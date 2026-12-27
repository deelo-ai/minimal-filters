"""Real map -> region graph (rooms + doorways).  Written from scratch for track robot-real.

Two sources:
  * ipa_room_segmentation test maps (Bormann et al., ICRA 2016): real occupancy maps
    (laser scans of Freiburg 52/79/101, Intel lab, ... and drawn office plans) together with
    a hand-made ground-truth room segmentation (the same map with black separating lines
    drawn across doorways).  0.05 m/pixel.
  * HouseExpo (Li et al., 2019; MIT licence): 35,126 floor plans (from SUNCG) given as a
    free-space polygon plus axis-aligned bounding boxes of rooms with category labels.

A RegionGraph has
  rooms : list of dicts {id, area_m2, cx, cy, elong, cat}
  doors : list of dicts {a, b, width_m, cx, cy, nx, ny}   (nx,ny = unit normal from a to b)
Doors are the connected components of the contact between two room labels inside the free
space; a contact narrower than `min_door_m` is discarded (wall leaks / scan noise).
"""
import json
import numpy as np
from scipy import ndimage

import os
IPA_DIR = (os.path.join(os.path.dirname(os.path.abspath(__file__)), "../data/ipa/"
           "ipa_coverage_planning-noetic_dev/ipa_room_segmentation/common/files/test_maps/"))
HE_DIR = (os.path.join(os.path.dirname(os.path.abspath(__file__)), "../data/houseexpo/"
          "HouseExpo-master/HouseExpo/json/"))

IPA_MAPS = ["Freiburg101_scan", "Freiburg52_scan", "Freiburg79_scan", "NLB", "lab_a_scan",
            "lab_b_scan", "lab_c_scan", "lab_d_scan", "lab_f_scan", "lab_intel", "lab_ipa",
            "office_a", "office_b", "office_c", "office_d", "office_e", "office_f", "office_g",
            "office_h", "office_i"]


def _png(path):
    from PIL import Image
    return np.array(Image.open(path).convert("L"))


def graph_from_labels(free, lab, res, min_door_m=0.4, min_room_px=0):
    """free: bool grid; lab: int grid (0 = unlabelled), labels 1..K on free pixels.
    Unlabelled free pixels are given the label of the nearest labelled pixel (only inside the
    free components that contain labelled pixels).  Returns (rooms, doors, lab_filled)."""
    lab = lab.copy()
    lab[~free] = 0
    comp, nc = ndimage.label(free)
    keep = np.zeros(nc + 1, bool)
    keep[np.unique(comp[lab > 0])] = True
    keep[0] = False
    free = keep[comp]
    if (free & (lab == 0)).any():
        _, (ii, jj) = ndimage.distance_transform_edt(lab == 0, return_indices=True)
        fill = lab[ii, jj]
        lab = np.where(free & (lab == 0), fill, lab)
    lab[~free] = 0
    # contacts between different labels (4-neighbourhood)
    H, W = lab.shape
    contact = {}
    for (di, dj) in ((0, 1), (1, 0)):
        A = lab[:H - di, :W - dj]
        B = lab[di:, dj:]
        m = (A > 0) & (B > 0) & (A != B)
        ys, xs = np.nonzero(m)
        for y, x in zip(ys, xs):
            a, b = int(A[y, x]), int(B[y, x])
            key = (min(a, b), max(a, b))
            contact.setdefault(key, []).append((y, x, a, di, dj))
    rooms = []
    ids = sorted(set(np.unique(lab)) - {0})
    for r in ids:
        ys, xs = np.nonzero(lab == r)
        if len(ys) < max(1, min_room_px):
            pass
        c = np.cov(np.vstack([xs, ys])) if len(ys) > 2 else np.eye(2)
        ev = np.sort(np.linalg.eigvalsh(c))
        elong = float(np.sqrt(ev[1] / max(ev[0], 1e-9)))
        rooms.append(dict(id=int(r), area_m2=round(len(ys) * res * res, 2), cx=float(xs.mean()),
                          cy=float(ys.mean()), elong=round(elong, 2), cat=None, px=int(len(ys))))
    doors = []
    for (a, b), pts in contact.items():
        grid = np.zeros((H, W), bool)
        for (y, x, _, _, _) in pts:
            grid[y, x] = True
        cl, ncl = ndimage.label(grid, structure=np.ones((3, 3)))
        for k in range(1, ncl + 1):
            sel = [p for p in pts if cl[p[0], p[1]] == k]
            ys = np.array([p[0] for p in sel]); xs = np.array([p[1] for p in sel])
            width = max(ys.max() - ys.min(), xs.max() - xs.min()) + 1
            if width * res < min_door_m:
                continue
            # normal from a to b: average step direction of the contacts
            nx = ny = 0.0
            for (y, x, s, di, dj) in sel:
                sgn = 1 if s == a else -1    # A side holds label s at (y,x); B side at (y+di,x+dj)
                ny += sgn * di; nx += sgn * dj
            nrm = (nx * nx + ny * ny) ** 0.5 or 1.0
            doors.append(dict(a=a, b=b, width_m=round(width * res, 2), cx=float(xs.mean()),
                              cy=float(ys.mean()), nx=nx / nrm, ny=ny / nrm))
    return rooms, doors, lab


def load_ipa(name, min_room_m2=1.0, min_door_m=0.4, res=0.05):
    M = _png(IPA_DIR + name + ".png")
    G = _png(IPA_DIR + name + "_gt_segmentation.png")
    free = M > 250
    gl, n = ndimage.label(G > 250)
    sizes = np.bincount(gl.ravel())
    big = np.zeros(n + 1, int)
    k = 0
    for i in range(1, n + 1):
        if sizes[i] * res * res >= min_room_m2:
            k += 1
            big[i] = k
    lab = big[gl]
    rooms, doors, labf = graph_from_labels(free, lab, res, min_door_m)
    return dict(name=name, src="ipa", res=res, rooms=rooms, doors=doors), labf


HE_CATS = None


def load_houseexpo(hid, ppm=20, min_room_m2=1.0, min_door_m=0.5):
    """Rasterise at ppm pixels per metre.  Room label of a free pixel = the room box with the
    smallest area that contains it (boxes overlap on shared walls); free pixels in no box get
    the nearest label.  Boxes are rooms; category = HouseExpo label."""
    from PIL import Image, ImageDraw
    d = json.load(open(HE_DIR + hid + ".json"))
    V = np.array(d["verts"], float)
    x0, y0 = V.min(0) - 0.2
    x1, y1 = V.max(0) + 0.2
    W, H = int((x1 - x0) * ppm) + 1, int((y1 - y0) * ppm) + 1
    img = Image.new("L", (W, H), 0)
    ImageDraw.Draw(img).polygon([((x - x0) * ppm, (y - y0) * ppm) for x, y in V], fill=255)
    free = np.array(img) > 0
    free = ndimage.binary_opening(free, iterations=1)   # remove one-pixel slivers
    boxes = []
    for cat, bl in d["room_category"].items():
        for bb in bl:
            boxes.append((cat, bb))
    lab = np.zeros((H, W), int)
    best = np.full((H, W), np.inf)
    for i, (cat, (bx0, by0, bx1, by1)) in enumerate(boxes):
        a = (bx1 - bx0) * (by1 - by0)
        c0, c1 = int(max(0, (bx0 - x0) * ppm)), int(min(W, (bx1 - x0) * ppm + 1))
        r0, r1 = int(max(0, (by0 - y0) * ppm)), int(min(H, (by1 - y0) * ppm + 1))
        sub = best[r0:r1, c0:c1]
        m = (a < sub) & free[r0:r1, c0:c1]
        sub[m] = a
        lab[r0:r1, c0:c1][m] = i + 1
    # a box may end up with several disconnected pieces; keep the largest as the room and
    # relabel small pieces as unlabelled (they get the nearest label)
    res = 1.0 / ppm
    out = np.zeros_like(lab)
    k = 0
    cats = {}
    for i in range(1, len(boxes) + 1):
        cl, nc = ndimage.label(lab == i)
        if nc == 0:
            continue
        sz = np.bincount(cl.ravel())[1:]
        j = int(np.argmax(sz)) + 1
        if sz[j - 1] * res * res < min_room_m2:
            continue
        k += 1
        out[cl == j] = k
        cats[k] = boxes[i - 1][0]
    rooms, doors, labf = graph_from_labels(free, out, res, min_door_m)
    for r in rooms:
        r["cat"] = cats[r["id"]]
    return dict(name=hid, src="houseexpo", res=res, rooms=rooms, doors=doors), labf


def _disk(r):
    y, x = np.mgrid[-r:r + 1, -r:r + 1]
    return x * x + y * y <= r * r


def geodesic_fill(free, lab, max_iter=100000):
    """Grow labels inside `free` by 4-neighbour BFS rounds (ties: larger label wins)."""
    lab = lab.copy()
    for _ in range(max_iter):
        todo = free & (lab == 0)
        if not todo.any():
            break
        g = ndimage.grey_dilation(lab, footprint=np.array([[0, 1, 0], [1, 1, 1], [0, 1, 0]], bool))
        new = todo & (g > 0)
        if not new.any():
            break
        lab[new] = g[new]
    return lab


def load_houseexpo(hid, ppm=20, door_r_m=0.45, min_room_m2=1.0, min_door_m=0.5):
    """Morphological room segmentation of a HouseExpo plan (the box annotation of HouseExpo is
    inconsistent with room_num in ~45% of plans, so boxes are used for categories only).
    free = polygon rasterised at ppm px/m; cores = components of free eroded by a disk of radius
    door_r_m (openings narrower than 2*door_r_m are doorways); every free pixel joins the core
    that reaches it first by a geodesic BFS; region category = the HouseExpo category covering
    most of its pixels (smallest containing box), 'Unlabelled' if boxes cover < 50%."""
    from PIL import Image, ImageDraw
    d = json.load(open(HE_DIR + hid + ".json"))
    V = np.array(d["verts"], float)
    x0, y0 = V.min(0) - 0.2
    x1, y1 = V.max(0) + 0.2
    W, H = int((x1 - x0) * ppm) + 1, int((y1 - y0) * ppm) + 1
    img = Image.new("L", (W, H), 0)
    ImageDraw.Draw(img).polygon([((x - x0) * ppm, (y - y0) * ppm) for x, y in V], fill=255)
    free = np.array(img) > 0
    res = 1.0 / ppm
    # distance segmentation (Bormann et al. 2016, algorithm 2): the threshold on the
    # distance-to-wall map that yields the largest number of cores of area >= 0.05 m^2
    dist = ndimage.distance_transform_edt(free) * res
    bestt, bestc = door_r_m, -1
    for t in np.arange(0.25, 1.51, 0.05):
        cl, nc = ndimage.label(dist > t)
        if nc == 0:
            break
        cnt = int((np.bincount(cl.ravel())[1:] * res * res >= 0.05).sum())
        if cnt > bestc:
            bestc, bestt = cnt, t
    core = dist > bestt
    cl, nc = ndimage.label(core)
    sz = np.bincount(cl.ravel())
    keep = np.zeros(nc + 1, int)
    k = 0
    for i in range(1, nc + 1):
        if sz[i] * res * res >= 0.05:      # tiny cores are noise
            k += 1
            keep[i] = k
    lab = keep[cl]
    comp, ncomp = ndimage.label(free)
    lab = geodesic_fill(free, lab)
    # drop regions below min_room_m2 by re-growing their pixels from neighbours
    for _ in range(3):
        cnt = np.bincount(lab.ravel(), minlength=lab.max() + 1)
        small = [i for i in range(1, len(cnt)) if 0 < cnt[i] * res * res < min_room_m2]
        if not small:
            break
        m = np.isin(lab, small)
        lab[m] = 0
        lab = geodesic_fill(free, lab)
    # relabel 1..K
    ids = sorted(set(np.unique(lab)) - {0})
    remap = np.zeros(lab.max() + 1, int)
    for j, i in enumerate(ids):
        remap[i] = j + 1
    lab = remap[lab]
    # categories from boxes
    catmap = np.zeros((H, W), int)
    best = np.full((H, W), np.inf)
    names = ["Unlabelled"]
    for cat, bl in d["room_category"].items():
        for (bx0, by0, bx1, by1) in bl:
            names.append(cat)
            a = (bx1 - bx0) * (by1 - by0)
            c0, c1 = int(max(0, (bx0 - x0) * ppm)), int(min(W, (bx1 - x0) * ppm + 1))
            r0, r1 = int(max(0, (by0 - y0) * ppm)), int(min(H, (by1 - y0) * ppm + 1))
            sub = best[r0:r1, c0:c1]
            m = a < sub
            sub[m] = a
            catmap[r0:r1, c0:c1][m] = len(names) - 1
    rooms, doors, labf = graph_from_labels(free, lab, res, min_door_m)
    for r in rooms:
        vals = np.bincount(catmap[labf == r["id"]], minlength=len(names))
        j = int(np.argmax(vals[1:])) + 1 if len(vals) > 1 else 0
        r["cat"] = names[j] if vals[j] >= 0.5 * vals.sum() else "Unlabelled"
    return dict(name=hid, src="houseexpo", res=res, rooms=rooms, doors=doors,
                room_num=d.get("room_num")), labf
