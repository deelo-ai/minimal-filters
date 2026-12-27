"""Figures for the robotics paper, built only from CSV files committed in the repository.
Run from the repository root:  python3 -I papers/src/fig/make_figs.py
Two certified values closed after the CSV export are patched in explicitly (see PATCH)."""
import csv, math, collections, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = os.path.join("papers", "src", "fig")
BLUE, ORANGE, AQUA, GREY, TXT = "#257de0", "#f47230", "#00b894", "#999999", "#333333"
plt.rcParams.update({"font.size": 8, "axes.edgecolor": "#888888", "axes.labelcolor": TXT,
                     "xtick.color": TXT, "ytick.color": TXT, "axes.spines.top": False,
                     "axes.spines.right": False, "font.family": "serif"})

R3 = os.path.join("supplement", "real-building-maps", "csv")
# PATCH: values certified after the CSV export (supplement/real-building-maps/README.md, section 4)
PATCH = {"lab_f_scan": (65, 65), "office_e": (39, 65)}

# ---------- Figure: Theorem 1 on real connected buildings and small graphs
rows = list(csv.DictReader(open(os.path.join(R3, "fig4_theorem1_realmaps.csv"))))
conn = [x for x in rows if x["comps"] == "1" and int(x["n"]) >= 3]
pts = collections.Counter(); intervals = []
for x in conn:
    if x["triangles"] == "0":
        continue
    n, t = int(x["n"]), int(x["triangle_pairs"])
    lb, ub = PATCH.get(x["map"], (int(x["U_lb"]), int(x["U_ub"])))
    if lb == ub:
        pts[(t, lb - n, x["src"])] += 1
    else:
        intervals.append((t, lb - n, ub - n, x["map"]))
small = list(csv.DictReader(open(os.path.join(R3, "fig5_idbeam_smallgraphs.csv"))))
spts = collections.Counter()
for x in small:
    if x["triangles"] != "0":
        # small connected graphs: t computed from the edge list
        E = [tuple(map(int, e.split("-"))) for e in x["edges"].split()]
        adj = collections.defaultdict(set)
        for a, b in E: adj[a].add(b); adj[b].add(a)
        tp = sum(1 for a, b in E if adj[a] & adj[b])
        spts[(tp, int(x["min_minus_n"]))] += 1
fig, ax = plt.subplots(figsize=(3.4, 2.5))
ts = range(0, 17)
ax.plot(ts, [t + 1 for t in ts], color=GREY, lw=1, ls="--", label="proved bounds $1$ and $t+1$")
ax.plot(ts, [1 for t in ts], color=GREY, lw=1, ls="--")
for (t, g), c in spts.items():
    ax.scatter(t, g, s=10 + 3 * c, color=AQUA, edgecolor="white", lw=0.5, zorder=3)
for (t, g, src), c in pts.items():
    ax.scatter(t + (0.25 if src == "ipa" else -0.25), g, s=22 + 2 * c, facecolor="none", edgecolor=BLUE if src == "ipa" else ORANGE, lw=1.3, zorder=4)
# intervals (office_e, t = 58) lie outside the plotted range; stated in the caption
ax.scatter([], [], color=AQUA, s=14, label="all graphs, $n\\leq 6$ (exhaustive)")
ax.scatter([], [], facecolor="none", edgecolor=BLUE, lw=1.3, s=22, label="ipa maps (certified)")
ax.scatter([], [], facecolor="none", edgecolor=ORANGE, lw=1.3, s=22, label="HouseExpo (certified)")
ax.set_xlim(0, 16); ax.set_ylim(0, 17); ax.set_yticks(range(0, 17, 2))
ax.set_xlabel("triangle pairs $t$"); ax.set_ylabel("$U_{\\det}-n$")
ax.legend(frameon=False, fontsize=6.5, loc="upper left")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "thm1_gap.pdf")); plt.close(fig)

# ---------- Figure: bits saved over the belief tracker
def saved(fn):
    out = collections.Counter()
    for x in csv.DictReader(open(os.path.join(R3, fn))):
        if x["U_opt"] == "1" and x["task"] == "room":
            out[math.ceil(math.log2(int(x["reach"]))) - math.ceil(math.log2(max(1, int(x["U_ub"]))))] += 1
    return out
a, b = saved("fig1_ipa_overview.csv"), saved("fig2_houseexpo.csv")
fig, ax = plt.subplots(figsize=(3.4, 2.0))
ks = [0, 1, 2]
na, nb = sum(a.values()), sum(b.values())
ax.set_xlim(-0.6, 3.6)
ax.bar([k - 0.18 for k in ks], [100 * a[k] / na for k in ks], width=0.34, color=BLUE, label=f"ipa ({na} certified rows)")
ax.bar([k + 0.18 for k in ks], [100 * b[k] / nb for k in ks], width=0.34, color=ORANGE, label=f"HouseExpo ({nb} certified rows)")
ax.set_xticks(ks); ax.set_xlabel("bits saved, $\\lceil\\log_2 \\mathrm{reach}\\rceil-\\lceil\\log_2 U_{\\det}\\rceil$")
ax.set_ylabel("% of rows"); ax.set_ylim(0, 105); ax.legend(frameon=False, fontsize=6.5, loc="upper right")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "bits_saved.pdf")); plt.close(fig)

# ---------- Figure: certification rate against tracker size (60 s budget, room task, all sensing models)
def cert_rate(fn):
    bins = [(1, 25), (25, 50), (50, 100), (100, 200), (200, 10**9)]
    tot = collections.Counter(); ok = collections.Counter()
    for x in csv.DictReader(open(os.path.join(R3, fn))):
        if x["task"] != "room" or not x["reach"]:
            continue
        r = int(x["reach"])
        for i, (lo, hi) in enumerate(bins):
            if lo <= r < hi:
                tot[i] += 1; ok[i] += x["U_opt"] == "1"
    return bins, tot, ok
syn = {0: (369, 369), 1: (132, 137), 2: (62, 98), 3: (12, 41), 4: (2, 12)}  # feasibility counts, supplement/synthetic-floor-plans/README.md, section 10
fig, ax = plt.subplots(figsize=(3.4, 2.5))
labels = ["<25", "25–49", "50–99", "100–199", "≥200"]
for off, fn, col, name in [(-0.27, "fig1_ipa_overview.csv", BLUE, "ipa"), (0.0, "fig2_houseexpo.csv", ORANGE, "HouseExpo")]:
    bins, tot, ok = cert_rate(fn)
    xs = [i for i in range(5) if tot[i]]
    ax.bar([i + off for i in xs], [100 * ok[i] / tot[i] for i in xs], width=0.25, color=col, label=name)
    print(name, {labels[i]: (ok[i], tot[i]) for i in xs})
ax.bar([i + 0.27 for i in syn], [100 * syn[i][0] / syn[i][1] for i in syn], width=0.25, color=AQUA, label="synthetic (657 instances)")
ax.set_xticks(range(5)); ax.set_xticklabels(labels, fontsize=7); ax.set_ylim(0, 115)
ax.set_xlabel("beliefs reachable in the tracker"); ax.set_ylabel("% certified optimal")
ax.legend(frameon=False, fontsize=6.5, ncol=3, loc="lower center", bbox_to_anchor=(0.5, 1.0),
          columnspacing=0.8, handlelength=1.2, handletextpad=0.4)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "cert_rate.pdf")); plt.close(fig)
print("ok", dict(pts), intervals, dict(spts))
