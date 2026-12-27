"""Independent implementation of the abstract world W(F) of robot.md Sec. 3 (B1)-(B5),
with my own random orthogonal drawing (random vertex order, random ports, random heights)."""
import random
from core import colours


def merge_initial(F):
    if len(F['V0']) == 1:
        return F
    iota = 'iota'
    delta = {k: set(v) for k, v in F['delta'].items()}
    for v0 in F['V0']:
        for y in F['Y']:
            for w in F['delta'].get((v0, y), set()):
                delta.setdefault((iota, y), set()).add(w)
    col = dict(F['col']); col[iota] = colours(F, F['V0'])
    return dict(V=list(F['V']) + [iota], V0={iota}, Y=F['Y'], delta=delta, col=col, C=F['C'])


def drawing(F, rng):
    E = []
    for (u, y), ws in sorted(F['delta'].items(), key=str):
        for w in sorted(ws, key=str):
            E.append((u, y, w))
    V = list(F['V']); rng.shuffle(V)
    pos = {v: i for i, v in enumerate(V)}
    used = set()
    def port(v):
        while True:
            x = 1000 * pos[v] + rng.randint(1, 999)
            if x not in used:
                used.add(x); return x
    tx = [port(e[0]) for e in E]
    hx = [port(e[2]) for e in E]
    H = list(range(1, len(E) + 1)); rng.shuffle(H)
    # crossings: (owner_vertical f, side, owner_horizontal e)
    cross = {}  # id -> (f, e)
    along = {i: [] for i in range(len(E))}  # list of (key, crossing id, role)
    cid = 0
    for e in range(len(E)):
        lo, hi = min(tx[e], hx[e]), max(tx[e], hx[e])
        for f in range(len(E)):
            if f == e:
                continue
            for side, x in (('t', tx[f]), ('h', hx[f])):
                if H[e] < H[f] and lo < x < hi:
                    c = cid; cid += 1
                    cross[c] = (f, e)
                    # position along e (horizontal role)
                    d = (x - tx[e]) if tx[e] < hx[e] else (tx[e] - x)
                    along[e].append(((1, d), c, 'h'))
                    # position along f (vertical role)
                    if side == 't':
                        along[f].append(((0, H[e]), c, 'v'))
                    else:
                        along[f].append(((2, -H[e]), c, 'v'))
    for e in along:
        along[e].sort()
    return E, along, cross


def build_world(F, model='dir', single=False, rng=None, juncol=None):
    rng = rng or random.Random(0)
    F = merge_initial(F)
    iota = next(iter(F['V0']))
    E, along, cross = drawing(F, rng)
    m = 2 if model == 'dir' else 4
    rho = {'v': 0, 'h': 1} if m == 2 else {'v': 0, 'h': 2}
    tau = {}  # (e, c) -> time
    maxt = 1
    for e, lst in along.items():
        prev = 1
        for _, c, role in lst:
            t = prev + 1
            while t % m != rho[role]:
                t += 1
            tau[(e, c)] = t; prev = t; maxt = max(maxt, t)
    T = 1 + max(1, maxt)
    clock = ['s%d' % i for i in range(m)]
    def L(t):
        return clock[t % m]
    Lam = list(F['Y']) + clock
    Cl = sorted(F['C'])
    copies = Cl if single else [None]
    col = {}
    def cc(g):
        return frozenset([g]) if g is not None else F['C']
    for v in F['V']:
        col[('room', v)] = F['col'][v]
    def P(e, t):
        if t == 0:
            return ('room', E[e][0])
        if t == T + 1:
            return ('room', E[e][2])
        for _, c, _r in along[e]:
            if tau[(e, c)] == t:
                return ('J', c)
        return ('p', e, t)
    beams = []
    for e in range(len(E)):
        for t in range(1, T + 2):
            lab = E[e][1] if t == 1 else L(t)
            beams.append((P(e, t - 1), lab, P(e, t)))
    for e in range(len(E)):
        for t in range(1, T + 1):
            r = P(e, t)
            if r not in col:
                col[r] = frozenset([rng.choice(Cl)]) if single else F['C']
    closets = []
    for g in copies:
        for u in F['V']:
            for y in F['Y']:
                K = ('K', u, y, g); col[K] = cc(g); closets.append(K)
                for t in range(1, T + 1):
                    q = ('q', u, y, t, g); col[q] = cc(g)
                    prevq = ('room', u) if t == 1 else ('q', u, y, t - 1, g)
                    beams.append((prevq, y if t == 1 else L(t), q))
                    nxt = L(t + 1)
                    for lam in Lam:
                        if model == 'dir':
                            if lam != nxt:
                                beams.append((q, lam, K))
                            beams.append((K, lam, q))  # crossing q->K reads lam-bar (always != L(t+1) unbarred)
                        else:
                            if lam != nxt:
                                beams.append((q, lam, K))
            Ku = ('Ku', u, g); col[Ku] = cc(g); closets.append(Ku)
            if model == 'dir':
                for lam in Lam:
                    beams.append((Ku, lam, ('room', u)))
            else:
                for s in clock:
                    beams.append((('room', u), s, Ku))
        for K in closets:
            if K[-1] == g:
                for lam in Lam:
                    beams.append((K, lam, K))
    delta = {}
    if model == 'dir':
        Ys = [(l, 1) for l in Lam] + [(l, -1) for l in Lam]
        for a, l, b in beams:
            delta.setdefault((a, (l, 1)), set()).add(b)
            delta.setdefault((b, (l, -1)), set()).add(a)
    else:
        Ys = list(Lam)
        for a, l, b in beams:
            delta.setdefault((a, l), set()).add(b)
            delta.setdefault((b, l), set()).add(a)
    regions = set(col)
    W = dict(V=sorted(regions, key=str), V0={('room', iota)}, Y=Ys, delta=delta, col=col, C=F['C'])
    cl = set(closets)
    def absorbing(I):
        s = set()
        for v in I:
            if v in cl:
                s |= col[v]
        return s == set(F['C'])
    info = dict(T=T, ncross=len(cross), nE=len(E), beams=len(beams), regions=len(regions), L=L, closets=cl)
    return W, absorbing, info
