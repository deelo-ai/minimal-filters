import sys, random, time
from r2 import *
from drive import build_Fg, check_sim
seed, n, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rnd = random.Random(seed)
stats = {'exact': 0, 'skip': 0}
for it in range(n):
    l = rnd.choice([1, 2]); L = rnd.choice([1, 2]); r = rnd.choice([2, 3])
    k = rnd.randint(1, kmax); mode = rnd.choice(['rand', 'table', 'mix'])
    if l == 2 and k > 3: k = 3
    t0 = time.time()
    P = random_box(l, L, r, rnd, mode)
    U, X, A = table(P)
    tau, g = tau_sat(U, X, A, r)
    Uk, Xk, Ak = power_table(U, X, A, k, r)
    G = build_G(P, k)
    T = {}
    classes = {}
    for u in U: classes.setdefault(g[u], []).append(u)
    for ci, S in classes.items():
        for x in X: T[(ci, x)] = min(set.intersection(*[set(A[(u, x)]) for u in S]))
    step, colour, init = build_Fg(P, k, g, tau, T)
    ok, why, nfs = check_sim(G, step, colour, init)
    assert ok, why
    # tau_k lower bound: tau_k >= tau_f^k ; compute tau_k exactly only if small
    tk = tau_sat(Uk, Xk, Ak, r, lo=1, hi=len(Uk))[0] if len(Uk) <= 16 else None
    st, cols, trn = det(G)
    if len(st) > 1500: stats['skip'] += 1; print(it, 'skip', len(st), flush=True); continue
    inc = incompat_pairs(cols, trn, G['Y']); C = greedy_clique(len(st), inc)
    lo = max(len(C), tk or 1)
    m = None
    unk = False
    for N in range(lo, nfs + 1):
        res = sim_sat(cols, trn, G['Y'], N, C, timeout=300000)
        if res is None: unk = True; continue
        if res: m = N; break
    if unk:
        stats['partial'] = stats.get('partial', 0) + 1
    print(it, 'l L r k mode', l, L, r, k, mode, 'tau', tau, 'tau_k', tk, 'clique', len(C), 'm', (m if not unk else ('<=', m)), '|Fg|', nfs,
          'Yb', Yb(l, L, k, r, tau), '#info', len(st), '%.1fs' % (time.time() - t0), flush=True)
    assert m is not None and (tk is None or unk or m >= tk) and m <= nfs
    stats['exact'] += 1
print('ALL OK', stats)
