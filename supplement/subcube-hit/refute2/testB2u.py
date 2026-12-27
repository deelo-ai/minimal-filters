"""Theorem B threshold regime: lower bound by SAT (UNSAT at hT+2), upper bound by building the
proof's explicit cover, turning it into a DFA, and checking it output-simulates F by product BFS."""
import sys, random, itertools, time
from lib import *
from fn import *
def cover_to_dfa_check(F, members, order, tr):
    # members: list of frozensets; DFA state i; delta(i,y)= first j with M_i.y <= M_j
    k = len(members); idx = {}
    init = [i for i, M in enumerate(members) if frozenset(F.V0) <= M][0]
    delta = {}
    for i, M in enumerate(members):
        for y in F.Y:
            D = F.step(M, y)
            if D:
                js = [j for j, M2 in enumerate(members) if D <= M2]
                if not js: return False, 'not closed'
                delta[(i, y)] = js[0]
    outc = {}
    seen = {(init, 0)}; st = [(init, 0)]
    while st:
        q, c = st.pop()
        lab = cell_label(F, order[c], 'sso')
        if outc.setdefault(q, lab) != lab: return False, 'output clash'
        for y in F.Y:
            if (c, y) in tr:
                if (q, y) not in delta: return False, 'undefined'
                nx = (delta[(q, y)], tr[(c, y)])
                if nx not in seen: seen.add(nx); st.append(nx)
    return True, k
m, n, seed, cnt = map(int, sys.argv[1:5]); rng = random.Random(seed)
T = 2 ** (n + 1) - 1; Pmax = (3 ** (m + 1) - 1) // 2
allp = [''.join(t) for t in itertools.product('01*', repeat=m)]
for it in range(cnt):
    fam = sorted(rng.sample(allp, rng.randint(1, min(5, len(allp)))))
    F, ids = build(fam, m, n); order, tr = det(F); R = set().union(*order)
    for C in order: cell_label(F, C, 'sso')
    h = hnum(fam, m); t0 = time.time()
    # hitting set
    pts = [''.join(t) for t in itertools.product('01', repeat=m)]
    Sig = next(S for S in itertools.combinations(pts, h) if all(any(cons(p, s) for s in S) for p in fam))
    pref = set()
    for r in range(m + 1):
        for w in itertools.product('01*', repeat=r):
            C = frozenset(F.V0)
            for a in w: C = F.step(C, a)
            pref.add(C)
    mem = list(pref)
    for s in Sig:
        for e in range(n + 1):
            for v in itertools.product('01', repeat=e):
                M = {ids[('lam', e)]} | {ids[('l', e, i, s[i - 1])] for i in range(1, m + 1) if ('l', e, i, s[i - 1]) in ids} \
                    | {ids[('reg', e, j, v[j - 1])] for j in range(1, e + 1)}
                mem.append(frozenset(M) & R)
    mem += [frozenset({ids[('o', 0)]}), frozenset({ids[('o', 1)]})]
    mem = list(dict.fromkeys(mem))
    ok, k = cover_to_dfa_check(F, mem, order, tr)
    low = sim_sat(F, h * T + 2) if (len(sys.argv) < 6) else None
    thr_ok = ok and (k <= h * T + Pmax + 2) and not low
    print(fam, 'h', h, 'T', T, 'Pmax', Pmax, '|V|', F.nv, 'cells', len(order), 'explicit cover valid', ok, 'size', k,
          'SAT(hT+2)', low, '=> min in [%d,%d]' % (h * T + 3, k), 'THRESHOLD-OK' if thr_ok and T > Pmax + 1 else ('ok' if thr_ok else 'VIOLATION'),
          '%.1fs' % (time.time() - t0), flush=True)
