"""Borderline test: optimal simulators (SAT) and their single-entry mutants; structural refuter vs BFS.
Also ablations: (a) no killing, (b) killing with closed walks of W_i only (ignoring D)."""
import sys, random
from world import *
from satmin import solve_k
import structref
from structref import refute
seed, N, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
abl = sys.argv[4] if len(sys.argv) > 4 else 'none'
rng = random.Random(seed)
from test_structref import oneway_world
_ctx = {}
def _W_killable(W, beta, b):
    # beta index in current base graph: recover i-position via structref's last nodes
    a = structref._cur_nodes[beta][0]
    delta = W['delta']; L = len(delta)
    # SCC of a in world graph
    def reach(x):
        s={x}; st=[x]
        while st:
            u=st.pop()
            for z in range(L):
                if u in delta[z] and delta[z][u] not in s: s.add(delta[z][u]); st.append(delta[z][u])
        return s
    R = reach(a); comp = {u for u in R if a in reach(u)}
    seen={(a,b)}; st=[(a,b)]
    while st:
        u,x=st.pop()
        for z in range(L):
            if u in delta[z] and delta[z][u] in comp:
                if x not in delta[z]: return True
                y=(delta[z][u],delta[z][x])
                if y not in seen: seen.add(y); st.append(y)
    return False
if abl == 'wkill':
    # WRONG probes: kill using closed walks of the survivor's world component only (ignores D)
    _orig = structref.killable
    def wk(W, E, comp, beta, b, L, _cache={}):
        return _W_killable(W, beta, b)
    structref.killable = wk
stats = {'agree': 0, 'mismatch': 0, 'refuted': 0, 'sim': 0, 'worlds': 0}
for it in range(N):
    n = rng.randint(3, 7)
    if mode == 'rev':
        W = random_world(rng, n, rng.randint(1, 2), rng.randint(0, 1), rng.choice([.6, .8, .9]), rng.choice([2, 3]), rng.randint(2, min(4, n)))
    else:
        W = oneway_world(rng, n, rng.randint(2, 3), rng.choice([.6, .8, .9]), rng.choice([2, 3]), rng.randint(2, min(4, n)))
    st, tr, C = info_automaton(W)
    if len(st) > 200: continue
    D = None
    for k in range(1, 6):
        ok, mdl = solve_k(W, st, tr, C, k, 'gen', True)
        if ok: D = mdl; break
    if D is None: continue
    stats['worlds'] += 1
    Dt, Dout = D; L = len(W['delta']); k = len(Dt)
    cands = [(Dt, Dout)]
    for _ in range(6):
        Dt2 = [row[:] for row in Dt]; Do2 = Dout[:]
        if rng.random() < .8:
            q = rng.randrange(k); z = rng.randrange(L); Dt2[q][z] = rng.randrange(k)
        else:
            q = rng.randrange(k); Do2[q] = rng.randrange(W['ncol'])
        cands.append((Dt2, Do2))
    for Dt2, Do2 in cands:
        ok, _ = check_sim(W, Dt2, Do2)
        r = refute(W, Dt2, Do2)
        if r == (not ok): stats['agree'] += 1
        else:
            stats['mismatch'] += 1
            if stats['mismatch'] <= 2: print('MISMATCH bfs_ok', ok, 'struct', r, W, Dt2, Do2)
        stats['refuted' if not ok else 'sim'] += 1
print(mode, seed, N, abl, stats)
