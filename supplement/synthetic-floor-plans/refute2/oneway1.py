"""Does making ONE door one-way ever increase min(F)? Own solver (minsat), BSP buildings."""
import sys, json
import os
sys.path[:0] = ['.', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')]
import minsat, bsp, worlds

def minF(F, kmax=40, tl=30):
    V = sorted(F.V, key=repr); Y = sorted(F.Y, key=repr); vi = {v: i for i, v in enumerate(V)}
    succ = {(vi[v], y): frozenset(vi[x] for x in F.succ(v, y)) for v in V for y in Y}
    col = {vi[v]: frozenset(F.c[v]) for v in V}
    minsat.YIDX = {y: i for i, y in enumerate(Y)}
    L, d, W = minsat.beliefs(len(V), Y, frozenset(vi[v] for v in F.V0), succ); minsat.WORD = W
    C = [frozenset(c for v in S for c in col[v]) for S in L]
    cols = sorted(set().union(*C)); bad = minsat.incompat(L, d, C); cl = minsat.greedy_clique(len(L), bad, 30)
    if len(L) > 40: return None, len(L)
    for k in range(max(1, len(cl)), kmax):
        r, t, D = minsat.solve_k(L, d, C, cols, k, cl, tl)
        if r is None: return ('?', k), len(L)
        if r: assert minsat.verify(L, d, C, D); return k, len(L)
    return None, len(L)

rooms, seeds, types, sensing = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
t = int(types) if types.isdigit() else types
for seed in map(int, seeds.split(',')):
    w = bsp.random_building(rooms, seed, t, 0.3, 0.0)
    base, rb = minF(w.filter(sensing, 'room', 'all'))
    if not isinstance(base, int): print(json.dumps({'seed': seed, 'base': base, 'reach': rb})); continue
    two = [dd for dd in w.doors if dd[6] is None]
    for (i, typ, pos, a, b, d, ow) in two:
        for fwd in (True, False):
            ch = {("E", True): ">", ("E", False): "<", ("S", True): "v", ("S", False): "^"}[(d, fwd)]
            w2 = worlds._with_doors(w, {i: ch}, f"_d{i}{fwd}", keep_types=True)
            m2, r2 = minF(w2.filter(sensing, 'room', 'all'))
            if isinstance(m2, int) and m2 > base:
                print(json.dumps({'rooms': rooms, 'seed': seed, 'types': types, 'sensing': sensing, 'door': i, 'fwd': fwd, 'base': base, 'base_reach': rb, 'new': m2, 'new_reach': r2}), flush=True)
    print(json.dumps({'seed': seed, 'done': True, 'base': base, 'reach': rb}), flush=True)
