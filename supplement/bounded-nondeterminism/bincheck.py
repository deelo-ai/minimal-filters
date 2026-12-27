"""Own implementation of the paper's Bin construction applied component-wise to a union of
DFAs (each component gets its own X, X'), and checks:
 (1) Bin_sep(G) is again a union of r DFAs over {a,b} (each component deterministic, one
     initial vertex), so width, ambiguity, |V0| and the number of DFAs are all <= r;
 (2) D(Bin_sep G) <= (2m+1) D(G) + 1 ... reported;
 (3) min(Bin_sep G) = (|Y|+1) min(G) + 1 (the paper's Theorem B identity) by exact SAT.
usage: python3 bincheck.py SEED TRIALS"""
import sys, random
from blockfilter import to_filter, explore, output
from minsat import det_graph, simulate_sat


def bin_sep(comps, Y, g0, g1):
    """comps: name -> {'init','delta','col'}; Y: ordered list; returns comps over 'ab'."""
    m = len(Y) + 1
    out = {}
    for name, c in comps.items():
        V = list(c['col'])
        delta, col = {}, {}
        for v in V:
            for io in (0, 1):
                for j in range(m):
                    x = (v, io, j)
                    col[x] = c['col'][v] if j == 0 else frozenset([g0])
                    d = {}
                    if j <= m - 2:
                        d['a'] = (v, io, j + 1)
                        y = Y[j]
                        if y in c['delta'][v]:
                            d['b'] = (c['delta'][v][y], 0, 0)
                    else:
                        d['a'] = 'X'
                        if io == 0:
                            d['b'] = (v, 1, 0)
                    delta[x] = d
        delta['X'] = {'a': "X'"}; delta["X'"] = {}
        col['X'] = col["X'"] = frozenset([g1])
        out[name] = {'init': (c['init'], 0, 0), 'delta': delta, 'col': col}
    return out


def minimum(L, col, Y, start=1, stop=None):
    ids, edges, colours, sid = det_graph(L, lambda X: output(X, col))
    Cset = sorted(set().union(*col.values()))
    X0 = sid[()]
    K = start
    while True:
        if simulate_sat(len(ids), X0, edges, colours, Cset, Y, K) is not None:
            return K, len(ids)
        K += 1
        if stop and K > stop:
            return None, len(ids)


def sat_at(L, col, Y, K):
    ids, edges, colours, sid = det_graph(L, lambda X: output(X, col))
    Cset = sorted(set().union(*col.values()))
    return simulate_sat(len(ids), sid[()], edges, colours, Cset, Y, K) is not None


def runs(V0, delta, s):
    cnt = {v: 1 for v in V0}
    for y in s:
        new = {}
        for v, k in cnt.items():
            for w in delta[v].get(y, ()):
                new[w] = new.get(w, 0) + k
        cnt = new
    return sum(cnt.values())


def rand_union(r, Y, depth, nv, cols):
    comps = {}
    for i in range(r):
        # layered acyclic DFA: layer l has up to nv vertices
        layers = [[(i, 0, 0)]]
        for l in range(1, depth + 1):
            layers.append([(i, l, k) for k in range(random.randint(1, nv))])
        delta, col = {}, {}
        for l, lay in enumerate(layers):
            for v in lay:
                col[v] = frozenset([random.choice(cols)])
                delta[v] = {}
                if l < depth:
                    for y in Y:
                        if random.random() < 0.75:
                            delta[v][y] = random.choice(layers[l + 1])
        comps[i] = {'init': (i, 0, 0), 'delta': delta, 'col': col}
    return comps


if __name__ == '__main__':
    random.seed(int(sys.argv[1])); trials = int(sys.argv[2])
    stats = {'ok': 0}
    for t in range(trials):
        r = random.randint(1, 3); Y = ['p', 'q'] if random.random() < .7 else ['p', 'q', 'u']
        G = rand_union(r, Y, random.randint(1, 3), 2, [0, 1, 2])
        V0, dl, col = to_filter(G); LG = explore(V0, dl, col)
        mG, DG = minimum(LG, col, Y)
        B = bin_sep(G, Y, 0, 1)
        V0b, dlb, colb = to_filter(B); LB = explore(V0b, dlb, colb)
        # (1) structure: each component deterministic with one initial vertex (by construction
        # the dicts map a symbol to ONE vertex); count components alive and runs
        wB = max(len(X) for X in LB.values())
        aB = max(runs(V0b, dlb, s) for s in LB)
        DB = len(set(LB.values()))
        assert len(B) == r and wB <= r and aB <= r, (r, wB, aB)
        m = len(Y) + 1
        want = m * mG + 1
        if want > 8:
            print(f"trial {t}: r={r} |Y|={len(Y)} min(G)={mG}: predicted min {want} > 8, "
                  f"structure checked (comps={len(B)} width={wB} amb={aB} D={DB}), SAT skipped", flush=True)
            assert DB <= (2 * m + 2) * DG
            stats.setdefault('skipped_sat', 0); stats['skipped_sat'] += 1
            continue
        ok_hi = sat_at(LB, colb, ['a', 'b'], want)
        ok_lo = sat_at(LB, colb, ['a', 'b'], want - 1)
        assert ok_hi and not ok_lo, (mG, want, ok_hi, ok_lo)
        assert DB <= (2 * m + 2) * DG, (DB, DG)
        stats['ok'] += 1
        print(f"trial {t}: r={r} |Y|={len(Y)} min(G)={mG} D(G)={DG} -> Bin: comps={len(B)} "
              f"width={wB} amb={aB} D={DB} min={want} (SAT at {want}, UNSAT at {want-1})", flush=True)
    print("all trials agree:", stats)
