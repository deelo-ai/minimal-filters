"""Exact check of Lemma 3.5 (min(F) <= k0 iff tiling) on small block filters.
mode 'full' : SAT with K = k0 states, no symmetry breaking.
mode 'fixed': SAT with K = k0, images of the fooling set R fixed (WLOG, proof.md Sec. 7).
Always: (1) fooling set R checked directly (=> min >= k0);
        (2) the explicit YES simulator F'_t is checked on every string of L_I(F)."""
import random, sys, itertools, time
from blockfilter import *
from minsat import *
from tiling import tilings, yes_simulator

def fooling_check(inst, L, co):
    S, B = inst.S, inst.B
    words = [()]
    for d in range(1, B + 1):
        words += list(itertools.product(S, repeat=d))
    R = [tuple(('s', x) for x in w) for w in words]
    R += [(('pi', c),) for c in inst.T] + [(('#',),), (('s', 0), ('?', 1)), (('s', 2 ** (inst.b - 1)), ('?', 1))]
    assert len(R) == inst.k0()
    # suffixes available: strings z such that r z in L; search all pairs
    for r1, r2 in itertools.combinations(R, 2):
        ok = False
        if not co(L[r1]) & co(L[r2]): ok = True
        else:
            for z in [(y,) for y in inst.Y()]:
                if r1 + z in L and r2 + z in L and not co(L[r1 + z]) & co(L[r2 + z]):
                    ok = True; break
        assert ok, (r1, r2)
    return R

def fixed_pairs(inst, R):
    """state of r = index in R; transitions r -y-> r' whenever r' = r y is in R"""
    pos = {r: i for i, r in enumerate(R)}
    fx = []
    for r in R:
        if len(r) >= 1 and r[:-1] in pos:
            fx.append((pos[r[:-1]], r[-1], pos[r]))
    return fx

def main():
    seed, ntr, b, beta, mode = map(str, sys.argv[1:6])
    random.seed(int(seed)); b = int(b); beta = int(beta); ntr = int(ntr)
    stats = {'yes': 0, 'no': 0}
    for trial in range(ntr):
        nt = random.choice([1, 2, 2, 3]) if beta * b == 1 else random.choice([1, 2, 2])
        T = list(range(nt))
        p = random.choice([0.4, 0.6, 0.8])
        Rh = {(a, c) for a in T for c in T if random.random() < p}
        Rv = {(a, c) for a in T for c in T if random.random() < p}
        inst = Inst(b, beta, T, 0, Rh, Rv)
        V0, delta, col = to_filter(inst.components())
        L = explore(V0, delta, col)
        co = lambda X: output(X, col)
        ids, edges, colours, sid = det_graph(L, co)
        k0 = inst.k0()
        t1 = time.time()
        R = fooling_check(inst, L, co)
        til = tilings(beta * b, T, 0, Rh, Rv)
        fx = fixed_pairs(inst, R) if mode == 'fixed' else ()
        res = simulate_sat(len(ids), sid[()], edges, colours, sorted(ALL), inst.Y(), k0, fixed=fx)
        assert (res is not None) == bool(til), ("mismatch", T, Rh, Rv, bool(til))
        if res is not None:
            ok, s = check_simulator(L, co, res[0], res[1]); assert ok, s
            dl, cl, q0, nq = yes_simulator(inst, til[0])
            ok, s = check_simulator(L, co, dl, cl, q0); assert ok and nq == k0, s
            stats['yes'] += 1
        else:
            stats['no'] += 1
        print(f"trial {trial}: |T|={nt} |Rh|={len(Rh)} |Rv|={len(Rv)} D={len(ids)} k0={k0} tiling={bool(til)} "
              f"SAT(k0)={res is not None} time={time.time()-t1:.1f}s", flush=True)
    print(f"b={b} beta={beta} mode={mode}: {stats}; fooling set of size k0 verified each time; "
          f"min<=k0 iff tiling in all trials")


if __name__ == '__main__':
    main()
