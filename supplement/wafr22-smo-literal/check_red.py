import itertools, sys, time
from tiling_red import Inst, build_filter, expected_k, DIRS
from filtertools import Filter, product_test, sat_min_leq


def entries(I):
    Z = [('th', t) for t in I.T] + [('la', d, a) for d in DIRS for a in I.T]
    Z += [('ka', d, b) for d in DIRS for b in I.T] + [('OL', d) for d in DIRS] + [('OS', d) for d in DIRS]
    return Z


def bits(x):
    return tuple(str(b) for b in x)


def fooling(I):
    N = I.N
    K = []
    for j in range(N + 1):
        for p in itertools.product((0, 1), repeat=j):
            K.append(bits(p))
    for x in I.cells():
        for Z in entries(I):
            K.append(bits(x) + (Z,))
    z = bits((0,) * N)
    t1 = I.T[0]
    K.append(('0', ('s', 1))); K.append(('1', ('s', 1)))
    for Z in entries(I):
        K.append(z + (Z, '?'))
    K.append(z + (('la', 'h', t1), 'rho')); K.append(z + (('th', t1), 'rho'))
    K.append(z + ('nat', ('mu', 'h'), ('pi', 'h', t1), 'inv'))
    K.append(z + ('nat', ('pi', 'h', t1), 'inv'))
    return K


def tilings(I):
    cells = I.cells()
    for vals in itertools.product(I.T, repeat=len(cells)):
        tau = dict(zip(cells, vals))
        if tau[(0,) * I.N] != I.t0:
            continue
        ok = True
        for x in cells:
            for d in DIRS:
                x2 = I.inc(x, d)
                if x2 is not None and (tau[x], tau[x2]) not in I.R[d]:
                    ok = False; break
            if not ok:
                break
        if ok:
            yield tau


def D_tau(I, F, tau):
    """intended simulator; states are strings of K (as names)."""
    N = I.N
    dt = {}; out = {}
    def st(name, col):
        out[name] = col; return name
    for j in range(N + 1):
        for p in itertools.product((0, 1), repeat=j):
            st(('P', p), ('d', j))
    for x in I.cells():
        for Z in entries(I):
            st(('M', x, Z), 'e')
    sinks = [('b', 0), ('b', 1)] + [('eta', Z) for Z in entries(I)] + ['w0', 'w1', 'bL', 'bS']
    for c in sinks:
        st(('K', c), c)
    for j in range(N + 1):
        for p in itertools.product((0, 1), repeat=j):
            if j < N:
                for a in (0, 1):
                    dt[(('P', p), str(a))] = ('P', p + (a,))
            for i in range(1, j + 1):
                dt[(('P', p), ('s', i))] = ('K', ('b', p[i - 1]))
    for x in I.cells():
        for Z in entries(I):
            dt[(('P', x), Z)] = ('M', x, Z)
        dt[(('P', x), 'nat')] = ('M', x, ('th', tau[x]))
        for Z in entries(I):
            q = ('M', x, Z)
            for i in range(1, N + 1):
                dt[(q, ('s', i))] = ('K', ('b', x[i - 1]))
            dt[(q, '?')] = ('K', ('eta', Z))
            dt[(q, 'rho')] = ('K', 'w1' if Z[0] == 'th' else 'w0')
        for a in I.T:
            for d in DIRS:
                x2 = I.inc(x, d)
                if x2 is not None:
                    dt[(('M', x, ('th', a)), ('mu', d))] = ('M', x2, ('la', d, a))
        for d in DIRS:
            for b in I.T:
                for a in I.T:
                    dt[(('M', x, ('la', d, a)), ('pi', d, b))] = ('M', x, ('ka', d, b) if (a, b) not in I.R[d] else ('OL', d))
                for c in I.T:
                    dt[(('M', x, ('th', c)), ('pi', d, b))] = ('M', x, ('ka', d, b) if c == b else ('OS', d))
                # inv from Conf: L if the left/lower neighbour's tile is incompatible with b
                xm = [y for y in I.cells() if I.inc(y, d) == x]
                if xm and (tau[xm[0]], b) not in I.R[d]:
                    dt[(('M', x, ('ka', d, b)), 'inv')] = ('K', 'bL')
                else:
                    dt[(('M', x, ('ka', d, b)), 'inv')] = ('K', 'bS')
            dt[(('M', x, ('OL', d)), 'inv')] = ('K', 'bL')
            dt[(('M', x, ('OS', d)), 'inv')] = ('K', 'bS')
    return (('P', ()), dt, out)


def main(T, H, Vr, t0, n, do_sat=True, pin=True):
    I = Inst(T, H, Vr, t0, n)
    V, V0, Y, delta, colour = build_filter(I)
    F = Filter(V, V0, Y, delta, colour)
    # each component deterministic?
    comps = {}
    nondet = 0
    for (v, y), ts in delta.items():
        if len(ts) > 1:
            nondet += 1
    print(f"|V|={len(V)} |V0|={len(V0)} |Y|={len(Y)} nondet-pairs={nondet}")
    rep, trans = F.det()
    print(f"|Det|={len(rep)}  SSO={F.is_sso(rep)}")
    k = expected_k(I)
    K = fooling(I)
    Kset = [F.run(s) for s in K]
    assert all(Kset), "fooling string not in L(F)"
    print(f"k={k} |K|={len(K)}")
    assert len(K) == k
    bad = 0
    for i in range(len(K)):
        for j in range(i + 1, len(K)):
            if F.compatible(Kset[i], Kset[j]):
                bad += 1
    print("fooling set pairwise incompatible:", bad == 0)
    til = list(tilings(I))
    print("number of valid tilings:", len(til))
    for tau in til[:3]:
        D = D_tau(I, F, tau)
        print("  D_tau simulates F (product test):", product_test(F, D), " states:", len(D[2]))
    if do_sat:
        pinmap = None
        if pin:
            # justified by the fooling-set lemma: in a k-state simulator every state is the
            # image of a unique member of K, and a string can only share a state with a
            # compatible member.
            pinmap = {}
            for S in rep:
                pinmap[S] = [i for i, KS in enumerate(Kset) if F.compatible(S, KS)]
                assert pinmap[S], "string compatible with no fooling member"
            pinmap[F.V0] = [K.index(())]
        t = time.time()
        r, size = sat_min_leq(F, rep, trans, k, pin=pinmap)
        print(f"SAT(min<=k={k}): {r}  (vars,clauses)={size}  {time.time()-t:.1f}s")
        return r, len(til)


if __name__ == '__main__':
    T = [1, 2]
    print("=== YES: checkerboard")
    main(T, {(1, 2), (2, 1)}, {(1, 2), (2, 1)}, 1, 1)
    print("=== NO: H={(1,2)} V={(1,2)}")
    main(T, {(1, 2)}, {(1, 2)}, 1, 1)
