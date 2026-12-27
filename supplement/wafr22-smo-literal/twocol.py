"""2-colour transform for SSO filters and independent SAT checks."""
import sys, time, itertools
from tiling_red import Inst, build_filter, expected_k
from filtertools import Filter, sat_min_leq, product_test
from check_red import fooling, D_tau, tilings

def two_colour(V, V0, Y, delta, colour):
    cols = sorted({c for v in V for c in colour[v]}, key=str)
    L = max(1, (len(cols)).bit_length())
    code = {c: [((i + 1) >> j) & 1 for j in range(L)] for i, c in enumerate(cols)}  # codes nonzero
    psi = [('psi', j) for j in range(L)]
    V2 = set(V) | {'S0', 'S1'}
    d2 = {k: set(v) for k, v in delta.items()}
    col2 = {v: {0} for v in V}
    col2['S0'] = {0}; col2['S1'] = {1}
    for v in V:
        (c,) = tuple(colour[v])  # vertex single-output
        for j in range(L):
            d2[(v, psi[j])] = {'S1' if code[c][j] else 'S0'}
    return V2, V0, list(Y) + psi, d2, col2, code, psi

def run(T, H, Vr, t0, n, mode):
    I = Inst(T, H, Vr, t0, n)
    V, V0, Y, delta, colour = build_filter(I)
    F1 = Filter(V, V0, Y, delta, colour)
    V2, V0, Y2, d2, col2, code, psi = two_colour(V, V0, Y, delta, colour)
    F = Filter(V2, V0, Y2, d2, col2)
    rep, trans = F.det()
    print("2-colour filter: |V|=%d |Y|=%d |Det|=%d SSO=%s colours=%s" % (len(V2), len(Y2), len(rep), F.is_sso(rep), sorted({c for v in V2 for c in col2[v]})))
    k = expected_k(I) + 1
    K = fooling(I)
    # add a string with colour 1
    one = None
    for s in K:
        S = F1.run(s)
        (c,) = tuple(F1.Cunion(S))
        j = [jj for jj in range(len(psi)) if code[c][jj] == 1][0]
        one = s + (psi[j],); break
    K = K + [one]
    KS = [F.run(s) for s in K]
    assert all(KS) and len(K) == k
    if mode == 'fool':
        pin = {}
        # symmetry breaking only: fooling strings occupy distinct states; relabel kappa_i -> i
        # (encoded as: m[S_kappa_i, i] forced true)
        r, sz = sat_fool(F, rep, trans, k, KS)
    else:
        pin = {S: [i for i, X in enumerate(KS) if F.compatible(S, X)] for S in rep}
        pin[F.V0] = [K.index(())]
        r, sz = sat_min_leq(F, rep, trans, k, pin=pin)
    print("SAT(min <= k+1 = %d): %s %s" % (k, r, sz))
    r2 = None
    return r

def sat_fool(F, rep, trans, k, KS):
    # same encoding as sat_min_leq but with only symmetry-breaking units
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc, EncType
    import filtertools
    Ss = list(rep); idx = {S: i for i, S in enumerate(Ss)}
    cols = sorted({c for S in Ss for c in F.Ccap(S)}, key=str); cidx = {c: i for i, c in enumerate(cols)}
    Ys = sorted({y for (_, y) in trans}, key=str); yidx = {y: i for i, y in enumerate(Ys)}
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    m = {(i, q): new() for i in range(len(Ss)) for q in range(k)}
    t = {(q, yi, q2): new() for q in range(k) for yi in range(len(Ys)) for q2 in range(k)}
    o = {(q, ci): new() for q in range(k) for ci in range(len(cols))}
    cl = []
    for i, X in enumerate(KS):
        cl.append([m[(idx[X], i)]])
    for q in range(k):
        for yi in range(len(Ys)):
            enc = CardEnc.atmost([t[(q, yi, q2)] for q2 in range(k)], 1, top_id=nv[0], encoding=EncType.seqcounter)
            nv[0] = max(nv[0], enc.nv); cl.extend(enc.clauses)
        cl.append([o[(q, ci)] for ci in range(len(cols))])
    # initial
    i0 = idx[F.V0]
    for (S, y), T in trans.items():
        i, j, yi = idx[S], idx[T], yidx[y]
        for q in range(k):
            cl.append([-m[(i, q)]] + [t[(q, yi, q2)] for q2 in range(k)])
            for q2 in range(k):
                cl.append([-m[(i, q)], -t[(q, yi, q2)], m[(j, q2)]])
    for S in Ss:
        i = idx[S]; okc = F.Ccap(S)
        for q in range(k):
            for c, ci in cidx.items():
                if c not in okc:
                    cl.append([-m[(i, q)], -o[(q, ci)]])
    # NOTE: m[S,q] over-approximates the product: a solution exists iff a simulator exists
    # in which kappa_i reaches state i (WLOG, by relabelling) -- the initial info state is
    # forced into state of kappa_0 = epsilon by the unit clause for K[0]=().
    s = Cadical153(bootstrap_with=cl)
    t0 = time.time(); r = s.solve(); s.delete()
    return r, (nv[0], len(cl), round(time.time() - t0, 1))

if __name__ == '__main__':
    mode = sys.argv[1]
    T = [1, 2]
    print("YES"); run(T, {(1, 2), (2, 1)}, {(1, 2), (2, 1)}, 1, 1, mode)
    print("NO"); run(T, {(1, 2)}, {(1, 2)}, 1, 1, mode)
