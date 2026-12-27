#!/usr/bin/env python3
"""From-scratch check of the Label-Cover -> hypergraph construction H_G
(file: approx_2exp.md, Section 3).

Game G: edges e (uniform over a list) with a(e), b(e), projection pi_e: [M]->[m],
accepted A-labels Acc(a) subset of [M].
H_G: vertices (b,z), z in {0,1}^m.  An observation at a is (e,z) with a(e)=a; its
value at label x is z[pi_e(x)].  E (2<=|E|<=2M) is an edge iff E subset N(a) for some a
and for every x in Acc(a) two observations from E disagree at x.

Checks, on random small games (planted-satisfiable and arbitrary):
 (L1) independence <=> local criterion of Lemma 3.2, on random vertex sets;
 (L2) val(G)=1  =>  chi(H_G) <= 2 (Lemma 3.3);
 (L3) for every independent I with eps=w(I) and 2^m>=4/eps:
          val(G) >= eps / (2*log2(2/eps))            (Lemma 3.4)
      and the decoded randomized strategy of the proof achieves
          sum_b Pr[b] * 1[|I_b|>=2] / |S(b)|  at least;
 (L4) chi(H_G) <= c  =>  val(G) >= 1/(2 c log2(2c))   (Corollary 3.5, needs 2^m >= 4c).
Exact: val by enumeration, chi by SAT (pysat), max-weight independent set by RC2 MaxSAT.
"""
import itertools, random, math, sys
from fractions import Fraction
from pysat.solvers import Glucose4
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2


def rand_game(rng, nA, nB, M, m, nE, planted):
    if planted:
        fA = [rng.randrange(M) for _ in range(nA)]
        fB = [rng.randrange(m) for _ in range(nB)]
    edges = []
    for _ in range(nE):
        a = rng.randrange(nA); b = rng.randrange(nB)
        pi = [rng.randrange(m) for _ in range(M)]
        if planted:
            pi[fA[a]] = fB[b]
        edges.append((a, b, tuple(pi)))
    acc = []
    for a in range(nA):
        S = set(x for x in range(M) if rng.random() < 0.7)
        if planted:
            S.add(fA[a])
        acc.append(frozenset(S))
    return dict(nA=nA, nB=nB, M=M, m=m, edges=edges, acc=acc)


def game_value(G):
    nA, nB, M, m, E, acc = G['nA'], G['nB'], G['M'], G['m'], G['edges'], G['acc']
    best = Fraction(0)
    for fA in itertools.product(range(M), repeat=nA):
        # best fB per b: majority of projected labels among satisfied-acc edges
        cnt = [[0] * m for _ in range(nB)]
        for (a, b, pi) in E:
            if fA[a] in acc[a]:
                cnt[b][pi[fA[a]]] += 1
        v = Fraction(sum(max(c) for c in cnt), len(E))
        best = max(best, v)
    return best


def build(G):
    nB, m, M, E, acc = G['nB'], G['m'], G['M'], G['edges'], G['acc']
    V = [(b, z) for b in range(nB) for z in itertools.product((0, 1), repeat=m)]
    idx = {v: i for i, v in enumerate(V)}
    # observations per a: list of (b, pi)
    obs = {a: [(b, pi) for (aa, b, pi) in E if aa == a] for a in range(G['nA'])}
    nbhd = {a: sorted(set(idx[(b, z)] for (b, pi) in obs[a]
                          for z in itertools.product((0, 1), repeat=m))) for a in obs}

    def violates_all(a, Eset):
        # every x in Acc(a) has two disagreeing observations from Eset
        for x in acc[a]:
            vals = set()
            for vi in Eset:
                b, z = V[vi]
                for (bb, pi) in obs[a]:
                    if bb == b:
                        vals.add(z[pi[x]])
            if len(vals) < 2:
                return False
        return True

    hedges = set()
    r = max(2, 2 * M)
    for a in obs:
        Na = nbhd[a]
        for s in range(2, r + 1):
            for Eset in itertools.combinations(Na, s):
                if violates_all(a, Eset):
                    hedges.add(frozenset(Eset))
    # keep inclusion-minimal edges (same independent sets)
    hl = sorted(hedges, key=len)
    minimal = []
    for e in hl:
        if not any(f <= e for f in minimal):
            minimal.append(e)
    return V, idx, obs, nbhd, minimal, violates_all


def criterion_independent(G, V, obs, nbhd, I):
    """Lemma 3.2 local criterion."""
    m = G['m']; acc = G['acc']
    Iset = set(I)
    for a in obs:
        if len(Iset.intersection(nbhd[a])) < 2:
            continue
        ok = False
        for x in acc[a]:
            vals = set()
            for vi in Iset.intersection(nbhd[a]):
                b, z = V[vi]
                for (bb, pi) in obs[a]:
                    if bb == b:
                        vals.add(z[pi[x]])
            if len(vals) <= 1:
                ok = True; break
        if not ok:
            return False
    return True


def chrom(nv, hedges, cmax=8):
    for c in range(1, cmax + 1):
        s = Glucose4()
        var = lambda v, j: v * c + j + 1
        for v in range(nv):
            s.add_clause([var(v, j) for j in range(c)])
        for e in hedges:
            for j in range(c):
                s.add_clause([-var(v, j) for v in e])
        if s.solve():
            s.delete(); return c
        s.delete()
    return None


def max_weight_indep(G, V, hedges):
    E = G['edges']; nB = G['nB']; m = G['m']
    pb = [Fraction(sum(1 for e in E if e[1] == b), len(E)) for b in range(nB)]
    D = 1
    for b in range(nB):
        D = D * pb[b].denominator // math.gcd(D, pb[b].denominator)
    wint = [int(pb[V[i][0]] * D) for i in range(len(V))]
    wcnf = WCNF()
    for i in range(len(V)):
        wcnf.append([i + 1, -(i + 1)])  # declare every variable
    for e in hedges:
        wcnf.append([-(v + 1) for v in e])
    for i, w in enumerate(wint):
        if w > 0:
            wcnf.append([i + 1], weight=w)
    with RC2(wcnf) as rc2:
        model = rc2.compute()
    pos = set(l for l in model if l > 0)
    I = [i for i in range(len(V)) if (i + 1) in pos]
    wI = Fraction(sum(wint[i] for i in I), D * 2 ** m)
    return I, wI, pb


def decoded_bound(G, V, obs, nbhd, I, pb):
    """sum_b Pr[b] 1[|I_b|>=2]/|S(b)| (the lower bound proved for the random strategy),
    and the exact expected value of that randomized strategy."""
    m = G['m']; E = G['edges']; acc = G['acc']
    Iset = set(I)
    # x_a: smallest x in Acc(a) on which all I-observations at a agree
    xa = {}
    for a in obs:
        In = Iset.intersection(nbhd[a])
        if len(In) < 2:
            continue
        for x in sorted(acc[a]):
            vals = set(V[vi][1][pi[x]] for vi in In for (bb, pi) in obs[a] if bb == V[vi][0])
            if len(vals) <= 1:
                xa[a] = x; break
        assert a in xa
    lb = Fraction(0); ev = Fraction(0)
    for b in range(G['nB']):
        Ib = [V[vi][1] for vi in Iset if V[vi][0] == b]
        eb = [e for e in E if e[1] == b]
        if not eb:
            continue
        # p_y over edges at b
        p = {}
        for (a, bb, pi) in eb:
            if a in xa:
                y = pi[xa[a]]
                p[y] = p.get(y, 0) + Fraction(1, len(eb))
        ev += pb[b] * sum(v * v for v in p.values())
        if len(Ib) >= 2:
            S = [y for y in range(m) if len(set(z[y] for z in Ib)) == 1]
            assert len(S) >= 1
            assert set(p.keys()) <= set(S), (p, S)
            assert sum(p.values()) == 1
            assert len(S) <= math.log2(2 ** m / len(Ib)) + 1e-9
            lb += pb[b] / len(S)
    assert ev >= lb
    return lb, ev


def main(seed=1, trials=60):
    rng = random.Random(seed)
    stats = dict(trials=0, yes=0, L1=0, L2=0, L3=0, L3applicable=0, L4=0)
    for t in range(trials):
        planted = (t % 2 == 0)
        M = rng.choice([2, 3]); m = rng.choice([2, 3])
        nB = 2 if m == 3 else rng.choice([2, 3])
        nA = rng.choice([2, 3]); nE = rng.choice([3, 4, 5, 6])
        G = rand_game(rng, nA, nB, M, m, nE, planted)
        val = game_value(G)
        V, idx, obs, nbhd, hedges, _ = build(G)
        stats['trials'] += 1
        # L1
        for _ in range(200):
            I = [i for i in range(len(V)) if rng.random() < rng.choice([0.2, 0.4, 0.6])]
            expl = not any(e <= set(I) for e in hedges)
            crit = criterion_independent(G, V, obs, nbhd, I)
            assert expl == crit, ("L1 fail", G, I)
        stats['L1'] += 1
        chi = chrom(len(V), hedges)
        if val == 1:
            stats['yes'] += 1
            assert chi is not None and chi <= 2, ("L2 fail", G, chi)
            stats['L2'] += 1
        I, eps, pb = max_weight_indep(G, V, hedges)
        assert criterion_independent(G, V, obs, nbhd, I)
        lb, ev = decoded_bound(G, V, obs, nbhd, I, pb)
        assert val >= ev >= lb
        if eps > 0 and 2 ** G['m'] >= 4 / eps:
            stats['L3applicable'] += 1
            assert val >= eps / (2 * math.log2(2 / eps)) - 1e-12, ("L3 fail", val, eps)
        stats['L3'] += 1
        if chi is not None and 2 ** G['m'] >= 4 * chi:
            assert val >= 1 / (2 * chi * math.log2(2 * chi)) - 1e-12
            stats['L4'] += 1
        print(f"trial {t:2d} planted={planted!s:5} M={M} m={m} |A|={nA} |B|={nB} |E|={nE} "
              f"val={str(val):6} chi={chi} |minimal edges|={len(hedges):4d} "
              f"max w(I)={str(eps):6} decoded-LB={float(lb):.3f} decoded-EV={float(ev):.3f}")
    print("ALL CHECKS PASSED", stats)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 60)
