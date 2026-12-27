"""Proposition H check: Lund-Yannakakis hypercube gadget embedded in SUBCUBE-HIT.
Label Cover: left U, right W, edges with bijections pi_e : [L] -> [L] (balanced), L odd.
Legit points: sigma(v, a) = side bit | vertex id (binary) | U-label one-hot | W-label one-hot.
Pattern p_{e,b} (b in {0,1}^L): smallest subcube containing sigma(u,a) for b[pi_e(a)]=1 and
sigma(w,c) for b[c]=0.  We compute h exactly (SAT over all 2^m points), the best labeling value
of the LC instance, and |U|+|W| (the YES cost).  Proposition H predicts h <= |U|+|W| always.
usage: python3 ly_collapse.py SEED TRIALS NU NW [onlyNO]"""
import itertools, random, sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool

def span(points):
    m = len(points[0]); p = []
    for i in range(m):
        vals = set(pt[i] for pt in points)
        p.append(vals.pop() if len(vals) == 1 else None)
    return tuple(p)

def contains(p, x):
    return all(pi is None or pi == xi for pi, xi in zip(p, x))

def hitting_number(pats, m, ub):
    pts = list(itertools.product((0, 1), repeat=m))
    cover = [[j for j, x in enumerate(pts) if contains(p, x)] for p in pats]
    for k in range(1, ub + 1):
        pool = IDPool()
        with Cadical153() as S:
            for t in range(k):
                S.add_clause([pool.id((t, j)) for j in range(len(pts))])
            for cv in cover:
                S.add_clause([pool.id((t, j)) for t in range(k) for j in cv])
            # at most one point per slot not needed: extra points only help, k is an upper bound;
            # but we need exactly k points: enforce at-most-one per slot
            for t in range(k):
                lits = [pool.id((t, j)) for j in range(len(pts))]
                from pysat.card import CardEnc, EncType
                enc = CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter)
                for cl in enc.clauses: S.add_clause(cl)
            if S.solve():
                return k
    return None

def lc_value(U, W, E, L):
    best = 0
    for labU in itertools.product(range(L), repeat=len(U)):
        for labW in itertools.product(range(L), repeat=len(W)):
            sat = sum(1 for (u, w, pi) in E if pi[labU[u]] == labW[w])
            best = max(best, sat)
    return best

if __name__ == '__main__':
    seed, trials = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    L = 3
    nU, nW = int(sys.argv[3]), int(sys.argv[4])
    onlyno = len(sys.argv) > 5
    tr = 0; done = 0
    while done < trials:
        tr += 1
        E = []
        for u in range(nU):
            for w in range(nW):
                pi = list(range(L)); rng.shuffle(pi)
                E.append((u, w, tuple(pi)))
        val = lc_value(range(nU), range(nW), E, L)
        if onlyno and val == len(E):
            continue
        done += 1
        vb = max(1, (max(nU, nW) - 1).bit_length())
        def pt(side, v, a):
            vid = [(v >> i) & 1 for i in range(vb)]
            ul = [1 if (side == 0 and i == a) else 0 for i in range(L)]
            wl = [1 if (side == 1 and i == a) else 0 for i in range(L)]
            return tuple([side] + vid + ul + wl)
        pats = []
        for (u, w, pi) in E:
            for b in itertools.product((0, 1), repeat=L):
                pts = [pt(0, u, a) for a in range(L) if b[pi[a]] == 1] + \
                      [pt(1, w, c) for c in range(L) if b[c] == 0]
                pats.append(span(pts))
        m = 1 + vb + 2 * L
        h = hitting_number(pats, m, nU + nW + 2)
        print(f"trial {tr}: LC value {val}/{len(E)} ({'YES' if val == len(E) else 'NO'}), "
              f"|U|+|W| = {nU + nW}, h = {h}", flush=True)

def legit_cover_number(nU, nW, E, L):
    """genuine LY set cover: sets (v,a); element (e,b) covered by (u,a) iff b[pi(a)]=1, by (w,c) iff b[c]=0"""
    sets = [(0, u, a) for u in range(nU) for a in range(L)] + [(1, w, c) for w in range(nW) for c in range(L)]
    elems = [(ei, b) for ei in range(len(E)) for b in itertools.product((0, 1), repeat=L)]
    def cov(s, el):
        (ei, b) = el; (u, w, pi) = E[ei]
        if s[0] == 0: return s[1] == u and b[pi[s[2]]] == 1
        return s[1] == w and b[s[2]] == 0
    for k in range(1, len(sets) + 1):
        for C in itertools.combinations(sets, k):
            if all(any(cov(s, el) for s in C) for el in elems):
                return k
