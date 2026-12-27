"""Random acyclic DISJOINT-SEP instances: check kappa <= minsep, Helly identity
kappa = (min #maximal-independent-sets covering all cells), and kappa_f <= kappa.
usage: python3 tests_random.py SEED COUNT"""
import random, sys, itertools
from cellcover import *
from pysat.solvers import Cadical153
from pysat.formula import IDPool

def mis_cover_number(cells, B, R):
    mis = maximal_independent_sets(R, B)
    cells = list(cells)
    cov = [[j for j, U in enumerate(mis) if c <= U] for c in cells]
    k = 1
    while True:
        pool = IDPool()
        with Cadical153() as S:
            # choose k MIS indices: variables u_{t,j}
            for t in range(k):
                S.add_clause([pool.id((t, j)) for j in range(len(mis))])
                for j in range(len(mis)):
                    for j2 in range(j + 1, len(mis)):
                        S.add_clause([-pool.id((t, j)), -pool.id((t, j2))])
            for i, c in enumerate(cells):
                S.add_clause([pool.id((t, j)) for t in range(k) for j in cov[i]])
            if S.solve():
                return k
        k += 1

def rand_inst(rng, layers, width, s, dens):
    # layered NFA: layer l states; last layer split into F1/F0/neither
    states = []
    nid = 0
    L = []
    for l in range(layers + 1):
        L.append(list(range(nid, nid + (1 if l == 0 else width))))
        nid += len(L[-1])
    trans = {}
    for l in range(layers):
        for q in L[l]:
            for a in range(s):
                T = set(t for t in L[l + 1] if rng.random() < dens)
                if T:
                    trans[(q, a)] = T
    last = L[-1]
    F1 = set(q for q in last if rng.random() < 0.4)
    F0 = set(q for q in last if q not in F1 and rng.random() < 0.6)
    return Inst(nid, s, trans, L[0], F1, F0)

if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    LMIN, LMAX, WMIN, WMAX, S_ALPH = (map(int, sys.argv[3:8]) if len(sys.argv) > 3 else (2, 4, 2, 4, 2))
    rng = random.Random(seed)
    done = 0; tries = 0
    ratios = {}
    while done < count and tries < 100000:
        tries += 1
        inst = rand_inst(rng, rng.randint(LMIN, LMAX), rng.randint(WMIN, WMAX), S_ALPH, rng.choice([0.25, 0.35, 0.5]))
        if not inst.F1 or not inst.F0 or not inst.languages_disjoint():
            continue
        C = inst.cells(); B = inst.bad(); R = inst.reach_states()
        cells, E = conflict_graph(C, B)
        if len(cells) > 150 or len(R) > 26:
            continue
        kap = chromatic(len(cells), E)
        kmis = mis_cover_number(cells, B, R)
        kf, _ = kappa_f(cells, B, R)
        ms = minsep(inst, lo=1)
        assert kap == kmis, (kap, kmis)
        assert kf <= kap + 1e-9
        assert kap <= ms, (kap, ms)
        ratios[(kap, ms)] = ratios.get((kap, ms), 0) + 1
        if ms > kap:
            print("strict", (kap, round(kf,3), ms), "cells", len(cells), "|R|", len(R), flush=True)
        done += 1
    print("instances", done, "tries", tries)
    print("(kappa, minsep) histogram:", dict(sorted(ratios.items())))
    print("all checks passed: kappa == MIS-cover number (Helly), kappa_f <= kappa <= minsep")
