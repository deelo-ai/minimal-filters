"""Checks for Theorem B.  Usage: python3 test_revnexp.py SEED N m n [sat]
For each random family F (as minimal layered DFA):
  * the world is reversible and alias-free (asserted in build_world, re-checked here);
  * the explicit simulator D (upper bound) is checked EXACTLY against the world (product BFS);
  * counts: |D| = h*T + P with P reported, T = 2^(n+1)-1;
  * lower bound: chromatic number of the query-incompatibility graph on the info states
    I(p^ # r_v) (p in F, |v| <= n) equals h*T (SAT);
  * with 'sat': exact min(F_W) by SAT, checked to lie in [h*T+1, |D|].
"""
import sys, random, itertools
from pysat.solvers import Solver
from pfdm import check_simulator, is_reversible, info_automaton, colours_of, sat_le_k
from revnexp2 import *


def alias_free(W):
    # every region: letters readable when leaving it are distinct (automatic: delta is a function);
    # reversibility = injectivity + inverse letters
    invmap = {z: inv(z) for z in W['letters']}
    return is_reversible(W['delta'], invmap)


def run_word(W, word):
    S = frozenset(W['V0'])
    for z in word:
        d = W['delta'][z]
        S = frozenset(d[v] for v in S if v in d)
    return S


def annotate(M, Plet, p):
    s = M.start; out = []
    for a in p:
        out.append(Plet[(a, s)]); s = M.delta[(s, a)]
    return out


def incompat(W, S1, S2):
    for z in W['letters']:
        d = W['delta'][z]
        T1 = frozenset(d[v] for v in S1 if v in d)
        T2 = frozenset(d[v] for v in S2 if v in d)
        if T1 and T2 and not (colours_of(T1, W['col']) & colours_of(T2, W['col'])):
            return True
    return False


def chromatic(nv, edges, kmax):
    for k in range(1, kmax + 1):
        x = lambda v, c: v * k + c + 1
        cl = [[x(v, c) for c in range(k)] for v in range(nv)]
        for (u, v) in edges:
            for c in range(k):
                cl.append([-x(u, c), -x(v, c)])
        with Solver(name='cd15', bootstrap_with=cl) as s:
            if s.solve():
                return k
    return None


def structured_chi(W, words, run_word, h, T):
    """Lower-bound structure: info states of p^#r_v are pairwise incompatible across different
    (e,v); inside one class the incompatibility graph has chromatic number h.  Returns h*T if both
    hold (so chi of the whole graph is h*T), else -1."""
    cls = {}
    for (p, v, w) in words:
        cls.setdefault(v, []).append(run_word(W, w))
    keys = list(cls)
    for a in range(len(keys)):
        for b in range(a + 1, len(keys)):
            for S1 in cls[keys[a]]:
                for S2 in cls[keys[b]]:
                    if not incompat(W, S1, S2):
                        return -1
    for k in keys:
        L = cls[k]
        E = [(i, j) for i in range(len(L)) for j in range(i + 1, len(L)) if incompat(W, L[i], L[j])]
        if chromatic(len(L), E, h + 1) != h:
            return -1
    return h * len(keys)


def main():
    seed, N, m, n = map(int, sys.argv[1:5])
    dosat = len(sys.argv) > 5 and sys.argv[5] == 'sat'
    rng = random.Random(seed)
    T = 2 ** (n + 1) - 1
    bad = 0
    for it in range(N):
        fam = random_family(rng, m, int(sys.argv[6]) if len(sys.argv) > 6 else 6)
        M = min_dfa_of(fam, m)
        assert sorted(M.lang()) == sorted(fam)
        W = build_world(M, n)
        assert alias_free(W)
        h, Sigma = min_hitting(fam, m)
        Dt, Do, q0, Dstates = build_D(W, Sigma)
        ok, npairs, wit = check_simulator(Dt, Do, q0, W['V0'], W['delta'], W['letters'], W['col'])
        ntrie = sum(1 for X in Dstates if X[0] == 'S' and X[2] == 't')
        P = len(Dstates) - h * T
        # lower bound structure
        words = []
        for p in fam:
            for e in range(n + 1):
                for v in itertools.product('01', repeat=e):
                    words.append((p, v, annotate(M, W['Plet'], p) + ['#'] + ['r' + c for c in v]))
        chi = structured_chi(W, words, run_word, h, T)
        line = 'fam=%s h=%d T=%d |D|=%d (trie-part %d, P=%d) D_ok=%s pairs=%d chi=%d chi==hT:%s' % (
            fam, h, T, len(Dstates), ntrie, P, ok, npairs, chi, chi == h * T)
        if not ok or chi != h * T or ntrie != h * T:
            bad += 1
            line += ' BAD wit=%r' % (wit,)
        if dosat:
            states, idx, trans = info_automaton(W['V0'], W['delta'], W['letters'])
            Cset = [colours_of(S, W['col']) for S in states]
            # min >= chi (proved); search upward from chi
            k = chi
            while True:
                r, _ = sat_le_k(states, trans, W['letters'], Cset, k)
                if r:
                    break
                k += 1
            line += ' | SAT min=%d (info states %d) in [hT+1,|D|]: %s' % (k, len(states), h * T + 1 <= k <= len(Dstates))
            if not (h * T + 1 <= k <= len(Dstates)):
                bad += 1
        print(line, flush=True)
    print('SUMMARY seed=%d N=%d m=%d n=%d bad=%d' % (seed, N, m, n, bad))


if __name__ == '__main__':
    main()
