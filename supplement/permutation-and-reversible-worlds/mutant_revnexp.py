"""Sanity: the exact checker rejects broken simulators.  python3 mutant_revnexp.py SEED N m n
Mutant A: at the first '#' always pick Sigma[0] (ignores the tracked pattern) -> must fail when h>=2.
Mutant B: the shared sink states drop context: ~K from any K-sink returns to H at pattern layer 0.
Mutant C: drop the tracker (start directly in the sigma-world with Sigma[0]) -> must fail when h>=2.
"""
import sys, random
import revnexp
from revnexp2 import *
from pfdm import check_simulator

def main():
    seed, N, m, n = map(int, sys.argv[1:5])
    rng = random.Random(seed)
    res = {'A': [0, 0], 'B': [0, 0], 'C': [0, 0]}
    for it in range(N):
        fam = random_family(rng, m)
        M = min_dfa_of(fam, m)
        W = build_world(M, n)
        h, Sigma = min_hitting(fam, m)
        # A: Sigma list with only first element used by choice -> emulate by giving a 1-element Sigma
        try:
            Dt, Do, q0, St = build_D(W, [Sigma[0]])
            okA = check_simulator(Dt, Do, q0, W['V0'], W['delta'], W['letters'], W['col'])[0]
        except AssertionError:
            okA = False  # choice impossible = would need another point
        if h >= 2:
            res['A'][0] += 1; res['A'][1] += (not okA)
        # B
        Dt, Do, q0, St = build_D(W, Sigma)
        idx = {X: i for i, X in enumerate(St)}
        tgt = idx.get(('H', 'p', 0))
        if tgt is not None:
            Dt2 = [dict(r) for r in Dt]
            for i, X in enumerate(St):
                if X[0] in ('Kp', 'Kt'):
                    Dt2[i]['~K'] = tgt
            okB = check_simulator(Dt2, Do, q0, W['V0'], W['delta'], W['letters'], W['col'])[0]
            res['B'][0] += 1; res['B'][1] += (not okB)
        # C: tracker replaced: initial state = sigma-world pattern layer 0 with Sigma[0]
        X0 = ('S', Sigma[0], 'p', 0)
        if X0 in idx and h >= 2:
            okC = check_simulator(Dt, Do, idx[X0], W['V0'], W['delta'], W['letters'], W['col'])[0]
            res['C'][0] += 1; res['C'][1] += (not okC)
    for k, (tot, rej) in res.items():
        print('mutant', k, 'applicable', tot, 'rejected', rej)

if __name__ == '__main__':
    main()
