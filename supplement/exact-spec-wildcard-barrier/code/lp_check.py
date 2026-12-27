"""Check Theorem W2: if every nontrivial clause has >= 2 literal entries then tau*(F(Phi)) = 2A.
Also report tau* - 2A on instances that violate the hypothesis. Uses wildcard_check.build/semantics.
Usage: python3 lp_check.py SEED COUNT N [HASH]"""
import sys, random, itertools
from wildcard_check import build, semantics, tau_star
seed, count, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); share = len(sys.argv) > 4
rng = random.Random(seed); hyp = ok = 0; other = []
for it in range(count):
    A, B, act, addrs, fam, clauses = build(N, rng, rng.randint(1, 3 * (1 << N)), share)
    sem = semantics(N, A, act, addrs, clauses)
    pts = []
    for a in range(A):
        for w in itertools.product('01', repeat=3):
            blocks = ['111'] * B; blocks[act(a)] = ''.join(w); pts.append(addrs[a] + ''.join(blocks))
    ts = tau_star(fam, pts)
    if all(len(l) >= 2 for l, _ in sem):
        hyp += 1; assert abs(ts - 2 * A) < 1e-7, (it, ts); ok += 1
    else:
        other.append(round(ts - 2 * A, 3))
print(f'N={N} share={share}: hypothesis holds on {hyp} instances, tau*=2A on all {ok}; '
      f'others ({len(other)}): tau*-2A in [{min(other, default=0)}, {max(other, default=0)}]')
