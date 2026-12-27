"""Cross-check SAT min_sep against brute-force enumeration of all DFAs (k<=3, |alphabet|<=2..3)."""
import itertools, random, sys
from sep import min_sep, random_sample, check_dfa


def brute(sample, kmax=4):
    alph = sorted({a for w in sample for a in w}) or [0]
    for k in range(1, kmax + 1):
        keys = [(q, a) for q in range(k) for a in alph]
        for tgt in itertools.product(range(k), repeat=len(keys)):
            delta = dict(zip(keys, tgt))
            # acceptance forced by sample: compute reached states
            need = {}
            ok = True
            for w, b in sample.items():
                q = 0
                for a in w: q = delta[q, a]
                if need.get(q, b) != b: ok = False; break
                need[q] = b
            if ok: return k
    return None

seed = int(sys.argv[1]); N = int(sys.argv[2])
rng = random.Random(seed)
bad = 0; dist = {}
for t in range(N):
    s = random_sample(rng, alph=rng.choice([2, 3]), maxlen=rng.choice([2, 3, 4]), npos=rng.randint(1, 5), nneg=rng.randint(1, 5))
    b = brute(s, 4)
    k, dfa = min_sep(s, return_dfa=True)
    assert check_dfa(s, dfa)
    if b is not None and b != k: bad += 1; print('BAD', s, b, k)
    if b is None and k <= 4: bad += 1; print('BAD2', s, k)
    dist[k] = dist.get(k, 0) + 1
print('validate seed', seed, 'N', N, 'bad', bad, 'dist', dict(sorted(dist.items())))
