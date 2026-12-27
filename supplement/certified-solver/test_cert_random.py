"""Random end-to-end test of certificates: python3 test_cert_random.py N OFFSET
For random filters: reference optimum from the repository's determinise-then-SAT
(independent code); LazyMin + certificate generator; independent checker in a fresh
process.  Reports instances where the CERTIFIED interval is not exactly [ref, ref]."""
import random, sys, tempfile, re, shutil
import os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"), os.path.join(os.path.dirname(os.path.abspath(__file__)), ".")]
from filters import random_filter
from minimize import sat_min_det
from gen_cert import certify
N, OFF = int(sys.argv[1]), int(sys.argv[2])
CFGS = [{"try_sat": False}] if len(sys.argv) > 3 and sys.argv[3] == "chrom" else [{}, {"det_budget": 0}, {"det_budget": 0, "seed": 1, "max_cex": 1}]
bad = tested = 0
kinds = {}
for i in range(OFF, OFF + N):
    rng = random.Random(i)
    n = rng.randint(3, 13)
    F = random_filter(n, ("a", "b") if i % 3 else ("a", "b", "c"), ("r", "g", "b"),
                      p_edge=rng.choice([0.3, 0.5]), p_branch=rng.choice([0.2, 0.4]),
                      n_initial=rng.randint(1, 3), p_multi=rng.choice([0.0, 0.3]),
                      max_colours=2, rng=rng)
    ref = sat_min_det(F, time_limit=20)
    if not ref.optimal:
        continue
    for cfg in CFGS:
        d = tempfile.mkdtemp()
        info = certify(F, d, 30, **cfg)
        shutil.rmtree(d)
        m = re.match(r"CERTIFIED\s+(\d+) <= min\(F\) <= (\d+)", info["checker"])
        tested += 1
        types = tuple(sorted(set(re.findall(r"^(clique|sat|chrom|ub)", info.get("checker_all", ""), re.M))))
        kinds[types] = kinds.get(types, 0) + 1
        if not m or int(m.group(1)) != ref.size or int(m.group(2)) != ref.size:
            bad += 1
            print("BAD", i, cfg, ref.size, info["checker"], info.get("lb"), info.get("ub"), flush=True)
print(f"tested {tested} bad {bad} claim-type combinations {kinds}")
