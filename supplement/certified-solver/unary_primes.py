"""Remark (ii) of Theorem D: unary prime-cycle filter; every certificate of min >= 2 needs a
string of length >= P-1.  python3 unary_primes.py"""
import sys, json, os
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib"), os.path.dirname(os.path.abspath(__file__))]
from filters import Filter
from gen_cert import certify
for primes in [(2, 3), (2, 3, 5), (2, 3, 5, 7)]:
    tr, col, V0 = [], {}, []
    for j, p in enumerate(primes):
        for i in range(p):
            tr.append(((j, i), "a", (j, (i + 1) % p)))
            col[(j, i)] = {"g"} if i == p - 1 else {"r"}
        V0.append((j, 0))
    F = Filter.from_transitions(tr, set(V0), col, states=set(col), observations={"a"}, colour_set={"r", "g"})
    d = "certs/unary_" + "_".join(map(str, primes))
    info = certify(F, d, 60)
    c = json.load(open(d + "/cert.json"))
    P = 1
    for p in primes: P *= p
    longest = max([len(s) for s in c["strings"]] + [0])
    # Remark (ii): EVERY certified pair must satisfy max(|s_i|, |s_j|) + |w| >= P - 1
    per_pair = [max(len(c["strings"][i]), len(c["strings"][j])) + len(w) for i, j, w in c["pairs"]]
    print(primes, "P-1 =", P - 1, "|F| =", sum(primes), info["checker"], "| longest access string", longest,
          "| pairs", len(per_pair), "| min over pairs of max(|s_i|,|s_j|)+|w|", min(per_pair) if per_pair else None)
