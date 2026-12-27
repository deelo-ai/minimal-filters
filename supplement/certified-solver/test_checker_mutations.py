"""Mutation tests: the checker must reject tampered certificates.
python3 test_checker_mutations.py certs/e2[16,11] -> prints one line per mutation"""
import json, sys, copy, random, os
import check_cert as CC
d = sys.argv[1]
fj = json.load(open(os.path.join(d, "filter.json")))
cj = json.load(open(os.path.join(d, "cert.json")))
def run(c):
    try:
        lb, ub, _ = CC.check(fj, c, base=d)
        return f"ACCEPTED lb={lb} ub={ub}"
    except AssertionError as e:
        return f"rejected ({e})"
print("original:", run(cj))
rng = random.Random(1)
m = copy.deepcopy(cj)
for c in m["claims"]:
    if c["type"] == "sat": c["k"] += 1
print("sat claim k+1 with old proof:", run(m))
m = copy.deepcopy(cj)
for c in m["claims"]:
    if c["type"] == "sat": c["pins"] = c["pins"][:-1]
print("drop one pin (CNF differs from proof):", run(m))
m = copy.deepcopy(cj); m["pairs"] = m["pairs"][: len(m["pairs"]) // 2]
print("drop half of the incompatible pairs:", run(m))
m = copy.deepcopy(cj)
bad = 0
for p in m["pairs"]:
    if p[2]:
        p[2] = p[2][:-1]; bad += 1
        if bad > 3: break
print("truncate 4 witnesses:", run(m))
m = copy.deepcopy(cj)
for c in m["claims"]:
    if c["type"] == "ub":
        q = rng.randrange(len(c["out"])); c["out"][q] = (c["out"][q] + 1) % len(fj["colours"])
print("change one output of the ub witness:", run(m))
m = copy.deepcopy(cj)
for c in m["claims"]:
    if c["type"] == "ub":
        c["delta"][0][0] = (c["delta"][0][0] + 1) % len(c["delta"])
print("redirect one transition of the ub witness:", run(m))
m = copy.deepcopy(cj)
if m["partition"]:
    p = m["partition"]; b = sorted(set(p)); p[:] = [b[0] if x == b[1] else x for x in p]
print("merge two bisimulation blocks:", run(m))
m = copy.deepcopy(cj)
for c in m["claims"]:
    if c["type"] == "clique": c["members"] = c["members"] + [x for x in range(len(m["strings"])) if x not in c["members"]][:1]
print("extend clique by one arbitrary member:", run(m))
m = copy.deepcopy(cj); m["strings"][1] = m["strings"][1] + [0]
print("alter one access string:", run(m))
