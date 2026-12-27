"""Round-3 statistics demanded by the refuters: size distributions of certified instances,
time fractions over ALL instances, closed-form coverage.  python3 -I r3stats.py"""
import json, statistics as st, collections
import os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../csv/")
def load(f): return [json.loads(l) for l in open(D + f)]
def q(xs, p):
    xs = sorted(xs); return xs[min(len(xs) - 1, int(p * (len(xs) - 1) + 0.5))]
for name in ["ipa.jsonl", "he.jsonl"]:
    R = load(name)
    R = [r for r in R if isinstance(r.get("reach"), int)]
    allR = load(name)
    print("==", name, "instances", len(allR), "with finite tracker", len(R))
    for t in ["u", "l"]:
        cert = [r for r in R if r.get(t + "_lb") is not None and r.get(t + "_lb") == r.get(t + "_ub")]
        rs = [r["reach"] for r in cert]
        ns = [r["n"] for r in cert]
        fast_all = sum(1 for r in cert if r[t + "_t"] < 10)
        print(f" {t.upper()}: certified {len(cert)}/{len(allR)}; reach of certified: median {st.median(rs)}, "
              f"p90 {q(rs,0.9)}, max {max(rs)}; #reach>100: {sum(1 for x in rs if x>100)}; n median {st.median(ns)}")
        print(f"    certified in <10 s: {fast_all}/{len(cert)} = {fast_all/len(cert):.3f} of certified, "
              f"{fast_all/len(allR):.3f} of ALL {len(allR)}")
        unc = [r for r in allR if not (r.get(t + "_lb") is not None and r.get(t + "_lb") == r.get(t + "_ub"))]
        ur = [r.get("reach") for r in unc]
        print(f"    uncertified {len(unc)}: reach values {sorted([x for x in ur if isinstance(x,int)])[:5]}..{sorted([x for x in ur if isinstance(x,int)])[-5:] if ur else ''}")
    # by sensing
    by = collections.defaultdict(list)
    for r in allR: by[(r["spec"]["sens"].split("@")[0], r["spec"].get("task"))].append(r)
    for k in sorted(by):
        rr = by[k]; c = [r for r in rr if r.get("u_lb") is not None and r.get("u_lb") == r.get("u_ub")]
        reach = [r["reach"] for r in rr if isinstance(r.get("reach"), int)]
        print(f"   {k}: inst {len(rr)} U-cert {len(c)} reach med {st.median(reach) if reach else '-'} max {max(reach) if reach else '-'}")
