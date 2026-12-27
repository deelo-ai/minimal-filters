"""Independent check of Proposition A on every ring/line world with anonymous undirected
detectors: build the explicit 2-state estimator (parity of the trailing o-run; answer
segment a, resp. its office) from an adjacent pair a~b of office segments, and verify it
against the filter by exhaustive product search over (belief, estimator state).
Also checks the lower bound min >= 2 (words 'c' and 'co' are in L(F))."""
import sys, json
from collections import deque
import analyse

def check(spec):
    F, w = analyse.build(spec)
    Ys = sorted(F.Y)
    assert Ys == ["c", "o"], Ys
    seg = {v for v in F.V if F.succ(v, "c")}
    off_of = {}
    for v in seg:
        t = F.succ(v, "o")
        if t:
            (o,) = t
            off_of[v] = o
    P = set(off_of)
    pair = next(((a, b) for a in sorted(P) for b in sorted(F.succ(a, "c")) if b in P and b != a), None)
    if pair is None:
        return {"spec": spec, "pair": None}
    a, b = pair
    out = {0: a, 1: off_of[a]}
    def step(q, y):
        return 0 if y == "c" else 1 - q
    start = (frozenset(F.V0), 0)
    seen = {start}; dq = deque([start]); bad = 0
    while dq:
        S, q = dq.popleft()
        if out[q] not in S:
            bad += 1
        for y in Ys:
            T = frozenset(x for v in S for x in F.succ(v, y))
            if T:
                st = (T, step(q, y))
                if st not in seen:
                    seen.add(st); dq.append(st)
    # lower bound: some r in V(c) and V(co) simultaneously is impossible (segments vs offices)
    Vc = frozenset(x for v in F.V0 for x in F.succ(v, "c"))
    Vco = frozenset(x for v in Vc for x in F.succ(v, "o"))
    lb2 = bool(Vco) and not (Vc & Vco)
    return {"spec": spec, "pair": pair, "product_pairs": len(seen), "violations": bad, "min_ge_2": lb2}

if __name__ == "__main__":
    tot = ok = nopair = 0
    for n in range(4, 31):
        for ps in range(1, 9):
            for cl in (True, False):
                spec = {"kind": "ring", "nseg": n, "pseed": ps, "closed": cl, "sensing": "type", "task": "room"}
                try:
                    r = check(spec)
                except ValueError as e:
                    continue
                tot += 1
                if r["pair"] is None:
                    nopair += 1
                elif r["violations"] == 0 and r["min_ge_2"]:
                    ok += 1
                else:
                    print("FAIL", r)
    print(json.dumps({"worlds": tot, "with_adjacent_office_pair": tot - nopair, "verified_min_eq_2": ok, "no_pair": nopair}))
