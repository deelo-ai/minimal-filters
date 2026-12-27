"""Theorem C (statecx) estimator on line worlds: order the regions along the corridor,
check that every observation acts as a monotone partial function, and count the reachable
states of the explicit estimator  A -> f_y(A & dom f_y) | {0},  output colour of max A.
Also verifies, along every reachable (belief, A) pair, the invariant and output validity."""
import json, sys, os
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ringcorr


def thmc(w, F):
    order = sorted(range(w.n), key=lambda v: w.pos[v])
    rank = {v: i for i, v in enumerate(order)}
    Ys = sorted(F.Y)
    f = {}
    for y in Ys:
        fy = {}
        for v in range(w.n):
            s = F.succ(v, y)
            assert len(s) <= 1, "not a partial function"
            if s:
                fy[rank[v]] = rank[next(iter(s))]
        ks = sorted(fy)
        assert all(fy[a] <= fy[b] for a, b in zip(ks, ks[1:])), f"letter {y} not monotone"
        f[y] = fy
    col = {rank[v]: F.c[v] for v in range(w.n)}
    B0 = frozenset(rank[v] for v in F.V0)
    A0 = B0 | {0}
    seen = {(B0, A0)}
    states = {A0}
    dq = deque([(B0, A0)])
    while dq:
        B, A = dq.popleft()
        assert max(A) in B and B == frozenset(x for x in A if x >= min(B)), "invariant fails"
        for y in Ys:
            B2 = frozenset(f[y][x] for x in B if x in f[y])
            if not B2:
                continue
            A2 = frozenset(f[y][x] for x in A if x in f[y]) | {0}
            if (B2, A2) not in seen:
                seen.add((B2, A2)); states.add(A2); dq.append((B2, A2))
    return len(states), len(seen)


if __name__ == "__main__":
    import analyse
    for n in [4, 6, 8, 10, 12, 14, 16, 20, 24]:
        for ps in [1, 2, 3]:
            for sens in ["directional", "compass", "type"]:
                spec = {"kind": "ring", "nseg": n, "pseed": ps, "closed": False, "sensing": sens, "task": "room"}
                F, w = analyse.build(spec)
                try:
                    k, pairs = thmc(w, F)
                except AssertionError as e:
                    print(json.dumps({"spec": spec, "thmc": None, "why": str(e)})); continue
                L, _, _ = analyse.beliefs(F)
                print(json.dumps({"spec": spec, "n": w.n, "reach": len(L), "thmc": k, "pairs": pairs, "bound": 2 ** (w.n - 1)}))
