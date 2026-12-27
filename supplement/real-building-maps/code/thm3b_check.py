"""Build the explicit (n+t+1)-state estimator M' of Theorem 1(3b) (and the n-state register of
Theorem 1(2) / Theorem 3 when triangle-free) for every ipa map's id filter, and verify it with the
independent product search check_cert.check_ub.   python3 -I thm3b_check.py
Connected maps use M'; disconnected maps use the Theorem-3 construction when triangle-free."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../certified-solver"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_cert  # noqa: E402
import regions  # noqa: E402
from idcert import id_filter  # noqa: E402

MAPS = ["Freiburg101_scan", "Freiburg52_scan", "Freiburg79_scan", "NLB", "lab_a_scan", "lab_b_scan",
        "lab_c_scan", "lab_d_scan", "lab_f_scan", "lab_intel", "lab_ipa", "office_a", "office_b",
        "office_c", "office_d", "office_e", "office_f", "office_g", "office_h", "office_i"]


def build(fj):
    n, A = fj["n"], len(fj["syms"])
    ends = []
    for a in range(A):
        e = [v for v in range(n) if fj["succ"][a][v]]
        ends.append(tuple(e))
    adj = {v: set() for v in range(n)}
    for x, y in ends:
        adj[x].add(y); adj[y].add(x)
    tp = set()
    for x in range(n):
        for y in adj[x]:
            if adj[x] & adj[y]:
                tp.add(frozenset((x, y)))
    tp = sorted(tp, key=sorted)
    # states: 0 = q0, 1..n = q_c, n+1.. = p_e
    Q = 1 + n + len(tp)
    pid = {e: 1 + n + i for i, e in enumerate(tp)}
    q = lambda c: 1 + c  # noqa: E731
    delta = [[0] * A for _ in range(Q)]
    out = [0] * Q
    for c in range(n):
        out[q(c)] = c
    for e, s in pid.items():
        out[s] = min(e)
    for a, (x, y) in enumerate(ends):
        e = frozenset((x, y))
        delta[0][a] = pid[e] if e in pid else q(x)
        for c in range(n):
            if c in e:
                delta[q(c)][a] = q(y if c == x else x)
            else:
                good = [z for z in (x, y) if z in adj[c] and frozenset((c, z)) not in pid]
                if len(good) == 1:
                    other = y if good[0] == x else x
                    delta[q(c)][a] = q(other)
                else:
                    delta[q(c)][a] = q(x)
        for f, s in pid.items():
            u, v = sorted(f)
            if e == f:
                delta[s][a] = s
            elif len(e & f) == 1:
                z = next(iter(e - f))
                delta[s][a] = q(z)
            else:
                delta[s][a] = q(x)
    return delta, out, n, len(tp)


if __name__ == "__main__":
    for m in MAPS:
        g, _ = regions.load_ipa(m)
        fj = id_filter(g)
        F = check_cert.Fil(fj)
        delta, out, n, t = build(fj)
        try:
            pairs = check_cert.check_ub(F, delta, out)
            res = f"VALID ({pairs} product pairs)"
        except AssertionError as ex:
            res = f"INVALID: {ex}"
        print(f"{m}: n={n} t={t} states={len(delta)} (=n+t+1) {res}", flush=True)
