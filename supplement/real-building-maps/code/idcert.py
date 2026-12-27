"""Round-3 fix: direct certificate generator for identity-beam union instances.

    python3 idcert.py MAP K_UNSAT|- K_SAT|- OUTDIR [timeout_s]

Builds the id/room filter of an ipa map (one symbol per door, undirected, unknown start),
writes OUTDIR/filter.json in supplement/certified-solver/check_cert.py format and, if requested,
  * a 'sat' claim: the CNF P_K(X) of check_cert.build_sat_cnf (X = ALL reachable beliefs,
    incompatibilities = all pairs of reachable beliefs with disjoint colour sets, witness eps,
    pins = the n singletons) solved UNSAT with CaDiCaL 1.5.3 + DRAT proof  -> min >= K_UNSAT+1
  * a 'ub' claim: a K_SAT-state DFA read off a model of the same CNF        -> min <= K_SAT.
The certificate is then checked by the independent check_cert.py (run separately).
Only the CNF *builder* is shared with the checker (so that DRAT variable numbers agree);
the checker rebuilds the CNF itself, so a bug here can only make the check fail.
"""
import json
import os
import sys
import time
from collections import deque

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../certified-solver"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_cert  # noqa: E402
import regions  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def id_filter(g):
    rooms = [r["id"] for r in g["rooms"]]
    ix = {r: i for i, r in enumerate(rooms)}
    n = len(rooms)
    succ = []
    for e in g["doors"]:
        row = [[] for _ in range(n)]
        a, b = ix[e["a"]], ix[e["b"]]
        assert a != b
        row[a].append(b)
        row[b].append(a)
        succ.append(row)
    return {"n": n, "syms": ["d%d" % k for k in range(len(g["doors"]))],
            "colours": ["r%d" % r for r in rooms], "succ": succ,
            "col": [[i] for i in range(n)], "init": list(range(n))}


def reach(F):
    S0 = F.init
    acc = {S0: []}
    dq = deque([S0])
    while dq:
        S = dq.popleft()
        for a in range(F.A):
            T = F.post(S, a)
            if T and T not in acc:
                acc[T] = acc[S] + [a]
                dq.append(T)
    return acc


def solve_to(s, tmo):
    import threading
    tm = threading.Timer(tmo, s.interrupt)
    tm.start()
    r = s.solve_limited(expect_interrupt=True)
    tm.cancel()
    if r is None:
        print("TIMEOUT", flush=True)
        sys.exit(2)
    return r


def main():
    name, ku, ks, outdir = sys.argv[1:5]
    tmo = float(sys.argv[5]) if len(sys.argv) > 5 else 1e9
    os.makedirs(outdir, exist_ok=True)
    g, _ = regions.load_ipa(name)
    fj = id_filter(g)
    json.dump(fj, open(os.path.join(outdir, "filter.json"), "w"))
    F = check_cert.Fil(fj)
    acc = reach(F)
    Xs = list(acc)
    strings = [acc[S] for S in Xs]
    sing = [i for i, S in enumerate(Xs) if len(S) == 1]
    pairs = []
    for i in range(len(Xs)):
        for j in range(i + 1, len(Xs)):
            if not (F.C(Xs[i]) & F.C(Xs[j])):
                pairs.append([i, j, []])
    print(f"{name}: n={F.n} doors={F.A} reach={len(Xs)} singletons={len(sing)} "
          f"eps-incompatible pairs={len(pairs)}", flush=True)
    inc = check_cert.check_pairs(F, check_cert.info_states(F, strings), pairs)
    X = check_cert.info_states(F, strings)
    cert = {"partition": None, "strings": strings, "pairs": pairs,
            "claims": [{"type": "clique", "members": sing}]}
    if ku != "-":
        k = int(ku)
        top, cl = check_cert.build_sat_cnf(F, X, inc, k, sing)
        t0 = time.time()
        s = Solver(name="cadical153", with_proof=True, bootstrap_with=cl)
        r = solve_to(s, tmo)
        print(f"k={k}: {'SAT' if r else 'UNSAT'} ({top} vars, {len(cl)} clauses) {time.time()-t0:.1f}s",
              flush=True)
        if not r:
            with open(os.path.join(outdir, "sat.drat"), "w") as f:
                for line in s.get_proof():
                    f.write(line + "\n")
            cert["claims"].append({"type": "sat", "k": k, "pins": sing, "drat": "sat.drat"})
        s.delete()
    if ks != "-":
        k = int(ks)
        top, cl = check_cert.build_sat_cnf(F, X, inc, k, sing)
        t0 = time.time()
        s = Solver(name="cadical153", bootstrap_with=cl)
        r = solve_to(s, tmo)
        print(f"k={k}: {'SAT' if r else 'UNSAT'} {time.time()-t0:.1f}s", flush=True)
        if r:
            m = set(v for v in s.get_model() if v > 0)
            # variable layout of build_sat_cnf: Y[q][a][j], Z[q][o], I[q]
            v = 0
            Y = [[[None] * k for _ in range(F.A)] for _ in range(k)]
            for q in range(k):
                for a in range(F.A):
                    for j in range(k):
                        v += 1
                        Y[q][a][j] = v
            Z = [[None] * F.NC for _ in range(k)]
            for q in range(k):
                for o in range(F.NC):
                    v += 1
                    Z[q][o] = v
            I = [v + 1 + q for q in range(k)]
            q0 = next(q for q in range(k) if I[q] in m)
            perm = [q0] + [q for q in range(k) if q != q0]   # new index -> old
            inv = {old: new for new, old in enumerate(perm)}
            delta = [[inv[next(j for j in range(k) if Y[perm[nq]][a][j] in m)]
                      for a in range(F.A)] for nq in range(k)]
            out = [next(o for o in range(F.NC) if Z[perm[nq]][o] in m) for nq in range(k)]
            cert["claims"].append({"type": "ub", "delta": delta, "out": out})
        s.delete()
    json.dump(cert, open(os.path.join(outdir, "cert.json"), "w"))


if __name__ == "__main__":
    main()
