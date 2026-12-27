"""Independent checker for LazyMin bound certificates (deepening round).

Trusted base: this file (stdlib only; no import of lazymin / reduce / the repository)
and drat-trim (github.com/marijnheule/drat-trim) for UNSAT claims.

    python3 check_cert.py FILTER.json CERT.json

FILTER.json: {"n": int, "syms": [..], "colours": [..],
              "succ": [[ [targets of v on symbol a] for v ] for a],
              "col": [[colour indices of v] for v], "init": [vertices]}
CERT.json:   {"partition": [block of v] or null,        # optional bisimulation (Lemma 7)
              "strings": [[symbol indices], ...],       # access strings s_i, X_i = V(s_i)
              "pairs": [[i, j, [witness symbols]], ...],  # claimed incompatible X_i, X_j
              "claims": [ {"type": "clique", "members": [i..]}            -> min >= |members|
                        | {"type": "sat", "k": k, "pins": [i..], "drat": FILE}  -> min >= k+1
                        | {"type": "chrom", "c": c, "pins": [i..], "drat": FILE} -> min >= c+1
                        | {"type": "ub", "delta": [[..]], "out": [..]}   -> min <= #states ] }

The CNFs are built here (build_sat_cnf / build_chrom_cnf); the certificate generator
imports these functions so that variable numbering coincides with the DRAT proof.
See README.md, Theorem C, for the soundness proof of every check.
"""
import json
import os
import subprocess
import sys
import tempfile
from collections import deque

DRAT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ext", "drat-trim", "drat-trim")


class Fil:
    def __init__(self, d):
        self.n, self.A = d["n"], len(d["syms"])
        self.NC = len(d["colours"])
        self.succ = [[frozenset(t) for t in row] for row in d["succ"]]
        self.col = [frozenset(c) for c in d["col"]]
        self.init = frozenset(d["init"])
        assert all(len(c) > 0 for c in self.col), "every vertex needs a colour"

    def post(self, S, a):
        r = set()
        for v in S:
            r |= self.succ[a][v]
        return frozenset(r)

    def C(self, S):
        r = set()
        for v in S:
            r |= self.col[v]
        return frozenset(r)

    def run(self, s):
        S = self.init
        for a in s:
            S = self.post(S, a)
        return S


def quotient(F, part):
    """Check the hypothesis of Lemma 7 for the partition and return F/~."""
    assert len(part) == F.n
    blocks = sorted(set(part))
    bid = {b: i for i, b in enumerate(blocks)}
    p = [bid[b] for b in part]
    first = {}
    for u in range(F.n):
        u2 = first.setdefault(p[u], u)   # compare every vertex with its block's first one
        assert F.col[u] == F.col[u2], "partition not colour-respecting"
        for a in range(F.A):
            assert {p[w] for w in F.succ[a][u]} == {p[w] for w in F.succ[a][u2]}, \
                "partition is not a bisimulation"
    m = len(blocks)
    succ = [[set() for _ in range(m)] for _ in range(F.A)]
    col = [None] * m
    for u in range(F.n):
        col[p[u]] = sorted(F.col[u])
        for a in range(F.A):
            for w in F.succ[a][u]:
                succ[a][p[u]].add(p[w])
    return Fil({"n": m, "syms": list(range(F.A)), "colours": list(range(F.NC)),
                "succ": [[sorted(x) for x in row] for row in succ], "col": col,
                "init": sorted({p[v] for v in F.init})})


def info_states(F, strings):
    X = []
    for s in strings:
        S = F.run(s)
        assert S, "access string not in L(F)"
        X.append(S)
    return X


def check_pairs(F, X, pairs):
    inc = set()
    for i, j, w in pairs:
        A, B = X[i], X[j]
        for a in w:
            A, B = F.post(A, a), F.post(B, a)
        assert A and B, "witness leaves the language"
        assert not (F.C(A) & F.C(B)), "witness does not separate colours"
        inc.add((i, j))
        inc.add((j, i))
    return inc


def check_clique(members, inc):
    for x in range(len(members)):
        for y in range(x + 1, len(members)):
            assert (members[x], members[y]) in inc, "clique pair not certified"
    assert len(set(members)) == len(members)


def _dedupe(X):
    """Index of the first equal set, so equal info states share variables."""
    first = {}
    rep = []
    for i, S in enumerate(X):
        rep.append(first.setdefault(S, i))
    return rep


def build_sat_cnf(F, X, inc, k, pins):
    """CNF P_k(X) (README.md, Def. P): satisfiable whenever min(F) <= k."""
    rep = _dedupe(X)
    idx = sorted(set(rep))
    top = 0

    def new():
        nonlocal top
        top += 1
        return top
    A, NC = F.A, F.NC
    Y = [[[new() for _ in range(k)] for _ in range(A)] for _ in range(k)]
    Z = [[new() for _ in range(NC)] for _ in range(k)]
    I = [new() for _ in range(k)]
    R = {i: [new() for _ in range(k)] for i in idx}
    cl = []
    for q in range(k):
        for a in range(A):
            cl.append([Y[q][a][j] for j in range(k)])
            for j in range(k):
                for j2 in range(j + 1, k):
                    cl.append([-Y[q][a][j], -Y[q][a][j2]])
        cl.append([Z[q][o] for o in range(NC)])
        for o in range(NC):
            for o2 in range(o + 1, NC):
                cl.append([-Z[q][o], -Z[q][o2]])
    cl.append(list(I))
    for q in range(k):
        for q2 in range(q + 1, k):
            cl.append([-I[q], -I[q2]])
    pos = {X[i]: i for i in idx}
    if F.init in pos:
        for q in range(k):
            cl.append([-I[q], R[pos[F.init]][q]])
    for i in idx:
        cl.append(list(R[i]))
        Ci = F.C(X[i])
        for o in range(NC):
            if o not in Ci:
                for q in range(k):
                    cl.append([-R[i][q], -Z[q][o]])
        for a in range(A):
            t = F.post(X[i], a)
            if t and t in pos:
                j = pos[t]
                for q in range(k):
                    for q2 in range(k):
                        cl.append([-R[i][q], -Y[q][a][q2], R[j][q2]])
    seen = set()
    for (i, j) in sorted(inc):
        a, b = rep[i], rep[j]
        if a < b and (a, b) not in seen:
            seen.add((a, b))
            for q in range(k):
                cl.append([-R[a][q], -R[b][q]])
    assert len(pins) <= k
    for t, i in enumerate(pins):
        cl.append([R[rep[i]][t]])
    return top, cl


def build_chrom_cnf(X, inc, c, pins):
    """'The certified incompatibility graph on X is c-colourable' (Lemma 9)."""
    rep = _dedupe(X)
    idx = sorted(set(rep))
    var = {}
    top = 0
    for i in idx:
        for j in range(c):
            top += 1
            var[i, j] = top
    cl = [[var[i, j] for j in range(c)] for i in idx]
    seen = set()
    for (i, j) in sorted(inc):
        a, b = rep[i], rep[j]
        assert a != b, "an info state cannot be incompatible with itself"
        if a < b and (a, b) not in seen:
            seen.add((a, b))
            for t in range(c):
                cl.append([-var[a, t], -var[b, t]])
    assert len(pins) <= c
    for t, i in enumerate(pins):
        cl.append([var[rep[i], t]])
    return top, cl


def write_dimacs(path, top, cl):
    with open(path, "w") as f:
        f.write(f"p cnf {top} {len(cl)}\n")
        for c in cl:
            f.write(" ".join(map(str, c)) + " 0\n")


def drat_ok(top, cl, proof):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "f.cnf")
        write_dimacs(p, top, cl)
        r = subprocess.run([DRAT, p, proof, "-t", "100000"], capture_output=True, text=True)
        return "s VERIFIED" in r.stdout, r.stdout.strip().splitlines()[-1] if r.stdout else ""


def check_ub(F, delta, out):
    """Exact product search over (V(s), delta(q0,s)), s in L(F): proof of (*)."""
    k = len(delta)
    assert all(len(row) == F.A and all(0 <= t < k for t in row) for row in delta)
    start = (F.init, 0)
    seen = {start}
    dq = deque([start])
    while dq:
        S, q = dq.popleft()
        assert out[q] in F.C(S), "upper-bound witness violates (*)"
        for a in range(F.A):
            T = F.post(S, a)
            if T:
                nx = (T, delta[q][a])
                if nx not in seen:
                    seen.add(nx)
                    dq.append(nx)
    return len(seen)


def check(filter_json, cert_json, base=None):
    F0 = Fil(filter_json)
    cert = cert_json
    F = quotient(F0, cert["partition"]) if cert.get("partition") else F0
    X = info_states(F, cert["strings"])
    inc = check_pairs(F, X, cert["pairs"])
    lb, ub, notes = 1, None, []
    for c in cert["claims"]:
        t = c["type"]
        if t == "clique":
            check_clique(c["members"], inc)
            lb = max(lb, len(c["members"]))
            notes.append(f"clique {len(c['members'])} OK")
        elif t in ("sat", "chrom"):
            check_clique(c["pins"], inc)
            proof = c["drat"] if os.path.isabs(c["drat"]) else os.path.join(base or ".", c["drat"])
            if t == "sat":
                top, cl = build_sat_cnf(F, X, inc, c["k"], c["pins"])
                val = c["k"] + 1
            else:
                top, cl = build_chrom_cnf(X, inc, c["c"], c["pins"])
                val = c["c"] + 1
            ok, line = drat_ok(top, cl, proof)
            assert ok, f"DRAT check failed: {line}"
            lb = max(lb, val)
            notes.append(f"{t} UNSAT ({top} vars, {len(cl)} clauses) DRAT VERIFIED -> lb {val}")
        elif t == "ub":
            # the witness is checked against the ORIGINAL filter (no quotient needed)
            m = check_ub(F0, c["delta"], c["out"])
            ub = len(c["delta"]) if ub is None else min(ub, len(c["delta"]))
            notes.append(f"ub witness with {len(c['delta'])} states OK ({m} product pairs)")
    return lb, ub, notes


if __name__ == "__main__":
    fj = json.load(open(sys.argv[1]))
    cj = json.load(open(sys.argv[2]))
    lb, ub, notes = check(fj, cj, base=os.path.dirname(os.path.abspath(sys.argv[2])))
    for n in notes:
        print(n)
    print(f"CERTIFIED  {lb} <= min(F) <= {ub if ub is not None else 'inf'}"
          + ("   (OPTIMUM)" if ub == lb else ""))
