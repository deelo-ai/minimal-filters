"""Certificate generator for LazyMin runs (untrusted; the checker is check_cert.py).

    python3 gen_cert.py OUTDIR 'SPEC_JSON' [time_limit]

Runs lazymin.solve on the bisimulation quotient of the instance, then writes
OUTDIR/filter.json (the ORIGINAL filter), OUTDIR/cert.json and DRAT proof files, and
finally calls the checker in a fresh process.  The lower-bound certificate uses only
strings (access strings and incompatibility witnesses) and so does not depend on any
internal data structure of the solver; this fixes the Corollary gap reported by the
refuters (witnesses of clique pairs may leave the sample T*: they are now exported).
"""
import json
import os
import subprocess
import sys
import time
from collections import deque

ALGO = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib")
sys.path[:0] = [ALGO, LIB]

import check_cert as CC  # noqa: E402


def export_filter(F):
    vs = sorted(F.V, key=repr)
    vid = {v: i for i, v in enumerate(vs)}
    ys = sorted(F.Y, key=repr)
    cs = sorted(F.C, key=repr)
    cid = {o: i for i, o in enumerate(cs)}
    return {"n": len(vs), "syms": [repr(y) for y in ys], "colours": [repr(o) for o in cs],
            "succ": [[sorted(vid[w] for w in F.succ(v, y)) for v in vs] for y in ys],
            "col": [sorted(cid[o] for o in F.c[v]) for v in vs],
            "init": sorted(vid[v] for v in F.V0)}, vs


def access_strings(reg):
    par = {0: None}
    dq = deque([0])
    while dq:
        x = dq.popleft()
        d = reg.delta[x]
        if d is None:
            continue
        for a, t in enumerate(d):
            if t >= 0 and t not in par:
                par[t] = (x, a)
                dq.append(t)

    def s(x):
        out = []
        while par[x] is not None:
            x, a = par[x]
            out.append(a)
        return out[::-1]
    return par, s


def internal_pairs(reg, X):
    """All pairs of X incompatible via X-internal paths, with witness strings."""
    pos = {s: i for i, s in enumerate(X)}
    A = reg.bf.A
    pred = [[[] for _ in X] for _ in range(A)]
    for s in X:
        d = reg.delta[s]
        if d is None:
            continue
        for a, t in enumerate(d):
            if t >= 0 and t in pos:
                pred[a][pos[t]].append(pos[s])
    how = {}
    dq = deque()
    cm = [reg.cmask[s] for s in X]
    for i in range(len(X)):
        for j in range(i + 1, len(X)):
            if cm[i] & cm[j] == 0:
                how[i, j] = None
                dq.append((i, j))
    while dq:
        e = dq.popleft()
        for a in range(A):
            for d1 in pred[a][e[0]]:
                for d2 in pred[a][e[1]]:
                    if d1 == d2:
                        continue
                    key = (d1, d2) if d1 < d2 else (d2, d1)
                    if key not in how:
                        how[key] = (a, e)  # e is a sorted key; witnesses are symmetric
                        dq.append(key)

    def wit(key):
        w = []
        while how[key] is not None:
            a, key = how[key]
            w.append(a)
        return w
    return {key: wit(key) for key in how}


def pair_witness(bf, S, T, limit=5000000):
    """Shortest w with post_w S, post_w T nonempty and colour-disjoint (BFS)."""
    start = (S, T)
    par = {start: None}
    dq = deque([start])
    while dq:
        x = dq.popleft()
        if bf.C(x[0]) & bf.C(x[1]) == 0:
            w = []
            while par[x] is not None:
                x, a = par[x]
                w.append(a)
            return w[::-1]
        for a in range(bf.A):
            y = (bf.post(x[0], a), bf.post(x[1], a))
            if y[0] and y[1] and y not in par:
                par[y] = (x, a)
                dq.append(y)
                if len(par) > limit:
                    return None
    return None


def solve_with_proof(top, cl, path, deadline):
    from pysat.solvers import Solver
    s = Solver(name="cadical153", with_proof=True, bootstrap_with=cl)
    r = s.solve()
    if r is False:
        with open(path, "w") as f:
            for line in s.get_proof():
                f.write(line + "\n")
    s.delete()
    return r


def certify(F, outdir, time_limit=60.0, chrom_limit=3000, try_sat=True, **solve_kw):
    from reduce import bisim_quotient
    from lazymin import solve, BitFilter
    os.makedirs(outdir, exist_ok=True)
    fj, vs = export_filter(F)
    G, block = bisim_quotient(F)
    bf = BitFilter(G)
    assert bf.syms == sorted(F.Y, key=repr) and bf.colours == sorted(F.C, key=repr)
    t0 = time.perf_counter()
    r = solve(G, time_limit=time_limit, bf=bf, **solve_kw)
    t_solve = time.perf_counter() - t0
    L = r.lazy
    if L is None:   # solve() returned through a min = 1 shortcut: only the ub claim is needed
        cert = {"partition": None, "strings": [[]], "pairs": [],
                "claims": [{"type": "ub", "delta": r.witness[0], "out": r.witness[1]}]}
        info = dict(lb=r.lb, ub=r.ub, opt=r.optimal, t_solve=round(t_solve, 2), T=1, disc=1,
                    pairs=0, clique=0, lb_certified_by_generator=1, t_cert=0.0)
        return _finish(fj, cert, info, outdir)
    reg = L.reg
    par, acc = access_strings(reg)
    X = [s for s in L.T]
    # clique candidates, all inside T
    tcl = L.tclique()[0]
    cands = [c for c in (list(L.gclique), list(tcl)) if c]
    best = max(cands, key=len) if cands else []
    pairs = internal_pairs(reg, X)
    pos = {s: i for i, s in enumerate(X)}
    for cq in cands:          # witnesses for the pairs of every clique the solver may have used
      for x in range(len(cq)):
        for y in range(x + 1, len(cq)):
            i, j = sorted((pos[cq[x]], pos[cq[y]]))
            if (i, j) not in pairs:
                w = pair_witness(bf, reg.sets[X[i]], reg.sets[X[j]])
                assert w is not None, "clique pair without witness (bug)"
                pairs[i, j] = w
    cert = {"partition": [block[v] for v in vs], "strings": [acc(s) for s in X],
            "pairs": [[i, j, w] for (i, j), w in sorted(pairs.items())], "claims": []}
    info = dict(lb=r.lb, ub=r.ub, opt=r.optimal, t_solve=round(t_solve, 2), T=len(X),
                disc=len(reg.sets), pairs=len(pairs), clique=len(best))
    t1 = time.perf_counter()
    lbc = 1
    if best:
        cert["claims"].append({"type": "clique", "members": [pos[s] for s in best]})
        lbc = len(best)
    if r.lb > lbc and try_sat:
        # rebuild exactly the checker's objects so that variable numbering matches
        Fc = CC.quotient(CC.Fil(fj), cert["partition"])
        Xc = CC.info_states(Fc, cert["strings"])
        inc = CC.check_pairs(Fc, Xc, cert["pairs"])
        pins = [pos[s] for s in best]
        top, cl = CC.build_sat_cnf(Fc, Xc, inc, r.lb - 1, pins)
        res = solve_with_proof(top, cl, os.path.join(outdir, "sat.drat"), None)
        info["sat_cnf"] = (top, len(cl), res)
        if res is False:
            cert["claims"].append({"type": "sat", "k": r.lb - 1, "pins": pins, "drat": "sat.drat"})
            lbc = r.lb
    if r.lb > lbc:
        # chromatic certificate over all constrained info states of a full exploration
        from lazymin import unconstrained
        free = unconstrained(reg, (1 << bf.NC) - 1)
        cons = [i for i in range(len(reg.sets)) if not free[i] and i in par]
        if len(cons) <= chrom_limit:
            base = len(cert["strings"])
            X2 = [s for s in cons if s not in pos]
            for s in X2:
                pos[s] = len(cert["strings"])
                cert["strings"].append(acc(s))
            pc = internal_pairs(reg, cons)
            have = {(a, b) for a, b, _ in cert["pairs"]}
            for (i, j), w in pc.items():
                a, b = sorted((pos[cons[i]], pos[cons[j]]))
                if (a, b) not in have:
                    cert["pairs"].append([a, b, w if pos[cons[i]] == a else w])
                    have.add((a, b))
            Fc = CC.quotient(CC.Fil(fj), cert["partition"])
            Xc = CC.info_states(Fc, cert["strings"])
            inc = CC.check_pairs(Fc, Xc, cert["pairs"])
            pins = [pos[s] for s in best]
            top, cl = CC.build_chrom_cnf(Xc, inc, r.lb - 1, pins)
            res = solve_with_proof(top, cl, os.path.join(outdir, "chrom.drat"), None)
            info["chrom_cnf"] = (top, len(cl), res)
            if res is False:
                cert["claims"].append({"type": "chrom", "c": r.lb - 1, "pins": pins,
                                       "drat": "chrom.drat"})
                lbc = r.lb
    if r.witness is not None:
        cert["claims"].append({"type": "ub", "delta": r.witness[0], "out": r.witness[1]})
    info["lb_certified_by_generator"] = lbc
    info["t_cert"] = round(time.perf_counter() - t1, 2)
    return _finish(fj, cert, info, outdir)


def _finish(fj, cert, info, outdir):
    json.dump(fj, open(os.path.join(outdir, "filter.json"), "w"))
    json.dump(cert, open(os.path.join(outdir, "cert.json"), "w"))
    t2 = time.perf_counter()
    p = subprocess.run([sys.executable, "-I", os.path.join(ALGO, "check_cert.py"),
                        os.path.join(outdir, "filter.json"), os.path.join(outdir, "cert.json")],
                       capture_output=True, text=True)
    info["checker"] = (p.stdout.strip().splitlines() or [p.stderr.strip()[-300:]])[-1]
    info["checker_all"] = p.stdout.strip()[-800:] + p.stderr.strip()[-300:]
    info["t_check"] = round(time.perf_counter() - t2, 2)
    info["cert_bytes"] = sum(os.path.getsize(os.path.join(outdir, f)) for f in os.listdir(outdir))
    return info


if __name__ == "__main__":
    from runner import build
    spec = json.loads(sys.argv[2])
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 60.0
    info = certify(build(tuple(spec)), sys.argv[1], tl)
    print(json.dumps({"inst": spec, **{k: v for k, v in info.items() if k != "checker_all"}}))
    print(info["checker_all"], file=sys.stderr)
