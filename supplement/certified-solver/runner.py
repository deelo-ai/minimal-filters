"""Run one (instance, method) pair in a fresh process with a hard wall-clock cap.
Usage from bench.py; prints one JSON line."""
import json
import random
import multiprocessing as mp
import os
import sys
import time
import traceback

ALGO = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".")
LIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lib")
CHECK_BUDGET = 20.0  # seconds for the optional independent re-check of a witness
sys.path[:0] = [ALGO, LIB]


def build(spec):
    import instances as I
    fam, args = spec
    if fam == "loc":
        return I.localisation(*args)
    if fam == "ring":
        return I.ring_agents(*args)
    if fam == "e2":
        return I.random_e2(*args)
    if fam == "sparse":
        return I.random_sparse(*args)
    if fam == "lastsym":
        return I.last_symbol_family(*args)
    if fam == "lit":
        d = I.lit_and_paper()
        d.update(I.lit_extra())
        return d[args[0]]
    if fam == "lemma8":
        return I.lemma8_random(*args)
    if fam == "box":
        return I.box_graph(*args)[0]
    if fam == "boxc":
        return I.box_cycle(*args)[0]
    if fam == "hyp":
        return I.hypotheses(*args)
    if fam == "nuis":
        return I.nuisance(I.nuisance_base(args[0]), *args[1:])
    if fam == "sso":
        from common import sso_product_filter
        nw, ns, sd = args
        return sso_product_filter(random.Random(100000 * nw + 1000 * ns + sd), nw, ns, p_branch=.5)
    if fam == "pickle":
        import pickle
        return pickle.load(open(args[0], "rb"))
    raise ValueError(fam)


def run_method(spec, method, cap, q):
    try:
        F = build(spec)
        t0 = time.perf_counter()
        res = {}
        if method in ("detsat", "detsat_bisim"):
            from minimize import sat_min_det
            G = F
            if method == "detsat_bisim":
                from reduce import bisim_quotient
                G = bisim_quotient(F)[0]
                res0 = dict(reduced_states=G.n)
            r = sat_min_det(G, time_limit=max(1.0, cap - (time.perf_counter() - t0)))
            res = dict(min=r.size if r.optimal else None, lb=r.proven_lb, ub=r.size,
                       det=r.det_size, how=r.method)
            if G is not F:
                res.update(res0)
                from filters import output_simulates
                from lazymin import BitFilter, InfoRegistry, explore
                if explore(InfoRegistry(BitFilter(F)), 20000):
                    res["indep_check"] = output_simulates(r.witness, F)
        elif method == "eager":
            from eager import eager
            from reduce import bisim_quotient
            G = bisim_quotient(F)[0]
            res["reduced_states"] = G.n
            r = eager(G, time_limit=max(1.0, cap - (time.perf_counter() - t0)))
            res.update(min=r.min, lb=r.lb, ub=r.ub, disc=r.discovered, stage=r.stage,
                       det=r.det, clique=r.clique, unverified=r.unverified_witness)
            if r.witness is not None:
                from lazymin import BitFilter
                r.verify_visits = None
                import signal
                try:
                    _independent_check(F, BitFilter(G), r, res)
                except Exception as e:
                    res["check"] = repr(e)[:100]
        elif method == "ssosat":
            from sso_sat import sso_sat_min, is_sso
            sso = is_sso(F)
            if not sso:
                q.put(dict(sso=False, seconds=round(time.perf_counter() - t0, 3), states=F.n))
                return
            r = sso_sat_min(F, deadline=t0 + cap)
            res = dict(sso=sso, isem=r["min"], lb=r["lb"] if sso else None)
            if sso:
                res["min"] = r["min"]
        elif method == "fold":
            from fold_baseline import fold
            from sso_sat import is_sso
            from minimize import sat_min_det
            Ft = F.trim()
            D = fold(Ft)
            if D is None:
                res = dict(fold="conflict", sso=is_sso(F))
            else:
                from filters import output_simulates
                r = sat_min_det(D, time_limit=cap, verify=False)
                valid = output_simulates(r.witness, F)
                res = dict(fold=D.n, ub=r.size if valid else None, valid=valid,
                           foldmin_optimal=r.optimal, sso=is_sso(F))
        elif method.startswith("lazy"):
            from lazymin import solve, BitFilter, to_filter
            kw = json.loads(method[4:]) if len(method) > 4 else {}
            G = F
            if kw.pop("bisim", True):
                from reduce import bisim_quotient
                G = bisim_quotient(F)[0]
                res["reduced_states"] = G.n
            bf = BitFilter(G)
            r = solve(G, time_limit=max(1.0, cap - (time.perf_counter() - t0)), bf=bf, **kw)
            res.update(min=r.min, lb=r.lb, ub=r.ub, sample=r.sample, disc=r.discovered,
                       it=r.iterations, vis=r.verify_visits, refs=r.refinements)
            res["seconds_solve"] = round(time.perf_counter() - t0, 3)
            res["bounds"] = [(t[1], t[2]) for t in (r.trace or [])
                             if t[1] in ("moore", "greedy", "cover", "chromatic")]
            res["cover_ok"] = any(t[1] == "cover" for t in (r.trace or []))
            import signal

            class _ChkTO(BaseException):
                pass

            def _h(sig, frm):
                raise _ChkTO

            signal.signal(signal.SIGALRM, _h)
            signal.alarm(int(max(5, cap * 0.4)))
            try:
                try:
                    _independent_check(F, bf, r, res)
                finally:
                    signal.alarm(0)
                    signal.signal(signal.SIGALRM, signal.SIG_IGN)
            except _ChkTO:
                res["check"] = "check timed out"
        res["seconds"] = round(time.perf_counter() - t0, 3)
        res["states"] = F.n
        import signal as _s
        _s.signal(_s.SIGALRM, _s.SIG_IGN)
        q.put(res)
    except Exception as e:  # noqa
        q.put(dict(error=repr(e)[:300], tb=traceback.format_exc()[-600:]))


def _independent_check(F, bf, r, res):
    from lazymin import to_filter
    if True:
            if r.witness is not None:
                from lazymin import BitFilter, InfoRegistry, explore, verify_antichain
                bf0 = BitFilter(F)
                if explore(InfoRegistry(bf0), 20000):
                    from filters import output_simulates
                    W = to_filter(bf, *r.witness, Y=F.Y, C=F.C)
                    res["indep_check"] = output_simulates(W, F) and W.n == r.ub
                else:  # raw determinisation too large for the repository checker
                    # re-index the witness alphabet to the raw filter's symbols
                    perm = [bf.syms.index(y) for y in bf0.syms]
                    d2 = [[row[a] for a in perm] for row in r.witness[0]]
                    o2 = [bf0.colours.index(bf.colours[o]) for o in r.witness[1]]
                    t1 = time.perf_counter()
                    from lazymin import verify_antichain_reg, VerifyTimeout
                    try:
                        cex, vis = verify_antichain_reg(InfoRegistry(bf0), d2, o2,
                                                        deadline=t1 + CHECK_BUDGET)
                    except VerifyTimeout:
                        res["check"] = "check timed out"
                        return
                    res["raw_antichain_check"] = (not cex)
                    res["raw_check_seconds"] = round(time.perf_counter() - t1, 2)


def run(spec, method, cap, slack=1.5):
    q = mp.Queue()
    p = mp.Process(target=run_method, args=(spec, method, cap, q))
    t0 = time.perf_counter()
    p.start()
    p.join(cap * slack + 10)
    if p.is_alive():
        p.kill()
        p.join()
        return dict(timeout=True, seconds=round(time.perf_counter() - t0, 1))
    try:
        return q.get(timeout=5)
    except Exception:
        return dict(error="no result (crash/oom?)", seconds=round(time.perf_counter() - t0, 1))


if __name__ == "__main__":
    spec = json.loads(sys.argv[1])
    print(json.dumps(run(tuple(spec), sys.argv[2], float(sys.argv[3]))))
