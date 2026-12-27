"""Exact min(F) via Lemma 1, candidate blocks restricted to families that are
(i) pairwise compatible (exact incompatibility by BFS over pairs) and (ii) share a colour.
Both are necessary for every block Phi(q) of a simulator, so the restriction is exact.
"""
import sys, time
from collections import deque
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def post(ty, S):
    r = 0
    for v in range(len(ty)):
        if S >> v & 1: r |= ty[v]
    return r

def reach(trans, init):
    R = [init]; seen = {init}; i = 0
    while i < len(R):
        for ty in trans:
            T = post(ty, R[i])
            if T and T not in seen: seen.add(T); R.append(T)
        i += 1
    return R

def incompat(trans, col, R):
    """pairs (S,T) such that some w has S.w,T.w nonempty with disjoint colours."""
    C = lambda S: post(col, S)
    bad = set()
    # backward: pair p bad if C disjoint, or some letter maps it to bad pair (both nonempty)
    idx = {S: i for i, S in enumerate(R)}
    succ = {}
    pred = {}
    pairs = [(a, b) for a in R for b in R if a < b]
    key = lambda a, b: (a, b) if a < b else (b, a)
    dq = deque()
    for (a, b) in pairs:
        for ty in trans:
            x, y = post(ty, a), post(ty, b)
            if x and y and x != y:
                pred.setdefault(key(x, y), []).append((a, b))
        if not (C(a) & C(b)):
            bad.add((a, b)); dq.append((a, b))
    while dq:
        p = dq.popleft()
        for q in pred.get(p, []):
            if q not in bad: bad.add(q); dq.append(q)
    return bad

def run(trans, init, col, k, verbose=False):
    R = reach(trans, init)
    bad = incompat(trans, col, R)
    comp = lambda a, b: a == b or ((a, b) if a < b else (b, a)) not in bad
    C = {S: post(col, S) for S in R}
    # enumerate cliques (as families) with nonzero common colour, by extension in R order
    fams = []
    def ext(cur, cc, start):
        for j in range(start, len(R)):
            S = R[j]
            if cc & C[S] and all(comp(S, T) for T in cur):
                nf = cur + [S]; fams.append(frozenset(nf)); ext(nf, cc & C[S], j + 1)
    ext([], -1, 0)
    var = {B: i + 1 for i, B in enumerate(fams)}
    contain = {S: set() for S in R}
    for B in fams:
        for S in B: contain[S].add(var[B])
    clauses = [[var[B] for B in fams if init in B]]
    cache = {}
    for B in fams:
        for ty in trans:
            img = frozenset(x for x in (post(ty, S) for S in B) if x)
            if not img: continue
            if img not in cache:
                it = iter(img); s = set(contain[next(it)])
                for S in it: s &= contain[S]
                cache[img] = sorted(s)
            clauses.append([-var[B]] + cache[img])
    top = len(fams)
    card = CardEnc.atmost(lits=list(range(1, top + 1)), bound=k, top_id=top, encoding=EncType.seqcounter)
    with Solver(name='cadical153', bootstrap_with=clauses + card.clauses) as s:
        ok = s.solve()
    return len(R), len(bad), len(fams), ok

if __name__ == "__main__":
    trans = eval(sys.argv[1]); init = int(sys.argv[2]); col = eval(sys.argv[3]); k = int(sys.argv[4])
    t = time.time(); r = run(trans, init, col, k)
    print("reach %d incompat-pairs %d families %d k %d -> %s  %.1fs" % (r[0], r[1], r[2], k, "SAT" if r[3] else "UNSAT", time.time() - t))
