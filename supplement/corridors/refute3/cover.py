"""Refuter-3 independent closed-cover solver.
Lower-bound relaxation: candidate blocks = families of reachable sets that are pairwise
compatible (no word drives the pair to nonempty sets with disjoint colour sets) and have a
common colour.  Any simulator's block Phi(q) is such a family, and blocks satisfy:
V0 in some block; for each block B and letter y with B.y nonempty, B.y subset of some block.
So UNSAT(<=k) => min(F) > k.  SAT answers are then validated by building the DFA and
checking it against F by product exploration (exact)."""
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from direct import post, colset, reach

def compat(R, letters, col, n):
    idx = {S: i for i, S in enumerate(R)}
    inc = set()
    for S in R:
        for T in R:
            if colset(S, col, n) & colset(T, col, n) == 0: inc.add((S, T))
    ch = True
    while ch:
        ch = False
        for S in R:
            for T in R:
                if (S, T) in inc: continue
                for m in letters:
                    a, b = post(S, m, n), post(T, m, n)
                    if a and b and (a, b) in inc:
                        inc.add((S, T)); ch = True; break
    return inc

def cliques(R, inc, col, n):
    out = []
    def rec(cur, cands, cc):
        if cur: out.append(frozenset(cur))
        for i, S in enumerate(cands):
            c2 = cc & colset(S, col, n)
            if not c2: continue
            rec(cur + [S], [T for T in cands[i+1:] if (S, T) not in inc], c2)
    rec([], list(R), (1 << 30) - 1)
    return out

def image(B, m, n):
    return frozenset(x for x in (post(S, m, n) for S in B) if x)

def solve(letters, V0, col, n, k):
    R = reach(letters, V0, n)
    inc = compat(R, letters, col, n)
    C = cliques(R, inc, col, n)
    var = {B: i + 1 for i, B in enumerate(C)}
    cl = [[var[B] for B in C if V0 in B]]
    for B in C:
        for m in letters:
            I = image(B, m, n)
            if not I: continue
            sup = [var[B2] for B2 in C if I <= B2]
            cl.append([-var[B]] + sup)
    card = CardEnc.atmost(list(var.values()), bound=k, top_id=len(C), encoding=EncType.seqcounter)
    s = Cadical153(bootstrap_with=cl + card.clauses)
    res = s.solve()
    model = s.get_model() if res else None
    s.delete()
    chosen = [B for B in C if model and model[var[B] - 1] > 0]
    return res, len(R), len(C), chosen

def validate(letters, V0, col, n, chosen):
    """Build DFA from cover: state = block; delta(B,y) = some block containing B.y; output = common colour.
    Then check output-simulation exactly by exploring (info state, dfa state) pairs."""
    blocks = list(chosen)
    start = next(B for B in blocks if V0 in B)
    def out(B):
        c = (1 << 30) - 1
        for S in B: c &= colset(S, col, n)
        return c & -c
    seen = {(V0, start)}; st = [(V0, start)]
    while st:
        S, B = st.pop()
        if not (colset(S, col, n) & out(B)): return False
        for m in letters:
            T = post(S, m, n)
            if not T: continue
            I = image(B, m, n)
            B2 = next(X for X in blocks if I <= X)
            if (T, B2) not in seen: seen.add((T, B2)); st.append((T, B2))
    return True
