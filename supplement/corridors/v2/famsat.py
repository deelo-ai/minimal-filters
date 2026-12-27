"""Independent exact check of min(F) via Lemma 1 (closed covers), written fresh.
Variables: one per candidate block = nonempty family of reachable info states sharing a colour.
Constraints: (B1) some chosen block contains V0; (B3) chosen B, letter y with nonempty image
=> some chosen block contains B.y.  At most k blocks chosen (cardinality encoding).
Usage: python3 famsat.py "<trans>" init "<col>" k
"""
import sys, time, itertools
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def post(ty, S):
    r = 0
    for v in range(len(ty)):
        if S >> v & 1: r |= ty[v]
    return r

def run(trans, init, col, k):
    n = len(trans[0])
    R = [init]; seen = {init}; i = 0
    while i < len(R):
        for ty in trans:
            T = post(ty, R[i])
            if T and T not in seen: seen.add(T); R.append(T)
        i += 1
    C = {S: post(col, S) for S in R}  # col as "trans" gives colour union
    allc = 0
    for S in R: allc |= C[S]
    fams = set()
    c = 0
    while allc >> c:
        if allc >> c & 1:
            Fc = [S for S in R if C[S] >> c & 1]
            for r in range(1, len(Fc) + 1):
                for comb in itertools.combinations(Fc, r):
                    fams.add(frozenset(comb))
        c += 1
    fams = list(fams); var = {B: j + 1 for j, B in enumerate(fams)}
    # index: supersets lookup by brute force
    cnf = CNF()
    cnf.append([var[B] for B in fams if init in B])
    for B in fams:
        for ty in trans:
            img = frozenset(x for x in (post(ty, S) for S in B) if x)
            if not img: continue
            sup = [var[B2] for B2 in fams if img <= B2]
            cnf.append([-var[B]] + sup)
    top = len(fams)
    card = CardEnc.atmost(lits=list(range(1, top + 1)), bound=k, top_id=top, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    with Solver(name='cadical153', bootstrap_with=cnf.clauses) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    chosen = [B for B in fams if model and model[var[B] - 1] > 0]
    return len(R), len(fams), ok, chosen

if __name__ == "__main__":
    trans = eval(sys.argv[1]); init = int(sys.argv[2]); col = eval(sys.argv[3]); k = int(sys.argv[4])
    t = time.time()
    nR, nf, ok, ch = run(trans, init, col, k)
    print("reach", nR, "families", nf, "k", k, "SAT" if ok else "UNSAT", "%.1fs" % (time.time() - t))
