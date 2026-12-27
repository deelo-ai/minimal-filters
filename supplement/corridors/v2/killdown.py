"""min closed cover of the n-vertex 'kill' union filter (profile 1^n; letters = all restrictions),
via the down-closed formulation: x_K (chain K in G), G down-closed & restriction-closed, contains {V};
m_K >= x_K and no one-step refinement in G; minimize sum m_K (decide <= k)."""
import sys, time
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n = int(sys.argv[1]); k = int(sys.argv[2]); full = (1 << n) - 1
P = list(range(1, 1 << n)); chains = []
def ext(c):
    chains.append(tuple(c))
    for S in P:
        if S != c[-1] and (S & c[-1]) == c[-1]: ext(c + [S])
for S in P: ext([S])
X = {c: i + 1 for i, c in enumerate(chains)}; N = len(chains); Mv = {c: N + i + 1 for i, c in enumerate(chains)}
cl = [[X[(full,)]]]
for c in chains:
    for D in range(1, 1 << n):
        img = tuple(sorted(set(S & D for S in c) - {0}))
        if img and img != c: cl.append([-X[c], X[img]])
    if len(c) > 1:
        for i in range(len(c)): cl.append([-X[c], X[c[:i] + c[i + 1:]]])
    ref = []
    for S in P:
        if S in c: continue
        c2 = tuple(sorted(c + (S,)))
        if c2 in X: ref.append(X[c2])
    cl.append([-X[c], Mv[c]] + ref)
card = CardEnc.atmost([Mv[c] for c in chains], bound=k, top_id=2 * N, encoding=EncType.seqcounter)
t = time.time()
with Solver(name='cadical153', bootstrap_with=cl + card.clauses) as s:
    print("kill n=%d k=%d chains=%d ->" % (n, k, N), s.solve(), "%.0fs" % (time.time() - t), flush=True)
