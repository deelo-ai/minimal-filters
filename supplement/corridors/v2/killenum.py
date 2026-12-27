"""Enumerate all minimum closed covers (8 chains) of the n=4 'kill' filter (profile 1^4)."""
import itertools, sys
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n = int(sys.argv[1]); k = int(sys.argv[2])
P = list(range(1, 1 << n))
chains = []
def ext(c):
    chains.append(tuple(c))
    for S in P:
        if S != c[-1] and (S & c[-1]) == c[-1]: ext(c + [S])
for S in P: ext([S])
var = {c: i + 1 for i, c in enumerate(chains)}
cont = {S: set() for S in P}
for c in chains:
    for S in c: cont[S].add(var[c])
cl = [[var[c] for c in chains if c[-1] == (1 << n) - 1]]
for c in chains:
    for D in range(1, 1 << n):
        img = sorted(set(S & D for S in c) - {0})
        if not img: continue
        s = set(cont[img[0]])
        for S in img[1:]: s &= cont[S]
        cl.append([-var[c]] + sorted(s))
card = CardEnc.atmost(list(range(1, len(chains) + 1)), bound=k, top_id=len(chains), encoding=EncType.seqcounter)
sols = []
with Solver(name='cadical153', bootstrap_with=cl + card.clauses) as s:
    while s.solve():
        m = s.get_model(); ch = [c for c in chains if m[var[c] - 1] > 0]
        sols.append(ch); s.add_clause([-var[c] for c in ch])
        if len(sols) > 2000: break
from collections import Counter
print("solutions", len(sols))
print(Counter(tuple(sorted(len(c) for c in ch)) for ch in sols))
fmt = lambda S: ''.join(str(v) for v in range(n) if S >> v & 1)
for ch in sols[:5]: print([ '<'.join(fmt(S) for S in c) for c in ch])
