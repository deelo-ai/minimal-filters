"""F(i): the 7-vertex counterexample; own Bad, own MIS, own exhaustive closed-cover search."""
import itertools
from lib import *
edges = [(0,'c',5),(5,'c',4),(4,'b',1),(1,'c',6),(6,'b',2),(2,'b',4),(2,'c',3),(3,'b',0),(3,'c',6)]
E = {}
for u,y,v in edges: E.setdefault((u,y),set()).add(v)
col = [0,1,1,1,1,1,0]; F = Filt(7, ['b','c'], E, col, [0])
order, tr = det(F); R = set().union(*order)
print('deterministic:', all(len(s)==1 for s in E.values()), 'R', sorted(R))
for k in range(1,7):
    if sim_sat(F,k,'sso',clique=False): print('min (DFA-SAT, no symmetry breaking) =',k); break
# Bad
bad = {(u,v) for u in range(7) for v in range(7) if col[u]!=col[v]}
ch=True
while ch:
    ch=False
    for (u,y),U in E.items():
        for (v,y2),W in E.items():
            if y==y2 and (u,v) not in bad and any((a,b) in bad for a in U for b in W): bad.add((u,v)); ch=True
indep = lambda S: all((a,b) not in bad for a in S for b in S)
comp = sorted((a,b) for a in range(7) for b in range(a+1,7) if (a,b) not in bad)
print('compatible pairs', comp)
subs = [frozenset(S) for r in range(1,8) for S in itertools.combinations(range(7),r) if indep(S)]
MIS = [S for S in subs if not any(S < T for T in subs)]
print('MIS', [sorted(S) for S in MIS])
def step(S,y): return frozenset(set().union(*[E.get((v,y),set()) for v in S])) if S else frozenset()
def covers(pool, k):
    res=[]
    for fam in itertools.combinations(pool,k):
        if not any(0 in S for S in fam): continue
        if all((not step(S,y)) or any(step(S,y) <= T for T in fam) for S in fam for y in 'bc'): res.append(fam)
    return res
for k in range(1,6):
    c = covers(subs,k)
    if c: print('min closed independent cover size',k,'covers:',[[sorted(S) for S in f] for f in c]); break
for k in range(1,7):
    c = covers(MIS,k)
    if c: print('min MIS-only cover size',k, 'e.g.', [sorted(S) for S in c[0]]); break
