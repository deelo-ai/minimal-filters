# re-solve K and extract DFA, then verify by explicit product BFS over (belief,state)
import sys, json, itertools
import minsim
from pysat.solvers import Cadical153
name=sys.argv[1]; K=int(sys.argv[2])
g=json.load(open(name+'.graph.json'))
ids=sorted({d['a'] for d in g['doors']}|{d['b'] for d in g['doors']}); idx={v:i for i,v in enumerate(ids)}
n=len(g['rooms']); doors=[(idx[d['a']],idx[d['b']],1) for d in g['doors']]
# monkeypatch solver to capture model
cap={}
orig=Cadical153
class C(orig):
    def solve(self,*a,**k):
        r=super().solve(*a,**k); cap['m']=set(v for v in self.get_model() if v>0) if r else None; return r
minsim.Cadical153=C
src=open('minsim.py').read()
order,obs,trans=minsim.beliefs(n,doors)
assert minsim.feasible(n,doors,K,'union')
m=cap['m']
# reconstruct variable numbering identically to feasible()
vid=0
def nv():
    global vid; vid+=1; return vid
x={(b,q):nv() for b in range(len(order)) for q in range(K)}
t={(q,d,r):nv() for q in range(K) for d in obs for r in range(K)}
o={(q,a):nv() for q in range(K) for a in range(n)}
init={q:nv() for q in range(K)}
q0=[q for q in range(K) if init[q] in m][0]
delta={(q,d):[r for r in range(K) if t[(q,d,r)] in m][0] for q in range(K) for d in obs}
out={q:[a for a in range(n) if o[(q,a)] in m][0] for q in range(K)}
# product BFS
seen={(0,q0)}; st=[(0,q0)]; bad=0
while st:
    b,q=st.pop()
    if out[q] not in order[b]: bad+=1
    for d in obs:
        if (b,d) in trans:
            p=(trans[(b,d)],delta[(q,d)])
            if p not in seen: seen.add(p); st.append(p)
print(name,'K',K,'product pairs',len(seen),'violations',bad,'states used',len({q for _,q in seen}))
