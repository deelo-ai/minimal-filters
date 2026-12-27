import itertools, sys, random
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n=int(sys.argv[1]); k=int(sys.argv[2]); random.seed(int(sys.argv[3])); maxsol=int(sys.argv[4])
FULL=(1<<n)-1
P=list(range(1,1<<n))
chains=[]
def ext(c):
    chains.append(tuple(c))
    for S in P:
        if S!=c[-1] and (S&c[-1])==c[-1]: ext(c+[S])
for S in P: ext([S])
var={c:i+1 for i,c in enumerate(chains)}
cont={S:set() for S in P}
for c in chains:
    for S in c: cont[S].add(var[c])
cl=[[var[c] for c in chains if c[-1]==FULL]]
for S in P: cl.append(sorted(cont[S]))
dels=[FULL&~(1<<y) for y in range(n)]
for c in chains:
    for D in dels:
        img=sorted(set(S&D for S in c)-{0})
        if not img: continue
        s=set(cont[img[0]])
        for S in img[1:]: s&=cont[S]
        cl.append([-var[c]]+sorted(s))
card=CardEnc.atmost(list(range(1,len(chains)+1)),bound=k,top_id=len(chains),encoding=EncType.seqcounter)
sols=[]
with Solver(name='cadical153',bootstrap_with=cl+card.clauses) as s:
    while s.solve() and len(sols)<maxsol:
        m=s.get_model(); ch=[c for c in chains if m[var[c]-1]>0]
        sols.append(ch); s.add_clause([-var[c] for c in ch])
print('solutions',len(sols))
stat={'dfas':0,'exists_x':0,'x_out_q0':0}
for ch in sols:
  for rep in range(5):
    blocks=[set(c) for c in ch]
    q0=random.choice([i for i,b in enumerate(blocks) if FULL in b])
    def trans(i,D):
        img=set(S&D for S in blocks[i])-{0}
        if not img: return None
        opts=[j for j,b in enumerate(blocks) if img<=b]
        return random.choice(opts)
    T={(i,y):trans(i,dels[y]) for i in range(len(blocks)) for y in range(n)}
    out={i:random.choice([v for v in range(n) if min(blocks[i],key=lambda S:bin(S).count('1'))>>v&1]) for i in range(len(blocks))}
    # validity check: simulate all deletion words via (state,set) BFS
    seen={(q0,FULL)}; st=[(q0,FULL)]; ok=True
    while st:
        q,S=st.pop()
        if not (S>>out[q]&1): ok=False
        for y in range(n):
            S2=S&dels[y]
            if S2:
                q2=T[(q,y)]
                if (q2,S2) not in seen: seen.add((q2,S2)); st.append((q2,S2))
    assert ok
    stat['dfas']+=1
    def region(start,allowed):
        R={start}; st=[start]
        while st:
            q=st.pop()
            for y in allowed:
                q2=T[(q,y)]
                if q2 is not None and q2 not in R: R.add(q2); st.append(q2)
        return R
    good=[]
    for x in range(n):
        RA=region(T[(q0,x)],range(n))
        # only states reached with x dead: BFS on (state,set) pairs with x dead
        RA=set(q for (q,S) in seen if not S>>x&1)
        RB=set(q for (q,S) in seen if S>>x&1)
        if not RA&RB: good.append(x)
    if good: stat['exists_x']+=1
    if out[q0] in good: stat['x_out_q0']+=1
print(stat)
