# One undirected beam label: derived filter is a symmetric unary NFA. Claim: min computable in poly time
# (info states V(l^n) are 2-periodic for n >= 2|V|+1), so the table entry "coNP-complete" is wrong.
import random,sys
from r1 import minsim
random.seed(int(sys.argv[1])); bad=0
for it in range(int(sys.argv[2])):
    n=random.randint(2,9); C=['0','1','2']
    tr={}
    for _ in range(random.randint(1,n+3)):
        a,b=random.randrange(n),random.randrange(n)
        tr.setdefault((a,'l'),set()).add(b); tr.setdefault((b,'l'),set()).add(a)
    col={v:set(random.sample(C,random.choice([1,1,2]))) for v in range(n)}
    S0=random.sample(range(n),random.randint(1,2))
    # poly algorithm
    N=2*n+2
    seq=[set(S0)]
    for i in range(N+4):
        nxt=set()
        for v in seq[-1]: nxt|=tr.get((v,'l'),set())
        seq.append(nxt)
    assert all(seq[i]==seq[i+2] for i in range(2*n+1,N+2)) or not seq[N]
    Cn=[set().union(*[col[v] for v in S]) if S else None for S in seq]
    if not seq[1]:
        poly=1
    else:
        best=None
        for t in range(0,N+1):
            for c in range(1,N+3-t):
                ok=True
                for r in range(c):
                    inter=set(C)
                    for m_ in range(t+r,N+2*c+2,c):
                        mm=m_ if m_<len(Cn) else (N+((m_-N)%2))
                        inter&=Cn[mm]
                    if not inter: ok=False;break
                if ok:
                    for p in range(t):
                        pass
                    # tail positions are single states with own colours: always fine (Cn nonempty)
                    if best is None or t+c<best: best=t+c
                    break
        poly=best
    m,_=minsim(S0,tr,['l'],col,C,set(),kmax=N+3)
    bad+= m!=poly
    print(n,'sat',m,'poly',poly,'OK' if m==poly else 'BAD')
print('bad',bad)
