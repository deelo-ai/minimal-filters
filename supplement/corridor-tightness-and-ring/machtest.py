import sys, random
from lib import *
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
FULL=(1<<n)-1
def rc():
    perm=list(range(n)); random.shuffle(perm)
    k=random.randint(1,n)
    cuts=sorted(random.sample(range(1,k+1),random.randint(1,k)))
    return tuple(sum(1<<perm[i] for i in range(c)) for c in cuts)
def machine(mx):
    sets=[frozenset(K) for K in mx]
    q0=random.choice([i for i,K in enumerate(sets) if FULL in K])
    delta={}
    for i,K in enumerate(sets):
        for y in range(n):
            R=frozenset(S&(FULL&~(1<<y)) for S in K)-{0}
            if R: delta[i,y]=random.choice([j for j,L in enumerate(sets) if R<=L])
    return q0,delta
def reach(q0,delta,letters,B0):
    # configurations (state, belief)
    seen={(q0,B0)}; st=[(q0,B0)]
    while st:
        q,B=st.pop()
        for y in letters:
            B2=B&~(1<<y)
            if B2:
                c=(delta[q,y],B2)
                if c not in seen: seen.add(c); st.append(c)
    return seen
def outp(mx,q): return None
bad=0; badout=0
for t in range(T):
    mx=closure_max(n,[rc() for _ in range(random.randint(1,30))])
    q0,delta=machine(mx)
    allconf=reach(q0,delta,range(n),FULL)
    good=[]; 
    # output of q0: any element of the bottom of the reachable beliefs at q0
    B0s=[B for (q,B) in allconf if q==q0]; bot=min(B0s,key=lambda b:bin(b).count('1'))
    for x in range(n):
        R2={q for (q,B) in reach(q0,delta,[y for y in range(n) if y!=x],FULL)}
        R1={q for (q,B) in allconf if not B>>x&1}
        if not (R1&R2): good.append(x)
    if not good: bad+=1
    if not any((bot>>x)&1 for x in good): badout+=1
print(n,"machines with no good x:",bad," machines where no output-candidate x is good:",badout)
