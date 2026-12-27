# Own PId cover search. Selects a set M of chains
# with closure: for each selected K and each y, K.(V-y) is contained in some selected chain.
import sys, itertools
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
def allchains(Ss):
    Ss=sorted(Ss,key=lambda s:(bin(s).count('1'),s)); out=[]
    def ext(c):
        out.append(frozenset(c))
        for S in Ss:
            if S!=c[-1] and (S&c[-1])==c[-1]: ext(c+[S])
    for S in Ss: ext([S])
    return out
def restrict(K,D): return frozenset(x for x in (S&D for S in K) if x)
def valid(n,Ss,M):
    FULL=(1<<n)-1; Ss=set(Ss)
    for K in M:
        L=sorted(K,key=lambda s:bin(s).count('1'))
        if any((L[i]&L[i+1])!=L[i] for i in range(len(L)-1)): return False,"nonchain"
        if not K<=Ss: return False,"outside"
    for S in Ss:
        if not any(S in K for K in M): return False,"uncovered %d"%S
    for K in M:
        for D in range(1,FULL+1):
            R=restrict(K,D)
            if R and not any(R<=K2 for K2 in M): return False,"closure"
    return True,""
def encode(n,Ss,k):
    FULL=(1<<n)-1
    ch=allchains(Ss); idx={K:i+1 for i,K in enumerate(ch)}
    sup={}
    cl=[]
    for S in Ss: cl.append([idx[K] for K in ch if S in K])
    for K in ch:
        for y in range(n):
            R=restrict(K,FULL&~(1<<y))
            if not R or R<=K and False: pass
            if R:
                cl.append([-idx[K]]+[idx[K2] for K2 in ch if R<=K2])
    e=CardEnc.atmost([idx[K] for K in ch],bound=k,top_id=len(ch),encoding=EncType.seqcounter)
    return ch,idx,cl+e.clauses
def solve(n,Ss,k):
    ch,idx,cls=encode(n,Ss,k)
    with Solver(name='cadical153',bootstrap_with=cls) as s:
        if s.solve():
            m=set(v for v in s.get_model() if v>0)
            return [K for K in ch if idx[K] in m]
        return None
def fmt(K,n): return ' < '.join(''.join(str(i) for i in range(n) if S>>i&1) for S in sorted(K,key=lambda s:bin(s).count('1')))
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='f':
        n=int(sys.argv[2]); Ss=list(range(1,1<<n))
        for k in range(1,2**n):
            M=solve(n,Ss,k)
            if M: print("n",n,"f=",k,"valid",valid(n,Ss,M)); break
    if mode=='hered':
        n=4; Ss=[S for S in range(1,16) if S not in (0b1110,0b1111)]
        print(len(Ss))
        for k in range(1,14):
            M=solve(n,Ss,k)
            if M:
                print("k",k,valid(n,Ss,M));
                for K in M: print("  ",fmt(K,n))
                break
