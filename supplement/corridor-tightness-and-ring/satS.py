# minimal number of maximal chains of a restriction-closed down-closed chain family covering a hereditary family S
import sys, random, itertools
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
def chains_of(Ss):
    Ss=sorted(Ss); out=[]
    def ext(c):
        out.append(tuple(c))
        for S in Ss:
            if S!=c[-1] and S&c[-1]==c[-1]: ext(c+[S])
    for S in Ss: ext([S])
    return out
def minimum(n,Ss,lo=1):
    Sset=set(Ss); FULL=(1<<n)-1
    ch=chains_of(Ss); idx={frozenset(c):i+1 for i,c in enumerate(ch)}; top=len(ch); cl=[]; m=[]
    for c in ch:
        v=idx[frozenset(c)]
        if len(c)==1: cl.append([v])
        else:
            for S in c: cl.append([-v, idx[frozenset(set(c)-{S})]])
        for y in range(n):
            R=frozenset(S&(FULL&~(1<<y)) for S in c)-{0}
            if R and R!=frozenset(c): cl.append([-v, idx[R]])
        cs=set(c); exts=[idx[frozenset(cs|{T})] for T in Ss if T not in cs and all((T&S)==T or (T&S)==S for S in c)]
        top+=1; m.append(top); cl.append([-v]+exts+[top])
    k=lo
    while True:
        e=CardEnc.atmost(m,bound=k,top_id=top,encoding=EncType.seqcounter)
        with Solver(name='cadical153',bootstrap_with=cl+e.clauses) as s:
            if s.solve(): return k
        k+=1
def hered(n,facets):
    S=set()
    for F in facets:
        sub=F
        while sub:
            S.add(sub); sub=(sub-1)&F
    return sorted(S)
if __name__=='__main__':
    n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]))
    worst=None
    for t in range(T):
        facets=[random.randint(1,(1<<n)-1) for _ in range(random.randint(1,5))]
        Ss=hered(n,facets)
        k=minimum(n,Ss,lo=max(1,(len(Ss)+1)//2-1))
        r=k-len(Ss)/2
        if worst is None or r<worst[0]: worst=(r,k,len(Ss),[bin(f) for f in facets])
        if 2*k<len(Ss): print("G FAILS",k,len(Ss),[bin(f) for f in facets])
    print("n",n,"worst k-|S|/2:",worst)
