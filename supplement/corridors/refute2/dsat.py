"""Independent exact solver: is there a deterministic k-state F' output-simulating F?
Direct DFA encoding (states x belief sets), not closed-cover enumeration.
Filter: letters = list of lists succ[y][v] = bitmask of successors; V0 mask; col[v] = set of colours."""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def post(S, row):
    r=0; v=0
    while S:
        if S&1: r|=row[v]
        S>>=1; v+=1
    return r

def reach(letters, V0):
    seen={V0}; st=[V0]
    while st:
        S=st.pop()
        for row in letters:
            T=post(S,row)
            if T and T not in seen: seen.add(T); st.append(T)
    return sorted(seen)

def colours(S, col):
    c=set(); v=0
    while S:
        if S&1: c|=col[v]
        S>>=1; v+=1
    return c

def solve(letters, V0, col, k, symbreak=True):
    R=reach(letters,V0); idx={S:i for i,S in enumerate(R)}
    allc=sorted(set().union(*col))
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    x={(q,i):nv() for q in range(k) for i in range(len(R))}
    t={(q,y,r):nv() for q in range(k) for y in range(len(letters)) for r in range(k)}
    o={(q,c):nv() for q in range(k) for c in allc}
    cl=[]
    cl.append([x[0,idx[V0]]])
    for q in range(k):
        # output: at most one colour
        for c1,c2 in itertools.combinations(allc,2): cl.append([-o[q,c1],-o[q,c2]])
        for i,S in enumerate(R):
            cs=colours(S,col)
            cl.append([-x[q,i]]+[o[q,c] for c in allc if c in cs])
            for y,row in enumerate(letters):
                T=post(S,row)
                if not T: continue
                j=idx[T]
                # need a successor
                cl.append([-x[q,i]]+[t[q,y,r] for r in range(k)])
                for r in range(k):
                    cl.append([-x[q,i],-t[q,y,r],x[r,j]])
        for y in range(len(letters)):
            for r1,r2 in itertools.combinations(range(k),2):
                cl.append([-t[q,y,r1],-t[q,y,r2]])
    if symbreak:
        # BFS-like: every state r>=1 that is used must be reached by a transition from a state q<r
        for r in range(1,k):
            used=nv()
            for i in range(len(R)): cl.append([-x[r,i],used])
            cl.append([-used]+[t[q,y,r] for q in range(r) for y in range(len(letters))])
            # used states are a prefix
            if r+1<k:
                for i in range(len(R)): cl.append([-x[r+1,i],used])
    with Solver(name='cadical153',bootstrap_with=cl) as s:
        return s.solve()

def minimum(letters,V0,col,lo=1,hi=None):
    R=reach(letters,V0)
    if hi is None: hi=len(R)
    k=lo
    while k<hi and not solve(letters,V0,col,k): k+=1
    return k
