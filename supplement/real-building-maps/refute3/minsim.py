# Independent from-scratch min-simulator by SAT (pysat). Union semantics or exact reporting.
# Filter given as: rooms 0..n-1, doors list of (x,y,instrumented). Observation = door id of instrumented doors.
# Belief update with silent doors via closure.
import itertools, sys
from pysat.solvers import Cadical153
def closure(B, silent):
    B=set(B); ch=True
    while ch:
        ch=False
        for (x,y) in silent:
            if x in B and y not in B: B.add(y); ch=True
            if y in B and x not in B: B.add(x); ch=True
    return frozenset(B)
def beliefs(n, doors):
    silent=[(x,y) for (x,y,i) in doors if not i]
    obs=[k for k,(x,y,i) in enumerate(doors) if i]
    R=closure(range(n),silent)
    def post(B,k):
        x,y,_=doors[k]; S=set()
        if x in B: S.add(y)
        if y in B: S.add(x)
        return closure(S,silent) if S else None
    seen={R:0}; order=[R]; trans={}
    i=0
    while i<len(order):
        B=order[i]; i+=1
        for k in obs:
            P=post(B,k)
            if P is None: continue
            if P not in seen: seen[P]=len(order); order.append(P)
            trans[(seen[B],k)]=seen[P]
    return order, obs, trans
def feasible(n, doors, K, mode):
    order,obs,trans=beliefs(n,doors)
    outs = list(range(n)) + (['?'] if mode=='exact' else [])
    vid=[0]
    def nv(): vid[0]+=1; return vid[0]
    x={(b,q):nv() for b in range(len(order)) for q in range(K)}
    t={(q,d,r):nv() for q in range(K) for d in obs for r in range(K)}
    o={(q,a):nv() for q in range(K) for a in range(len(outs))}
    cl=[]
    init={q:nv() for q in range(K)}
    cl.append([init[q] for q in range(K)])
    for q in range(K): cl.append([-init[q],x[(0,q)]])
    # pin pairwise-incompatible beliefs (disjoint allowed-output sets) to distinct states
    def allowed_of(B):
        if mode=='union': return frozenset(B)
        return frozenset([next(iter(B))]) if len(B)==1 else frozenset(['?'])
    clique=[]
    for b in sorted(range(len(order)),key=lambda b:len(order[b])):
        B=order[b]; A=allowed_of(B)
        if all(not (A & allowed_of(order[c])) for c in clique): clique.append(b)
    if len(clique)>K: return False
    for i,b in enumerate(clique): cl.append([x[(b,i)]])
    for q in range(K):
        for d in obs:
            cl.append([t[(q,d,r)] for r in range(K)])
            for r1,r2 in itertools.combinations(range(K),2): cl.append([-t[(q,d,r1)],-t[(q,d,r2)]])
        cl.append([o[(q,a)] for a in range(len(outs))])
        for a1,a2 in itertools.combinations(range(len(outs)),2): cl.append([-o[(q,a1)],-o[(q,a2)]])
    for (b,d),b2 in trans.items():
        for q in range(K):
            for r in range(K):
                cl.append([-x[(b,q)],-t[(q,d,r)],x[(b2,r)]])
    for b,B in enumerate(order):
        if mode=='union': allowed={a for a in range(n) if a in B}
        else: allowed={next(iter(B))} if len(B)==1 else {n}
        for q in range(K):
            for a in range(len(outs)):
                if a not in allowed: cl.append([-x[(b,q)],-o[(q,a)]])
    s=Cadical153(bootstrap_with=cl); r=s.solve(); s.delete(); return r
def minimum(n,doors,mode,lo=1):
    order,_,_=beliefs(n,doors)
    K=lo
    while not feasible(n,doors,K,mode): K+=1
    return K, len(order)
