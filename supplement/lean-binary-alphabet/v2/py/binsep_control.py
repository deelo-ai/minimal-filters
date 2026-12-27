# Exact check: Bin(G) and Bin_sep(G) (per-component X_i, X'_i) have identical specifications
# (same language, same union-output on every string), for random unions of partial DFAs G.
import random, sys
def bin_build(V, Y, V0, tau, col, comp=None, g0='g0', g1='g1'):
    # tau: dict (v,y)->set of w ; e: Y index; n=|Y|; vertices ('p',v,iota,j) and ('X',i),('Xp',i)
    n=len(Y); T={}; C={}
    def add(u,x,w): T.setdefault((u,x),set()).add(w)
    for v in V:
        i = comp[v] if comp else 0
        for io in (0,1):
            for j in range(n+1):
                u=('p',v,io,j); C[u]= col[v] if j==0 else {g0}
                if j<n: add(u,'a',('p',v,io,j+1))
                else: add(u,'a',('X',i))
                if j<n:
                    for w in tau.get((v,Y[j]),()): add(u,'b',('p',w,0,0))
                if io==0 and j==n: add(u,'b',('p',v,1,0))
    ks = set(comp.values()) if comp else {0}
    for i in ks:
        add(('X',i),'a',('Xp',i)); C[("X",i)]={g1 if i==0 else g0}; C[('Xp',i)]={g1}
    init=frozenset(('p',v,0,0) for v in V0)
    return T,C,init
def spec_eq(A,B):
    (TA,CA,IA),(TB,CB,IB)=A,B
    out=lambda C,S: frozenset().union(*[C[u] for u in S]) if S else None
    seen=set(); st=[(IA,IB)]
    while st:
        SA,SB=st.pop()
        if (SA,SB) in seen: continue
        seen.add((SA,SB))
        if bool(SA)!=bool(SB) or out(CA,SA)!=out(CB,SB): return False
        if not SA: continue
        for x in 'ab':
            NA=frozenset(w for u in SA for w in TA.get((u,x),()))
            NB=frozenset(w for u in SB for w in TB.get((u,x),()))
            st.append((NA,NB))
    return True
seed=int(sys.argv[1]); N=int(sys.argv[2]); rnd=random.Random(seed); bad=0
for t in range(N):
    r=rnd.randint(1,3); Y=['y%d'%i for i in range(rnd.randint(1,3))]
    V=[];comp={};tau={};col={};V0=[]
    for i in range(r):
        q=[(i,k) for k in range(rnd.randint(1,4))]; V+=q
        for v in q:
            comp[v]=i; col[v]={rnd.choice('cde')}
            for y in Y:
                if rnd.random()<0.7: tau[(v,y)]={rnd.choice(q)}
        V0.append(q[0])
    A=bin_build(V,Y,V0,tau,col); B=bin_build(V,Y,V0,tau,col,comp)
    if not spec_eq(A,B): bad+=1
print("seed",seed,"instances",N,"spec mismatches",bad)
