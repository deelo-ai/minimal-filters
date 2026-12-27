"""Check the paper's Theorem B, min(Bin(G)) = (|Y|+1) min(G) + 1, on random small SSO filters
(own implementation of Construction con:bin), and that Bin preserves SSO."""
import random, sys
from filtertools import Filter, sat_min_leq
def rand_sso(rng, nv, Y, C):
    # random NFA; colour classes forced to make it SSO: colour = function of reached set? we
    # build random NFA and then colour each vertex by its 'depth class' via a random DFA image:
    # simplest SSO construction: product of random DFA D (coloured) with random NFA N; colour of (d,n)=c(d)
    nd = nv
    dd = {(q,y): rng.randrange(nd) for q in range(nd) for y in Y if rng.random()<0.85}
    cd = {q: rng.choice(C) for q in range(nd)}
    nn = 2
    dn = {}
    for p in range(nn):
        for y in Y:
            dn[(p,y)] = {p2 for p2 in range(nn) if rng.random()<0.5}
    V=set(); delta={}; col={}
    V0=[(0,0),(0,1)]
    st=list(V0); seen=set(V0)
    while st:
        v=st.pop(); V.add(v); col[v]={cd[v[0]]}
        for y in Y:
            if (v[0],y) in dd:
                for p2 in dn[(v[1],y)]:
                    w=(dd[(v[0],y)],p2); delta.setdefault((v,y),set()).add(w)
                    if w not in seen: seen.add(w); st.append(w)
    return V,V0,Y,delta,col
def binG(V,V0,Y,delta,col,g0,g1):
    m=len(Y)+1
    VB=set(); dB={}; cB={}
    for v in V:
        for i in (0,1):
            for j in range(m):
                x=(v,i,j); VB.add(x); cB[x]=set(col[v]) if j==0 else {g0}
                if j<=m-2: dB.setdefault((x,'a'),set()).add((v,i,j+1))
                else: dB.setdefault((x,'a'),set()).add('X')
                if j<=m-2:
                    for w in delta.get((v,Y[j]),()):
                        dB.setdefault((x,'b'),set()).add((w,0,0))
                if j==m-1 and i==0: dB.setdefault((x,'b'),set()).add((v,1,0))
    VB|={'X','Xp'}; cB['X']={g1}; cB['Xp']={g1}; dB[('X','a')]={'Xp'}
    return VB,[(v,0,0) for v in V0],['a','b'],dB,cB
def minimum(F, hi):
    rep,trans=F.det()
    for k in range(1,hi+1):
        if sat_min_leq(F,rep,trans,k)[0]: return k
rng=random.Random(int(sys.argv[1])); bad=0
for it in range(int(sys.argv[2])):
    G=rand_sso(rng,rng.randrange(2,4),['p','q'],[0,1])
    FG=Filter(*G); rG,_=FG.det()
    assert FG.is_sso(rG)
    mg=minimum(FG,20)
    B=binG(*G,0,1); FB=Filter(*B); rB,_=FB.det()
    mb=minimum(FB,3*mg+3)
    ok = (mb==3*mg+1)
    bad += not ok
    print(it,"|V(G)|",len(G[0]),"min G",mg,"min Bin",mb,"SSO(Bin)",FB.is_sso(rB),"formula ok",ok,flush=True)
print("violations",bad)
