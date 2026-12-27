import sys; sys.path.insert(0,'..')
from myspec import *
from tiling_red import Inst, build_filter, expected_k
import check_red
def their_lang(I):
    V,V0,Y_,delta,colour=build_filter(I)
    from filtertools import Filter
    F=Filter(V,V0,Y_,delta,colour)
    # enumerate L(F) by BFS over strings (finite language)
    Y=I.symbols(); out={}
    from collections import deque
    dq=deque([((),F.V0)])
    while dq:
        s,St=dq.popleft()
        out[s]=F.Cunion(St)
        assert len(s)<12
        for y in Y:
            S2=F.step(St,y)
            if S2: dq.append((s+(y,),S2))
    return F,out
for (T,H,Vr,t0,n) in [([1,2],{(1,2),(2,1)},{(1,2),(2,1)},1,1),([1,2,3],{(1,2),(3,3),(2,1)},{(1,1),(2,3)},2,1),([1,2],{(1,2)},{(2,2),(1,1)},1,2)]:
    S=spec(T,H,Vr,t0,n)
    I=Inst(T,H,Vr,t0,n); F,L=their_lang(I)
    same = set(S)==set(L) and all(L[s]==frozenset([S[s]]) for s in S)
    print("n",n,"|T|",len(T),"|L|spec",len(S),"|L|F",len(L),"identical:",same, "k",expected_k(I) if callable(expected_k) else None)
    if not same:
        a=set(S)-set(L); b=set(L)-set(S); print(list(a)[:5], list(b)[:5]); print([ (s,S[s],L[s]) for s in S if s in L and L[s]!=frozenset([S[s]])][:5])
