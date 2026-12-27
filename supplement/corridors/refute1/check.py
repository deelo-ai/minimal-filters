# verify a decoded simulator by product BFS over (belief, state)
from filters import *
def verify(F,mod,t,o,k,Y):
    n,Ls,V0,c=F
    delta={(q,y):[r for r in range(k) if t[q,y,r] in mod][0] for q in range(k) for y in range(Y)}
    out={q:[cc for (qq,cc) in o if qq==q and o[qq,cc] in mod][0] for q in range(k)}
    start=(frozenset(V0),0); seen={start}; st=[start]
    while st:
        S,q=st.pop()
        if out[q] not in cols(F,S): return False
        for y in range(Y):
            T=post(Ls[y],S)
            if T:
                z=(T,delta[q,y])
                if z not in seen: seen.add(z); st.append(z)
    return True
