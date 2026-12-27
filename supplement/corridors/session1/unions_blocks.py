import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import sys, itertools
from collections import deque
from core import reach, decide, post
prof=[1,1,1,1]; n=4
trans=[[ (1<<v) if (D>>v)&1 else 0 for v in range(n)] for D in range(16)]
init=15; col=[1<<v for v in range(n)]
ok,(delta,out)=decide(trans,init,col,8)
seen={(init,0)}; dq=deque([(init,0)])
while dq:
    S,q=dq.popleft()
    for y in range(len(trans)):
        T=post(trans[y],S)
        if T and (T,delta[q][y]) not in seen:
            seen.add((T,delta[q][y])); dq.append((T,delta[q][y]))
for q in range(8):
    print(q,"out",out[q],sorted(bin(S)[2:].zfill(4) for (S,p) in seen if p==q))
