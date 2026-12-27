import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import itertools, sys
from core import *
from collections import deque
n=3; full=7
trans=[list(t) for t in itertools.product(range(full+1), repeat=n)]
col=[1<<v for v in range(n)]
ok,(delta,out)=decide(trans,1,col,6)
# compute served families
st,_=reach(trans,1)
seen=set([(1,0)]);dq=deque([(1,0)])
while dq:
    S,q=dq.popleft()
    for y in range(len(trans)):
        T=post(trans[y],S)
        if T and (T,delta[q][y]) not in seen:
            seen.add((T,delta[q][y]));dq.append((T,delta[q][y]))
for q in range(6):
    print(q,"out",out[q],sorted(bin(S)[2:].zfill(3) for (S,p) in seen if p==q))
