"""Print an optimal simulator found by the hinted solver, with hosted spec states per vertex."""
import sys; sys.path.insert(0,'..')
from redC import build
from ssosolve import min_le
from cases import cases
from runE2 import extra_fn
from collections import deque
name,withy,which,k=sys.argv[1],sys.argv[2]=='y',sys.argv[3],int(sys.argv[4])
F,b=build(cases[name],1,which=='full',withy); ex,R=extra_fn(F,b)
ok,G,_=min_le(F,k,'sso',extra=ex); print('found',ok)
sn={v:k_ for k_,v in b.st.items()}; ln={v:k_ for k_,v in b.let.items()}; cn={v:k_ for k_,v in b.cols.items()}
host={u:set() for u in range(G['k'])}
st=(F['q0'],frozenset(G['init'])); seen={st}; dq=deque([st])
while dq:
    q,S=dq.popleft()
    for u in S: host[u].add(sn[q])
    for a in range(F['L']):
        if (q,a) in F['d']:
            S2=frozenset(v for u in S for v in G['E'].get((u,a),()))
            if S2 and (F['d'][(q,a)],S2) not in seen: seen.add((F['d'][(q,a)],S2)); dq.append((F['d'][(q,a)],S2))
for u in range(G['k']):
    if cn[G['col'][u]]=='rho':
        out={}
        for (x,a),vs in G['E'].items():
            if x==u and not (isinstance(ln[a],tuple) and ln[a][0]=='nu'): out[ln[a]]=sorted(vs)
        print(u,cn[G['col'][u]],sorted(map(str,host[u])),out)
