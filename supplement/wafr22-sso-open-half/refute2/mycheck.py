"""Independent checker (refute2): strict-SSO / sso_L / R1 validity of an explicit NFA filter G
against a deterministic spec F (dict n,L,C,d,col,q0).  G: dict k, col[list of int], init[list], E{(u,a):set}."""
from collections import deque
def post(G,S,a):
    o=set()
    for u in S: o|=G['E'].get((u,a),set())
    return frozenset(o)
def valid(F,G):
    """returns (inclusion_ok, compat_ok, ssoL_ok, strict_ok, witness-info)"""
    inc=comp=ssoL=True; info=[]
    st=(F['q0'],frozenset(G['init'])); seen={st:()}; dq=deque([st])
    while dq:
        q,S=dq.popleft(); s=seen[(q,S)]
        if not S: inc=False; info.append(('dead',s)); continue
        cs={G['col'][u] for u in S}
        if not cs<=F['col'][q]: comp=False; info.append(('compat',s))
        if len(cs)>1: ssoL=False
        for a in range(F['L']):
            if (q,a) in F['d']:
                k2=(F['d'][(q,a)],post(G,S,a))
                if k2 not in seen: seen[k2]=s+(a,); dq.append(k2)
    strict=True
    S0=frozenset(G['init']); seen2={S0:()}; dq=deque([S0])
    while dq:
        S=dq.popleft()
        if len({G['col'][u] for u in S})>1: strict=False; info.append(('sso',seen2[S])); break
        for a in range(F['L']):
            S2=post(G,S,a)
            if S2 and S2 not in seen2: seen2[S2]=seen2[S]+(a,); dq.append(S2)
    return inc,comp,ssoL,strict,info[:3]
