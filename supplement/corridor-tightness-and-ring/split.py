from lib import *
def maxof(cs):
    cs=set(frozenset(c) for c in cs if c)
    L=sorted(cs,key=len,reverse=True); mx=[]
    for c in L:
        if not any(c<=m for m in mx): mx.append(c)
    return mx
def split_data(n, mx, y):
    b=1<<y
    minus=[frozenset(S for S in K if not S&b) for K in mx]
    plus=[frozenset(S&~b for S in K if S&b and S!=b) for K in mx]
    md=maxof(minus); ml=maxof(plus)
    mds=set(md); mls=set(ml)
    bad=[K for K,a,c in zip(mx,minus,plus) if a in mds and c in mls]
    return len(md),len(ml),bad
