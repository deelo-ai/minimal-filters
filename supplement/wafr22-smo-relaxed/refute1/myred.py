"""Independent re-implementation of the semR1 T1 reduction, from README.md text only."""
import random, itertools, sys
def rand_dfa(ns, gam, rng, pf):
    return dict(n=ns, init=0, d={(p,a):rng.randrange(ns) for p in range(ns) for a in gam},
                fin={p for p in range(ns) if rng.random()<pf})
def padded(B, gam):
    d={}
    for p in range(B['n']):
        for j in (0,1):
            for a in gam: d[((p,j),a)]=(B['d'][(p,a)],j)
            d[((p,j),'e')]=(p,1-j)
    return dict(n=2*B['n'], states=[(p,j) for p in range(B['n']) for j in (0,1)], init=(B['init'],0), d=d,
                fin={(p,j) for p in B['fin'] for j in (0,1)})
def unpadded(B):
    return dict(n=B['n'], states=list(range(B['n'])), init=B['init'], d=B['d'], fin=set(B['fin']))
def univ(Bs, sig):
    st=tuple(B['init'] for B in Bs); seen={st}; Q=[st]
    while Q:
        t=Q.pop()
        if not any(t[i] in Bs[i]['fin'] for i in range(len(Bs))): return False
        for a in sig:
            t2=tuple(Bs[i]['d'][(t[i],a)] for i in range(len(Bs)))
            if t2 not in seen: seen.add(t2); Q.append(t2)
    return True
def build(Bs, sig):
    d={}; col={}
    col['q0']={'rho0'}; col['zd']={'acc'}; col['racc']={'acc'}; col['beta']={'gam'}
    col['z0']={('rho',i,B['init']) for i,B in enumerate(Bs)}
    col['zs']={('rho',i,p) for i,B in enumerate(Bs) for p in B['states']}
    d[('q0','#')]='z0'; d[('q0','nacc')]='racc'; d[('q0','nbeta')]='beta'
    for c in sig: d[('z0',c)]='zs'; d[('zs',c)]='zs'
    d[('z0','$')]='zd'; d[('zs','$')]='zd'
    for i,B in enumerate(Bs):
        for p in B['states']:
            r=('r',i,p); col[r]={('rho',i,p)}; d[('q0',('nu',i,p))]=r
            for c in sig: d[(r,c)]=('r',i,B['d'][(p,c)])
            if p in B['fin']: d[(r,'$')]='racc'
            else:
                b=('b',i,p); col[b]={('rho',i,p),'gam'}; d[('q0',('sg',i,p))]=b
                d[(b,'t')]=r; d[(b,'$')]='beta'
    letters=sorted({a for (_,a) in d}, key=str)
    k=3+sum(B['n'] for B in Bs)
    return ('q0', d, col, letters), k
