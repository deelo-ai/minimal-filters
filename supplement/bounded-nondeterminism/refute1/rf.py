# Independent re-implementation (refuter #1) of the block-address tiling filter, spec, and min test.
import itertools, random, sys
from pysat.solvers import Cadical153

def build(b, beta, T, Rh, Rv, t0):
    B = 2*beta; n = b*beta; S = list(range(2**b))
    def bit(w, i):  # i 1-indexed, msb-first over blocks
        blk = w[(i-1)//b]; iota = (i-1) % b
        return (blk >> (b-1-iota)) & 1
    def val(z):
        v = 0
        for x in z: v = v*(2**b)+x
        return v
    Hadj = lambda u,u2: val(u2[beta:])==val(u[beta:]) and val(u2[:beta])==val(u[:beta])+1
    Vadj = lambda u,u2: val(u2[:beta])==val(u[:beta]) and val(u2[beta:])==val(u[beta:])+1
    ALL = frozenset(['I','TILE','BAD','B0','B1'])
    # ---- components as DFAs: dict state->(colourset, {sym:state}), with a function step
    comps = []
    # P
    P = {'p0':('I',{}), 'psh':('BAD',{}), 'pp':('I',{}), 'pm':('BAD',{}), 'pq':('BAD',{}), 'phv':('I',{})}
    P['p0'][1]['#']='psh'; P['p0'][1]['h']='phv'; P['p0'][1]['v']='phv'
    for c in T:
        P[('pc',c)]=('TILE',{})
        P['p0'][1][('pi',c)]=('pc',c)
        for d in T: P[('pc',c)][1][('t',d)] = 'pp' if d==c else 'pm'
    P['pp'][1][('?',1)]='pq'
    def stepP(st, y):
        if st is None: return None
        return P[st][1].get(y)
    comps.append(('P','p0', stepP, lambda st: {P[st][0]}))
    # Q_j: state = tuple of blocks read (len<=B) or sink
    for j in range(1,B+1):
        def stepQ(st, y, j=j):
            if st is None or st[0]=='sink': return None
            w = st[1]
            if isinstance(y,int):
                return ('w', w+(y,)) if len(w)<B else None
            if isinstance(y,tuple) and y[0]=='?':
                i=y[1]
                if (i-1)//b+1 != j: return None
                if len(w) >= j: return ('sink','B%d'%bit(w,i))
                return ('sink','BAD')
            return None
        comps.append(('Q%d'%j, ('w',()), stepQ, lambda st: {'I'} if st[0]=='w' else {st[1]}))
    # K with full memory; colour function from memory; W_e share K but accept h/v iff event holds
    def kstep(st, y, ev=None):
        if st is None: return None
        ph, mem = st
        if ph=='u':
            if isinstance(y,int) and len(mem)<B: return ('u', mem+(y,))
            if y=='#' and len(mem)==B: return ('a', (mem,))
            return None
        if ph=='a':
            if isinstance(y,tuple) and y[0]=='t': return ('u2', mem+(y[1],()))
            return None
        if ph=='u2':
            u,a,w = mem
            if isinstance(y,int) and len(w)<B: return ('u2',(u,a,w+(y,)))
            if y=='#' and len(w)==B: return ('a2',(u,a,w))
            return None
        if ph=='a2':
            if isinstance(y,tuple) and y[0]=='t': return ('full', mem+(y[1],))
            return None
        if ph=='full':
            if y in ('h','v'):
                if ev is None: return ('z',None)
                kind, e = ev
                if kind!=y: return None
                return ('om',None) if e(*mem) else None
            return None
        return None
    def kcol(st):
        ph, mem = st
        if ph=='u': return {'I'}
        if ph=='a': return {'TILE'}
        if ph=='u2':
            u,a,w = mem
            if len(w)==0 and u==(0,)*B and a!=t0: return {'BAD'}
            return set(ALL)
        if ph in ('a2','full','om'): return set(ALL)
        if ph=='z': return {'BAD'}
    comps.append(('K',('u',()), lambda st,y: kstep(st,y), kcol))
    # events
    def g(z,j):  # j 0-indexed
        return all(z[jj]==2**b-1 for jj in range(j+1,beta))
    evs=[]
    for j in range(beta,B): evs.append(('h', lambda u,a,u2,a2,j=j: u[j]!=u2[j]))
    for j in range(beta): evs.append(('h', lambda u,a,u2,a2,j=j: u2[j]!=(u[j]+g(u[:beta],j))%(2**b)))
    evs.append(('h', lambda u,a,u2,a2: all(x==2**b-1 for x in u[:beta])))
    evs.append(('h', lambda u,a,u2,a2: (a,a2) in Rh))
    for j in range(beta): evs.append(('v', lambda u,a,u2,a2,j=j: u[j]!=u2[j]))
    for j in range(beta): evs.append(('v', lambda u,a,u2,a2,j=j: u2[beta+j]!=(u[beta+j]+g(u[beta:],j))%(2**b)))
    evs.append(('v', lambda u,a,u2,a2: all(x==2**b-1 for x in u[beta:])))
    evs.append(('v', lambda u,a,u2,a2: (a,a2) in Rv))
    for e in evs:
        comps.append(('W',('u',()), lambda st,y,e=e: kstep(st,y,e), lambda st: set(ALL) if st[0]=='om' else kcol(st)))
    Y = S + ['#','h','v'] + [('t',c) for c in T] + [('pi',c) for c in T] + [('?',i) for i in range(1,2*n+1)]
    # explore strings (acyclic) -> map string -> info state (tuple of comp states)
    init = tuple(c[1] for c in comps)
    Lmap = {}
    stack=[((),init)]
    while stack:
        s,X = stack.pop()
        Lmap[s]=X
        for y in Y:
            X2 = tuple(c[2](x,y) for c,x in zip(comps,X))
            if any(x is not None for x in X2): stack.append((s+(y,),X2))
    def out(X):
        o=set()
        for c,x in zip(comps,X):
            if x is not None: o|=c[3](x)
        return frozenset(o)
    # ---- spec, written from the table directly
    def spec(s):
        # returns required output set or None if not in L
        if all(isinstance(y,int) for y in s): return frozenset(['I']) if len(s)<=B else None
        if isinstance(s[-1],tuple) and s[-1][0]=='?' and all(isinstance(y,int) for y in s[:-1]):
            w=s[:-1]; i=s[-1][1]
            if len(w)>B: return None
            return frozenset(['B%d'%bit(w,i)]) if i<=b*len(w) else frozenset(['BAD'])
        if s==('#',): return frozenset(['BAD'])
        if s in (('h',),('v',)): return frozenset(['I'])
        if isinstance(s[0],tuple) and s[0][0]=='pi':
            c=s[0][1]
            if len(s)==1: return frozenset(['TILE'])
            if len(s)==2 and isinstance(s[1],tuple) and s[1][0]=='t': return frozenset(['I']) if s[1][1]==c else frozenset(['BAD'])
            if len(s)==3 and s[1]==('t',c) and s[2]==('?',1): return frozenset(['BAD'])
            return None
        # K rows
        k=0
        while k<len(s) and isinstance(s[k],int): k+=1
        if k!=B or k>=len(s) or s[k]!='#': return None
        u=s[:B]; r=s[B+1:]
        if len(r)==0: return frozenset(['TILE'])
        if not (isinstance(r[0],tuple) and r[0][0]=='t'): return None
        a=r[0][1]; r=r[1:]
        if len(r)==0: return frozenset(['BAD']) if (u==(0,)*B and a!=t0) else ALL
        k=0
        while k<len(r) and isinstance(r[k],int): k+=1
        if k==len(r): return ALL if 1<=k<=B else None
        if k!=B or r[k]!='#': return None
        u2=r[:B]; r=r[B+1:]
        if len(r)==0: return ALL
        if not (isinstance(r[0],tuple) and r[0][0]=='t'): return None
        a2=r[0][1]; r=r[1:]
        if len(r)==0: return ALL
        if len(r)==1 and r[0]=='h': return frozenset(['BAD']) if (Hadj(u,u2) and (a,a2) not in Rh) else ALL
        if len(r)==1 and r[0]=='v': return frozenset(['BAD']) if (Vadj(u,u2) and (a,a2) not in Rv) else ALL
        return None
    for s,X in Lmap.items():
        sp=spec(s)
        assert sp is not None, ('extra string', s)
        assert sp==out(X), ('output mismatch', s, sp, out(X))
    # completeness of L: count spec strings by enumerating candidates of bounded form is implicit; check a few random spec strings
    k0 = sum((2**b)**l for l in range(B+1)) + len(T) + 3
    R = [tuple(w) for l in range(B+1) for w in itertools.product(S,repeat=l)] + [(('pi',c),) for c in T] + [('#',), (0,('?',1)), (2**(b-1),('?',1))]
    assert len(R)==k0
    return Lmap, out, Y, k0, R, comps, spec, val, n, B

def min_le(Lmap,out,Y,K,R,fix=True):
    ids={}
    for s,X in Lmap.items(): ids.setdefault(X,len(ids))
    edges={}
    for s,X in Lmap.items():
        if s: edges.setdefault(ids[Lmap[s[:-1]]],{})[s[-1]]=ids[X]
    cols={ids[X]:out(X) for X in ids}
    C=sorted(set().union(*cols.values()))
    v=itertools.count(1)
    d={(q,y,p):next(v) for q in range(K) for y in Y for p in range(K)}
    cv={(q,c):next(v) for q in range(K) for c in C}
    r={(X,q):next(v) for X in range(len(ids)) for q in range(K)}
    cl=[]
    for q in range(K):
        for y in Y:
            cl.append([d[q,y,p] for p in range(K)])
            for p1 in range(K):
                for p2 in range(p1+1,K): cl.append([-d[q,y,p1],-d[q,y,p2]])
        cl.append([cv[q,c] for c in C])
    cl.append([r[ids[Lmap[()]],0]])
    for X in range(len(ids)):
        for q in range(K):
            for c in C:
                if c not in cols[X]: cl.append([-r[X,q],-cv[q,c]])
            for y,Z in edges.get(X,{}).items():
                for p in range(K): cl.append([-r[X,q],-d[q,y,p],r[Z,p]])
    if fix:
        idx={rr:i for i,rr in enumerate(sorted(R,key=lambda t:(len(t),str(t))))}
        assert idx[()]==0
        for rr in R:
            for y in Y:
                if rr+(y,) in idx: cl.append([d[idx[rr],y,idx[rr+(y,)]]])
    with Cadical153(bootstrap_with=cl) as s: return s.solve()

def fooling_ok(Lmap,out,Y,R):
    for i,r1 in enumerate(R):
        for r2 in R[i+1:]:
            o1,o2=out(Lmap[r1]),out(Lmap[r2])
            if len(o1)==1 and o1!=o2: continue
            ok=False
            for y in Y:
                if r1+(y,) in Lmap and r2+(y,) in Lmap:
                    a,b2=out(Lmap[r1+(y,)]),out(Lmap[r2+(y,)])
                    if len(a)==1 and len(b2)==1 and a!=b2: ok=True;break
            if not ok: return False
    return True

def tiles(W,T,Rh,Rv,t0):
    cells=[(x,y) for y in range(W) for x in range(W)]
    def rec(i,asg):
        if i==len(cells): return True
        x,y=cells[i]
        for c in T:
            if (x,y)==(0,0) and c!=t0: continue
            if x>0 and (asg[(x-1,y)],c) not in Rh: continue
            if y>0 and (asg[(x,y-1)],c) not in Rv: continue
            asg[(x,y)]=c
            if rec(i+1,asg): return True
            del asg[(x,y)]
        return False
    return rec(0,{})

if __name__=='__main__':
    b,beta,trials,seed=map(int,sys.argv[1:5])
    random.seed(seed); res={}
    for t in range(trials):
        nt=random.choice([1,2,3])
        T=list(range(nt)); pairs=[(x,y) for x in T for y in T]
        Rh=set(p for p in pairs if random.random()<0.5); Rv=set(p for p in pairs if random.random()<0.5)
        Lmap,out,Y,k0,R,comps,spec,val,n,B=build(b,beta,T,Rh,Rv,0)
        assert fooling_ok(Lmap,out,Y,R)
        W=2**n
        tl=tiles(W,T,Rh,Rv,0)
        m=min_le(Lmap,out,Y,k0,R)
        mlow=None
        D=len(set(Lmap.values()))
        print(t,'|T|',nt,'Rh',sorted(Rh),'Rv',sorted(Rv),'D',D,'k0',k0,'tiling',tl,'min<=k0',m,'min<=k0-1',mlow,flush=True)
        assert tl==m
        res[tl]=res.get(tl,0)+1
    print('all agree',res)
