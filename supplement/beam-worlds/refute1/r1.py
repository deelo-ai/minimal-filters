# Independent re-implementation of W(F) from robot.md (B1)-(B5) and exact min via SAT.
import random, itertools, sys
from pysat.solvers import Glucose4
from pysat.card import CardEnc

def info_states(V0, trans, letters, colour, allC, absorb):
    # trans: dict (v,letter)->set ; absorb: set of vertices whose presence => TOP
    start = frozenset(V0)
    TOP='TOP'
    def norm(S):
        if any(v in absorb for v in S): return TOP
        return S
    start=norm(start)
    idx={start:0}; order=[start]; edges={}
    i=0
    while i<len(order):
        S=order[i]; i+=1
        if S==TOP: continue
        for a in letters:
            T=set()
            for v in S: T|=trans.get((v,a),set())
            if not T: continue
            T=norm(frozenset(T))
            if T not in idx: idx[T]=len(order); order.append(T)
            edges[(idx[S],a)]=idx[T]
            if len(order)>20000: raise RuntimeError('big')
    outs=[]
    for S in order:
        if S==TOP: outs.append(set(allC))
        else:
            c=set()
            for v in S: c|=colour[v]
            outs.append(c)
    return order, edges, outs

def sim_exists(nS, edges, outs, letters, C, k):
    # product encoding: x[q][S] reachable pair; t[q][a][q'] complete DFA; col[q][c]
    vid=[0]
    def nv():
        vid[0]+=1; return vid[0]
    x={(q,S):nv() for q in range(k) for S in range(nS)}
    t={(q,a,r):nv() for q in range(k) for a in letters for r in range(k)}
    col={(q,c):nv() for q in range(k) for c in C}
    cl=[]
    cl.append([x[(0,0)]])
    for q in range(k):
        for a in letters:
            lits=[t[(q,a,r)] for r in range(k)]
            cl.append(lits)
            for r1,r2 in itertools.combinations(range(k),2): cl.append([-t[(q,a,r1)],-t[(q,a,r2)]])
        cl.append([col[(q,c)] for c in C])
    for (S,a),T in edges.items():
        for q in range(k):
            for r in range(k):
                cl.append([-x[(q,S)],-t[(q,a,r)],x[(r,T)]])
    for S in range(nS):
        for q in range(k):
            for c in C:
                if c not in outs[S]: cl.append([-x[(q,S)],-col[(q,c)]])
    s=Glucose4(bootstrap_with=cl); r=s.solve(); s.delete(); return r

def minsim(V0,trans,letters,colour,C,absorb=set(),kmax=8):
    order,edges,outs=info_states(V0,trans,letters,colour,C,absorb)
    for k in range(1,kmax+1):
        if sim_exists(len(order),edges,outs,letters,C,k): return k,len(order)
    return None,len(order)

def build_world(V,iota,Y,E,colour,C,model):
    # E: list of (u,y,v). geometry drawing
    m=2 if model=='dir' else 4
    rho={'V':0,'H':(1 if m==2 else 2)}
    # ports: each vertex is box; assign ports sequentially per vertex
    xs=0; port={}
    for u in V:
        for ei,(a,y,b) in enumerate(E):
            if a==u: port[(ei,'t')]=xs; xs+=1
            if b==u: port[(ei,'h')]=xs; xs+=1
        xs+=1
    hts=list(range(1,len(E)+1)); random.shuffle(hts)
    H={ei:hts[ei] for ei in range(len(E))}
    # crossings: vertical of e at port p from 0..H[e] vs horizontal of f at H[f] spanning ports
    cross={ei:[] for ei in range(len(E))}  # list of (param, xid, role)
    xid=0
    for e in range(len(E)):
        for end in ('t','h'):
            px=port[(e,end)]
            for f in range(len(E)):
                if f==e: continue
                lo,hi=sorted((port[(f,'t')],port[(f,'h')]))
                if lo<px<hi and H[f]<H[e]:
                    # param along e: tail vertical up: H[f]; head vertical down: after horizontal
                    tx,hx=port[(e,'t')],port[(e,'h')]
                    L=abs(hx-tx)
                    pe = H[f] if end=='t' else H[e]+L+(H[e]-H[f])
                    ft,fh=port[(f,'t')],port[(f,'h')]
                    pf = H[f]+abs(px-ft)
                    cross[e].append((pe,xid,'V')); cross[f].append((pf,xid,'H')); xid+=1
    times={}
    T=1
    for e in range(len(E)):
        cross[e].sort()
        t=1
        for (_,x,role) in cross[e]:
            t=t+1
            while t%m!=rho[role]%m or t<2: t+=1
            times[(e,x)]=t; T=max(T,t)
    T=T+1
    Lt=lambda t: 's%d'%(t%m)
    clock=['s%d'%i for i in range(m)]
    Lam=list(Y)+clock
    def P(e,t):
        a,y,b=E[e]
        if t==0: return ('room',a)
        if t==T+1: return ('room',b)
        for (_,x,_r) in cross[e]:
            if times[(e,x)]==t: return ('J',x)
        return ('p',e,t)
    beams=[]  # (a,label,b)
    for e,(a,y,b) in enumerate(E):
        for t in range(1,T+2):
            lab=y if t==1 else Lt(t)
            beams.append((P(e,t-1),lab,P(e,t)))
    if model=='dir': signed=[l for l in Lam]+[l+'~' for l in Lam]
    else: signed=list(Lam)
    for u in V:
        for y in Y:
            beams.append((('room',u),y,('q',u,y,1)))
            for t in range(2,T+1): beams.append((('q',u,y,t-1),Lt(t),('q',u,y,t)))
            K=('K',u,y)
            for t in range(1,T+1):
                q=('q',u,y,t)
                for w in signed:
                    if w==Lt(t+1): continue
                    if w.endswith('~'): beams.append((K,w[:-1],q))
                    else: beams.append((q,w,K))
        Ku=('Ku',u)
        if model=='dir':
            for l in Lam: beams.append((Ku,l,('room',u)))
        else:
            for l in clock: beams.append((('room',u),l,Ku))
    regs=set()
    for a,l,b in beams: regs.add(a); regs.add(b)
    for u in V: regs.add(('room',u))
    closets=[r for r in regs if r[0] in ('K','Ku')]
    for K in closets:
        for l in Lam: beams.append((K,l,K))
    trans={}
    for a,l,b in beams:
        trans.setdefault((a,l),set()).add(b)
        bl = l+'~' if model=='dir' else l
        trans.setdefault((b,bl),set()).add(a)
    col={r:(colour[r[1]] if r[0]=='room' else set(C)) for r in regs}
    return [('room',iota)], trans, signed, col, set(closets), len(xid and range(xid) or []), T

def randF(n,Y,C,p):
    V=list(range(n)); E=[]
    for u in V:
        for y in Y:
            for v in V:
                if random.random()<p: E.append((u,y,v))
    colour={v:set(random.sample(C,random.choice([1,1,2]))) for v in V}
    return V,E,colour

if __name__=='__main__':
    seed=int(sys.argv[1]); N=int(sys.argv[2]); n=int(sys.argv[3]) if len(sys.argv)>3 else 3
    random.seed(seed)
    Y=['a','b']; C=['0','1','2']
    bad=0; done=0
    for it in range(N):
        V,E,colour=randF(n,Y,C,0.35)
        trans={}
        for (u,y,v) in E: trans.setdefault((u,y),set()).add(v)
        # one initial vertex 0 (multi-initial handled by merge lemma)
        mF,_=minsim([0],trans,Y,colour,C)
        for model in ('dir','undir'):
            try:
                W=build_world(V,0,Y,E,colour,C,model)
                mW,ns=minsim(W[0],W[1],W[2],W[3],C,W[4])
            except RuntimeError: continue
            done+=1
            ok = mW==mF
            if not ok: bad+=1
            print(it,model,'|E|=%d crossings=%d T=%d'%(len(E),W[5],W[6]),'minF',mF,'minW',mW,'infostates',ns,'OK' if ok else 'MISMATCH',flush=True)
    print('checks',done,'mismatches',bad)
