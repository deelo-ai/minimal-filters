"""Independent test of Lemma 2.1 (machine -> tiling) on RANDOM normal-form NTMs.
Written from the lemma statement only. Usage: python3 ntm_tiling_rand.py SEED NUM [Wmode]
Wmode: 'pow2' (W = least power of 2 >= 2tau+N+2, as in the lemma) or 'exact' (W = 2tau+N+2)
or 'small' (W = tau+N+1, below the lemma's bound, to see whether the bound matters)."""
import sys, random, itertools
from pysat.solvers import Cadical153

LM='>' ; BL='_'
def rand_machine(rng):
    nq = rng.randint(1,3)
    Q = ['qs','q0'] + ['p%d'%i for i in range(nq-1)] + ['qa','qr']
    G = ['0','1',LM,BL]
    work = [q for q in Q if q not in ('qs','qa','qr')]
    delta = {}
    for q in Q:
        for s in G:
            delta[(q,s)] = []
    delta[('qs',LM)] = [('q0',LM,'R')]
    for q in G: delta[('qa',q)] = [('qa',q,'S')]
    for q in work:
        for s in G:
            k = rng.choice([1,1,1,2,2,3])
            opts=set()
            for _ in range(k):
                q2 = rng.choice(work+['qa','qr','qa','qr'])
                if s==LM:
                    opts.add((q2,LM,'R'))
                else:
                    opts.add((q2,rng.choice(['0','1',BL]),rng.choice('LRS')))
            delta[(q,s)] = sorted(opts)
    return Q,G,delta

def run_all(Q,delta,x,cap):
    """return (accepts, tau) where tau = max steps to enter {qa,qr} over all paths, None if > cap."""
    tape0 = (LM,)+tuple(x)
    start = ('qs',0,tape0)
    frontier={start}; acc=False; t=0
    while True:
        live = {c for c in frontier if c[0] not in ('qa','qr')}
        if any(c[0]=='qa' for c in frontier): acc=True
        if not live: return acc,t
        if t>=cap: return None,None
        nf=set()
        for (q,hd,tp) in live:
            s = tp[hd] if hd<len(tp) else BL
            moves = delta[(q,s)]
            if not moves:
                nf.add(('qr',hd,tp)); continue   # stuck = reject (treat as entering qr? no: stuck state)
            for (q2,w,d) in moves:
                tl=list(tp)+[BL]*(hd+1-len(tp)); tl[hd]=w
                h2 = hd + (1 if d=='R' else -1 if d=='L' else 0)
                assert h2>=0
                nf.add((q2,h2,tuple(tl)))
        frontier=nf; t+=1

def valid_machine(Q,delta):
    # normal form: only qr has empty delta (stuck states other than qr would break "enters {qa,qr}")
    for (q,s),m in delta.items():
        if q not in ('qr','qs') and not m: return False
    return True

def tileable_attr(Q,G,delta,x,W):
    """attribute-wise SAT encoding of exactly the tile rules of Lemma 2.1"""
    N=len(x)
    trans=sorted(set(a for m in delta.values() for a in m))
    labels=['-']+list(range(N+1))+['B']
    marks=['-']+[(d,q) for d in 'LR' for q in Q]
    cnt=[0]
    def nv():
        cnt[0]+=1; return cnt[0]
    S=Cadical153()
    def onehot(lits):
        S.add_clause(lits)
        for i in range(len(lits)):
            for j in range(i+1,len(lits)): S.add_clause([-lits[i],-lits[j]])
    V={}
    for r in range(W):
        for c in range(W):
            d={'s':{g:nv() for g in G},'h':{q:nv() for q in Q+['-']},'a':{a:nv() for a in trans+['-']},
               'm':{m:nv() for m in marks},'l':{l:nv() for l in labels}}
            for k in d: onehot(list(d[k].values()))
            # alpha in delta(h,sigma), alpha='-' iff h='-'
            S.add_clause([-d['h']['-'],d['a']['-']]); S.add_clause([d['h']['-'],-d['a']['-']])
            for q in Q:
                for g in G:
                    S.add_clause([-d['h'][q],-d['s'][g]]+[d['a'][a] for a in delta[(q,g)]])
            for l in labels:
                if l==0: S.add_clause([-d['l'][l],d['s'][LM]]); S.add_clause([-d['l'][l],d['h']['qs']])
                elif l=='B': S.add_clause([-d['l'][l],d['s'][BL]]); S.add_clause([-d['l'][l],d['h']['-']])
                elif l=='-': S.add_clause([-d['l'][l],-d['h']['qs']])
                else: S.add_clause([-d['l'][l],d['s'][x[l-1]]]); S.add_clause([-d['l'][l],d['h']['-']])
            for m in marks:
                if m!='-' and m[0]=='L': S.add_clause([-d['s'][LM],-d['m'][m]])
            V[(c,r)]=d
    def succ(l):
        if l=='-': return '-'
        if l=='B': return 'B'
        return l+1 if l<N else 'B'
    for r in range(W):
        for c in range(W):
            d=V[(c,r)]
            if c+1<W:
                e=V[(c+1,r)]
                # H1: mu_r=(L,q) iff alpha_l moves R into q
                for a in trans:
                    if a[2]=='R': S.add_clause([-d['a'][a],e['m'][('L',a[0])]])
                for q in Q:
                    S.add_clause([-e['m'][('L',q)]]+[d['a'][a] for a in trans if a[2]=='R' and a[0]==q])
                # H2: mu_l=(R,q) iff alpha_r moves L into q
                for a in trans:
                    if a[2]=='L': S.add_clause([-e['a'][a],d['m'][('R',a[0])]])
                for q in Q:
                    S.add_clause([-d['m'][('R',q)]]+[e['a'][a] for a in trans if a[2]=='L' and a[0]==q])
                for l in labels: S.add_clause([-d['l'][l],e['l'][succ(l)]])
            if r+1<W:
                u=V[(c,r+1)]
                S.add_clause([u['l']['-']])
                for g in G: S.add_clause([-d['h']['-'],-d['s'][g],u['s'][g]])
                for a in trans: S.add_clause([-d['a'][a],u['s'][a[1]]])
                for a in trans:
                    if a[2]=='S': S.add_clause([-d['a'][a],u['h'][a[0]]])
                notS=[d['a'][a] for a in trans if a[2]=='S']
                for m in marks:
                    tgt='-' if m=='-' else m[1]
                    S.add_clause([-d['m'][m],u['h'][tgt]]+notS)
    t0=V[(0,0)]
    for lit in [t0['s'][LM],t0['h']['qs'],t0['a'][('q0',LM,'R')],t0['m']['-'],t0['l'][0]]: S.add_clause([lit])
    res=S.solve(); S.delete(); return res

if __name__=='__main__':
    seed=int(sys.argv[1]); num=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'pow2'
    rng=random.Random(seed); done=0; dis=0; stats={'acc':0,'rej':0}
    while done<num:
        Q,G,delta=rand_machine(rng)
        if not valid_machine(Q,delta): continue
        N=rng.randint(0,2); x=''.join(rng.choice('01') for _ in range(N))
        acc,tau=run_all(Q,delta,x,5)
        if acc is None or tau<2: continue
        if mode=='pow2':
            W=1
            while W<2*tau+N+2: W*=2
        elif mode=='exact': W=2*tau+N+2
        else: W=tau+N+1
        if W>32: continue
        til=tileable_attr(Q,G,delta,x,W)
        done+=1; stats['acc' if acc else 'rej']+=1
        flag = '' if til==acc else '  <-- DISAGREE'
        if til!=acc: dis+=1
        print(f'machine#{done} N={N} x={x!r} tau={tau} W={W} accepts={acc} tiling={til}{flag}',flush=True)
    print('stats',stats,'disagreements',dis)
