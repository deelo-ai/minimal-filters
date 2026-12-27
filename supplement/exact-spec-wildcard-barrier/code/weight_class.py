"""Round-3 revision checks (from scratch, CSP level; W1 already ties mu to h).
(a) exhaustive: every subcube of {0,1}^N of dim>=d meets every Hamming-weight class mod d+1 (N<=7).
(b) random block-clause CSPs (clauses = span subcube + letter per address in {T0,T1,BOT}):
    - mu(Phi) <= mu(Phi_{<d}) + minclass_d/A   for all d (Prop R)
    - the poly-time test: no 'bad' address (BOT unit / contradictory units)  =>  mu <= 1/2  (Prop R2)
    - bad address => mu > 0.
mu by brute force over sigma and transversals.  Usage: python3 weight_class.py SEED COUNT N"""
import itertools, random, sys

def subcubes(N):
    for s in itertools.product('01*', repeat=N):
        yield s

def members(s):
    free=[i for i,c in enumerate(s) if c=='*']
    base=[0 if c!='1' else 1 for c in s]
    for bits in itertools.product((0,1), repeat=len(free)):
        x=base[:]
        for i,b in zip(free,bits): x[i]=b
        yield sum(v<<i for i,v in enumerate(x))

def part_a(Nmax=7):
    bad=0; tot=0
    for N in range(1,Nmax+1):
        for s in subcubes(N):
            dim=s.count('*'); ws={bin(a).count('1') for a in members(s)}
            for d in range(0,dim+1):
                tot+=1
                if {w%(d+1) for w in ws}!=set(range(d+1)): bad+=1
    print('part a: subcube/d pairs checked',tot,'failures',bad)

def mu(N, clauses):
    A=2**N; best=A
    for sig in range(2**A):
        viol=[]
        for span,ent in clauses:
            sat=any(l!='B' and ((sig>>a)&1)==int(l[1]) for a,l in ent.items())
            if not sat: viol.append(set(span))
        if not viol: return 0
        # min transversal
        for k in range(1,best):
            if any(all(set(W)&v for v in viol) for W in itertools.combinations(range(A),k)):
                best=k; break
    return best

def rand_inst(N, rng):
    A=2**N; cls=[]
    for _ in range(rng.randint(2,7)):
        s=''.join(rng.choice('01**') for _ in range(N))
        span=list(members(s))
        # random act-classes: letter is a function of a random coloring of span (block sharing)
        col={a:rng.randrange(3) for a in span}; let={c:rng.choice(['T0','T1','T0','T1','B']) for c in range(3)}
        ent={a:let[col[a]] for a in span}
        if all(l=='B' for l in ent.values()) and len(span)>1 and rng.random()<0.7:
            ent[span[0]]='T0'
        cls.append((span,ent))
    return cls

def part_b(seed,count,N):
    rng=random.Random(seed); A=2**N; nviol=0; maxmu_nobad=0; nbad=0; badzero=0
    for t in range(count):
        cls=rand_inst(N,rng); m=mu(N,cls)
        for d in range(0,N+2):
            low=[c for c in cls if len(c[0])<2**d]   # span dim < d
            mc=min(sum(1 for a in range(A) if bin(a).count('1')%(d+1)==r) for r in range(d+1))
            if m>mu(N,low)+mc: nviol+=1; print('VIOL R',t,d)
        units={}
        bad=False
        for span,ent in cls:
            if len(span)==1:
                (a,l),=ent.items()
                if l=='B': bad=True
                units.setdefault(a,set()).add(l)
        bad=bad or any(len(v)>1 for v in units.values())
        if bad:
            nbad+=1
            if m==0: badzero+=1; print('VIOL bad but mu=0',t)
        else:
            maxmu_nobad=max(maxmu_nobad,m/A)
            if m/A>0.5: nviol+=1; print('VIOL R2',t,m)
    print(f'part b seed={seed} N={N}: instances {count}, with bad address {nbad}, '
          f'violations {nviol+badzero}, max mu without bad address {maxmu_nobad}')

if __name__=='__main__':
    seed,count,N=map(int,sys.argv[1:4])
    if seed==0: part_a()
    else: part_b(seed,count,N)
