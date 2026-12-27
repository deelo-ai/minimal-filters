# Check: for a DFA-presented family F of {0,1,*}^m patterns, the inconsistency graph
# E(p,q)=F(p)&F(q)&[exists i {p_i,q_i}={0,1}] has a small ordered decision diagram
# under the interleaved order p1 q1 p2 q2 ... (symbol-level MDD; binary OBDD = x2 bits).
import itertools, random, sys
def run(nq, m, seed):
    rnd=random.Random(seed); S='01*'
    d={(s,a):rnd.randrange(nq) for s in range(nq) for a in S}
    acc=set(rnd.sample(range(nq), max(1,nq//2)))
    def inF(p):
        s=0
        for a in p: s=d[(s,a)]
        return s in acc
    pats=[''.join(t) for t in itertools.product(S,repeat=m)]
    Fset=set(p for p in pats if inF(p))
    E=lambda p,q: (p in Fset) and (q in Fset) and any({a,b}=={'0','1'} for a,b in zip(p,q))
    widths=[]
    for i in range(m+1):
        res=set()
        for pp in itertools.product(S,repeat=i):
            for qq in itertools.product(S,repeat=i):
                key=tuple(E(''.join(pp)+''.join(ps),''.join(qq)+''.join(qs))
                          for ps in itertools.product(S,repeat=m-i) for qs in itertools.product(S,repeat=m-i))
                res.add(key)
        widths.append(len(res))
    return len(Fset), widths, 2*nq*nq
for nq,m,seed in [(3,4,1),(4,4,2),(5,4,3),(4,5,4)]:
    print(nq,m,seed, run(nq,m,seed))
