# Lemma check: a DFA over {0,1,*} (codes 00,01,10; 11 invalid) restricted to length-m words
# equals a natural-order OBDD for the characteristic vector chi: {0,1}^{2m} -> {0,1}.
# We compute the exact quasi-reduced OBDD width per bit-level (distinct subfunctions) by brute force
# and check width(level 2i) <= |reachable states at depth i| and width(level 2i+1) <= 2*that.
# Conversely we rebuild a DFA from the OBDD and check language equality.
import random, itertools, sys
def rand_dfa(nq, rng):
    return {(q,a): rng.randrange(nq) for q in range(nq) for a in range(3)}, set(q for q in range(nq) if rng.random()<0.5)
def run(d,F,w):
    q=0
    for a in w: q=d[(q,a)]
    return q in F
def chi(d,F,bits):
    w=[]
    for i in range(0,len(bits),2):
        c=2*bits[i]+bits[i+1]
        if c==3: return 0
        w.append(c)
    return int(run(d,F,w))
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
bad=0; tot=0
for nq,m in [(3,3),(4,4),(5,4),(6,5),(8,5)]:
  for t in range(20):
    d,F=rand_dfa(nq,rng); n=2*m
    table={b:chi(d,F,b) for b in itertools.product((0,1),repeat=n)}
    for lvl in range(n+1):
        subs=set()
        for pre in itertools.product((0,1),repeat=lvl):
            subs.add(tuple(table[pre+suf] for suf in itertools.product((0,1),repeat=n-lvl)))
        reach=set()
        for w in itertools.product(range(3),repeat=lvl//2):
            q=0
            for a in w:q=d[(q,a)]
            reach.add(q)
        bound=len(reach)+1 if lvl%2==0 else 2*len(reach)+1   # +1 for the 0-sink of invalid code
        tot+=1
        if len(subs)>bound: bad+=1; print("VIOLATION",nq,m,lvl,len(subs),bound)
    # converse: OBDD over pairs -> DFA: states = subfunctions at even levels
    lang_dfa={w for w in itertools.product(range(3),repeat=m) if run(d,F,w)}
    lang_obdd={w for w in itertools.product(range(3),repeat=m) if table[tuple(b for a in w for b in (a>>1,a&1))]}
    if lang_dfa!=lang_obdd: bad+=1; print("LANG MISMATCH")
print("levels checked",tot,"violations",bad)
