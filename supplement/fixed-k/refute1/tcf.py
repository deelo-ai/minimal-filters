# Lemma 6a greedy numerically
import itertools,math
def greedy(N,r):
    t=math.ceil(math.log2(N)); w=r*(t-1)+1; l=math.ceil(2*math.e*r*r*t); kept=[]
    for B in itertools.combinations(range(l),w):
        B=frozenset(B)
        if all(len(B&A)<t for A in kept):
            kept.append(B)
            if len(kept)>=N: break
    return kept,l,w,t
for r in (1,2,3):
    for N in (2,3,4,5,8,9,16):
        kept,l,w,t=greedy(N,r)
        ok=len(kept)>=N
        # cover-free check (r others) brute for small
        cf=True
        for x in kept:
            oth=[A for A in kept if A!=x]
            for k in range(1,r+1):
                for c in itertools.combinations(oth,k):
                    if x<=frozenset().union(*c): cf=False
        print(r,N,'l',l,'w',w,'t',t,'kept',len(kept),ok,'cf',cf)
