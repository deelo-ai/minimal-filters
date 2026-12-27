# Verify Theorem C's cover: blocks B_A = {upper segments of A}, A ∋ 0, is closed under EVERY
# monotone (non-decreasing) partial function on {0..n-1}; each block has the common element max(A).
import itertools, sys
def upper_segments(A):
    els=sorted(A); return [frozenset(els[i:]) for i in range(len(els))]
def check(n):
    V=range(n)
    blocks={}
    for r in range(0,n):
        for rest in itertools.combinations(range(1,n),r):
            A=frozenset((0,)+rest); blocks[A]=frozenset(upper_segments(A))
    # coverage
    for r in range(1,n+1):
        for S in itertools.combinations(V,r):
            assert any(frozenset(S) in B for B in blocks.values())
    # common element
    for A,B in blocks.items(): assert all(max(A) in U for U in B)
    nmaps=0
    for r in range(0,n+1):
        for dom in itertools.combinations(V,r):
            for vals in itertools.combinations_with_replacement(V,r):  # nondecreasing value lists
                f=dict(zip(dom,vals)); nmaps+=1
                for A,B in blocks.items():
                    img=frozenset(frozenset(f[x] for x in U if x in f) for U in B)-{frozenset()}
                    if not img: continue
                    assert any(img<=B2 for B2 in blocks.values()), (n,f,A)
    return len(blocks), nmaps
for n in range(1,int(sys.argv[1])+1):
    b,m=check(n); print('n=%d: %d blocks = 2^(n-1), closed under all %d monotone partial functions: OK'%(n,b,m))
