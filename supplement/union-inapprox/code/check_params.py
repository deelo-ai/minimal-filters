# Exact-integer check of the Theorem N parameter arithmetic (section 5.6):
# with l=L=p (worst case), c=2, r<=2^p, k=p^D, D>=2:  A=Yb <= 2^(k+2p)  and  B/A >= 2^k with B=8^k.
# Also shows the D=1 slip: for k=p the chain B/A >= 2^(2k-2p) >= 2^k fails.
import math, sys
def Yb(l,L,k,r,c):
    lam=(k-1).bit_length()
    s=sum(c**(i//l)*2**(i%l) for i in range(k*l+1))
    return s+c**(k-1)+c**k*(2**(lam+L)-1)+r
bad=0; rows=0
for D in (2,3,4):
    for p in range(4, {2:40,3:14,4:8}[D]):
        k=p**D; A=Yb(p,p,k,2**p,2); B=8**k; rows+=1
        crude = A<=2**(k+2*p)          # crude bound used in the old text ("for large p")
        refined = A<=2**(k+p)*(3*k*p+3)+2**p   # bound used in the revised text, valid for all p>=1
        gap = B>=2**k*A                # what the theorem needs
        if not (refined and gap): bad+=1; print("FAIL",D,p,k)
        if not crude: print("  note: crude 2^(k+2p) bound not yet valid at D=%d p=%d (small p); refined bound and gap hold"%(D,p))
print("D>=2 rows",rows,"fail",bad)
for p in (8,16,32):
    k=p; A=Yb(p,p,k,2**p,2); B=8**k
    print("D=1 p=k=%d: log2(B/A)=%.1f, k=%d, 2k-2p=%d, crude bound 2^(k+2p) holds: %s"%(p, math.log2(B)-math.log2(A), k, 2*k-2*p, A<=2**(k+2*p)))
# exponent: (D+3)(1-eps) < D-1+eps  iff eps(D+4)>4 ; choose D=max(2, floor(4/eps)-3)
for eps in (0.05,0.1,0.3,0.5,0.81,0.9,0.99):
    D=max(2,math.floor(4/eps)-3)
    assert eps*(D+4)>4 and (D+3)*(1-eps) < D-1+eps, eps
    print("eps",eps,"D",D)
print("OK")
