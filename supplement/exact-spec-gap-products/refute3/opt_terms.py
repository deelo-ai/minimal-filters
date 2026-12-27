# Theorem G gap expressed in terms of OPT rather than input size N.
# YES: sep <= a=(n^eps+3)^k ; NO: sep >= n^{(1-2eps)k}. log(NO)/log(YES) -> (1-2eps)/eps : NO = YES^{O(1)}.
import math
for eps in [0.2,0.1,0.05,0.01]:
    for n,k in [(10**6,10**3),(10**9,10**4)]:
        la=k*math.log(n**eps+3); lno=(1-2*eps)*k*math.log(n)
        print(f"eps {eps} n {n:.0e} k {k}: NO-threshold = YES-threshold^{lno/la:.2f}")
