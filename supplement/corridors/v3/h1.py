import sys
from famgen import families
from collections import Counter
n=int(sys.argv[1]); ks=[int(a) for a in sys.argv[2].split(',')]
v=Counter(); tot=0
for mx in families(n,200,ks,2000 if n==4 else 300):
    m=len(mx); s=sum(1 for K in mx if len(K)==1); tot+=1
    if m < 2**(n-1)+(s-1)//2: v[(m,s)]+=1
print(tot,'H1 violations',v)
