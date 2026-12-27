import sys,time
from mu import *
from fam import *
n=int(sys.argv[1]); w=sys.argv[2]
L={'U':U,'G':G}[w](n)
t=time.time()
print(w,n,minimum(n,L,(1<<n)-1,two(n),lo=2**n-2),time.time()-t)
