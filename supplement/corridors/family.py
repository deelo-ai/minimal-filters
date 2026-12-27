"""Witness family W_n: letters a (cycle), b (transposition 0<->1), c (0->{0,1}, 1->dead), d (0->dead)."""
import sys, time, itertools
from core import *
def letters(n):
    a=[1<<((v+1)%n) for v in range(n)]
    b=[1<<v for v in range(n)]; b[0]=2; b[1]=1
    c=[1<<v for v in range(n)]; c[0]=3; c[1]=0
    d=[1<<v for v in range(n)]; d[0]=0
    e=[1<<v for v in range(n)]; e[0]=3; e[1]=0; e[n-1]=0
    return dict(a=a,b=b,c=c,d=d,e=e)
if __name__=="__main__":
    n=int(sys.argv[1]); subset=sys.argv[2]; colmode=sys.argv[3]
    L=letters(n); trans=[L[x] for x in subset]
    col=[1<<v for v in range(n)] if colmode=="id" else [1]+[2]*(n-1)
    t=time.time()
    st,_=reach(trans,1)
    lo=int(sys.argv[4]) if len(sys.argv)>4 else 1
    k=min_det(trans,1,col,lo=lo)
    print("n",n,"letters",subset,"colours",colmode,"|Reach|",len(st),"min",k,"time %.1fs"%(time.time()-t))
