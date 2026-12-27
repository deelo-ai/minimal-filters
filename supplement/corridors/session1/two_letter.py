import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import sys, itertools
from family import letters
from core import post
from certify_fast import certify_fast
def comp(x,y,n):  # letter "x then y"
    return [post(y, x[v]) for v in range(n)]
n=int(sys.argv[1]); init=int(sys.argv[2]) if len(sys.argv)>2 else (1<<n)-1
L=letters(n)
base={'a':L['a'],'b':L['b'],'e':L['e'],'c':L['c'],'d':L['d']}
words=['a','b','e','be','eb','ab','ba','ae','ea','abe','bea','cd','bc','bd','dc','cb']
def lt(w):
    t=[1<<v for v in range(n)]
    for ch in w: t=comp(t,base[ch],n)
    return t
res=[]
for w1,w2 in itertools.combinations(words,2):
    tr=[lt(w1),lt(w2)]
    b=certify_fast(tr,init,[1<<v for v in range(n)],verbose=False)
    if b and b>=2**n-1: print("2-letter certified:",w1,w2,b,flush=True)
print("done")
