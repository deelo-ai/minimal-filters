"""Universal union-of-DFAs filters: components of given sizes, every letter = tuple of partial
functions (one per component). Identity colours. Computes |Reach|, chain-orbit certificate,
chain-simulator size, and exact min by SAT when small."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import sys, itertools, time
from core import reach, min_det
from certify import certify
from verify_bounds import chain_simulator, count_maximal_chains
prof=[int(x) for x in sys.argv[1].split(',')]
n=sum(prof); offs=[sum(prof[:i]) for i in range(len(prof))]
comp_funcs=[]
for j,s in enumerate(prof):
    o=offs[j]
    fs=[]
    for f in itertools.product(range(s+1),repeat=s):  # value s = undefined
        fs.append([(1<<(o+f[i])) if f[i]<s else 0 for i in range(s)])
    comp_funcs.append(fs)
trans=[sum(parts,[]) for parts in itertools.product(*comp_funcs)]
init=sum(1<<o for o in offs)
col=[1<<v for v in range(n)]
st,_=reach(trans,init)
print("profile",prof,"n",n,"|Y|",len(trans),"|Reach|",len(st),"prod(n_i+1)-1",eval('*'.join(str(s+1) for s in prof))-1)
lb=certify(trans,init,col,verbose=False)
d,o,k=chain_simulator(trans,init,col)
print(" certificate lower bound",lb,"chain-simulator states",k,"#maximal chains",count_maximal_chains(st))
if len(sys.argv)>2:
    t=time.time(); print(" exact min (SAT)",min_det(trans,init,col,lo=lb if lb else 1),"%.1fs"%(time.time()-t))
