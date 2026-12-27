import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import time
from core import decide
n=5
trans=[[ (1<<v) if (D>>v)&1 else 0 for v in range(n)] for D in range(32)]
col=[1<<v for v in range(n)]
for k in [16,15]:
    t=time.time(); ok,_=decide(trans,31,col,k); print("singleton-union n=5 k=%d:"%k, ok, "%.0fs"%(time.time()-t), flush=True)
