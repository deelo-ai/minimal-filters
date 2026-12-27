import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import sys,time
from core import decide
from sbsat import decide_sb
tr=eval(sys.argv[1]); k=int(sys.argv[2]); mode=sys.argv[3]
n=len(tr[0]); col=[1<<v for v in range(n)]
t=time.time()
ok=(decide if mode=="plain" else decide_sb)(tr,1,col,k)[0]
print(sys.argv[1],k,mode,ok,"%.0fs"%(time.time()-t),flush=True)
