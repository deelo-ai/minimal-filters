import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), ".."))  # moved to session1/: use the modules one folder up
import sys,time
from core import *
tr=eval(sys.argv[1]); init=int(sys.argv[2]); k=int(sys.argv[3])
t=time.time(); ok,m=decide(tr,init,[1,2,4,8],k); print(sys.argv[1:],ok,"%.1f"%(time.time()-t))
