import sys
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import analyse,bsp,worlds
from minimize import sat_min_det
for seed,types,door,fwd in [(6,3,None,None),(6,3,1,True),(9,2,None,None),(9,2,12,False)]:
    base=bsp.random_building(12,seed,types,0.3,0.0); w=base
    if door is not None:
        d=[x for x in base.doors if x[0]==door][0]
        ch={("E",True):">",("E",False):"<",("S",True):"v",("S",False):"^"}[(d[5],fwd)]
        w=worlds._with_doors(base,{door:ch},"_x",keep_types=True)
    F=w.filter('type','room','all')
    m=sat_min_det(F,time_limit=60)
    print(seed,types,door,fwd,'sat_min_det:',m if isinstance(m,int) else getattr(m,'__len__',lambda:m)() if False else (m.n if hasattr(m,'n') else m))
