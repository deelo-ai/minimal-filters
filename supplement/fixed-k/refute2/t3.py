import math,time
from comp import *
for r,N in [(1,2),(1,5),(1,9),(2,2),(2,4),(2,8),(1,16),(2,5),(3,2),(3,3),(3,4)]:
    t=time.time(); l,fam=greedy_6a(N,r)
    if fam is None: print('GREEDY FAILED',r,N,l); continue
    print('r',r,'N',N,'l',l,'w',len(fam[0]),'cover-free',is_cover_free(fam,r),'%.1fs'%(time.time()-t))
