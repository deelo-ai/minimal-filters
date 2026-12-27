# generate many valid PId families on n points: random closures + exact covers (various k)
import random
from kill_ind_lib import Lib
from enumopt import enum_covers, dels
def families(n, nrand=200, ks=None, maxsol=2000, seed=0):
    random.seed(seed); lib=Lib(n); out=[]
    for t in range(nrand):
        seeds=[lib.randchain() for _ in range(random.randint(0,3*n))]
        fam=lib.close(seeds); out.append(lib.maxel(fam))
    for k in (ks or []):
        for ch in enum_covers(n,dels(n),k,maxsol):
            fam=lib.downclose([frozenset(c) for c in ch]); out.append(lib.maxel(fam))
    return out
