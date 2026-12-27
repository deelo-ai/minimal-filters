"""Exact strict-SSO minima with sound symmetry breaking (refute2), redC tracker family, unary instances.
Symmetry breaking (sound): each rigid colour (rho0, acc, gam, accY, sigma_{i,p}) is carried by >=1 vertex
(colour_sub + reachability of that state); WLOG vertex j carries rigid colour j.  Sink-coloured vertices
(all rigid except rho0) can only host sink states, so their out-edges are useless for L(F) and deleting them
only shrinks reached sets: WLOG none.  Vertex 0 (rho0) is WLOG initial."""
import sys,time; sys.path.insert(0,'..')
from redC import build
from ssosolve import min_le
from mycheck import valid
from dfa import universal
from cases import cases
G=1
def rigid(F,b):
    names=['rho0','acc','gam','accY']+[c for c in b.cols if isinstance(c,tuple) and c[0]=='sig']
    return [b.cols[c] for c in names]
def extra_fn(F,b):
    R=rigid(F,b)
    def ex(enc):
        cl=[]
        for j,c in enumerate(R):
            cl.append([enc.col[j][c]])
            if j>0:
                for a in range(F['L']):
                    for v in range(enc.k): cl.append([-enc.E[j][a][v]])
        cl.append([enc.init[0]])
        return cl
    return ex,len(R)
if __name__=='__main__':
    name,withy,which=sys.argv[1],sys.argv[2]=='y',sys.argv[3]
    lo=int(sys.argv[4]) if len(sys.argv)>4 else 0
    As=cases[name]; t=time.time()
    F,b=build(As,G,which=='full',withy); ex,R=extra_fn(F,b)
    print(name,'univ',universal(As,G)[0],which,'y' if withy else 'n','spec n',F['n'],'L',F['L'],'rigid',R,flush=True)
    for k in range(max(lo,R+1),F['n']+1):
        r,Gm,it=min_le(F,k,'sso',extra=ex)
        print(' k',k,r,'it',it,'%.0fs'%(time.time()-t),flush=True)
        if r:
            print(' indep check',valid(F,Gm)[:4],flush=True); break
