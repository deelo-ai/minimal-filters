"""Explicit strict-SSO simulators for the redC family on par2 (A1=even, A2=odd, unary), built by hand:
cross-DFA 'paired' tracks (r-layer and, for withy, a separate y-layer).  B_i states: 0,1 dfa; 2=o_i; 3=dd_i.
Checked by the independent BFS checker mycheck.valid."""
import sys; sys.path.insert(0,'..')
from redC import build
from cases import cases
from mycheck import valid
Bd={(0,0):1,(1,0):0,(2,0):3,(3,0):3,(0,1):3,(1,1):3,(2,1):0,(3,1):3}
fin={0:{0,2},1:{1,2}}
def paired(b,kinds,extraZ=False):
    let,cols=b.let,b.cols; col=[]; E={}
    def vx(c): col.append(cols[c]); return len(col)-1
    def e(u,a,v): E.setdefault((u,let[a]),set()).add(v)
    I=vx('rho0'); RA=vx('acc'); BE=vx('gam'); YD=vx('accY')
    S={(i,p):vx(('sig',i,p)) for i in (0,1) for p in range(4)}
    e(I,'nu_acc',RA); e(I,'nu_beta',BE); e(I,'nu_y$',YD)
    tracks={}
    for kind in kinds:
        T={'1o':vx('rho'),'2o':vx('rho'),'01':vx('rho'),'10':vx('rho'),'dd':vx('rho')}
        host={(0,2):T['1o'],(1,2):T['2o'],(0,0):T['01'],(1,1):T['01'],(0,1):T['10'],(1,0):T['10'],(0,3):T['dd'],(1,3):T['dd']}
        for (i,p),t in host.items():
            e(I,('nu',kind,i,p),t)
            for c in range(2): e(t,('c',c),host[(i,Bd[(p,c)])])
            e(t,('pi',i),S[(i,p)])
        for key in ('1o','2o','01'): e(T[key],'$',RA)
        for key in ('10','dd'): e(T[key],'$',BE if kind=='r' else YD)
        tracks[kind]=T
    if extraZ:  # +1 clean Z vertex (Theorem C1 construction)
        Z=vx('rho'); e(I,'#',Z); e(Z,('c',0),Z); e(Z,('c',1),Z); e(Z,'$',RA)
    return dict(k=len(col),col=col,init=[I],E=E)
for withy in (False,True):
    kinds=('r','y') if withy else ('r',)
    Fr,b=build(cases['par2'],1,False,withy); G=paired(b,kinds); print('y' if withy else 'n','rest size',G['k'],valid(Fr,G)[:4])
    Ff,b=build(cases['par2'],1,True,withy); G=paired(b,kinds,True); print('y' if withy else 'n','full size',G['k'],valid(Ff,G)[:4])
