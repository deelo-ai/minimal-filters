"""Explicit 'paired' (cross-DFA merged) strict-SSO simulator for F_rest of the redC tracker family
on the unary parity instance A1=even, A2=odd (G=1).  Compare with the intended (unmerged) design."""
import sys; sys.path.insert(0,'..')
from redC import build
from mycheck import valid
G=1
A1=dict(S=2,d={(0,0):1,(1,0):0},fin={0},init=0); A2=dict(S=2,d={(0,0):1,(1,0):0},fin={1},init=0)
As=[A1,A2]
def mk(withz):
    F,b=build(As,G,withz,True); return F,b
def paired(F,b,withz=False):
    st,let,cols=b.st,b.let,b.cols
    # B_i states: 0,1 (dfa), 2=o, 3=dd
    V=[]; col=[]; E={}
    def vx(name,c): V.append(name); col.append(cols[c]); return len(V)-1
    def e(u,a,v): E.setdefault((u,let[a]),set()).add(v)
    I=vx('I','rho0'); RA=vx('RA','acc'); BE=vx('BE','gam'); YD=vx('YD','accY')
    S={(i,p):vx(('S',i,p),('sig',i,p)) for i in (0,1) for p in range(4)}
    T1o=vx('T1o','rho'); T2o=vx('T2o','rho'); T01=vx('T01','rho'); T10=vx('T10','rho'); Tdd=vx('Tdd','rho')
    Xb=vx('Xb','rho'); Xy=vx('Xy','rho')
    host={}  # tracker (i,p) -> track
    host[(0,2)]=T1o; host[(1,2)]=T2o; host[(0,0)]=T01; host[(1,1)]=T01; host[(0,1)]=T10; host[(1,0)]=T10
    host[(0,3)]=Tdd; host[(1,3)]=Tdd
    e(I,'nu_acc',RA); e(I,'nu_beta',BE); e(I,'nu_y$',YD)
    Bd=lambda p,c: {(0,0):1,(1,0):0,(2,0):3,(3,0):3,(0,1):3,(1,1):3,(2,1):0,(3,1):3}[(p,c)]
    fin={0:{0,2},1:{1,2}}
    for (i,p),T in host.items():
        for kind in ('r','y'):
            e(I,('nu',kind,i,p),T)
        for c in range(2): e(T,('c',c),host[(i,Bd(p,c))])
        e(T,('pi',i),S[(i,p)])
    for T in (T1o,T2o,T01): e(T,'$',RA)
    for (i,p),T in host.items():
        if p not in fin[i]:
            e(I,('nu','r',i,p),Xb); e(I,('nu','y',i,p),Xy)
    e(Xb,'$',BE); e(Xy,'$',YD)
    if withz:
        e(I,'#',T1o)  # deliberately: z-run in the paired tracks (expected to fail)
    return dict(k=len(V),col=col,init=[I],E=E)
for withz in (False,True):
    F,b=mk(withz); Gp=paired(F,b,withz)
    print('withz',withz,'spec states',F['n'],'paired size',Gp['k'],'valid(inc,comp,ssoL,strict)',valid(F,Gp))
