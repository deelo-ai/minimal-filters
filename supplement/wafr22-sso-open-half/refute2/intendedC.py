"""The 'intended' F_rest-simulator sketched in README.md s4.3 for the y-variant: T_{i,p}={r_{i,p},y_{i,p}} (unmerged
across DFAs), no $-edge on non-final T, two absorbers X_r, X_y (reached by the nu-letters of non-final trackers)
carrying $.  Checked on par2 with the independent checker: it is NOT a valid simulator."""
import sys; sys.path.insert(0,'..')
from redC import build
from cases import cases
from mycheck import valid
from paired2 import Bd,fin
for withz in (False,True):
    F,b=build(cases['par2'],1,withz,True); let,cols=b.let,b.cols; col=[]; E={}
    def vx(c): col.append(cols[c]); return len(col)-1
    def e(u,a,v): E.setdefault((u,let[a]),set()).add(v)
    I=vx('rho0'); RA=vx('acc'); BE=vx('gam'); YD=vx('accY')
    S={(i,p):vx(('sig',i,p)) for i in (0,1) for p in range(4)}
    e(I,'nu_acc',RA); e(I,'nu_beta',BE); e(I,'nu_y$',YD)
    T={(i,p):vx('rho') for i in (0,1) for p in range(4)}; Xr=vx('rho'); Xy=vx('rho')
    for (i,p),t in T.items():
        for kind in 'ry': e(I,('nu',kind,i,p),t)
        for c in range(2): e(t,('c',c),T[(i,Bd[(p,c)])])
        e(t,('pi',i),S[(i,p)])
        if p in fin[i]: e(t,'$',RA)
        else: e(I,('nu','r',i,p),Xr); e(I,('nu','y',i,p),Xy)
    e(Xr,'$',BE); e(Xy,'$',YD)
    if withz:
        for i in (0,1): e(I,'#',T[(i,2)])
    G=dict(k=len(col),col=col,init=[I],E=E)
    inc,comp,sl,st,info=valid(F,G); inv={v:k for k,v in let.items()}
    print('withz',withz,'size',G['k'],'(inc,comp,ssoL,strict)',(inc,comp,sl,st),[(t,[inv[a] for a in s]) for t,s in info])
