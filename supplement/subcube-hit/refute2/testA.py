import itertools, random, sys, time
from lib import *
def tern(m):
    ids={}; v=lambda x: ids.setdefault(x,len(ids)); E={}
    e=lambda a,y,b: E.setdefault((v(a),y),set()).add(v(b))
    Y=['0','1','2']+['q%d_%d'%(i,s) for i in range(1,m+1) for s in (1,2)]
    for a in '012': e('z',a,'z'); e('z',a,('m',1,a))
    for i in range(1,m+1):
        for a in '012':
            if i<m:
                for c in '012': e(('m',i,a),c,('m',i+1,a))
            e(('m',i,a),'q%d_1'%i,('o',int(a=='1'))); e(('m',i,a),'q%d_2'%i,('o',int(a=='2')))
    v(('o',0)); v(('o',1))
    col=[0]*len(ids); col[ids[('o',1)]]=1
    return Filt(len(ids),Y,E,col,[ids['z']])
def badrel(F):
    nv=F.nv; bad={(u,w) for u in range(nv) for w in range(nv) if F.col[u]!=F.col[w]}; st=list(bad)
    pred={}
    for (u,y),S in F.E.items():
        for w in S: pred.setdefault((w,y),[]).append(u)
    while st:
        a,b=st.pop()
        for y in F.Y:
            for a2 in pred.get((a,y),[]):
                for b2 in pred.get((b,y),[]):
                    if (a2,b2) not in bad: bad.add((a2,b2)); st.append((a2,b2))
    return bad
def mis(R,bad):
    R=sorted(R); out=[]
    def rec(cur,cand,excl):
        if not cand and not excl: out.append(frozenset(cur)); return
        for x in list(cand):
            nb={y for y in R if (x,y) in bad or x==y}
            rec(cur+[x],[y for y in cand if y not in nb],[y for y in excl if y not in nb])
            cand=[y for y in cand if y!=x]; excl=excl+[x]
    rec([],R,[]); return out
for m in (1,2,3):
    F=tern(m); order,tr=det(F); R=set().union(*order); bad=badrel(F); M=mis(R,bad)
    t=time.time(); k=3**m+1
    lo = sim_sat(F,k-1); hi=sim_sat(F,k)
    print('ternary m=%d |V|=%d sat(3^m)=%s sat(3^m+1)=%s #MIS=%d 3^(|V|/3)=%.0f %.1fs'%(m,F.nv,lo,hi,len(M),3**(F.nv/3),time.time()-t),flush=True)
