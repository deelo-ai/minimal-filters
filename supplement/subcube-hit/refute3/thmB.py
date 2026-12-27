"""Independent build of F_N from the PROOFS.md text (N = trie of the family)."""
from r3core import *
import itertools, sys, time
def build(m,n,fam):
    prefs={p[:t] for p in fam for t in range(m+1)}
    Ntr=[(w,a,w+a) for w in prefs for a in '01*' if len(w)<m and w+a in prefs]
    E=[]; col={}
    def ad(u,y,v):
        E.append((u,y,v)); col.setdefault(u,'g'); col.setdefault(v,'g')
    col['o0']='b0'; col['o1']='b1'
    for t in range(m):
        for a in '01*': ad(('clk',t),a,('clk',t+1))
    ad(('clk',m),'#',('lam',0))
    for t in range(m+1): ad(('clk',t),'K','o1')
    for (q,a,q2) in Ntr:
        ad(('z',q),a,('z',q2))
        if a in '01': ad(('z',q),a,('tok',q2,len(q2),a))
    for q in prefs:
        for i in range(1,len(q)+1):
            for b in '01':
                for (q1,a,q2) in Ntr:
                    if q1==q: ad(('tok',q,i,b),a,('tok',q2,i,b))
                if q in fam: ad(('tok',q,i,b),'#',('l',0,i,b))
    for e in range(n+1):
        for i in range(1,m+1):
            for b in '01':
                ad(('l',e,i,b),f'q{i}','o'+b)
                if e<n:
                    for c in '01': ad(('l',e,i,b),c,('l',e+1,i,b))
        ad(('lam',e),'K','o0')
        for e2 in range(n+1): ad(('lam',e),f'k{e2}','o1' if e2==e else 'o0')
        if e<n:
            for c in '01': ad(('lam',e),c,('lam',e+1)); ad(('lam',e),c,('reg',e+1,e+1,c))
        for j in range(1,e+1):
            for c in '01':
                ad(('reg',e,j,c),f'r{j}','o'+c)
                if e<n:
                    for c2 in '01': ad(('reg',e,j,c),c2,('reg',e+1,j,c))
    Y=list('01*#K')+[f'q{i}' for i in range(1,m+1)]+[f'r{j}' for j in range(1,n+1)]+[f'k{e}' for e in range(n+1)]
    col.setdefault(('clk',0),'g'); col.setdefault(('z',''),'g')
    return Flt(Y,E,col,[('clk',0),('z','')])
def hit(m,fam):
    pts=[''.join(t) for t in itertools.product('01',repeat=m)]
    for h in range(len(pts)+1):
        for S in itertools.combinations(pts,h):
            if all(any(all(c=='*' or c==x for c,x in zip(p,s)) for s in S) for p in fam): return h
if __name__=='__main__':
    m,n=int(sys.argv[1]),int(sys.argv[2]); fams=[f.split(',') for f in sys.argv[3:]]
    T=2**(n+1)-1; Pm=(3**(m+1)-1)//2
    for fam in fams:
        t0=time.time(); h=hit(m,fam); F=build(m,n,fam); assert is_sso(F)
        cl,tr=det(F)
        lo=h*T+2  # claimed impossible
        lowunsat = not sat_sim(F,lo,cl,tr)
        k=lo+1
        while not sat_sim(F,k,cl,tr): k+=1
        print(f'm={m} n={n} fam={fam} h={h} T={T} Pmax={Pm} |V|={len(F.V)} cells={len(cl)} UNSAT@hT+2={lowunsat} min={k} P={k-h*T-2} floor((min-3)/T)={(k-3)//T} {time.time()-t0:.0f}s',flush=True)
