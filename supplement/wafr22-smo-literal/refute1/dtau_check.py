# Independent construction of D_tau from the completeness lemma; check against my spec (all strings of L(F)).
import itertools, sys, random
from myspec import spec, D
def check(T,H,Vr,t0,n,tau):
    N=2*n; R={'h':set(H),'v':set(Vr)}; S=spec(T,H,Vr,t0,n)
    def inc(x,d):
        col,row=list(x[:n]),list(x[n:]); part=col if d=='h' else row
        if all(part): return None
        v=int(''.join(map(str,part)),2)+1; part=[int(c) for c in format(v,'0%db'%n)]
        return tuple(part+row) if d=='h' else tuple(col+part)
    def dec(x,d):
        col,row=list(x[:n]),list(x[n:]); part=col if d=='h' else row
        if not any(part): return None
        v=int(''.join(map(str,part)),2)-1; part=[int(c) for c in format(v,'0%db'%n)]
        return tuple(part+row) if d=='h' else tuple(col+part)
    def step(q,y):
        k=q[0]
        if k=='p':
            p=q[1]
            if y in ('0','1'): return ('p',p+(int(y),)) if len(p)<N else None
            if isinstance(y,tuple) and y[0]=='s' and y[1]<=len(p): return ('sink',('b',p[y[1]-1]))
            if len(p)==N:
                if y=='nat': return ('c',p,('th',tau[p]))
                if isinstance(y,tuple) and y[0] in ('th','la','ka','OL','OS'): return ('c',p,y)
            return None
        if k=='c':
            x,Z=q[1],q[2]
            if isinstance(y,tuple) and y[0]=='s': return ('sink',('b',x[y[1]-1]))
            if y=='?': return ('sink',('eta',Z))
            if y=='rho': return ('sink','w1' if Z[0]=='th' else 'w0')
            if Z[0]=='th' and isinstance(y,tuple) and y[0]=='mu':
                x2=inc(x,y[1]); return None if x2 is None else ('c',x2,('la',y[1],Z[1]))
            if Z[0]=='la' and isinstance(y,tuple) and y[0]=='pi' and y[1]==Z[1]:
                return ('c',x,('ka',Z[1],y[2]) if (Z[2],y[2]) not in R[Z[1]] else ('OL',Z[1]))
            if Z[0]=='th' and isinstance(y,tuple) and y[0]=='pi':
                return ('c',x,('ka',y[1],y[2]) if Z[1]==y[2] else ('OS',y[1]))
            if y=='inv':
                if Z[0]=='OL': return ('sink','bL')
                if Z[0]=='OS': return ('sink','bS')
                if Z[0]=='ka':
                    d,b=Z[1],Z[2]; xm=dec(x,d)
                    return ('sink','bL' if (xm is not None and (tau[xm],b) not in R[d]) else 'bS')
            return None
        return None
    def out(q):
        if q[0]=='p': return ('d',len(q[1]))
        if q[0]=='c': return 'e'
        return q[1]
    states=set(); bad=0
    for s,o in S.items():
        q=('p',())
        for y in s:
            q=step(q,y)
            if q is None: break
        if q is None or out(q)!=o: bad+=1
        else: states.add(q)
    return bad,len(states)
if __name__=='__main__':
    # checkerboard YES instances n=1..3; plus random valid tilings with H,V containing the tiling's pairs
    random.seed(5)
    for n in (1,2,3):
        T=[1,2]; H={(1,2),(2,1)}; Vr={(1,2),(2,1)}
        m=2**n
        tau={}
        for x in itertools.product((0,1),repeat=2*n):
            i=int(''.join(map(str,x[:n])),2); j=int(''.join(map(str,x[n:])),2); tau[x]=1 if (i+j)%2==0 else 2
        N=2*n;k=(2**(N+1)-1)+2**N*(5*2+4)+(5*2+10)
        print("checker n",n,check(T,H,Vr,1,n,tau),"k",k)
    for trial in range(6):
        n=random.choice([1,2,3]); T=[1,2,3]
        tau={x:random.choice(T) for x in itertools.product((0,1),repeat=2*n)}
        H=set();Vr=set()
        for x in tau:
            i=int(''.join(map(str,x[:n])),2); j=int(''.join(map(str,x[n:])),2)
            if i+1<2**n:
                x2=tuple(int(c) for c in format(i+1,'0%db'%n))+x[n:]; H.add((tau[x],tau[x2]))
            if j+1<2**n:
                x2=x[:n]+tuple(int(c) for c in format(j+1,'0%db'%n)); Vr.add((tau[x],tau[x2]))
        N=2*n;k=(2**(N+1)-1)+2**N*(5*3+4)+(5*3+10)
        print("random n",n,"|H|",len(H),"|V|",len(Vr),check(T,H,Vr,tau[(0,)*(2*n)],n,tau),"k",k)
