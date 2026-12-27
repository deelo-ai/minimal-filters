from r3core import *
import itertools, random, sys
def register(m):
    E=[]; col={'z':0,'o0':0,'o1':1}
    for a in '012': E.append(('z',a,'z')); E.append(('z',a,('m',1,a)))
    for i in range(1,m+1):
        for a in '012':
            col[('m',i,a)]=0
            if i<m:
                for b in '012': E.append((('m',i,a),b,('m',i+1,a)))
            E.append((('m',i,a),f'q{i}1','o1' if a=='1' else 'o0'))
            E.append((('m',i,a),f'q{i}2','o1' if a=='2' else 'o0'))
    Y=list('012')+[f'q{i}{j}' for i in range(1,m+1) for j in (1,2)]
    return Flt(Y,E,col,['z'])
def nmis(F):
    cl,_=det(F); R=set().union(*cl); B=badrel(F); R=sorted(R,key=str)
    ind=[frozenset(S) for r in range(1,len(R)+1) for S in itertools.combinations(R,r) if all((u,v) not in B for u in S for v in S)]
    return len([S for S in ind if not any(S<T for T in ind)])
for m in (1,2):
    F=register(m); assert is_sso(F)
    print('register m',m,'|V|',len(F.V),'min',minsim(F),'#MIS',nmis(F),flush=True)
# random SSO filters: check min <= #MIS
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
cnt=0; worst=0
while cnt<150:
    n=rng.randint(3,7); Y='ab'
    E=[(u,y,v) for u in range(n) for y in Y for v in range(n) if rng.random()<0.22]
    col={v:rng.randint(0,1) for v in range(n)}
    V0=[v for v in range(n) if rng.random()<0.35] or [0]
    F=Flt(Y,E,col,V0)
    if not is_sso(F): continue
    cnt+=1
    mn=minsim(F); mm=nmis(F); assert mn<=mm, (E,col,V0)
    worst=max(worst,mn/mm)
print('random SSO',cnt,'min<=#MIS ok; max ratio',worst)
