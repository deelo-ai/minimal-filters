# Brute-force check of Lemma 6 (min(F^(2)) = min(F)+1) on random finite SSO specs (trees).
import random, itertools, sys
from pysat.solvers import Cadical153
def minsize(out):
    nodes = sorted(out, key=len); outs = sorted(set(out.values()), key=str)
    for k in range(1, len(nodes)+1):
        vid=[0]
        def nv(): vid[0]+=1; return vid[0]
        X={(s,q):nv() for s in nodes for q in range(k)}; Z={(q,o):nv() for q in range(k) for o in outs}
        Y=sorted({s[-1] for s in nodes if s}, key=str); Tv={(q,y,r):nv() for q in range(k) for y in Y for r in range(k)}
        cl=[[X[(),0]]]
        for s in nodes:
            cl.append([X[s,q] for q in range(k)])
            for a,b in itertools.combinations(range(k),2): cl.append([-X[s,a],-X[s,b]])
            for q in range(k): cl.append([-X[s,q],Z[q,out[s]]])
            if s:
                p=s[:-1]
                for q in range(k):
                    for r in range(k): cl.append([-X[p,q],-X[s,r],Tv[q,s[-1],r]]); cl.append([-X[p,q],-Tv[q,s[-1],r],X[s,r]])
        for q in range(k):
            for a,b in itertools.combinations(outs,2): cl.append([-Z[q,a],-Z[q,b]])
            for y in Y:
                for a,b in itertools.combinations(range(k),2): cl.append([-Tv[q,y,a],-Tv[q,y,b]])
        with Cadical153(bootstrap_with=cl) as S:
            if S.solve(): return k
rnd=random.Random(int(sys.argv[1])); bad=0
for it in range(int(sys.argv[2])):
    C=['A','B','C'][:rnd.choice([2,3])]; Yl=['a','b']
    out={():rnd.choice(C)}; frontier=[()]
    while frontier and len(out)<9:
        s=frontier.pop(rnd.randrange(len(frontier)))
        for y in Yl:
            if rnd.random()<0.7: out[s+(y,)]=rnd.choice(C); frontier.append(s+(y,))
    code={c:format(i+1,'02b') for i,c in enumerate(C)}
    out2={s:0 for s in out}
    for s in list(out):
        for j in range(2): out2[s+(('psi',j),)]=int(code[out[s]][j])
    m1,m2=minsize(out),minsize(out2)
    print(len(out),C,m1,m2,'OK' if m2==m1+1 else 'VIOLATION'); bad+= m2!=m1+1
print('violations',bad)
