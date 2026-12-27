import random, sys
def binG(V,Y,tau,V0):
    n=len(Y); m=n+1; E=[]  # edges (u,x,w)
    for v in V:
        for i in (0,1):
            for j in range(m):
                if j<=m-2: E.append(((v,i,j),'a',(v,i,j+1)))
                if j==m-1: E.append(((v,i,j),'a','X'))
                if j<=m-2:
                    for w in V:
                        if Y[j] in tau.get((v,w),()): E.append(((v,i,j),'b',(w,0,0)))
                if j==m-1 and i==0: E.append(((v,0,j),'b',(v,1,0)))
    E.append(('X','a',"X'"))
    return E,[(v,0,0) for v in V0]
def acyclic(nodes,E):
    adj={}
    for u,x,w in E: adj.setdefault(u,[]).append(w)
    col={}
    def dfs(u):
        col[u]=1
        for w in adj.get(u,[]):
            c=col.get(w,0)
            if c==1: return False
            if c==0 and not dfs(w): return False
        col[u]=2; return True
    return all(col.get(u,0)!=0 or dfs(u) for u in nodes)
def det(E,I):
    if len(I)!=1: return False
    s=set()
    for u,x,w in E:
        if (u,x) in s: return False
        s.add((u,x))
    return True
random.seed(int(sys.argv[1])); bad=0; tot=0; dtot=0
for t in range(int(sys.argv[2])):
    nv=random.randint(1,6); ny=random.randint(1,4); V=list(range(nv)); Y=list(range(ny))
    order=V[:]; random.shuffle(order); rank={v:i for i,v in enumerate(order)}
    dag=random.random()<0.5; detG=random.random()<0.5
    tau={}
    for v in V:
        for y in Y:
            ws=[w for w in V if (rank[w]>rank[v] if dag else True)]
            if not ws: continue
            k=1 if detG else random.randint(0,len(ws))
            if random.random()<0.3: k=0
            for w in random.sample(ws,min(k,len(ws))): tau.setdefault((v,w),set()).add(y)
    V0=[order[0]] if detG else random.sample(V,random.randint(1,nv))
    E,I=binG(V,Y,tau,V0)
    nodes=[(v,i,j) for v in V for i in (0,1) for j in range(ny+1)]+['X',"X'"]
    gA=acyclic(V,[(v,0,w) for (v,w),ys in tau.items() if ys]); bA=acyclic(nodes,E)
    if gA!=bA: bad+=1; print("ACYC MISMATCH",V,Y,tau)
    tot+=1
    if detG:
        dtot+=1
        if not det(E,I): bad+=1; print("DET FAIL",tau)
print("trials",tot,"det-trials",dtot,"bad",bad)
