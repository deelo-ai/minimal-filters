from collections import defaultdict
def Cii(V0,E):
    E2=defaultdict(set,{k:set(v) for k,v in E.items()})
    E2[('o1','$')].add('O1'); E2[('o0','$')].add('O0')
    verts=set(V0)|{u for (u,y) in E}|{v for vs in E.values() for v in vs}|{'O0','O1'}
    col={v:(1 if v=='O1' else 0) for v in verts}
    return V0,E2,col
def Bin(V0,E,col,spine=None,g0=0,g1=1):
    Y=sorted({y for (u,y) in E})
    m=len(Y)+1
    verts={u for (u,y) in E}|{v for vs in E.values() for v in vs}|set(V0)
    EB=defaultdict(set); cB={}
    for v in verts:
        for io in (0,1):
            for j in range(m):
                cB[(v,io,j)]= col[v] if j==0 else g0
                if j<=m-2: EB[((v,io,j),'a')].add((v,io,j+1))
                if j==m-1 and (spine is None or v in spine): EB[((v,io,j),'a')].add('X')
                if j<=m-2:
                    for w in E.get((v,Y[j]),()): EB[((v,io,j),'b')].add((w,0,0))
            EB[((v,0,m-1),'b')].add((v,1,0))
    EB[('X','a')].add("X'")
    cB['X']=g1; cB["X'"]=g1
    return {(v,0,0) for v in V0},EB,cB,m
