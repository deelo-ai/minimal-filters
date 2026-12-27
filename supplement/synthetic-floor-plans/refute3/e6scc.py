import sys,json
sys.path.insert(0,'..')
import analyse
def sccs(V,adj):
    idx={};low={};st=[];on=set();out=[];c=[0]
    sys.setrecursionlimit(10000)
    def dfs(v):
        idx[v]=low[v]=c[0];c[0]+=1;st.append(v);on.add(v)
        for w in adj[v]:
            if w not in idx: dfs(w);low[v]=min(low[v],low[w])
            elif w in on: low[v]=min(low[v],idx[w])
        if low[v]==idx[v]:
            comp=[]
            while True:
                w=st.pop();on.discard(w);comp.append(w)
                if w==v:break
            out.append(comp)
    for v in V:
        if v not in idx: dfs(v)
    return out
if __name__=="__main__":
  for line in open('../specs_e6.jsonl'):
     s=json.loads(line)
     if s['sensing']!='type': continue
     F,w=analyse.build(s)
     V=list(F.V); adj={v:set() for v in V}
     for v in V:
         for y in F.Y: adj[v]|=set(F.succ(v,y))
     C=sccs(V,adj)
     comp={v:i for i,cc in enumerate(C) for v in cc}
     sinks=[cc for i,cc in enumerate(C) if all(comp[w]==i for v in cc for w in adj[v])]
     print(s['seed'],s['oneway'],'n',len(V),'#scc',len(C),'largest',max(map(len,C)),'sink sizes',sorted(len(c) for c in sinks))
