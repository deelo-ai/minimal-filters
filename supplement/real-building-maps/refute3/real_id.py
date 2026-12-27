import sys, json, time
from minsim import feasible, beliefs
name=sys.argv[1]; mode=sys.argv[2] if len(sys.argv)>2 else 'union'
g=json.load(open(name+'.graph.json'))
ids=sorted({d['a'] for d in g['doors']}|{d['b'] for d in g['doors']}|set(r['id'] if isinstance(r,dict) and 'id' in r else r for r in g['rooms']) if False else {d['a'] for d in g['doors']}|{d['b'] for d in g['doors']})
nrooms=len(g['rooms'])
# rooms without doors are isolated; include them as extra rooms
idx={v:i for i,v in enumerate(ids)}
n=len(ids)+ (nrooms-len(ids))
doors=[(idx[d['a']],idx[d['b']],1) for d in g['doors']]
order,_,_=beliefs(n,doors)
print(name,'n',n,'rooms',nrooms,'doors',len(doors),'reach',len(order),flush=True)
K=int(sys.argv[3]) if len(sys.argv)>3 else 1
while True:
    t=time.time(); r=feasible(n,doors,K,mode); print('K',K,r,round(time.time()-t,1),flush=True)
    if r: break
    K+=1
