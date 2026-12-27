import sys
from cons import *
def coverfree(fam,r):
    for x in range(len(fam)):
        others=[fam[u] for u in range(len(fam)) if u!=x]
        for k in range(1,r+1):
            for comb in itertools.combinations(others,k):
                if fam[x] <= frozenset().union(*comb): return False
    return len(set(fam))==len(fam) and all(fam)
def find_cf(N,r,rng):
    l=1
    while True:
        for _ in range(300):
            w=rng.randint(1,l)
            subs=list(itertools.combinations(range(l),w))
            if len(subs)<N: continue
            fam=[frozenset(s) for s in rng.sample(subs,N)]
            if coverfree(fam,r): return fam,l
        l+=1
def compress(F,rng):
    V=list(F['col']); Y=F['Y']
    def d(v,y):
        s=F['trans'].get((v,y),set()); assert len(s)<=1; return next(iter(s)) if s else None
    banks={}
    for v in V: banks.setdefault(F['col'][v],[]).append(v)
    r=max([sum(1 for v in banks[b] if d(v,y) is not None) for b in banks for y in Y]+[1])
    kap={}
    for b,vs in banks.items():
        fam,l=find_cf(len(vs),r,rng)
        for v,f in zip(vs,fam): kap[v]=frozenset((b,i) for i in f)
    allc=frozenset().union(*F['col'].values())
    J='J'; col={J:allc}; tr={}
    for y in Y: tr[(J,y)]={J}
    bits=set().union(*kap.values())
    for bit in bits: col[bit]=bit[0]
    for bit in bits:
        b,i=bit
        for y in Y:
            D=[v for v in banks[b] if d(v,y) is not None]
            O=[v for v in D if bit in kap[v]]
            if not O: tr[(bit,y)]={J}
            elif len(O)==1: tr[(bit,y)]=set(kap[d(O[0],y)])
    (v0,)=tuple(F['V0'])
    return {'V0':kap[v0],'trans':tr,'col':col,'Y':Y},kap,r
def randDet(rng):
    n=rng.randint(1,7); Y=['a','b','c'][:rng.randint(1,3)]
    cs=[frozenset('a'),frozenset('b'),frozenset('ab'),frozenset('c')][:rng.randint(2,4)]
    tr={(v,y):{rng.randrange(n)} for v in range(n) for y in Y if rng.random()<0.6}
    col={v:rng.choice(cs) for v in range(n)}
    return {'V0':frozenset([0]),'trans':tr,'col':col,'Y':Y}
if __name__=="__main__":
  rng=random.Random(int(sys.argv[1])); cnt=0; mx=0
  for t in range(int(sys.argv[2])):
      F=randDet(rng); Ft,kap,r=compress(F,rng)
      a=minF(F); b=minF(Ft); assert a==b,(F,a,b)
      # claim B on all strings up to length 4
      for L in range(5):
          for s in itertools.product(F['Y'],repeat=L):
              S=F['V0']; Tt=Ft['V0']
              for y in s: S=post(F,S,y); Tt=post(Ft,Tt,y)
              if S: assert Tt==kap[next(iter(S))]
              else: assert 'J' in Tt
      cnt+=1; mx=max(mx,len(Ft['col']))
  print('compression ok',cnt,'max |V~|',mx)
