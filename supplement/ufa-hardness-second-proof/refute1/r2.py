import sys, random, itertools
from collections import defaultdict
import r1
def min_dfa(fams,m):
    init=set(); d=defaultdict(set); fin=set()
    fam=fams[0]
    pre={p[:t] for p in fam for t in range(m+1)}
    res=lambda q: (len(q),frozenset(p[len(q):] for p in fam if p.startswith(q)))
    init.add((0,res(''))) 
    for q in pre:
        for c in '01*':
            if q+c in pre: d[((0,res(q)),c)].add((0,res(q+c)))
    for p in fam: fin.add((0,res(p)))
    # level function in r1 uses len(q[1]); patch: wrap so that q[1] has length = level
    conv=lambda s:(s[0],('x'*s[1][0],s[1][1]))
    class L(tuple): pass
    return init,d,fin
# monkeypatch level: states (0,(lvl,res)); r1 uses len(q[1]) -> len of tuple (lvl,res)=2 ; so remap
def patched(fams,m):
    init,d,fin=min_dfa(fams,m)
    ids={}
    def nm(s):
        lvl=s[1][0]
        if s not in ids: ids[s]=(0,'#'*lvl+'|%d'%len(ids))
        return ids[s]
    # r1 level = len(q[1]) must equal lvl: encode name as string of length lvl? use fixed-length padding trick
    return init,d,fin
random.seed(int(sys.argv[1])); m=int(sys.argv[2])
allp=[''.join(p) for p in itertools.product('01*',repeat=m)]
for it in range(int(sys.argv[3])):
    fam=random.sample(allp,random.randint(2,6))
    init,d,fin=min_dfa([fam],m)
    states=set(init)|{w for s in d.values() for w in s}
    # rename to (0, str of length level) uniquely: use chr codes
    names={}; cnt=defaultdict(int)
    for s in sorted(states,key=repr):
        lvl=s[1][0]; cnt[lvl]+=1; names[s]=(0,(chr(200+cnt[lvl]))*lvl if lvl>0 else '')
        if lvl==0: names[s]=(0,'')
    # ensure uniqueness per level: names collide if >1 state per level with same char repetition; use distinct chars
    assert len(set(names.values()))==len(names)
    I={names[s] for s in init}; D=defaultdict(set)
    for (q,c),S in d.items():
        for w in S: D[(names[q],c)].add(names[w])
    Fn={names[s] for s in fin}
    r1.trie_nfas=lambda fams,m,I=I,D=D,Fn=Fn:(I,D,Fn)
    V0,E,alph=r1.build_FN([fam],m,1)
    mr,langs,li,_=r1.explore(V0,E,alph,{'1':{'o1'},'0':{'o0'}})
    ntr=len({w[1] for w in names.values()})
    print(fam,'minDFA states',len(states),'locinj_viol',li,'maxruns',mr,flush=True)
