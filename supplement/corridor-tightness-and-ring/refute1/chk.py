from pid import valid, restrict
def S(s): return sum(1<<int(c) for c in s)
def K(*a): return frozenset(S(x) for x in a)
n=4
M=[K('0','01','012'),K('0','02','023'),K('0','03','013'),K('1','12'),K('2','23'),K('3','13'),K('123'),K('0123')]
print("phi family valid",valid(4,range(1,16),M),"size",len(M),"phi",sum(min(len(k),2) for k in M))
# Lemma Y at n=3 counterexample
n=3
M3=[K('2','12'),K('1','01'),K('0','02'),K('012')]
print("n3 family valid",valid(3,range(1,8),M3))
def maxfam(F):
    F=set(F); return [X for X in F if not any(X<Y for Y in F)]
def AB(M,y,n):
    A=set();B=set()
    for k in M:
        bot=min(k,key=lambda s:bin(s).count('1')); top=max(k,key=lambda s:bin(s).count('1'))
        if not bot>>y&1: A.add(frozenset(s for s in k if not s>>y&1))
        if top>>y&1: B.add(frozenset(x for x in (s&~(1<<y) for s in k) if x))
    return maxfam(A),maxfam(B)
for y in range(3):
    a,b=AB(M3,y,3); print("y",y,len(a),len(b),"|M|",len(M3))
