from mu import pinj
def rot(n): return pinj([(i+1)%n for i in range(n)])
def models(n):
    R=rot(n)
    allres=[pinj([a if (D>>a)&1 else -1 for a in range(n)]) for D in range(1,(1<<n)-1)]
    notz=pinj([-1]+list(range(1,n)))
    onlyz=pinj([0]+[-1]*(n-1))
    return {
     'rot+allres':[R]+allres,
     'rot+notzero':[R,notz],
     'rot+notzero+zero':[R,notz,onlyz],
     'line_LR':[pinj([i-1 if i>0 else -1 for i in range(n)]),pinj([i+1 if i<n-1 else -1 for i in range(n)])],
    }
