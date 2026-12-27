def W(n, letters="abcd"):
    full=(1<<n)-1; L={}
    L['a']=[1<<((v+1)%n) for v in range(n)]
    L['b']=[2,1]+[1<<v for v in range(2,n)]
    L['c']=[3,0]+[1<<v for v in range(2,n)]
    L['d']=[0]+[1<<v for v in range(1,n)]
    L['e']=[3,0]+[1<<v for v in range(2,n-1)]+[0]
    return [L[x] for x in letters]
