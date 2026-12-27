def U(n):
    a=[1<<((v+1)%n) for v in range(n)]
    b=[2,1]+[1<<v for v in range(2,n)]
    d=[0]+[1<<v for v in range(1,n)]
    return [a,b,d]
def G(n):
    a=[1<<((v+1)%n) for v in range(n)]
    b=[0,1]+[1<<v for v in range(2,n)]
    return [a,b]
def Wp(n):
    a=[1<<((v+1)%n) for v in range(n)]
    b=[2,1]+[1<<v for v in range(2,n)]
    e=[3,0]+[1<<v for v in range(2,n-1)]+[0]
    return [a,b,e]
def kill(n):
    # all restrictions S -> S cap D, D nonempty proper
    return [[(1<<v) if (D>>v)&1 else 0 for v in range(n)] for D in range(1,(1<<n)-1)]
def two(n): return [{0}]+[{1}]*(n-1)
def ident(n): return [{v} for v in range(n)]
