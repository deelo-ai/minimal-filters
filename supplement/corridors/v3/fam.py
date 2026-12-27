from mu import pinj
def U(n):
    a=[(i+1)%n for i in range(n)]; b=list(range(n)); b[0],b[1]=1,0
    d=[-1]+list(range(1,n)); return [pinj(a),pinj(b),pinj(d)]
def G(n):
    a=[(i+1)%n for i in range(n)]; b=[-1,0]+list(range(2,n)); return [pinj(a),pinj(b)]
def two(n): return [1]+[2]*(n-1)
def idc(n): return [1<<i for i in range(n)]
