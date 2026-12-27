from split import maxof
def AB(mx,y):
    b=1<<y
    A=[frozenset(S for S in K if not S&b) for K in mx if not K[0]&b]   # K sorted by size: K[0]=bottom
    B=[frozenset(S&~b for S in K if S!=b) for K in mx if K[-1]&b]
    return maxof(A), maxof(B)
def excess(n,mx):
    return sum(len(a)+len(b) for a,b in (AB(mx,y) for y in range(n))) - n*len(mx)
