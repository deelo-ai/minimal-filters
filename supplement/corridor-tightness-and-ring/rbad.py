from split import maxof
def rbad(mx,y):
    b=1<<y
    A=[(K,frozenset(S for S in K if not S&b)) for K in mx if not K[0]&b]
    B=[(K,frozenset(S&~b for S in K if S!=b)) for K in mx if K[-1]&b]
    mA=set(maxof([a for _,a in A])); mB=set(maxof([c for _,c in B]))
    r=0
    for K in mx:
        if len(K)>=2 and K[-1]==K[-2]|b and not K[-2]&b:
            km=frozenset(S for S in K if not S&b)
            if km in mA and km in mB: r+=1
    return len(mA),len(mB),r
