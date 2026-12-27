from math import comb
import sys
def compose(f,g): # f then g ; maps as tuples with -1 = undefined
    return tuple(-1 if f[i]<0 else g[f[i]] for i in range(len(f)))
def isOP(f,n):
    dom=[i for i in range(n) if f[i]>=0]
    if len(dom)<=2: return True
    img=[f[i] for i in dom]
    # cyclic sequence img must be cyclically increasing: number of descents (cyclic) <=1
    d=sum(1 for i in range(len(img)) if img[i]>img[(i+1)%len(img)])
    return d==1
for n in range(2,int(sys.argv[1])+1):
    a=tuple((i+1)%n for i in range(n)); b=tuple([-1,0]+list(range(2,n)))
    idt=tuple(range(n)); seen={idt}; fr=[idt]
    while fr:
        nf=[]
        for f in fr:
            for g in (a,b):
                h=compose(f,g)
                if h not in seen: seen.add(h); nf.append(h)
        fr=nf
    allop=all(isOP(f,n) for f in seen)
    # words
    def word(ws):
        f=idt
        for c in ws: f=compose(f,a if c=='a' else b)
        return f
    cp=lambda p: 'a'*(n-p)+'b'+'a'*p
    w=''.join(cp(p) for p in range(n-1))+'a'
    print(n,len(seen),1+n*comb(2*n,n)//2,allop, word(w)==tuple([-1]+list(range(1,n))))
