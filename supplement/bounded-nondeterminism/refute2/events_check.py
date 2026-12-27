# Independent check of the block-increment criterion and (*h)/(*v): for all u,u' in Sigma^B,
# not Hadj(u,u') <=> some event of E_h \ {Top_h} holds (same for v).
import itertools, sys
def run(b,beta):
    q=2**b; B=2*beta
    def val(z):
        v=0
        for x in z: v=v*q+x
        return v
    def g(z,j): # j 0-indexed; 1 iff all later blocks are 1^b
        return int(all(z[jj]==q-1 for jj in range(j+1,beta)))
    bad=0; cnt=0
    for u in itertools.product(range(q),repeat=B):
        xu,yu=u[:beta],u[beta:]
        for u2 in itertools.product(range(q),repeat=B):
            x2,y2=u2[:beta],u2[beta:]
            hadj = val(y2)==val(yu) and val(x2)==val(xu)+1
            vadj = val(x2)==val(xu) and val(y2)==val(yu)+1
            evh = any(u[j]!=u2[j] for j in range(beta,B)) or any(x2[j]!=(xu[j]+g(xu,j))%q for j in range(beta)) or all(c==q-1 for c in xu)
            evv = any(u[j]!=u2[j] for j in range(beta)) or any(y2[j]!=(yu[j]+g(yu,j))%q for j in range(beta)) or all(c==q-1 for c in yu)
            cnt+=1
            if evh != (not hadj) or evv != (not vadj): bad+=1
    print(f'b={b} beta={beta}: pairs {cnt}, violations {bad}')
for b,beta in [(1,1),(1,2),(1,3),(2,1),(2,2),(3,1),(1,4),(3,2)]:
    run(b,beta)
