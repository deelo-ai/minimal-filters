import sys; sys.path.insert(0,'.')
from pspace import det, distinguish, dfa_sat
for m in [1,2]:
    d={}; col={'z':0,'o0':0,'o1':1}
    def add(u,y,v): d.setdefault((u,y),set()).add(v)
    for a in '012': add('z',a,'z'); add('z',a,(1,a))
    for i in range(1,m+1):
        for a in '012':
            col[(i,a)]=0
            if i<m:
                for b in '012': add((i,a),b,(i+1,a))
            add((i,a),('q1',i),'o1' if a=='1' else 'o0'); add((i,a),('q2',i),'o1' if a=='2' else 'o0')
    Y=sorted({y for _,y in d},key=str); order,tr=det(d,frozenset(['z']),Y); inc,out=distinguish(order,tr,col,Y)
    k=1
    while not dfa_sat(order,tr,out,Y,k): k+=1
    print('ternary m',m,'|V|',len(col),'cells',len(order),'min',k,'3^m+1',3**m+1)
