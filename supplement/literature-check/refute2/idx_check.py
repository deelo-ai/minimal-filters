# Sanity check of the KLS/Thm5(a) "k >= index" shortcut and the one-DFA-vs-NFA mixed case:
# random NFA A0, DFA A1 (disjoint after pruning), brute-force min complete separating DFA,
# compare with minimal complete DFA size of L(A1) and of complement L(A0).
import itertools, random, sys
S=(0,1)
def nfa_rand(n,p):
    d={(q,a):[r for r in range(n) if random.random()<p] for q in range(n) for a in S}
    F={q for q in range(n) if random.random()<0.4}
    return n,d,F
def dfa_rand(n):
    d={(q,a):[random.randrange(n)] for q in range(n) for a in S}
    F={q for q in range(n) if random.random()<0.4}
    return n,d,F
def det(A):  # subset construction -> complete DFA (frozenset states)
    n,d,F=A; s0=frozenset([0]); st={s0:0}; Q=[s0]; tr={}; i=0
    while i<len(Q):
        X=Q[i]; i+=1
        for a in S:
            Y=frozenset(r for q in X for r in d[(q,a)])
            if Y not in st: st[Y]=len(Q); Q.append(Y)
            tr[(st[X],a)]=st[Y]
    acc={st[X] for X in Q if X&F}
    return len(Q),tr,acc
def minsize(D):
    n,tr,acc=D
    P={q:(q in acc) for q in range(n)}
    while True:
        sig={q:(P[q],)+tuple(P[tr[(q,a)]] for a in S) for q in range(n)}
        ids={};newP={q:ids.setdefault(sig[q],len(ids)) for q in range(n)}
        if len(set(newP.values()))==len(set(P.values())): return len(set(newP.values()))
        P=newP
def inter_empty(D,A,want_acc_D,want_acc_A):
    # exists word w with (w in L(D))==want_acc_D and w in L(A)?  D complete DFA, A NFA
    n,tr,acc=D; m,d,F=A
    start=(0,frozenset([0])); seen={start}; st=[start]
    while st:
        q,X=st.pop()
        if ((q in acc)==want_acc_D) and (X&F): return False
        for a in S:
            nx=(tr[(q,a)],frozenset(r for x in X for r in d[(x,a)]))
            if nx not in seen: seen.add(nx); st.append(nx)
    return True
def min_sep(A0,A1,cap):
    for k in range(1,cap+1):
        for trv in itertools.product(range(k),repeat=2*k):
            tr={(q,a):trv[2*q+a] for q in range(k) for a in S}
            for accm in range(1<<k):
                acc={q for q in range(k) if accm>>q&1}
                D=(k,tr,acc)
                if inter_empty(D,A1,False,True) and inter_empty(D,A0,True,True): return k
    return None
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
bad=0;tested=0
for t in range(300):
    A0=nfa_rand(random.randint(1,3),0.35); A1=dfa_rand(random.randint(1,3))
    D0=det(A0); D1=det(A1)
    # disjointness check
    if not inter_empty(D1,A0,True,True): continue
    i1=minsize(D1); i0=minsize(D0)  # complement has same min size
    ms=min_sep(A0,A1,min(i1,i0))
    tested+=1
    if ms is None or ms>min(i1,i0): bad+=1; print("VIOLATION",A0,A1,ms,i1,i0)
print("tested",tested,"violations",bad)
