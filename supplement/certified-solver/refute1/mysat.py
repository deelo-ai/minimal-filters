"""Independent plain SAT check (no symmetry breaking) on the full determinisation."""
from pysat.solvers import Solver
from mymin import determinise
def sat_exists(D, cm, A, NC, k):
    top=[0]
    def nv(): top[0]+=1; return top[0]
    y=[[[nv() for _ in range(k)] for _ in range(A)] for _ in range(k)]
    z=[[nv() for _ in range(NC)] for _ in range(k)]
    r=[[nv() for _ in range(k)] for _ in range(len(D))]
    s=Solver(name='g4')
    for q in range(k):
        for a in range(A):
            s.add_clause(y[q][a])
            for i in range(k):
                for j in range(i+1,k): s.add_clause([-y[q][a][i],-y[q][a][j]])
        s.add_clause(z[q])
    s.add_clause([r[0][0]])
    for i,row in enumerate(D):
        for o in range(NC):
            if o not in cm[i]:
                for q in range(k): s.add_clause([-r[i][q],-z[q][o]])
        for a,j in enumerate(row):
            if j>=0:
                for q in range(k):
                    for q2 in range(k): s.add_clause([-r[i][q],-y[q][a][q2],r[j][q2]])
    res=s.solve(); s.delete(); return res
def sat_min(n,A,succ,col,init,NC,kmax=40):
    sets,D,cm=determinise(n,A,succ,col,init)
    for k in range(1,kmax+1):
        if sat_exists(D,cm,A,NC,k): return k,len(sets)
    return None,len(sets)
