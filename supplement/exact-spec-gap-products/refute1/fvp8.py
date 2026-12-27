import sys,time
from msearch import *
S = [{(1, 1, 0): True, (0, 0, 1): True, (0, 1, 0): False},
     {(1, 1, 1): True, (0, 1, 1): True, (1, 1, 0): True, (1, 0, 0): False, (1, 0, 1): False},
     {(1, 1, 1): True, (0, 1, 0): True, (0, 1, 1): True, (0, 0, 1): True, (1, 0, 0): False, (0, 0, 0): False},
     {(0, 1, 1): True, (1, 1, 0): True, (1, 1, 1): True, (1, 0, 1): True, (0, 0, 0): False, (0, 0, 1): False}]
A=S[int(sys.argv[1])]; k=int(sys.argv[2])
P=free_power2(A,2); cl=clique_of(P); t=time.time()
print('sample',sys.argv[1],'sepA',minsep(A),'chif %.3f'%chif(A),'|P|',len(P),'clique',len(cl),flush=True)
r=solve(P,k,cl,int(sys.argv[3]))
print('sample',sys.argv[1],'k',k,'SAT' if r else ('UNSAT' if r is False else 'TIMEOUT'),'%.1fs'%(time.time()-t),flush=True)
