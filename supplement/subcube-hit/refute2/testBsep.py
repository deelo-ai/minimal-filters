import sys, itertools
from lib import *
from fn import *
m, n = int(sys.argv[1]), int(sys.argv[2]); T = 2**(n+1)-1; Pmax=(3**(m+1)-1)//2
for fam in [x.split(',') for x in sys.argv[3:]]:
    F, ids = build(fam, m, n)
    col = [None]*F.nv; col[ids[('o',1)]]='A'; col[ids[('o',0)]]='R'
    S = Filt(F.nv, F.Y, F.E, col, F.V0); h = hnum(fam, m)
    low = sim_sat(S, h*T, 'sep'); k = h*T+1
    while not sim_sat(S, k, 'sep'): k += 1
    print(fam, 'h', h, 'T', T, 'min_sep', k, 'SAT(hT)', low, 'in range' if (not low and k <= h*T+Pmax+2) else 'VIOLATION', flush=True)
