from msep import *
A = {(1,1,0): True, (0,0,1): True, (0,1,0): False}
s,_ = minsep(plain(A), [0,1], [0]); print('sep(A)', s, flush=True)
P = perfectpow(A, 2, 2)
s2, d = minsep(P, [0,1,2,3], [0,1], lo=2); print('perfect sep(D2 A)', s2, 'words', len(P), flush=True)
