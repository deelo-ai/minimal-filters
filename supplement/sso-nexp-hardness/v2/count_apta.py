import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sso_red import build
from test_red import rand_inst
from apta_sat import apta
for l,T in [(1,1),(1,2),(2,1),(2,2)]:
    A, Forb, Bad = rand_inst(l, T, 1, 0.3, 0.15, 0)
    F,k,_ = build(l,T,A,Forb,Bad)
    print(l,T,k,len(apta(F)[0]))
