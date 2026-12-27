import sys
sys.path.insert(0,'..')
from revnexp2 import *
from pfdm import check_simulator
def moore_min(Dt,Do,letters):
    part={i:str(Do[i]) for i in range(len(Do))}
    while True:
        sig={i:(part[i],tuple(part[Dt[i][z]] for z in letters)) for i in part}
        ids={}; new={i:ids.setdefault(sig[i],len(ids)) for i in part}
        if len(set(new.values()))==len(set(part.values())): return len(set(new.values()))
        part={i:str(new[i]) for i in new}
if __name__=="__main__":
  fam=["0","1"]; m=1; n=5
  M=min_dfa_of(fam,m); W=build_world(M,n); h,S=min_hitting(fam,m)
  Dt,Do,q0,st=build_D(W,S)
  print('|D|',len(st),'moore-min',moore_min(Dt,Do,W['letters']))
  print(check_simulator(Dt,Do,q0,W['V0'],W['delta'],W['letters'],W['col'])[:2])
