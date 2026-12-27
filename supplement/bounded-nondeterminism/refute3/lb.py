from spec_min import *
import random
random.seed(1)
T=[0,1]; Rh={(0,1),(1,0)}; Rv={(0,0),(1,1)}
S=build_spec(1,1,T,Rh,Rv,0)
print('k0-1 states w/o symmetry fix:', exists_sim(S, 11))
