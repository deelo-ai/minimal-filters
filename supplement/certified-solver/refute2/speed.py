import time, random, sys
from mybrute import *
for i in range(40):
    rng = random.Random(1000003 * i + 7)
    inst = rand_filter(rng)
    t=time.time(); r = exact_min(*inst); print(i, r, round(time.time()-t,2), flush=True)
