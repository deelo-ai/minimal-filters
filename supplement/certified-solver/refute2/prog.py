import sys, random, time
import mybrute; mybrute.LIMIT[0]=2_000_000
from cross2 import rand2
from mybrute import exact_min
for i in range(900, 915):
    t=time.time(); inst=rand2(random.Random(7919*i+3)); r=exact_min(*inst); print(i, r, round(time.time()-t,1), flush=True)
