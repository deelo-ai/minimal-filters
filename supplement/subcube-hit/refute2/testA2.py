import sys, random, time
sys.argv=['x','1','2','0','0']
from lib import *
exec(open('testA.py').read().split('for m in (1,2,3):')[0])
from testB2 import cover_to_dfa_check
