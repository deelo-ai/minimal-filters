#!/bin/sh
# Reproduce the v2 computations (run from this folder). Total a few minutes, mostly G_6.
python3 crossval2.py 1 400
python3 crossval2.py 2 400
python3 -c "
from wn import W; import famsat2 as f2, famsat as f1
for n,c in [(4,[1,2,4,8]),(4,[1,2,2,2])]:
  print('W4',c,'k14',f2.run(W(4),1,c,14)[3],'k15',f2.run(W(4),1,c,15)[3])
print('W4 id unrestricted-family k14', f1.run(W(4),1,[1,2,4,8],14)[2])
print('W5 2c k30', f2.run(W(5),1,[1,2,2,2,2],30)[3])
print('Wp4 id k14', f2.run(W(4,'abe'),15,[1,2,4,8],14)[3], 'Wp4 2c k14', f2.run(W(4,'abe'),15,[1,2,2,2],14)[3])
print('Wp5 2c k30', f2.run(W(5,'abe'),31,[1,2,2,2,2],30)[3])
print('U4 2c unrestricted k14', f1.run(W(4,'abd'),15,[1,2,2,2],14)[2], 'U5 2c k30', f2.run(W(5,'abd'),31,[1,2,2,2,2],30)[3])
"
python3 batch.py W6; python3 batch.py Wp6
python3 un.py 5
python3 shapes.py 9
for n in 4 5; do python3 twoletter.py $n 2c; python3 twoletter.py $n id; done
python3 famsat.py "[[4,1,8,2],[0,2,1,8]]" 15 "[1,2,2,2]" 14
python3 killdown.py 4 7; python3 killdown.py 4 8
