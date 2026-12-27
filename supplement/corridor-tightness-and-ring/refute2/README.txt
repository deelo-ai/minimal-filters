Refuter #2 (conjC), own code. Commands (from this folder) and outputs:
ddmin2.c  : gcc -O2 -o ddmin2 ddmin2.c; ./ddmin2 2 26 1 > ddmin_bb.txt  (exact min of max(TB,B), B&B, row encoding)
            ./ddmin2 15 17 > full15_17.txt (full enumeration, no pruning)  -> min = 2^{n-1} for n<=19,21; FAIL n=20,22..26
ringnum.py  -> ringnum.txt : max(A,B) fails only for n<=6 (n<=300)
popigen2.py -> popigen2.txt: <a,b> = POPI_n, n<=10
ringsat.py n k -> ring45.txt, ring6.txt: min(G_n)=15,31,63 for n=4,5,6
poifam.py 4 300 1 -> poifam.txt : bound sound on random POI-closed families
phichk.py, hered.py : negative results (i),(ii) confirmed
lemY_sat.py n s : SAT search for valid PId family of size s with no good y (Lemma Y counterexample)
   -> lemY4.txt (n=4: FOUND at s=11), lemY5_22.txt (n=5: FOUND at s=22); n=5 s=16..20,24 timed out (600 s)
lemX_sat.py n s X : Sum_y(|maxA_y|+|maxB_y|) <= (n+1)|M| holds for n=3 (s<=6), n=4 (s<=15)
