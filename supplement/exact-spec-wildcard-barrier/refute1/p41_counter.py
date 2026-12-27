# Counterexample to the summary phrasing of Prop 4.1 ("a test can only single out addresses inside small
# subcubes of dimension O(log m)"): with a 3-class act map (DFA-computable: all-zeros / all-ones / other),
# a clause with span = whole cube {0,1}^N gives literals to the two ANTIPODAL addresses 0^N, 1^N and BOT
# to every other address. Checked exactly: h = 2A + 1 (mu = 1/A), matching W1; the clause singles out
# addresses at Hamming distance N. (Its weakness is soundness, not presentability.)
import itertools, sys
sys.argv=[sys.argv[0]]
from w2_no import solve, T
N=int(3)
addrs=[''.join(x) for x in itertools.product('01',repeat=N)]
act={a:(1 if a=='0'*N else 2 if a=='1'*N else 0) for a in addrs}
cl=[('*'*N,['111',T[s0],T[s1]]) for s0 in (0,1) for s1 in (0,1)]
A,h,tau=solve(N,3,act,cl); print("N",N,"A",A,"B",3,"h",h,"tau*",tau,"predicted h=2A+1 =",2*A+1)
