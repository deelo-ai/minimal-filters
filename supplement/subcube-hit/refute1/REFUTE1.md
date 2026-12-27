# Refuter #1 for track sso-upper: line-by-line check, and a stronger lower bound

All code in this folder is mine, written from scratch (`pspace.py`, `checkF.py`, `checkD.py`, `checkA.py`).

## Main finding: SSO-PFDM-DEC with binary k is PSPACE-hard (2 colours suffice)

This supersedes Theorem D (DP-hardness). Theorem D is correct, but it is no longer the best
lower bound. The headline "first lower bound beyond NP, not in NP unless NP = coNP" becomes
"PSPACE-hard, so not in NP unless NP = PSPACE". Through Theorem C(i), DISJOINT-SEP with
binary k is PSPACE-hard as well.

**Reduction from DFA-INTERSECTION-NONEMPTINESS (Kozen 1977, PSPACE-complete).** The input is
a list of complete DFAs D_1..D_r over Σ, with D_i = (Q_i, s_i, δ_i, A_i). Put M = ∏|Q_i|, pick
n with T := 2^{n+1} − 1 > M + 2 (so n = O(Σ log|Q_i|)), and build the filter F:

* *Phase 1.* The vertices are (P,i,q) for q ∈ Q_i, with V_0 = {(P,i,s_i)}. Each letter a ∈ Σ
  acts as δ_i in each component. On the letter $, (P,i,q) goes to C(i,f,0) if q ∈ A_i and to
  C(i,n,0) otherwise. The vertices (P,1,q) also go to λ_0 on $.
* *Depth-0 letters.* For each j there are letters g_j and d_j. On g_j, component j goes to
  n and every other component goes to f. On d_j, component j goes to n and every other
  component stays where it is. λ_0 has self-loops on g_j and d_j.
* *Trie (depth e = 0..n).* On the bits 0 and 1, C(i,x,e) goes to C(i,x,e+1). The letter t_i
  sends C(i,f,e) to o_1 and C(i,n,e) to o_0. The depth markers λ_e, the registers R(e,j,c)
  and the letters K, κ_e, ρ_j are exactly as in Theorem B of the track.
* *Colours.* o_1 has colour 1. Every other vertex, o_0 included, has colour 0.

Every non-empty cell is one of three kinds: a phase-1 tuple (colour 0); a depth cell
{λ_e} ∪ {R(e,j,v_j)} ∪ {C(i,x_i,e) : i ≤ r} for a tuple x ∈ {f,n}^r; or a sink. After t_i,
κ or ρ_j a cell holds exactly one sink, because a cell holds one vertex per component, one λ
and one register bit per j. So F is SSO. Its size is polynomial.

**Reachable depth-0 tuples.** Write x(w) for the tuple reached by w$. With the letters
g_j and d_j the reachable set is X = {x(w) : w ∈ Σ*} ∪ {x : x has at least one n}. The
letter g_j reaches the tuple with a single n at position j, and the d's then reach every
tuple with more n's. The d's never remove an n. The all-f tuple lies in X iff some w is
accepted by every D_i. So N_post := |X| = 2^r − 1 + b, where b = [∩ L(D_i) ≠ ∅].

**Lower bound (fooling set, no Bad needed).** Take two depth cells with different (e, v, x).
If the depths differ, κ_e separates them. If v differs at j, ρ_j separates them. If x differs
at i, t_i separates them (o_1 against o_0). In each case one letter takes both cells to
non-empty cells of different outputs. No deterministic simulator state can serve two such
cells, so min(F) ≥ T·N_post.

**Upper bound.** Det(F) restricted to its reachable non-empty cells is a deterministic
simulator. So min(F) ≤ #cells ≤ T·N_post + M + 2.

**Threshold.** Put k = T·2^r − 1. If b = 0, then min ≤ T(2^r − 1) + M + 2 ≤ k, because
T > M + 2. If b = 1, then min ≥ T·2^r > k. Hence (F, k) is a YES instance iff
∩ L(D_i) = ∅. Since PSPACE is closed under complement, SSO-PFDM-DEC with binary k is
PSPACE-hard, already with 2 colours. ∎

**Machine check at full size** (T > M + 2, the threshold regime). The check needs no SAT: the
lower bound asserts that the depth cells number exactly T·N_post and are pairwise separated by
a single letter; the upper bound is the cell count of Det(F); SSO is asserted on every cell.
```
python3 pspace.py gap 2 1000          -> gap regime verified: instances with nonempty intersection 724 empty 276 ; min<=T*2^r-1 iff intersection empty, in every case
TWO=1 python3 pspace.py gap 3 600     -> ... nonempty 426 empty 174 ; ... in every case   (2 colours)
```
Exact DFA-SAT minima (Bad-free encoding, n = 0, T = 1): `python3 pspace.py exact 11 6 0` gives
min = 6 when b = 1 and 5 when b = 0. `TWO=1 ... exact 11 4 0` gives 5 and 4. These lie inside
[T·N_post, #cells] (outputs in run_exact_*.txt).

**Literature.** I searched the arXiv API for "combinatorial filter" (no result on SSO
hardness) and for "separating DFA" with PSPACE (no hits). The team paper, Cor. `cor:sso` and
§`sec:open` item 3, records only "NP-hard, in NEXP". I believe the result is new relative to
both the team and the track. The idea is folklore in spirit: it counts reachable product
states, as in the PSPACE-hardness of minimising an intersection of DFAs.

## Verdicts on the track's claims (summary; details in the structured output)

* C: correct. One edge case fails: |C| = 1 gives b = 0 and min_sep = 1 ≠ max(min, 2). The
  fix is b ≥ 1.
* B: correct as I re-derived it line by line. It is not machine-checked in the regime T > P_max + 1.
* D: correct, and the gadget passes my own brute force on 368 DNFs. It is strongly superseded
  by the PSPACE-hardness above, so its significance claims are overstated.
* E: valid as a barrier. It is soft; I did not verify the claim that no algorithm is known.
* A: correct. My own SAT confirms ternary min = 4 and 10 for m = 1, 2.
* F(i): reproduced exactly by `checkF.py`: a unique 4-cover with member {2}; the best MIS-only
  cover has 5; dfa_sat(3) = False and dfa_sat(4) = True.
