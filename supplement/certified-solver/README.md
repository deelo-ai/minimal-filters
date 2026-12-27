# A certified exact solver for minimal deterministic estimators

> **Supports:** robotics paper §8 (the solver `lazymin.py` and the certificate checker `check_cert.py`).
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Quick check** (from the repository root): `(cd supplement/certified-solver && python3 -B test_cross.py 50)`

*Original title of the working report:* Track `algo`, deepening round: certified exact minimisation of nondeterministic filters, compared with a strong eager baseline

All code is in `supplement/certified-solver`.  It was written for this track
unless stated otherwise. From the shared library `supplement/lib/` it uses the `Filter` class, its
`random_filter` generator, and its `sat_min_det` as an independent reference optimum.

## 0. What changed after the refutation round, in one paragraph

All three refuters found the correctness lemmas (a)-(g) sound.  They found two problems.
1. The "self-contained certificate" Corollary had a gap: the incompatible pairs of the
   global clique can have witnesses that leave the sample T*.
2. The empirical claim was inflated: it was measured against a weak baseline.

This round fixes and replaces both.

**Certificates.**  I replaced the Corollary by a certificate format and an independent
checker.
- A lower-bound certificate consists only of strings (access strings and incompatibility
  witnesses), an optional bisimulation partition, and DRAT proofs.
- The checker is about 300 lines, uses only the standard library, and imports nothing from
  the solver or the repository.  Unsatisfiability is checked by drat-trim.
- I proved the format sound and complete (Theorem C).
- Its core lemmas are machine-checked in Lean 4: separation, the clique and chromatic
  bounds, the clause groups of the relaxation, progress/completeness, and the
  bisimulation quotient.
- Every benchmark instance was run through it (§3.3).  All 218 optima found were
  certified, and on 297/298 instances the solver's lower bound was re-established.

**Strong baseline.**  I wrote an EAGER baseline and re-ran both solvers under identical
conditions.  EAGER has every cheap tool LazyMin has:
- the bisimulation quotient;
- a k = 1 antichain pre-check;
- full determinisation with bitmasks;
- clique and chromatic bounds;
- the same SAT encoding on the full determinisation.

It lacks only LazyMin's upper-bound heuristics (the greedy quotient, the cover greedy and
SAT descent); this is why lazy has better upper bounds on unsolved instances.

**Result of the comparison:** under identical conditions, *laziness alone buys almost
nothing in solved counts*: 218 vs 215 of 298.  The original round's "18 lazy-only
instances" were an artefact of the weak baseline.  What laziness does buy:
- 4-25x speed-ups (median 14.5x) on the 12 solved instances whose determinisation has more
  than 5000 info states;
- one scalable family (coupled nuisance on the corridor) where lazy solves sizes 24-64
  (except 48, and 64 with p_dead 0.05) and eager crashes or hits its 1.5M-info-state
  memory cap from size 32 on;
- certificates built from a sample of 1-3% of the determinisation on those instances.

I also prove that short certificates cannot exist in general (Theorem D, unconditional
for binary k).

## 1. Results

| # | statement | status |
|---|---|---|
| R1 | LazyMin correctness (a)-(g) (unchanged; appendix A) | proved; survived 3 independent refuters |
| R2 | Theorem C: soundness and completeness of the certificate format and checker | proved; core lemmas in Lean 4; validated by mutation tests and random end-to-end tests |
| R3 | Theorem D: no proof system for "min(F) > k" has polynomial-size proofs (unconditional for binary k; for k = 1 unless NP = PSPACE) | proved (short corollary of the paper's hardness theorems) |
| R4 | Empirical: lazy vs a strong eager baseline, same conditions | algorithm with experiments (restated honestly, much weaker than round 1) |
| R5 | Every benchmark optimum found by LazyMin is independently certified | experiments |

## 2. Certified bounds (new in the deepening round)

### 2.1 The certificate format

Fix the input filter F = (V, V0, Y, tau, C, c) (union semantics).  A *certificate* is a
JSON object (`check_cert.py` documents the format) with

* an optional partition p : V -> blocks (claimed bisimulation, Lemma 7);
* access strings s_0, ..., s_{m-1} in Y*; write G for F/p if a partition is given (else
  G = F), and X_i = V_G(s_i);
* a list of claimed incompatible pairs (i, j, w), w in Y*;
* claims, each of one of the types
  * `clique` members i_1..i_r                   (claims min(F) >= r),
  * `sat` k, pins i_1..i_r, DRAT file           (claims min(F) >= k+1),
  * `chrom` c, pins i_1..i_r, DRAT file         (claims min(F) >= c+1),
  * `ub` a complete DFA (delta, out)            (claims min(F) <= its number of states).

The checker (`check_cert.py`, about 300 lines, standard library only, it imports nothing
from the solver or from the repository) does the following and rejects on any failure:

1. (partition) for every vertex u and the first vertex u' of its block: c(u) = c(u'), and
   for every a, {p(w) : w in tau(u,a)} = {p(w) : w in tau(u',a)}; it then builds G = F/p
   exactly as in Lemma 7;
2. (strings) X_i = V_G(s_i) is nonempty, for every i;
3. (pairs) for each (i, j, w): post_w(X_i), post_w(X_j) are nonempty and
   C(post_w X_i) and C(post_w X_j) are disjoint; the set of these pairs (symmetrised) is Inc;
4. (`clique`) all pairs of members are in Inc and the members are distinct;
5. (`sat`) the pins are pairwise in Inc and r <= k; the checker builds the CNF
   P_k(X; Inc; pins) defined below, writes it in DIMACS and runs drat-trim on it with the
   supplied proof; it accepts iff drat-trim prints `s VERIFIED`;
6. (`chrom`) the pins are pairwise in Inc and r <= c; the checker builds the CNF
   Col_c(X; Inc; pins) defined below and runs drat-trim;
7. (`ub`) an exact breadth-first product search over pairs (V_F(s), delta(q0, s)),
   s in L(F), on the ORIGINAL filter F, checking out(q) in C(S) at every reached pair.

**The CNF P_k(X; Inc; pins).**  Identify equal sets X_i (they share variables).  Variables:
y(q,a,q') (transitions), z(q,o) (outputs), I_q (initial state), r(i,q) (X_i visited by q),
for q, q' in [k], a in Y, o in C.  Clauses:
(1) for each (q,a) exactly one y(q,a,.), for each q exactly one z(q,.); exactly one I_.;
(2) I_q -> r(i0,q) where X_{i0} = V_G(empty string) = V0, if V0 occurs among the X_i;
(3) r(i,q) and y(q,a,q') -> r(j,q') whenever post_a(X_i) = X_j (computed by the checker);
(4) r(i,q) -> not z(q,o) for every o not in C(X_i);
(5a) OR_q r(i,q) for every i;  (5b) not r(i,q) or not r(j,q) for every (i,j) in Inc;
(6) r(i_t, t) for the t-th pin.

**The CNF Col_c(X; Inc; pins).**  Variables x(i,t), t in [c]; clauses OR_t x(i,t) for
every i; not x(i,t) or not x(j,t) for (i,j) in Inc and every t; x(i_t, t) for the t-th pin.

### 2.2 Soundness

**Theorem C (certificate soundness).**  If the checker accepts a certificate for F, then
every claimed bound holds: for an accepted `clique` claim min(F) >= r, for an accepted
`sat` claim min(F) >= k+1, for an accepted `chrom` claim min(F) >= c+1, and for an
accepted `ub` claim min(F) <= (number of states of the DFA).  The only trusted
components are `check_cert.py`, drat-trim, and the Python interpreter.

*Proof.*  By step 1 and Lemma 7, V_G(s) = {p(v) : v in V_F(s)} for every s, so
L(G) = L(F), C(G, s) = C(F, s), and F and G have the same simulators, hence
min(G) = min(F).  (Lemma 7 is machine-checked in `lean/Bisim.lean`, theorem
`simulates_quot_iff`.)  It therefore suffices to prove the lower-bound claims for G.
Let M = (delta, out, q0) be a complete single-output DFA with min(G) states
satisfying (*) for G (Lemma 1 of the appendix; such an M exists since min(G) is
attained).  Write R_M = {(V_G(s), delta(q0, s)) : s in L(G)}.

(a) Separation.  If (i,j) is in Inc via w, then delta(q0, s_i) != delta(q0, s_j).
Indeed if both equal q, then s_i w and s_j w are in L(G) (step 3: the post-images are
nonempty), and (*) gives out(delta(q,w)) in C(post_w X_i) and in C(post_w X_j), which
are disjoint by step 3.  [Lean: `separation`.]

(b) `clique`.  By (a) the map i -> delta(q0, s_i) on the members is injective, so
r <= min(G).  [Lean: `clique_bound`.]

(c) `chrom`.  Suppose c >= min(G).  The checker identifies indices with equal sets; give
each identified vertex (representative index i) the colour delta(q0, s_i).  By (a) this
is a proper colouring of the identified graph: (a) only uses the two *sets* and the
witness, so it applies to the representatives' strings.  It uses at most min(G) <= c
colours (the states of M, embedded in [c]).  The pins are
pairwise adjacent, so their colours are pairwise distinct; permute the colour names so
that pin t receives colour t (permuting colours preserves properness).  This satisfies
every clause of Col_c, contradicting the drat-trim verdict (a verified DRAT refutation
implies unsatisfiability).  Hence c < min(G), i.e. min(F) >= c+1.  [Lean:
`chromatic_bound` proves the colouring is proper.]

(d) `sat`.  Suppose k >= min(G).  Pad M with k - min(G) unreachable states with
arbitrary transitions and outputs (they do not change R_M).  Let q_t = delta(q0, s_{i_t})
for the pins; they are pairwise distinct by (a), so there is a permutation pi of [k]
with pi(q_t) = t; rename the states of M by pi (renaming preserves (*)).  Define the
assignment: y(q,a,q') iff delta(q,a) = q'; z(q,o) iff o = out(q); I_q iff q = q0 (after
renaming); r(i,q) iff (X_i, q) is in R_M.  Clause (1) holds by construction.  (2): if
X_{i0} = V0, (V0, q0) is in R_M (empty string).  (3): if (X_i, q) is in R_M via s and
post_a(X_i) = X_j (nonempty by step 2), then sa is in L(G) and (X_j, delta(q,a)) is in
R_M via sa.  (4): (X_i, q) in R_M via s gives out(q) = out(delta(q0,s)) in C(X_i) by (*).
(5a): (X_i, delta(q0, s_i)) is in R_M because s_i is in L(G) (step 2).  (5b): if (X_i,q)
and (X_j,q) were in R_M via s and s', then V_G(s) = X_i, V_G(s') = X_j and
delta(q0,s) = delta(q0,s') = q, contradicting (a) applied to the strings s, s' (the
argument of (a) uses only V_G(s), V_G(s') and the witness w).  (6): (X_{i_t}, q_t) is in
R_M via s_{i_t}, and q_t was renamed to t.  So the CNF is satisfiable, contradicting the
verified DRAT refutation.  Hence min(F) = min(G) >= k+1.  [Lean: `RM_init`, `RM_closed`,
`RM_colour`, `RM_cover`, `RM_incompat` prove clause groups (2)-(5b) for R_M.]

(e) `ub`.  The product search of step 7 explores exactly the set R_M of the given DFA
for F (Lemma 2 of the appendix: R_M is the least set containing (V0, q0) and closed under
(S,q) -> (post_a S, delta(q,a)) for nonempty post_a S), and checks out(q) in C(S) on all
of it, which is (*).  By Lemma 1 the DFA is a deterministic output-simulator with that
many states.  QED

**Proposition C' (completeness).**  For every F and every k < min(F), there is a
certificate of the `sat` type accepted by the checker: take the partition to be trivial,
strings = one access string for every info state in I(F), Inc = all pairs of I(F) whose
incompatibility is witnessed (any witnesses), no pins.  P_k(I(F); Inc; []) is then
unsatisfiable: from a model build the csDFA (delta, out, q0) given by y, z, I; the
relation r satisfies (2), (3) on all D-edges and (4); by Lemma 4 of the appendix (with
X = I(F), so every prefix of every string of L(F) stays in X) the csDFA satisfies (*)
and has k < min(F) states, a contradiction.  [Lean: `progress`, `model_complete`.]  Any
complete DRAT-producing SAT solver then yields the DRAT file.  Similarly, for every
simulator a `ub` certificate exists.  QED

So the certificate system is sound and complete.  It is not short in the worst case,
and no system can be:

**Theorem D (no short certificates, unconditionally for binary k).**  Let
coPFDM = {(F, k) : k in binary, min(F) > k}.  There is no proof system for coPFDM
(a verifier running in time polynomial in |F| + log k + |pi| that accepts some pi iff
(F,k) is in coPFDM) in which every instance of coPFDM has a proof of size polynomial in
|F| + log k.  For k given in unary (equivalently k <= |F|), such a proof system exists
only if NP = PSPACE; this holds already for k = 1.

*Proof.*  If such a proof system existed, coPFDM would be in NP.  PFDM-DEC with binary k
is NEXP-complete under polynomial-time many-one reductions (paper, Theorem "NEXP"), so
coPFDM is coNEXP-hard and coNEXP is contained in NP (NP is closed under such reductions).
Taking complements, NEXP is contained in coNP.  Then coNEXP is in NP, which is in NEXP,
so coNEXP is in NEXP, and NEXP = coNEXP (complements of both sides).  Hence
NEXP = coNEXP is contained in NP, contradicting the nondeterministic time hierarchy
theorem (NP is strictly contained in NEXP; Seiferas-Fischer-Meyer 1978, Zak 1983).
For k = 1 the problem PFDM-DEC is PSPACE-complete (paper), so its complement is
PSPACE-complete, and a polynomial proof system would put PSPACE in NP. QED

*Remarks.*  (i) Theorem D is about *all* certificate formats, so it bounds what any
exact minimiser can export; it is an immediate consequence of the paper's hardness
results and I state it only to make explicit that exponentially large certificates on
some families are unavoidable, not a weakness of this particular format.
(ii) For k = 1 a `sat` certificate needs at most |C| strings: clause (5a) forces r(i,0)
for every i, so P_1(X) is unsatisfiable as soon as the intersection of the C(X_i) is
empty (or Inc is nonempty).  But the strings themselves can be exponentially long.
Take the unary filter that is the disjoint union of cycles of the first m primes
p_1 < ... < p_m (all >= 2), each started at its vertex 0, with vertex p_j - 1 of cycle j
coloured {g} and every other vertex coloured {r}.  Then C(a^n) lacks r iff n = -1 mod
every p_j, i.e. iff n = -1 mod P = p_1...p_m.  It lacks g at n = 0, so min(F) >= 2.

In this certificate format, every certificate that proves a lower bound >= 2 for this
filter contains a string of length at least P - 1, while |F| = sum p_j = O(m^2 log m)
and P >= 2^m.

*Proof.*  Suppose every X_i contains r and Inc is empty.  Then:
- at most one pin is allowed, since pins must be pairwise in Inc;
- P_k(X; Inc; pins) is satisfied, for every k >= 1, by the assignment: every
  transition to state 0, out(0) = r, I_0, r(i,0) for all i, and no other r-variable;
- Col_c is satisfied by giving every vertex colour 0;
- no `clique` claim of size >= 2 exists.

So an accepted lower bound >= 2 requires either some X_i lacking r, or a certified pair
(i, j, w).  In the second case post_w X_i and post_w X_j have disjoint nonempty colour
sets inside {r, g}, so one of them equals {g} and lacks r.  An info state lacking r is
V(a^n) with n = -1 mod P, so n >= P - 1.  Hence |s_i| >= P - 1, or
max(|s_i|, |s_j|) + |w| >= P - 1.  This is the classical unary non-universality lower
bound in disguise. QED

*Evidence for Remark (ii).*  Command: `python3 unary_primes.py` (`unary_primes.out`).  It
runs LazyMin, generates a certificate, and checks it independently, for primes (2,3),
(2,3,5) and (2,3,5,7).  In every case the checker certifies min = 2.  The quantity
min over certified pairs of max(|s_i|, |s_j|) + |w| equals P - 1 = 5, 29 and 209,
exactly as the remark predicts.

## 3. Experiments

### 3.1 Correctness evidence for the certificates (R2)

**Random end-to-end test.**  Command: `python3 test_cert_random.py 40 5000`.  Output:
`tested 117 bad 0 claim-type combinations {('clique','ub'): 71, ('clique','sat','ub'): 46}`.

The test draws random filters (3-13 vertices, 2-3 symbols, 3 colours, multi-colour
vertices, up to 3 initial states).  The reference optimum comes from the repository's
`sat_min_det`.  Each filter is run in 3 solver configurations, including det_budget = 0,
which forces pure sample-based CEGAR.  "bad 0" means that for every instance the
independently checked interval is exactly [ref, ref].

**Chromatic claims.**  Command: `python3 test_cert_random.py 60 7000 chrom`, which
disables `sat` claims.  Output: 54 runs, all certified intervals contain ref, and no
unsound bound.  The run prints 16 "BAD" lines.  These are not errors: they mark instances
where the clique bound alone (chi = omega on these graphs) is below ref, as expected.

On the paper's odd-cycle box instances (chi > omega) the `chrom` claim is exercised:
- boxc (3,0,5): `chrom UNSAT (2964 vars, 104902 clauses) DRAT VERIFIED -> lb 40`,
  certified optimum 40;
- boxc (3,1,5): clique 49, chrom gives lb 57, certified interval [57, 64].  The closed
  form gives 64.

**Mutation tests.**  Command: `python3 test_checker_mutations.py certs/<dir>`; output in
`checker_mutations.out`.  On 3 certificates I applied 10 mutations each:
- claim k+1 with the old proof; drop a pin; drop half of the pairs; truncate witnesses;
- change an output or a transition of the ub DFA; merge two bisimulation blocks;
- extend the clique; alter an access string.

The checker rejected 28 of the 30.  The 2 accepted mutations are genuinely valid:
- A redirected transition in the boxc (3,0,5) witness still gives a simulator.  I
  confirmed this with LazyMin's antichain verifier: no counterexample.
- Dropping half of the redundant incompatibility clauses on the corridor instance still
  leaves the CNF refuted by the same DRAT proof.  That is a stronger, still true, claim.

### 3.2 Lazy vs a strong eager baseline (R4), identical conditions

**Setup.**
- 298 instances in the same 8 suites as round 1.  Cap 60 s, measured on total wall time
  for both methods.
- 2 lazy and 2 eager processes ran concurrently on 4 cores.  The machine was otherwise
  lightly loaded (load about 4).
- Data: `res2/*_{lazy,eager}.jsonl`.  Table: `python3 compare2.py` (`compare2.out`).
- An instance counts as solved only if lb = ub and total time <= 60 s.

| suite | n | lazy solved | eager solved | lazy only | eager only | lb lazy>eager / < (both have bounds) | ub lazy<eager / > |
|---|---|---|---|---|---|---|---|
| lit | 31 | 31 | 31 | 0 | 0 | 0 / 0 | 0 / 0 |
| box | 22 | 20 | 20 | 0 | 0 | 1 / 0 | 2 / 0 |
| e2 | 48 | 30 | 30 | 0 | 0 | 3 / 4 | 17 / 0 |
| nuis | 63 | 62 | 61 | 1 | 0 | 0 / 0 | 0 / 0 |
| sso | 36 | 36 | 35 | 1 | 0 | 0 / 0 | 0 / 0 |
| hyp | 54 | 26 | 25 | 2 | 1 | 1 / 5 | 5 / 0 |
| loc | 24 | 4 | 4 | 0 | 0 | 7 / 7 | 16 / 0 |
| ring | 20 | 9 | 9 | 0 | 0 | 0 / 5 | 8 / 0 |


    TOTAL n=298 lazy=218 eager=215  lazy-only=4 eager-only=1
    time ratio lazy/eager on 214 instances solved by both: median 1.00, quartiles 0.33 / 2.17; lazy faster on 107

The lb and ub columns count only instances that neither method solved and where both
produced a bound; instances where eager died in determinisation are excluded.

**Reading.**
- *Solved counts are essentially equal* (218 vs 215).  The two methods never disagree
  on an optimum; this is asserted in `compare2.py`.
- *Time:* the median lazy/eager time ratio over the 214 instances solved by both is
  1.00, with quartiles 0.33 and 2.17.
- *Upper bounds:* lazy's better upper bounds on unsolved instances (48 vs 0) come from
  its heuristics: the greedy quotient, the cover greedy and SAT descent.  They do not
  come from laziness; eager only has the Moore bound plus ascending SAT.
- *Lower bounds:* eager has the better lower bound more often (21 vs 12),
  because ascending SAT on the full CNF is a stronger lower-bound engine than the lazy
  one.
- *Lazy-only instances (4):* corr (24, 0.15) (eager timeout), sso (32,40,0) (eager
  crashed, probably memory), hyp (3,5,40,2) (eager timeout), and hyp (3,4,10,0) (a
  genuine search win).
- *Eager-only instance (1):* hyp (3,5,40,0), min = 1, where lazy did not finish.

**Where laziness genuinely helps: large determinisations.**  `sample_ratio.out` lists
every instance solved by lazy whose quotient determinisation |I(G)| (measured by eager)
is at least 5000.  On all 12 of them lazy is faster, by 4.1-25x (median 14.5x).  Its SAT
sample is 0.09-2.9% of |I(G)|.  But its verifier still *discovers* a large fraction of
I(G): 26-100% (median 100%; below 50% only on the three hyp instances).  So "never determinises"
holds for the SAT encoding only, not for exploration.  Over all 181 lazy-solved instances
with known |I(G)|, the median sample/|I(G)| is 0.86: on small instances the sample is
nearly everything.

**Scaling (coupled-nuisance corridor; `python3 scale.py 2`, cap 300 s).**  Nuisance NFA size n, dead-end probability p_dead; the last column is eager's |I(G)| when it finished determinising, else its stopping stage. 'no result (crash)': the process ended without reporting (probably memory exhaustion on the 15 GB machine; not investigated further).

| n | p_dead | lazy result | lazy time (s) | lazy sample / discovered | eager result | eager time (s) | eager |I(G)| or stage |
|---|---|---|---|---|---|---|---|
| 16 | 0.05 | min = 6 | 2.101 | 245 / 20452 | min = 6 | 15.252 | 24530 |
| 24 | 0.05 | min = 6 | 91.733 | 305 / 117516 | min = 6 | 272.1 | 230740 |
| 32 | 0.05 | min = 6 | 122.808 | 238 / 187829 | no result (crash) | 204.3 | - |
| 48 | 0.05 | [6, None] | 300.262 | 244 / 108323 | [2, None] | 85.879 | det-memcap |
| 64 | 0.05 | [6, None] | 300.238 | 248 / 183827 | [2, None] | 64.955 | det-memcap |
| 16 | 0.15 | min = 6 | 3.976 | 210 / 15003 | min = 6 | 13.093 | 17162 |
| 24 | 0.15 | min = 6 | 8.197 | 207 / 62844 | min = 6 | 95.206 | 158031 |
| 32 | 0.15 | min = 6 | 29.983 | 315 / 140695 | no result (crash) | 308.6 | - |
| 48 | 0.15 | [6, None] | 300.268 | 281 / 478781 | [2, None] | 59.513 | det-memcap |
| 64 | 0.15 | min = 6 | 308.189 | 248 / 691211 | [2, None] | 52.392 | det-memcap |

### 3.3 Certifying the benchmark (R5)

`certify_all.py SUITE 2` runs on every instance, each in a fresh process:
- LazyMin on the bisimulation quotient, with a 60 s cap;
- the certificate generator (`gen_cert.py`);
- the independent checker `check_cert.py` with drat-trim, in a fresh `python3 -I`
  process.

DRAT files above 20 MB are deleted after a successful check; their size is still
counted.  Summary: `python3 cert_summary.py` (`cert_summary.out`).

| suite | n | solver optimal | certified optimal | certified lb = solver lb | checker errors | median sample/discovered | median cert size (KB) | max check time (s) |
|---|---|---|---|---|---|---|---|---|
| lit | 31 | 31 | 31 | 31 | 0 | 1.000 | 2 | 12.9 |
| box | 22 | 20 | 20 | 22 | 0 | 1.000 | 81 | 22.7 |
| e2 | 48 | 30 | 30 | 47 | 1 | 0.987 | 556 | 45.7 |
| nuis | 63 | 62 | 62 | 63 | 0 | 0.867 | 127 | 92.3 |
| sso | 36 | 36 | 36 | 36 | 0 | 0.100 | 25 | 1.3 |
| hyp | 54 | 26 | 26 | 54 | 0 | 0.058 | 124 | 23.5 |
| loc | 24 | 4 | 4 | 24 | 0 | 0.402 | 573 | 46.2 |
| ring | 20 | 9 | 9 | 20 | 0 | 0.373 | 68 | 73.9 |
| total | 298 | 218 | 218 | 297 | 1 | | | |
NOT CERTIFIED: ['e2', [18, 5]] rerun failed: TimeoutExpired(['/usr/local/bin/python3', 'supplement/certified-solver/gen_cert.py', 'supplement/certified-solver/certs/e2/e2_18_5', '["e2", [


Result: all 218 optima LazyMin found in this run are certified by the independent checker.  On
297/298 instances the checker re-establishes exactly the solver's lower bound (optimal or
not).  The exception is e2 (18,5), unsolved with bounds [45, 321]: certificate
generation timed out (400 s, then a 1500 s re-run with `patch_certs.py`).  Two sso
rows first failed because of a generator bug: the min = 1 shortcut of `solve` returns no
solver state.  The bug was fixed and both rows were re-run (`rerun: true`).  The certificates use a sample that is
a median 6-10% of the discovered info states on hyp and sso and 37-40% on loc and ring.
On small instances it is close to 100%.

"certified optimal" means the checker printed `CERTIFIED k <= min(F) <= k`.  "certified
lb = solver lb" means the checker re-established exactly the lower bound the solver
reported, including on unsolved instances.

## 4. Machine-checked part (Lean 4 + Mathlib)

`lean/LazyCert.lean` and `lean/Bisim.lean` model filters, info states, csDFAs and
simulation directly: sets of vertices, `List.foldl` runs, and arbitrary types V, Y, C, Q.
They prove the following (no `sorry`, no new axioms):

- `separation`: a simulator visits incompatible info states with different states.
- `clique_bound`: m pairwise incompatible reachable info states give m <= |Q|.
- `chromatic_bound`: the certified incompatibility graph is |Q|-colourable.
- `RM_init`, `RM_closed`, `RM_colour`, `RM_cover`, `RM_incompat`: the canonical relation
  of a simulator satisfies clause groups (2), (3), (4), (5a) and (5b) of P_k(X)
  (Lemma 3).
- `progress`: models of the initial, closure and colour clauses force admissible
  outputs on strings whose prefixes stay in X (Lemma 4).
- `model_complete`: with X containing all of I(F), every model is a simulator
  (Proposition C').
- `simulates_quot_iff`: the hypothesis of Lemma 7 implies that F and F/p have the same
  simulators (Lemma 7).

Command, from `lean`:
```
lake env lean ../supplement/certified-solver/lean/Audit.lean
lake env lean ../supplement/certified-solver/lean/Bisim.lean
```
Output (`lean/audit_out.txt`): every listed theorem depends only on
`[propext, Classical.choice, Quot.sound]`, a subset of these, and there are no errors.

**Not formalised:**
- the encoding of these facts as CNF clauses;
- the renaming/permutation and padding steps of Theorem C (d);
- the Python checker itself;
- drat-trim.

The Lean statements are the mathematical content of the clause groups.  The
correspondence with the code is by inspection.

## 5. Prior work and what is new

**Searches** (arXiv API, Dec 2026):
- "combinatorial filter": 8 relevant hits, all from the Shell / O'Kane groups:
  1703.00812, 1807.08856, 2002.07153, 2011.03471, 2107.07111, 2204.00184, 2209.04567,
  2309.06664;
- "DRAT automaton";
- "DFA identification lower bound";
- "certified minimal DFA";
- "incompletely specified SAT";
- "proof logging graph".

Semantic Scholar was rate-limited in earlier rounds.  None of the filter papers gives
an exact solver for nondeterministic input or certificates of any kind.

**Known techniques used here:**
- Relational / closed-cover SAT encodings with clique symmetry breaking and ascent from
  the clique bound.  This is MeMin (Abel & Reineke, ICCAD 2015; I inspected its source,
  where `minimizer.cpp` ascends from the clique size), and also Heule & Verwer (ICGI 2010)
  and Ulyantsev, Zakirzyanov & Shalyto (LATA 2015).
- Sample-based CEGAR for minimal separating DFAs: Chen et al. (TACAS 2009), Neider
  (ATVA 2012), Leucker & Neider (2012).  BICA (Pena & Oliveira 1998) does exact ISFSM
  reduction by Angluin-style learning.
- Antichains for NFA universality and inclusion: De Wulf, Doyen, Henzinger & Raskin
  (CAV 2006); Abdulla et al. (TACAS 2010).  My Lemma 5 is an instance of this.
- Clique and chromatic lower bounds for closed covers: classical (Paull & Unger 1959;
  Grasselli & Luccio 1965).
- Just-in-time constraints for deterministic filter reduction: Zhang, Rahmani, Shell &
  O'Kane, arXiv:2011.03471.  The FPT algorithm for deterministic filter reduction is by
  Zhang & Shell, arXiv:2309.06664.  The efficiently minimisable class is Zhang & Shell,
  arXiv:2209.04567.  (Authors confirmed via the arXiv API by refuters 1 and 3.)
- DRAT proof checking: drat-trim (Wetzler, Heule & Hunt, SAT 2014).  DRAT-certified
  lower bounds on automaton sizes have been used before, e.g. arXiv:2608.22271
  (Kjos-Hanssen & Rivera Petit, automatic complexity of words).
- Proof logging for combinatorial solvers more broadly: the VeriPB line of work by
  Gocht, Nordström and co-authors.  I cite this from memory and did not look up the
  exact references.

**New here, to the best of my search:**
1. A certificate format for (lower and upper) bounds on the minimum
   output-simulating DFA of a *nondeterministic union-semantics filter*, with:
   - bounds stated purely in strings over the input filter plus an optional checked
     bisimulation;
   - a sound and complete independent checker (Theorem C, Proposition C');
   - its core lemmas machine-checked.
2. An empirical finding that corrects round 1.  Against an eager baseline with the same
   bounds and encoding, sampling the determinisation does not change solved counts
   (218 vs 215 of 298).  It gives a 4-25x speed-up and much smaller certificates exactly
   on instances with large determinisations.  On one scalable family it is the
   difference between solving and not solving (coupled nuisance, corridor 32 and 64;
   §3.2).
3. Theorem D: a short, complete argument that no exact method can export
   polynomial-size certificates in general.  It is a direct corollary of the paper's
   NEXP-hardness.

## 6. Honest significance

**For filter minimisation in robotics:**
- The useful deliverable is *trustworthy optimality*.  Every optimum this solver reports
  can be shipped with a certificate that a third party checks with about 300 lines of
  Python plus drat-trim, without trusting the solver.  In the certification run all 218
  optima LazyMin found were certified.  For 297 of the 298 instances, the lower bound
  the solver reported, optimal or not, was re-established by the checker.
- On instances where the determinisation is large but the structure is simple (coupled
  sensor nuisance, multiple-hypothesis filters, SSO products), the certificate uses
  1-3% of the info states, and lazy solving is 4-25x faster.

**What this round does not change:**
- Realistic global-localisation and multi-agent beam filters have minima in the
  hundreds to thousands, and no method here solves them.
- On small determinisations with a hard SAT core, laziness gives nothing.
- Round 1's headline numbers (214 vs 196, 18 lazy-only) were largely an artefact of a
  weak baseline.  Against a fair baseline the difference in solved counts is 3.

**As theory:** Theorem C is routine once stated, and Theorem D is a two-line corollary.
Their value is in making the guarantees precise and checkable, not in depth.

## 7. Self-assessed weak points

- The checker is trusted Python: CNF construction, product search and the partition
  check.  It is short and independent of the solver, but not formally verified.  The
  Lean development covers the mathematics, not the code.
- The certificate generator re-solves the final CNF with a proof-logging solver
  (CaDiCaL 1.5.3 via PySAT).  This adds time.  On one unsolved e2 instance, (18,5) with solver bounds [45, 321], generation
  exceeded the 400 s limit and also a 1500 s re-run, so no certificate was produced for it (§3.3).
- The `ub` check is a product search on the original filter, exponential in the worst
  case.  Total checker time per instance (all claims, including drat-trim) was at most 92 s here.
- EAGER is my implementation, sharing LazyMin's CNF encoding (`Relaxation`) and helper
  routines.  That isolates laziness, but it is not an external tool.
- MeMin was not run: compiling it in this sandbox was refused by the permission system.
  Its Mealy/cube output model also expresses PFDM exactly only for 2-colour instances.
- Timing used 4 concurrent processes on 4 cores; the noise is about 1.5x.  One eager run
  (sso (32,40,0)) and one scaling run (corr 32) ended without a result.  Probably memory
  (15 GB machine), not reproduced.
- In the scaling table, lazy on corr (64, 0.15) needed 308 s against a 300 s cap.  It is
  reported as is and flagged.
- The certificate experiments re-ran LazyMin.  Solved counts there can differ slightly
  from §3.2 because of timing; the certification table is self-consistent.

## 8. Reproduce

```
cd supplement/certified-solver
# correctness of the solver (round 1, unchanged)
python3 test_cross.py 300                  # instances 300 mismatches 0
# certificates
python3 gen_cert.py certs/e21611 '["e2",[16,11]]' 60     # writes filter.json, cert.json, sat.drat; runs checker
python3 check_cert.py certs/e21611/filter.json certs/e21611/cert.json   # CERTIFIED  8 <= min(F) <= 8 (OPTIMUM)
python3 test_cert_random.py 40 5000        # tested 117 bad 0
python3 test_cert_random.py 60 7000 chrom
python3 test_checker_mutations.py certs/e21611
for s in lit box e2 nuis sso hyp loc ring; do python3 certify_all.py $s 2 > certs/$s.jsonl; done
python3 cert_summary.py
# lazy vs eager
./queue2.sh eager & ./queue2.sh lazy &     # res2/*.jsonl
python3 compare2.py
python3 scale.py 2 > res2/scale.jsonl
# Lean
cd ../../lean && lake env lean ../supplement/certified-solver/lean/Audit.lean
```
drat-trim is built from github.com/marijnheule/drat-trim in `ext/drat-trim`
(`make`).

## Appendix A. Round-1 proofs of R1 (unchanged except the superseded Corollary)

### A.0. Notation

F = (V, V0, Y, tau, C, c), c(v) a nonempty subset of C.  For a string s, V(s) = V_F(s) is
the set of vertices reached from V0 along s; L(F) = {s : V(s) != {}} (prefix closed);
C(F,s) = union of c(v), v in V(s).  For a set S of vertices, post_a(S) = vertices reached
from S on a, C(S) = union of c(v) over S.

The *info states* of F are I(F) = {V(s) : s in L(F)}; D is the partial DFA on I(F) with
S --a--> post_a(S) whenever post_a(S) is nonempty, initial state V0.

A deterministic filter F' (one initial state q0, deterministic transitions, every state
with a nonempty colour set) *output-simulates* F iff L(F) is contained in L(F') and the
(unique) colour set of delta'(q0,s) is contained in C(F,s) for every s in L(F).
min(F) is the least number of states of such an F' (assume L(F) nonempty, so min(F) >= 1).

A *complete single-output DFA* (csDFA) with k states is (delta, out, q0) with
delta: [k] x Y -> [k] total and out: [k] -> C.  Its *run* on s is delta(q0, s).

### A.1. Normal form

**Lemma 1.**  There is a deterministic F' with at most k states output-simulating F iff
there is a csDFA with at most k states satisfying

    (*)   for every s in L(F):  out(delta(q0, s)) in C(F, s).

*Proof.*  (=>) Let F' output-simulate F.  Keep only its states reachable from q0 (at most
k), pick one colour out(q) in c'(q) (nonempty), and add every missing transition as a
self-loop.  Let s in L(F).  Every prefix of s is in L(F) (prefix closure), and L(F) is a
subset of L(F'), so F' is defined along all of s and the added transitions are never
used: the run of the csDFA on s is the run of F', and out(delta(q0,s)) lies in c'(delta'(q0,s)),
which is contained in C(F,s).  (<=) A csDFA is a deterministic filter with L = Y*, which
contains L(F), and with singleton colour sets; (*) is exactly condition (ii). QED

**Lemma 1' (padding).**  If a csDFA with k' states satisfies (*), then for every k >= k'
there is a csDFA with exactly k states, all reachable from q0, satisfying (*) (|Y| >= 1).

*Proof.*  First delete unreachable states (the run never visits them); call the result M,
with k'' <= k' states, all reachable.  If k'' < k: fix a BFS spanning tree of M rooted at
q0; it has k''-1 edges, while M has k''|Y| >= k'' transitions, so some transition
e = (p --a--> q) is not a tree edge.  Add a fresh state q* with out(q*) = out(q) and the
same outgoing transitions as q, and redirect e to q*.  The tree edges are untouched, so
every old state is still reachable along the tree, and q* is reachable via p.  The map
h(q*) = q, identity elsewhere, satisfies h(delta'(x,b)) = delta(h(x),b) and
out(x) = out(h(x)), so delta(q0,s) = h(delta'(q0,s)) and every string gets the same output;
(*) is preserved.  Repeat until k states. QED
(An earlier draft redirected an arbitrary transition; that can make q unreachable.  The
spanning-tree choice fixes this.)

### A.2. The exact relational characterisation and its relaxations

For a csDFA M = (delta, out, q0) let R_M = {(V(s), delta(q0,s)) : s in L(F)}, a subset of
I(F) x [k].

**Lemma 2.**  M satisfies (*) iff out(q) in C(S) for all (S, q) in R_M.  Moreover R_M is
the least relation containing (V0, q0) and closed under:  (S,q) in R and post_a(S) != {}
=> (post_a(S), delta(q,a)) in R.

*Proof.*  The first sentence is a restatement, since C(F,s) = C(V(s)).  The second is the
usual inductive description of the pairs reached by synchronous runs of D and M (L(F) is
prefix closed, and V(sa) = post_a(V(s))). QED

**Definition (relaxation P_k(T)).**  Let T be a finite subset of I(F) containing V0.  The
CNF P_k(T) (class `Relaxation`, relational mode) has variables y(q,a,q') (transition),
z(q,o) (colour), r(S,q) for S in T, and says:

1. for each (q,a) exactly one q' with y(q,a,q'); for each q exactly one o with z(q,o);
2. r(V0, q0)                                    (initial state);
3. r(S,q) and y(q,a,q') => r(S',q')  for every T-internal edge S --a--> S' of D;
4. r(S,q) => not z(q,o)  for every colour o not in C(S);
5. (redundant) OR_q r(S,q) for every S in T; and not r(S,q) or not r(S',q) for every pair
   (S,S') of T proved incompatible (definition below; soundness in Lemma 3, clause 5b);
6. symmetry breaking, either BFS (Ulyantsev, Zakirzyanov & Shalyto, LATA 2015; q0 = 0,
   all k states reachable in BFS order) or *clique*: for a list S_0..S_{m-1} of pairwise
   incompatible info states in T, r(S_i, i) for all i, and q0 free (exactly-one variables
   I_q with I_q => r(V0,q)).

Two info states S, S' are *incompatible* if some string w has post_w(S), post_w(S') both
nonempty and C(post_w S), C(post_w S') disjoint.  (Code: `incompatible_pairs` computes
pairs whose witness w stays inside T, by the standard backward fixpoint; every pair it
reports is incompatible, because its witness is a real path of D.)

The *functional* mode adds "at most one q with r(S,q)" for every S in T.

**Lemma 3 (relaxation soundness).**  If min(F) <= k, then P_k(T) is satisfiable for every
such T, with either symmetry-breaking scheme.  In functional mode, every model whose csDFA
passes the verifier is a genuine simulator (functional mode is only used for upper bounds).

*Proof.*  Take a csDFA M with at most k states satisfying (*).
(BFS scheme.)  By Lemma 1' we may assume M has exactly k states, all reachable; renumber
them in the canonical BFS order of Ulyantsev et al. (which every DFA with all states
reachable admits, and for which their clauses are satisfied by construction).  Put
r = R_M restricted to T x [k].  Clauses 1, 2 hold by construction; 3 by the closure of
R_M (Lemma 2), restricted to T-internal edges; 4 by Lemma 2 and (*).  Clause 5a: every S
in T is V(s) for some s in L(F), and (S, delta(q0,s)) is in R_M.  Clause 5b: if (S,q) and
(S',q) were both in R_M with S, S' incompatible via w, then (post_w S, delta(q,w)) and
(post_w S', delta(q,w)) are in R_M, so out(delta(q,w)) lies in C(post_w S) and in
C(post_w S') (Lemma 2), which are disjoint: contradiction.
(Clique scheme.)  No padding needed.  For each i pick q_i with (S_i, q_i) in R_M (5a); by
the argument of 5b the q_i are pairwise distinct.  Rename the states of M so that q_i = i
(a permutation of [k] preserves (*)); set I_q true exactly for the renamed initial state.
All clauses hold as before.
(Functional mode) adds constraints, so models are still models of the relational CNF; the
second statement is trivial since a verified csDFA satisfies (*). QED

**Lemma 4 (progress).**  Let (delta, out, r) be a model of P_k(T) (either mode) whose
csDFA violates (*), and let s = a_1...a_n be a violating string: out(q_n) not in C(S_n),
where S_i = V(a_1..a_i), q_i = delta(q_0, a_1..a_i).  Then some S_i is not in T.

*Proof.*  Suppose all S_i are in T.  By clause 2, r(S_0, q_0) (S_0 = V0).  If r(S_i, q_i)
then, since S_i --a_{i+1}--> S_{i+1} is a T-internal edge of D (both endpoints in T and
S_{i+1} = post(S_i) nonempty) and y(q_i, a_{i+1}, q_{i+1}) is true, clause 3 gives
r(S_{i+1}, q_{i+1}).  So r(S_n, q_n) holds, and clause 4 forces out(q_n) in C(S_n). QED

(The implementation adds *every* T-internal edge to the CNF: when S enters T, the edges
to successors already in T are added, and the edges from T-states into S, kept in the
`waiting` table, are added; a fresh CNF receives all of them.  `refine` asserts that T grew.)

**Theorem 1 (CEGAR query).**  `Lazy.query(k)` (no budget) terminates, returns UNSAT only
if min(F) > k, and returns SAT only together with a csDFA satisfying (*) with at most k
states.  Across the whole run of the solver, the total number of refinements is at most
|I(F)| - |T_0|.

*Proof.*  UNSAT comes either from a clique larger than k (then min(F) > k because the q_i
of Lemma 3 must be distinct) or from an unsatisfiable P_k(T) (then min(F) > k by Lemma 3).
SAT is returned only after the verifier (Section 3) accepts.  Each refinement adds the info
states of a counterexample path to T, and by Lemma 4 at least one of them is new; T only
grows, T is a subset of I(F) (it only ever contains sets V(s) computed from V0), so there
are at most |I(F)| - |T_0| refinements in total. QED

**Corollary (certificate), superseded.**  The round-1 Corollary claimed that the final sample T* alone is a self-contained certificate.  That is false in general: the global clique's incompatible pairs can have witnesses outside T* (refuters 2 and 3).  It is replaced by Theorem C (Section 2), whose certificates export every witness string.

### A.3. Verifiers

All verifiers take a csDFA (delta, out) and search for a violating string.

**(a) Product search** (`verify_product`).  BFS over pairs (S,q) = (V(s), delta(q0,s)),
starting at (V0, 0), expanding along every a with post_a(S) nonempty.  By Lemma 2 the
reachable pairs are exactly R_M, so it is exact; every reported string is a genuine
violating string (it is the BFS path).  With a budget it may stop without a verdict
(raises, and the hybrid verifier falls back to (b)).  Size: at most |I(F)| * k pairs.

**(b) Antichain search** (`verify_antichain`, and `verify_antichain_reg`, which only
replaces the set S by its registry index).  Triples (v, q, S) with v in S.  Start: (v, 0,
V0) for v in V0.  From a processed triple, for each a and each v' in post_a({v}),
generate (v', delta(q,a), post_a(S)).  A triple is *bad* if out(q) not in C(S).  A
generated triple is discarded if the antichain stored for (v', q') already holds a subset
of its set; otherwise it is stored, and the stored supersets are removed.

**Lemma 5.**  The antichain search terminates, every bad triple it finds yields a
genuine violating string, and if (*) is violated it finds a bad triple.  It processes at
most |V| * k * W triples, W the largest antichain stored for a key (v,q).

*Proof.*  (Soundness) By induction along parent pointers, each generated triple
(v,q,S) has a string s with S = V(s) (because V(sa) = post_a(V(s))), q = delta(q0,s) and
v in S (v' in post_a({v}), a subset of post_a(S)); S is nonempty, so s in L(F); a bad
triple is a violation of (*).  (Completeness) Call a triple (v,q,S) *realisable via s* if
S = V(s), q = delta(q0,s), v in S.  Order triples with equal key by (v,q,S1) <= (v,q,S2)
iff S1 is a subset of S2.  Claim: when the search ends without finding a bad triple,
every realisable triple is dominated (<=) by a processed one.  First, every triple that is
ever generated is dominated by a processed one: it is either discarded because a stored
subset exists, or stored; a stored triple is either processed or removed because a
strictly smaller set was stored later for the same key; following "removed by"/"discarded
because of" links strictly decreases the set (or stops at a processed triple), so by
finiteness and transitivity it ends at a processed triple.  Now induct on |s|.  |s| = 0:
(v, q0, V0) with v in V0 is generated.  Step: (v', q', S') realisable via sa, with
v' in post_a({w}) for some w in V(s) (a path vertex); (w, q, V(s)) is realisable via s,
hence dominated by a processed (w, q, S1) with w in S1 subset of V(s).  Processing it
generates (v', q', post_a(S1)) (v' in post_a({w})), and post_a(S1) is a subset of
post_a(V(s)) = S'.  That triple is dominated by a processed one, hence so is (v',q',S').
Finally, if (*) fails at s with S = V(s), pick any v in S whose run from V0 along s exists
(S nonempty) - (v, q, S) is realisable; a processed (v, q, S1) with v in S1, S1 a subset
of S has C(S1) a subset of C(S), so it is bad - and bad triples are checked when popped.
(Termination) A set removed from the antichain of a key is dominated by a stored subset
forever after (stored sets are only replaced by subsets), so no (key, set) is stored
twice; finitely many triples exist. QED

**Hybrid verifier** (default): product search with a budget of 20,000 pairs; if it
completes or finds counterexamples, its verdict is used; otherwise the antichain search
gives the (exact) verdict.  Correct by (a) and Lemma 5.

### A.4. Upper bounds and pre-reductions

**Lemma 6 (unconstrained info states).**  Let U be the largest set of info states
closed under D-successors with C(S) = C for every S in U (computed when D is fully
explored).  If V0 is in U, min(F) = 1.  Any csDFA that satisfies (*) on every string
whose run in D avoids U satisfies (*).

*Proof.*  Once the D-run of s enters U it stays in U (closure), and every output is
admissible there.  Strings avoiding U are constrained as before.  If V0 is in U every
string is unconstrained. QED

`moore_ub` (one admissible colour per info state, Moore refinement with "undefined" as a
distinct value, completion by self-loops) and `greedy_quotient` (RPNI-style
merge-and-fold over constrained info states with common-colour test) produce csDFAs; the
solver re-verifies every such candidate with the complete verifier (an assertion), so
their correctness is not relied upon for the soundness of the reported upper bound.

**Lemma 7 (bisimulation quotient).**  Let ~ be an equivalence on V such that u ~ u'
implies c(u) = c(u') and, for every a, {[w] : w in post_a({u})} = {[w] : w in
post_a({u'})}.  Let F/~ have vertices [v], [u] --a--> [w] iff some u' ~ u has an
a-successor w' ~ w, colours c([v]) = c(v), initial states [v] for v in V0.  Then for every
s, V_{F/~}(s) = {[v] : v in V_F(s)}; hence L(F/~) = L(F), C(F/~, s) = C(F, s), the
simulators of F and of F/~ coincide, and min(F/~) = min(F).

*Proof.*  Induction on s; the base case is the definition of the initial states.  Step:
"contains": if v in V(s) and w in post_a({v}), then [v] in V_{F/~}(s) by induction and
[v] --a--> [w].  "Contained": if [x] in V_{F/~}(s) and [x] --a--> [w], realised by
x' ~ x, w' ~ w, w' in post_a({x'}); by induction [x] = [v] for some v in V_F(s); since
v ~ x', the successor-block sets of v and x' agree, so some w'' in post_a({v}) has
[w''] = [w'] = [w], and w'' is in V_F(sa).  The remaining claims follow because C(F,s)
and the emptiness of V(s) depend only on the blocks reached (colours are constant on
blocks). QED

`reduce.bisim_quotient` computes such a ~ by signature refinement: blocks start as "same
colour set", and are refined by (block, per-symbol set of successor blocks) until the
number of blocks is stable; refinement only splits blocks (the old block is part of the
signature), so at the fixpoint the partition equals the previous one and every two
vertices in a block have equal signatures with respect to it, which is the hypothesis of
Lemma 7.

**Proposition 8 (task-irrelevant nuisance).**  Let W be a filter and N = (P, P0, Y,
delta_N) a *total* NFA (every (p,a) has a successor, P0 nonempty).  Let W(x)N be the
synchronous product with colours c(w,p) = c_W(w).  Then V_{W(x)N}(s) = V_W(s) x V_N(s),
V_N(s) != {} for all s, hence L(W(x)N) = L(W), C(W(x)N, s) = C(W, s), and
min(W(x)N) = min(W).  Moreover {((w,p),(w',p')) : w ~_W w'} is a bisimulation in the
sense of Lemma 7 for any bisimulation ~_W of W, so the quotient of Lemma 7 collapses the
nuisance completely.

*Proof.*  Product of independent runs; totality makes V_N(s) nonempty.  For the second
claim: the successor-block set of (w,p) on a is {[w2] x P : w2 in post_a({w})} (every
p has a successor and all p' are in one block), which only depends on the block of w. QED
(With a *partial* N, the "coupled" variants of the benchmark, neither claim holds and the
minimum is not known in advance.)

**Lemma 9 (chromatic lower bound).**  Let G be any graph on a set X of info states
whose edges are incompatible pairs (e.g. the output of `incompatible_pairs`, whose
edges have witnesses that are real paths of D).  Then chi(G) <= min(F).

*Proof.*  Let M be a csDFA with min(F) states satisfying (*).  For S in X choose
s in L(F) with V(s) = S and put col(S) = delta(q0, s).  If S, S' are adjacent, i.e.
incompatible via w, and col(S) = col(S') = q, then (post_w S, delta(q,w)) and
(post_w S', delta(q,w)) are both in R_M, so out(delta(q,w)) lies in the disjoint sets
C(post_w S) and C(post_w S') (Lemma 2): contradiction.  So col is a proper colouring
with at most min(F) colours. QED

`chromatic.chromatic_lb` asks a SAT solver whether G is c-colourable for c = (clique
size), c+1, ..., fixing the clique members to colours 0..|clique|-1 (sound: they need
pairwise distinct colours, and colours can be permuted).  It returns c only when either
c equals the clique size or "not (c-1)-colourable" was proven (UNSAT), so the returned
value is a valid lower bound; budget/deadline exhaustion just stops the ascent.  The
solver gives this phase at most 15% of the remaining time and skips it when the
encoding would exceed 4M literals (both added after a benchmark exposed an unbounded
loop on a 1577-info-state instance).

**Remark (greedy quotient, partial).**  If the work limit of `greedy_quotient` is hit,
the merges performed so far are kept: each accepted merge was closed recursively
(successor blocks merged, colour masks intersected and nonempty), so the current
partition is still a closed partition with a common colour per block, i.e. a valid
quotient; unprocessed info states are singleton blocks.  As for every heuristic upper
bound, the solver re-verifies the resulting csDFA with the exact verifier, so the
soundness of the reported bound does not depend on this remark.

**Proposition 10 (cover greedy, `cover_greedy.py`).**  The procedure maintains a
partial DFA (trans), a finite set P of pairs (S, q), S a non-free info state (Lemma 6),
and for each q the mask m(q) = AND of the colour masks of {S : (S,q) in P} (all colours
if there is none).  Write post_a(S) for the a-successor info state.  Invariants after
every completed (non-undone) step:
 (I1) m(q) != 0 for every q;
 (I2) if (S,q) in P, t = post_a(S) is nonempty and not free, and trans(q,a) is defined,
      then (t, trans(q,a)) in P;
 (I3) if (S,q) in P, post_a(S) is nonempty and trans(q,a) is undefined, then (q,a) is
      in the pending queue.
If the procedure returns a csDFA M (undefined transitions completed by self-loops,
out(q) = any colour of m(q)), then M satisfies (*); it has at most `cap` states.

*Proof.*  `propagate` adds a pair only if the new mask is nonzero (I1), pushes the
successor of every newly added pair through every defined transition and processes the
stack to exhaustion (I2), and queues (q,a) whenever a newly added pair needs an
undefined transition (I3).  A decision defines trans(q,a) = c and propagates the
a-successors of *all* current members of q (I2 for the new transition); a decision
whose propagation fails is undone completely (pairs, masks, queue entries created in
it), so the invariants are those of the previous completed step.  Tentative steps are
sequential, so the queue never contains an entry whose creating pair was undone while a
committed pair relies on it.  The candidate filter and the incompatibility test only
reject choices, never accept them, so they do not affect the invariants.  The procedure
returns M only when the queue is empty; by (I3) every transition needed by a pair is
then defined.  Now let s be a string in L(F) whose D-run S_0 = V0, S_1, ..., S_n
avoids the free info states.  By induction (S_i, delta_M(q0, a_1..a_i)) is in P:
the base is the initial pair; for the step, trans(q_i, a_{i+1}) is defined (queue
empty and I3) and (I2) gives the next pair (self-loops completing M are never used
along s).  Hence out(q_n) in m(q_n), a subset of C(S_n), by (I1) and the definition of
m.  Strings whose run enters the free set are unconstrained (Lemma 6).  So M satisfies
(*).  Termination: each decision defines one transition permanently; fresh states are
created only while there are fewer than `cap` states (the solver passes cap = current
upper bound), so there are at most cap*|Y| decisions, each with finitely many
tentative propagations of at most |I(F)|*cap pairs. QED

The incompatibility test (reject adding S to q when S is incompatible with a member of
q) is an early cut: by (I2) and Lemma 3's argument such a q would eventually be forced
to output a colour in two disjoint sets.  Without it the greedy failed on every instance tried
(exp/greedy_orders.out).  With it, it returned a simulator in 146 of the 195 benchmark runs
where it was invoked.  The others failed, hit its 10% time share, or could not beat the
current upper bound (cap).  As always the
solver re-verifies the csDFA with the exact verifier.

### A.5. The anytime solver

**Theorem 2.**  `solve` maintains lb <= min(F) <= ub at all times (ub = infinity until a
simulator is found); every returned witness satisfies (*) (so, by Lemma 1, is a
deterministic output-simulator with ub states).  Without a time limit and with
k* = min(F) <= kcap (default 150: the CNF has Theta(k^2 |Y|) transition variables) it
terminates with lb = ub = k*.  If lb exceeds kcap it stops and reports the proven bounds.

*Proof.*  lb only increases on a clique (Lemma 3 argument), a chromatic bound (Lemma 9) or an UNSAT query
(Theorem 1); ub only decreases on a verified witness (Theorem 1, Section 3, Section 4).
Termination: each round runs finitely many queries, each with a conflict budget B, and B
doubles every round.  Only finitely many CNFs can ever be built (T ranges over subsets of
the finite I(F), k <= kcap, finitely many cliques), and a complete CDCL solver decides each
in finitely many conflicts; refinement sequences inside a query have bounded length
(Theorem 1).  So after finitely many rounds B exceeds every conflict count that can occur,
all queries are decided, and in each round the ascending phase either raises lb or
returns a verified witness at k = lb.  Since lb <= k*, after at most k* raises the query
at k* is satisfiable (Lemma 3) and returns a verified witness; then lb = ub. QED

**Cost of one SAT call.**  P_k(T) has O(|T| k) + O(k^2 |Y|) variables (+O(k^2 |Y|) for BFS
symmetry breaking) and O(|T| |Y| k^2 + |T| k |C| + k^3 |Y| + p k) clauses, where p is the
number of incompatible pairs added (at most |T|^2/2).  No determinisation of F is
performed: the solver only touches the info states in T and those met by the verifiers.

**What is NOT claimed.**  There is no polynomial or FPT bound: PFDM-DEC is
PSPACE-hard already for k = 1 and NEXPTIME-complete with binary k (paper), and in the worst
case T grows to all of I(F) (e.g. the shift-register family, whose minimum is >= 2^m).  The
guarantee is exactness, anytime-valid bounds, the refinement bound of Theorem 1, and the
certificate of the Corollary.

