# Exact specifications: products, co-normal powers and an NP-hard gap

> **Supports:** theory paper Thm 9.4, Thm 9.5, Appendix C items 1–2, Conj C.1.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem P = Thm 9.4; Theorem G = Thm 9.5; Theorem A = Appendix C items 1–2; Conjecture M = Conj C.1.
>
> **Quick check** (from the repository root): `(cd supplement/exact-spec-gap-products/code3 && python3 -B graphs_nolo.py K2)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track gap-closure (round 3, revised after refutation): product amplification for SSO / DISJOINT-SEP

All files are under `supplement/exact-spec-gap-products`:
* `code/`: round-3 code and run logs (first pass);
* `code3/`: code and runs added in this revision (refuter-requested re-checks);
* `lean/`: Lean file and build logs;
* `lit/`: literature notes;
* `refute1/`, `refute2/`, `refute3/`: the three refuters' independent code and logs, which this revision cites.



## 0. Verdict (revised)

**I did not obtain multiplicative NEXP-hardness for SSO minimisation or DISJOINT-SEP.** This is a negative
outcome for the track target.

1. **The suggested route fails for an arithmetic reason (Theorem A).** It amplifies the known additive SSO/SEP
   gaps (relative size 2^{−Θ(n)}) by self-products, and polynomially many factors only give ratio 1+o(1). This
   holds even if the product were exactly multiplicative. It is a barrier on *sandwich-type proofs from the known
   SSO/SEP base gaps*, not on the problem. It does not concern general PFDM, which already has a NEXP-hard
   2^{n^{1−ε}} gap (round 2).
2. **Theorem P (proved).** There is a poly-size product D_k (the free disjunctive power) whose value is
   sandwiched between χ_f(Dist A)^k (and sep(A)·χ_f^{k−1}) and sep(A)^k.
3. **Theorem X (proved modulo the same cited NC-LP facts as round 2).** χ_f(Dist A) is PSPACE-approximable for
   *every* NFA-presented instance. So D_k's proven lower bounds cannot carry a NEXP-hard gap beyond O(n) unless
   NEXP = PSPACE. This blocks the natural repair, and extends round 2's SUBCUBE ceiling to all NFA-presented
   instances.
4. **Theorem R (negative, scoped).** Exact multiplicativity fails for 2-colour AND/XOR products, for pair-label
   products (exponential alphabet), and for the layered perfect-shuffle power. **None of these is the product
   that matters.** The only poly-size product relevant to amplification, the free power D_k, is **not refuted**.
5. **Conjecture M (free D_k exactly multiplicative)** survives, with evidence much stronger than in the first
   draft. That draft's "26/26" was mostly vacuous: 22 of those instances are forced by Theorem P. Now:
   * at k = 2 there are **≥ 60 distinct non-forced instances**, from exhaustive families, with no counterexample.
     They include 6 with sep(A) = 4 and the 4 samples on which the perfect variant is sub-multiplicative.
   * k ≥ 3 on a non-forced instance remains untested; it was attempted and ran out of memory.
6. **Theorem G (NP-hardness, positive, modest).** DISJOINT-SEP for acyclic NFAs and 2-colour acyclic SSO
   filters are NP-hard to approximate within 2^{N^δ} for every δ < 1/3. The first draft overclaimed its
   significance:
   * Polynomial-ratio NP-hardness was **already known**: Pitt–Warmuth and Chalermsook–Laekhanukit–Nanongkai
     (CLN14) apply via tries and Theorem C(ii).
   * Measured against OPT, the gap is OPT^{Θ(1/ε)}, the same shape as Pitt–Warmuth.
   * The new content is only that the OR power is poly-size for NFA-presented samples, which makes OPT, and hence
     the ratio, exponential in the input size.
   * The OR-power amplification method is Linial–Vazirani / Feige.

| # | Statement | Status |
|---|---|---|
| **A** | Sandwich products α_k sep^k ≤ sep(Φ_k) ≤ β_k sep^k certify ratio ≤ ((a+d)/a)^k ≤ e^{kd/a} from base gap a vs a+d. For every polynomial p, L ∩ {a ≤ p} ∈ NP (Lemma A.1). Poly-size products force k ≤ poly (Lemma A.3). Hence known SSO/SEP base gaps (d/a = 2^{−Θ(n)}) give 1+o(1). | proved; inequality in Lean |
| **P** | Free D_k: (b) sep(A) ≤ sep(D_kA) ≤ max(2, sep^k); (c) sep(D_kA) ≥ χ(Dist^{∗k}) ≥ χ_f(Dist)^k; (d) sep(D_kA) ≥ sep(A)·χ_f^{k−1}. Size poly(k, \|A\|). | proved (paper). Lean: 3 abstract cores. SAT: no violations, with the circular `lo` start now removed |
| **R** | R1: AND/XOR products, R2: pair-label products, R3: perfect-shuffle D_k are not multiplicative. Free D_k not refuted. | negative result for those variants (exact SAT plus proof) |
| **G** | NP-hard to approximate DISJOINT-SEP (acyclic NFAs, poly alphabet) within 2^{N^δ}, δ < 1/3. Same for 2-colour SSO filters (δ′ > 0). | proved, modulo cited FK98+Zuckerman |
| **AMP** | A NEXP-hard gap "sep ≤ a vs χ_f(Dist) ≥ (1+1/p)a" would give NEXP-hard ratio 2^q for every polynomial q. | proved |
| **X** | χ_f(Dist A) is (1+ε)-approximable in PSPACE for every NFA-presented A. So AMP's hypothesis implies NEXP = PSPACE, and no Dist-certified NEXP-hard gap exceeds O(n) unless NEXP = PSPACE. | proved with cited gaps (Luby–Nisan precision, Borodin) |
| **M** | sep(D_kA) = sep(A)^k for the free power. | conjecture; ≥ 60 non-forced k = 2 instances, 0 counterexamples; k ≥ 3 untested |

The one-line summary: **the product route needs a base gap in a quantity that is (i) multiplicative under a
poly-size product and (ii) not PSPACE-approximable.**
* χ_f(Dist) has (i) but not (ii) (Theorem X).
* sep itself might have both, if Conjecture M holds. Even then, Theorem A requires a (1+1/poly) relative base gap
  in sep, which no known NEXP reduction for SSO/SEP gives.

---

## 1. Definitions

* An *instance* A is a pair of NFAs (N₊, N₋) over Σ with L₊ ∩ L₋ = ∅. Finite samples are the special case of
  tries. sep(A) is the least number of states of a complete DFA D with L₊ ⊆ L(D) and L₋ ∩ L(D) = ∅
  (DISJOINT-SEP).
  * By sso-upper Theorem C(ii) there is a poly-time, acyclicity-preserving map to a 2-colour SSO filter F′ with
    min(F′) = sep(A) + [L₊ ≠ ∅].
  * So ratio statements transfer to SSO filters up to +1.
* *Prefixes.* Pref(A) is the set of prefixes of words in L₊ ∪ L₋.
* *Distinguishability.* Two prefixes are *distinguishable*, x ~ y, if some z gives xz ∈ L₊ and yz ∈ L₋, or vice
  versa. Dist(A) = (Pref(A), ~).
  * A consistent DFA maps distinguishable prefixes to different states (Lean `dist_states_differ`).
  * Hence χ(Dist A) ≤ sep(A).
* *Co-normal product.* G ∗ H has (g,h) ~ (g′,h′) iff g ~ g′ or h ~ h′. χ_f is fractional chromatic number.
* **Disjunctive power D_k(A), free variant** (A acyclic, L = max word length, M = kL).
  * Alphabet: k disjoint copies Σ₁..Σ_k of Σ, plus test letters #₁..#_k. π_i erases all letters not in Σ_i.
  * Labelled words: w#_i with |w| ≤ M. The label is + iff π_i(w) ∈ L₊ and − iff π_i(w) ∈ L₋. The other
    components are arbitrary.
  * The two languages are disjoint.
* *Perfect variant* (layered A): w is the perfect shuffle of k length-L words.
  * Only P(b)-upper and a levelwise P(c) hold for it. P(b)-lower and P(d) fail, and the data confirm this (§4).
  * Theorems G, AMP, X and Conjecture M use the free variant.

**Lemma 1.1 (size).** D_k(A) is presented by acyclic NFAs with O(k·s·M) states and O(k·M·(t + k|Σ|s))
transitions, where s and t are the states and transitions of A's NFAs.

*Proof.* A state is (i, q, ℓ):
* Σ_i-letters follow N_± and increment ℓ;
* Σ_j-letters (j ≠ i) keep q and increment ℓ;
* #_i is read from a final q.

It is acyclic since ℓ increases. ∎

---

## 2. Theorem A: additive SSO/SEP gaps cannot be product-amplified by sandwich arguments

**Lemma A.1 (precise form).** Let R reduce a language L to instances (A, a) with x ∈ L ⇒ sep(A) ≤ a(x) and
x ∉ L ⇒ sep(A) > a(x). Then for every polynomial p, L ∩ {x : a(x) ≤ p(|x|)} ∈ NP.
* Consequently, if L is NEXP-complete, then for every p, a(x) > p(|x|) for infinitely many x. Otherwise
  L ∈ NP ⊊ NEXP (nondeterministic time hierarchy).

*Proof.* On inputs with a ≤ p:
* guess a DFA D with ≤ a states;
* check L₊ ⊆ L(D) (emptiness of N₊ × D̄) and L₋ ∩ L(D) = ∅;
* both checks run in polynomial time. ∎

The first draft's phrase "superpolynomial on its hard part" is replaced by this precise statement. It matches
pfdm.tex Cor. `cor:sso` (unary k ⇒ NP).

**Theorem A.** Let Φ_k satisfy α_k·sep(I)^k ≤ sep(Φ_k(I)) ≤ β_k·sep(I)^k for all I (α_k ≤ β_k). Take a base gap
YES: sep ≤ a, NO: sep ≥ a+d. The ratio certified for Φ_k is
$$\frac{\alpha_k (a+d)^k}{\beta_k a^k}\le\Bigl(1+\frac da\Bigr)^k\le e^{kd/a}.$$
* Lean: `additive_barrier` gives ((K+d)/K)^k ≤ exp(kd/K).
* Lean: `additive_barrier_small` gives the e^ε form when kd ≤ εK.

**Lemma A.3 (polynomial-size products have k ≤ poly).** sep(I) ≤ 2^{|Q₊|}: the complete subset-construction DFA
of N₊ separates, since L₋ ∩ L₊ = ∅.
* So if sep(Φ_k(I)) ≥ α_k a^k with a ≥ 2, then |Φ_k(I)| ≥ log₂ sep(Φ_k(I)) ≥ k + log₂ α_k.
* A polynomial-size Φ_k with α_k ≥ 2^{−poly} therefore has k ≤ poly(n).
* (The first draft assumed this silently; refuter 2 pointed out the gap.)

**Corollary A.2 (scoped).** Every NEXP-hard **SSO/SEP** base gap known to us has d/a = 2^{−Θ(n)}:
* round-2 N1/Theorem B: hT+P+2 vs (h+1)T+3 with h = 2^{Θ(m)};
* sso-hard and semantics Thm 1: exact budgets.

By Lemma A.3, k ≤ poly. So the certified ratio is 1 + 2^{−Θ(n)}·poly(n), even if Φ_k were exactly
multiplicative. In general, reaching constant ratio with poly-size Φ_k needs d/a ≥ 1/poly.

**Scope.**
1. The 2^{−Θ(n)} claim is about SSO/SEP only. General (union) PFDM already has a NEXP-hard 2^{n^{1−ε}} gap
   (round-2 SYNTHESIS item 3).
2. **Theorem A does not apply to D_k as analysed.** D_k's proven lower bounds are χ_f^k and sep·χ_f^{k−1}, not
   α_k sep^k. For those bounds the relevant barrier is Theorem X. Theorem A applies to D_k only if Conjecture M
   holds.
3. This is a barrier on sandwich-type proofs. A non-smooth product could amplify, but it would then be a
   gap-creating reduction in disguise.

---

## 3. Theorem P: the free disjunctive power

**Theorem P.** For every acyclic instance A and k ≥ 1:
* (b) sep(A) ≤ sep(D_kA) ≤ max(2, sep(A)^k);
* (c) sep(D_kA) ≥ χ(Dist(A)^{∗k}) ≥ χ_f(Dist A)^k;
* (d) sep(D_kA) ≥ sep(A)·χ_f(Dist A)^{k−1}.

*Proof.*

**(b), upper bound.** Let D be an optimal separator for A.
* Run D on each coordinate of Q^k, with Σ_j-letters acting on coordinate j.
* On #_i, go to a designated accepting tuple if q_i ∈ F, and to a designated rejecting tuple otherwise.
* Tuples carry no labelled words of their own, so two tuples suffice for the targets; hence max(2, ·).
* After w, coordinate i holds δ(q₀, π_i(w)).

**(b), lower bound.** Words x#₁ with x ∈ Σ₁*, |x| ≤ L ≤ M, are labelled as x is in A. So E restricted to Σ₁,
with accepting set {q : δ(q,#₁) ∈ F_E}, separates A.

**(c).** Map the tuple (x₁..x_k) to δ_E(q₀, x₁…x_k), with each x_j written in its own alphabet.
* If the tuples are adjacent in Dist^{∗k}, some x_i ~ y_i via a suffix z.
* Then x₁…x_k z^{(i)} #_i and y₁…y_k z^{(i)} #_i are labelled differently. Their total length is ≤ kL = M.
* So the map is a proper colouring.

For the second inequality, the tensor of fractional cliques is a fractional clique of G∗H (Lean
`frac_clique_conormal`). LP duality (χ_f = max fractional clique, **not in Lean**) then gives
χ_f(G∗H) ≥ χ_f(G)χ_f(H).

**(d).** Let Y = Pref(A)^{k−1} (components 2..k), q_y = δ_E(q₀, y), and R(y) = {δ_E(q_y, x) : x ∈ Σ₁*, |x| ≤ L}.
* E started at q_y, restricted to Σ₁ and tested by #₁, separates A, because yx#₁ is labelled as x.
* Redirect the transitions that leave R(y) to some state of R(y). No word of length ≤ L uses a redirected
  transition, so the result is still a complete separator. Hence |R(y)| ≥ sep(A).
* Y(q) = {y : q ∈ R(y)} is independent in Dist^{∗(k−1)}. Otherwise appending z^{(j)}#_j to y x and to y′ x′
  gives the same state but different labels, with all component lengths ≤ L.
* Double counting with the tensor fractional clique of total χ_f^{k−1} gives
  |Q| ≥ Σ_y w(y)|R(y)| ≥ sep(A)·χ_f^{k−1} (Lean `double_count`; its docstring is now corrected to say P(d)). ∎

**What is machine-checked.**
* In Lean: three abstract cores only, the co-normal fractional clique, `dist_states_differ` and
  `double_count`.
* Paper only:
  * the D_k labelling glue and the length bookkeeping;
  * LP duality;
  * the Scheinerman–Ullman-type multiplicativity of χ_f.

**Evidence (exact SAT, revised).** The first draft's graph checks started the search at lo = χ(G∗G), the very
bound P(c) is meant to test. Refuters 1 and 3 rightly called this circular.
* `code3/graphs_nolo.py` re-runs all six graphs (K2, P3, K3, C4, P4, S3) in the free variant with lo = 1. The
  only remaining lower bound is the greedy clique of the actual sample, which is sound.
* Results: sep(D₂A_G) = 4, 4, 9, 4, 4, 4 respectively. P(b) and P(c) hold. For K3, 5..8 states are UNSAT and 9 is
  SAT (504.6 s).
* `code/test_sandwich.py` started at lo = greedy clique (not circular). Its 20 random L = 3 samples show 0
  violations.
* Refuter 2's independent implementation of free D₂ matched ours word for word on 30 samples
  (`refute2/cmp_def.py`).

---

## 4. Theorem R: which products are not multiplicative (negative, scoped)

**Scope first.** The results below refute exact multiplicativity for products that are either not poly-size
(R2) or lack P(b)-lower (R1, R3). **The only poly-size product relevant to amplification, free D_k, is not
refuted.** "False for every natural product tested" in the first draft was an overclaim and is withdrawn.

**R1 (2-colour AND/XOR products).** The values depend on edge orientation in the graph sample. The first draft
quoted the code's **cyclic** orientation (edge (j, j+1 mod n), j positive) while §5's text used the min-endpoint
orientation; refuter 2 caught this.

| sample | orientation | shuffle-XOR | shuffle-AND | sync-XOR |
|---|---|---|---|---|
| C3 (sep 3) | cyclic (`code/graph_inst.py`, run_graph1.txt) | 3 | – | – |
| C5 (sep 3) | cyclic | 4 | 5 | 3 |
| C3 | min-endpoint (refute2/run_r1.txt) | 4 | 4 | – |
| C5 | min-endpoint | 3 | 3 | – |

All values are far below 9 under either orientation. On random samples the product is strictly
sub-multiplicative in 25/40 (shuffle-AND), 17/40 (shuffle-XOR), 37/40 (sync-AND) and 34/40 (sync-XOR) pairs.

**R2 (pair labels give the strong product).**
* With the label (lab u, lab v), conflicts in the graph sample are exactly the edges of G⊠G.
* χ(C5⊠C5) = 5, via the colouring i+2j mod 5.
* SAT gives sep = 5 < 9, synchronous and shuffle.
* The growth rate is governed by the Shannon capacity (√5 for C5).
* The alphabet is Σ^k, so this is not a hardness tool.

**R3 (perfect-shuffle D_k).**
* Exact at k = 2 (`code/test_disj.py`): (sep A, sep D₂A) = (3,5) in 4/30 samples with L = 2. With L = 3:
  (3,6), (3,5), (3,5), (3,6), (3,5), (4,10), (3,7), and one (3,9).
* Refuter 2 reproduced {110:+, 001:+, 010:−} → 3 and 6 independently (`refute2/run_perf_ex.txt`).
* Asymptotically: sep(D_kA_{C5}) ≤ (4k+3)·8^{k/2} for even k. This comes from a block DFA built from an
  8-colouring of C5∗C5 (χ = 8, χ_f = 6.25). `code/block_dfa.py` checks it exhaustively at k = 2 and on 20,000
  random words each at k = 4, 6.
* **Corrections.**
  * The bound beats 3^k first at **k = 104**, not "≈ 60" (`python3 -c` loop, reproduced in this revision).
  * Odd k: use one singleton block, with a 3-colour class and then 1 bit. This gives ≤ (4k+3)·3·8^{(k−1)/2},
    which beats 3^k from k = 105.
  * So limsup over all k is ≤ √8 < 3.
* This is for the perfect variant only.

**Free variant at k = 2.** See Conjecture M (§7). The four samples above on which the perfect variant gives 6, 5,
5, 7 have **free** sep(D₂A) = 9:
* refuter 2: 8 states UNSAT in 423–1241 s each (`refute2/run_fvp_*.txt`);
* our own re-run of samples 0 and 3 with our solver did not finish within 2400 s under load, so this rests on
  refuter 2's independent solver (validated against brute force on 350 samples).

So the two variants really differ.

---

## 5. Theorem G: NP-hardness of approximating DISJOINT-SEP / SSO within 2^{N^δ}

**Graph sample A_G.** Fix any orientation of each edge e = {u,w}, written (u → w). The alphabet is V ∪ E. The
word u e is positive and w e is negative.
* Present N₊ with states start, p_u (u ∈ V) and fin, and transitions start →u p_u →e fin for e with positive
  end u. Present N₋ likewise. So s = O(n) and t = O(n+m).
* **sep(A_G) ≤ χ(G)+3.** States: start, one per colour class, acc, rej. A class contains at most one endpoint
  of e and sends e to acc or rej according to that endpoint's sign. This works for any orientation.
* **Dist(A_G) restricted to vertex prefixes equals G.**

**Theorem G.** For every δ < 1/3, it is NP-hard, given two disjoint acyclic NFAs of total size N over an alphabet
of size poly(N) and a number a, to distinguish sep ≤ a from sep > 2^{N^δ}·a. For 2-colour acyclic SSO filters
over two observations the same holds for some δ′ > 0.

*Proof.* Feige–Kilian derandomised by Zuckerman (2007; as stated in CLN14 Thm 3.3): for every ε > 0 it is
NP-hard to distinguish χ(G) ≤ n^ε from α(G) < n^ε.
* In the NO case χ_f ≥ n/α > n^{1−ε} directly (refuter 2's simplification). Lovász's χ ≤ (1+ln n)χ_f is not
  needed.

Output D_k(A_G) with k = n^c. By Lemma 1.1 with M = 2k, s = O(n), t = O(n²) and |Σ| = n+m = O(n²):
N = O(k·k·(n² + k·n²·n)) = O(k³n³).
* With a trie presentation (s = Θ(m)) one gets N = O(k³n⁴) instead, as refuter 3 noted. That gives exponent
  c/(3c+4) in place of c/(3c+3). Both tend to 1/3.
* **YES:** sep ≤ (n^ε+3)^k ≤ n^{2εk} by P(b).
* **NO:** sep ≥ χ_f(Dist A_G)^k ≥ χ_f(G)^k > n^{(1−ε)k} by P(c) (vertex prefixes induce G in Dist).
* Ratio ≥ n^{(1−3ε)k} = 2^{Ω(n^c log n)} ≥ 2^{N^{c/(3c+3)}}. Let c → ∞ and ε → 0.

For filters:
* Theorem C(ii) gives min(F′) = sep+1, 2 colours, acyclic.
* Bin (pfdm.tex `thm:B`, Lean-checked in round 2) reduces to two observations with ratio preserved up to
  1+o(1) and polynomial size growth, which changes δ by a constant factor. ∎

**Significance (corrected).**
* **Not new:** multiplicative (polynomial-ratio) NP-hardness. Explicit samples are tries, so Pitt–Warmuth 1993
  ("cannot be approximated within any polynomial", i.e. OPT^k for every k) and CLN14 (n^{1−ε}) already give it for
  DISJOINT-SEP, and via Theorem C(ii) for 2-colour SSO filters. The first draft's "first multiplicative
  inapproximability" is **withdrawn**.
* **In OPT terms the gap is OPT^{Θ(1/ε)}:** NO ≥ YES^{(1−ε)/(2ε)}. That is the same shape as Pitt–Warmuth
  (`refute3/run_opt_terms.txt`: exponents 2.8–14 for ε from 0.2 to 0.01). The 2^{N^δ} form comes entirely from
  succinct inputs having exponentially large OPT.
* **Method:** amplifying colouring gaps by OR/co-normal powers with χ(G^{∗k}) ≈ χ_f^k is Linial–Vazirani (FOCS
  1989) and Feige (1997, randomized graph products), cited from memory. CLN14 use lexicographic pre-reduction
  products and remark that the OR product does not serve their purpose (explicit setting).
* **New:** only that the OR power stays poly-size for NFA-presented samples, giving a ratio exponential in N.
  Novelty was checked on arXiv only. Grade: C+.
* It is NP-hardness, not NEXP-hardness, so it does not meet the track target.

**Sanity check (revised).** `code3/graphs_nolo.py` on 6 graphs (not 8, as the first draft said; the K4 and C5 runs
did not finish). The P(b,c) bounds hold exactly at k = 2 with no circular lower start.

---

## 6. Theorem AMP and the PSPACE barrier X

**Theorem AMP.** Suppose L reduces to (A, a) with x ∈ L ⇒ sep(A) ≤ a and x ∉ L ⇒ χ_f(Dist A) ≥ (1+1/p)a. Then
x ↦ (D_kA, a^k) with k = ⌈pq⌉ has ratio ≥ (1+1/p)^{pq} ≥ 2^q, by P(b) and P(c). ∎

**Lemma X.1 (boxes).** Let S_±(x) be the subset-construction states after x, and
R = {(q,q′) : L₊(q) ∩ L₋(q′) ≠ ∅} (poly-time). Then:
* x ~ y iff (S₊(x)×S₋(y)) ∪ (S₊(y)×S₋(x)) meets R;
* I is independent iff (U₊×U₋) ∩ R = ∅, where U_± = ∪_{x∈I} S_±(x). The case x = y is excluded by disjointness.

Hence χ_f(Dist A) is the value of a positive covering LP with rows the realised types (S₊,S₋) and columns the
R-free boxes (U₊,U₋). χ(Dist) is its integral version, within factor 1 + |Q| ln 2.

**Theorem X.** For NFA-presented A (Q = Q₊ ⊔ Q₋) and ε ≥ 1/poly, χ_f(Dist A) is (1+ε)-approximable in space
poly(|Q|), and χ(Dist A) within (1+ε)(1+|Q| ln 2).

*Proof.* As round-2 T3, with the box LP in place of the subcube LP. The LP has 2^{|Q|} implicitly given rows and
columns, and each entry is poly-time.
* Type realisability: in NP for acyclic NFAs. For **cyclic** NFAs it is a reachability question in the subset
  construction, hence in PSPACE, which suffices. (This note was added at the refuters' request.)
* Luby–Nisan positive-LP NC solver plus Borodin's depth-to-space simulation, cited as in round 2. **The precision
  analysis is not re-derived; this is the declared gap.** ∎

**Corollary X.2.**
1. AMP's hypothesis for NEXP-complete L implies NEXP = PSPACE.
2. Any Gap-SEP/SSO reduction whose soundness is certified by χ(Dist) has ratio O(n) unless NEXP = PSPACE. This is
   round 2's SUBCUBE ceiling, now for all NFA-presented instances.
3. D_k's proven lower bounds (P(c), P(d)) are functions of χ_f(Dist) and one factor sep(A). So with these bounds
   the D_k route gains nothing beyond the base ratio unless NEXP = PSPACE.

**Evidence (weak, disclosed).** `code/box_lp.py`: box LP = direct χ_f on 45 random NFAs, but all have χ_f = 2.
`code/box_lp_graph.py`: C5 2.5, C7 2.333, K4 4, Petersen 2.5, all equal to χ_f(G).

**Not covered:** sep itself, and the rate ρ(A) = liminf sep(D_kA)^{1/k} ∈ [χ_f(Dist A), sep(A)].

---

## 7. Conjecture M (free D_k exactly multiplicative): evidence, honestly counted

**Conjecture M.** sep(D_kA) = sep(A)^k for every acyclic A and k ≥ 1.

**Consequence (self-improvement).** If M holds, Gap-SEP with ratio 1+1/p reduces to ratio c via D_k with
k = ⌈(p+1) ln c⌉. Theorem X does not block this, because sep is not a box LP. The remaining obstacle is a NEXP-hard
(1+1/poly) relative base gap in sep, which no known SSO/SEP reduction gives (Theorem A).

**Which instances are informative.** By Theorem P, M at k = 2 is *forced* whenever
* sep(A) ≤ 2: then Dist has an edge, χ_f ≥ 2, and P(d) gives ≥ 4; or
* χ_f(Dist A) = sep(A): then P(c) gives ≥ sep².

So only instances with sep(A) ≥ 3 and χ_f(Dist A) < sep(A) test M. The first draft's "26/26" contained just **4**
such instances (`refute3/run_forced.txt`: total 26, forced 22, informative 4). The graph instances were also run
with the circular lower start.

**Revised evidence at k = 2.** All entries below are non-forced instances (sep ≥ 3, χ_f < sep), and all have
sep(D₂A) = sep(A)², i.e. sep(A)²−1 states are UNSAT. The classification into forced and informative is ours
(`code3/classify.py`, using our own sep and χ_f code).

| family | informative instances | sep(A), χ_f | who decided sep(D₂A) = sep² |
|---|---|---|---|
| all binary samples, words of length ≤ 2, up to letter/label swap (502 classes) | **36** | 3, 2 refuter 2 (`refute2/bin2.py`, all "eq"); **ours: all 36 confirmed** (`code3/run_vinf_bin2_{0,1,2,3}.txt`) |
| all unary samples, max length 3 | **6** | 3, 2 | refuter 2; **ours: all 6 confirmed** (`code3/run_vinf_unary3.txt`) |
| all unary samples, max length 4 | **18** | 12 × (3, 2); 2 × (3, 2.5); 2 × (4, 2.5); 4 × (4, 3) | refuter 2 (`refute2/run_unary_4.txt`); **ours: 14 of 18 confirmed**: all 12 with sep = 3 (incl. both χ_f = 2.5) and 2 of the 6 with sep = 4 (χ_f = 3; 15 states UNSAT in 502 s and 609 s). The remaining 4 sep = 4 cases (incl. both χ_f = 2.5) hit our 1300 s timeout (`code3/run_vinf_unary4*.txt`) |
| random binary L = 3 (first draft) | 4 | 3, 2 | ours (`code/run_sandwich_*`) |
| 4 samples where the perfect variant is sub-multiplicative (6, 5, 5, 7) | 4 | 3, 2 | refuter 2 (`refute2/run_fvp_*.txt`); our own 8-state re-runs of samples 0 and 3 did not finish within 2400 s under load (`code3/run_fvp8_ours_*.txt` empty) |
| random L = 2, σ ∈ {2,3} | 8 | 3, 2 | refuter 1 (`refute1/run_m_*.txt`) |
| random binary L = 3 | ≈ 30 | 29 × (3, 2), 1 × (3, 2.5) | refuter 2 (`refute2/run_rand3c_*.txt`) |

The two exhaustive families are disjoint: unary informative instances have length ≥ 3. So there are **at least
60 distinct non-forced instances**, including 6 with sep(A) = 4 (where 15 states are UNSAT). There is **no
counterexample**. The other rows may overlap the exhaustive ones. **Our own solver independently confirms 56 of
the 60 exhaustive-family cases** (36 + 6 + 14); the other 4 (unary, sep = 4) rest on refuter 2's solver only.

**What is still missing.**
* **k ≥ 3 on a non-forced instance.** Refuter 2's k = 3 run on {1:+, 0:+, 00:−} is forced (χ_f = 3 = sep), so it
  is not evidence.
* I attempted k = 3 on the non-forced unary sample {0:+, 000:−}, using the "box" sub-sample of D₃: all component
  lengths ≤ L, which are exactly the words used in P's proofs, so UNSAT at 26 would prove sep(D₃A) = 27.
  `code3/k3_box.py` has 11,634 labelled words and 16,882 APTA nodes. The Python encoding hit a MemoryError at a
  3.5 GB cap. **Unresolved.**
* sep ≥ 5 is untested.
* The free D₂ of A_{C5} is unresolved (refuter 2's 8-state run did not finish; §9).
* Warning sign: the perfect variant is sub-multiplicative both at k = 2 and asymptotically (R3).
* Why M is plausible: in the free variant the R3 blocking trick must remember a per-component phase, so it costs
  about 5.5 per component against 3. Heuristic only.

---

## 8. Open problems (sharpest forms)

1. **Conjecture M**, starting with k = 3 on a non-forced instance (needs a leaner encoding than ours). The C5
   case: is sep(D₂A_{C5}) = 8 or 9?
2. **Base gap.** Is there a NEXP-hard SSO/SEP gap with relative size ≥ 1/poly? Combined with M this would give
   constant-factor NEXP-hardness.
3. **Is sep (or ρ) (1+1/poly)-approximable in PSPACE?** If so, the product route is dead unless NEXP = PSPACE.
4. **NEXP version of Theorem G.** By Lemma X.1, every NFA-presented Dist is a union of |Q₊||Q₋| bicliques over
   types, so Theorem X limits this to O(n) unless NEXP = PSPACE.

---

## 9. Evidence: commands and outputs

All commands use `python3 -B` with CaDiCaL 1.5.3 (python-sat) and HiGHS (scipy). The solver `code/sep.py` (APTA
colouring SAT plus greedy-clique symmetry breaking) is our own from-scratch code. It was validated against brute
force on 360 samples (`code/validate.py`, 0 mismatches).

First-pass runs (in `code/`):
```
test_products.py 11 40 {shuffle,sync}-{and,xor}   # lt counts 25,17,37,34 of 40; gt 0
graph_inst.py C3xC3,C5xC5 ...                      # cyclic orientation; values in the R1 table
graph_inst.py C5xC5 sync-pair / shuffle-pair       # 5, 5
conormal.py 2                                      # chi(C5*C5)=8, chi_f=6.25
test_sandwich.py (seeds 1-3)                       # 20 rows; (2,2,2,4)x14 (3,2,2,9)x4 (3,3,3,9)x2; violations 0
test_disj.py 2 30 2 2 all ; 1 30 3 2 all           # perfect variant, values in R3
block_dfa.py 2 0 1 ; 4 20000 2 ; 6 20000 3         # bad 0 ; states 36, 360, 3192
box_lp.py 7 40 ; box_lp_graph.py                   # mismatches 0 ; C5 2.5 C7 2.333 K4 4 Petersen 2.5
```

Revision runs (in `code3/`; run from `code3/`):
```
python3 -B graphs_nolo.py {K2,P3,K3,C4,P4,S3}   # run_nolo_*.txt
  K2/P3/C4/P4/S3: k 3 False, k 4 True -> sep(D2)=4, P(b),P(c) ok
  K3: k 5..8 False, k 9 True -> sep(D2)=9 (504.6 s), P(b),P(c) ok
python3 -B classify.py bin2                      # distinct 502: sep<=2 295; (3,chi_f 2) informative 36; (3,3) forced 165; (4,4) forced 6
python3 -B classify.py unary {2,3,4}             # L2: 0 informative; L3: 6; L4: 18 (see §7)
python3 -B verify_inf.py unary 3 0 1             # 6/6: sat(8)=False  (our solver)
python3 -B verify_inf.py unary 4 {0,4..17} {1,18}  # our solver: 14/18 sat(s^2-1)=False (12 sep 3, 2 sep 4); 4 sep-4 cases timed out
python3 -B verify_inf.py bin2 2 {0,1,2,3} 4      # our solver: 36/36 informative bin2 classes sat(8)=False
(cd ../code && python3 -B fvp_fixed.py {0,3} 8)  # our solver, free D2 at 8 states: unfinished in 2400 s (load ~13)
python3 -B k3_box.py 26                          # MemoryError at 3.5 GB cap (k=3 untested)
python3 -c "k=2
while (4*k+3)*8**(k/2)>=3**k: k+=2
print(k)"                                        # 104
```
Refuters' runs cited: `refute2/run_bin2_*.txt`, `run_unary_{2,3,4}.txt`, `run_fvp_*.txt`, `run_r1*.txt`,
`run_perf_ex.txt`, `run_rand3*.txt`; `refute1/run_m_*.txt`; `refute3/run_forced.txt`, `run_opt_terms.txt`.

Lean (no `sorry`; the log after the docstring fix is `lean/build_r3fix.log`, exit 0):
```
cd lean
\
  lake env lean ../supplement/exact-spec-gap-products/lean/GapClosure.lean
additive_barrier, additive_barrier_small, frac_clique_conormal, double_count: [propext, Classical.choice, Quot.sound]
dist_states_differ: [propext]
```

---

## 10. Literature

* Chalermsook–Laekhanukit–Nanongkai, arXiv:1408.0828 (full text read): n^{1−ε} for explicit samples via
  pre-reduction lexicographic products. P(c) is the analogue of their Lemma 5.2 / Cor 5.3.
* Pitt–Warmuth 1993 (cannot be approximated within any polynomial; n^{1/14−ε} as quoted by CLN14), Gold 1978,
  Feige–Kilian 1998, Zuckerman 2007: via CLN14.
* Linial–Vazirani 1989 (graph products and chromatic numbers), Feige 1997 (randomized graph products): the
  OR-power amplification method. Cited from memory.
* Lovász 1975; McEliece–Posner 1971 / Berge–Simonovits 1974; Shannon 1956 / Lovász 1979; Scheinerman–Ullman: from
  memory.
* Luby–Nisan 1993, Borodin 1977: as in round 2.
* arXiv searches (`lit/arxiv_searches.txt`) found no exponential-ratio hardness for succinct samples. Semantic
  Scholar was rate-limited.

---

## 11. Hostile self-review (revised)

* **Theorem A** is close to trivial. Its precise content is Lemma A.1 (now stated exactly), Lemma A.3 (k ≤ poly,
  newly added) and the arithmetic. It is scoped to SSO/SEP base gaps and sandwich proofs, and it does not apply to
  D_k's proven bounds.
* **Theorem P**: three refuters found no mathematical error. The evidence circularity is fixed. The DFA glue, LP
  duality and χ_f multiplicativity are paper only.
* **Theorem R**: R1's numbers depended on an undocumented orientation; both orientations are now given. R3's
  threshold is corrected from 60 to 104, and odd k is added. The headline is downgraded: R refutes only variants
  that are not usable for amplification.
* **Theorem G**: the significance claim is corrected. It is a modest transplant, with ratio OPT^{O(1)} in OPT
  terms, and it is NP-hard only.
* **Theorem X**: rests on cited Luby–Nisan / Borodin. The box-LP check is weak.
* **Conjecture M**: the evidence is now counted honestly. It is much better than in the first draft but still
  k = 2 and sep ≤ 4 only. Our own solver confirms 56 of the 60 exhaustive-family decisions (§7, §9); the 4 fvp
  samples rest on refuter 2's solver only.
* **Bottom line for the track:** the target (multiplicative NEXP-hardness for SSO) was **not reached**. The track
  produced a barrier, a refutation of the specific plan, a conditional route (M plus a 1/poly base gap), and a
  modest NP result.
