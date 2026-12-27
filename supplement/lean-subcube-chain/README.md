# An earlier Lean chain Tiling → SUBCUBE-HIT → SSO filter (superseded by `lean-headline/`)

> **Supports:** theory paper Lemma 4.3 (the cross-check in `n2check/`); otherwise superseded by [`../lean-headline/`](../lean-headline/).
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Lemma N.2 = Lemma 4.3; Theorem N1 = Thm 4.4; Theorem B = Thm 5.2.
>
> **Quick check** (from the repository root): `(cd supplement/lean-subcube-chain && python3 -B n2check/lean_family_vs_nfa.py 77 6 1 4)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track lean-subcube: a machine-checked Tiling → SUBCUBE-HIT → SSO-filter reduction

*Round-2 deepened version. The round-1 files are preserved in `v1/`. Changes made in response to the three
refuter reports are listed in §7. In short: the bit index `k` now uses the paper's binary code, so the paper's
Lemma N.2 automaton applies to the Lean family. A new file, `ThmBFin.lean`, restricts `F_N` to a finite vertex
type. A new computational cross-check, `n2check/`, compares the Lean family with the round-1 Lemma N.2
automaton. Two wording errors are corrected: Theorem B(a) needs `H` nonempty, and the "domination" framing was
wrong.*

All files are in `supplement/lean-subcube-chain`. `SSOCover.lean` is a verbatim copy of `supplement/sso-nexp-hardness/lean/SSO.lean`, renamed so it can be imported.
Everything is built on the repo's Zhang–Shell definitions in `lean/Pfdm/Filter.lean`:
`Filter`, union semantics, `Simulates`, `PFDMDec`.

## 0. Bottom line

**Machine-checked.** For every Exp-Tiling instance `I` I built, in Lean 4 + Mathlib:
- the SUBCUBE-HIT family `𝓕(I)` of sso-upper §4.2, over genuine points `{0,1}^m` with genuine `{0,1,*}`
  patterns;
- for **any** NFA `N` whose length-`m` language is `𝓕(I)`, the SSO filter `F_N` of sso-upper §3, built literally.

I then proved the following, with only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no
`sorry`, no `native_decide`, and no `admit`.

```
EndToEnd.tiling_iff_pfdm  :  Tiling I  ↔  PFDMDec (FB N m D).toSpec (K·T + P_max + 2)
EndToEnd.tiling_iff_pfdm_fin : same, for the finite restriction FBfin N m D (a Finite vertex type when Q is finite)
EndToEnd.tiling_iff_pfdm2 :  Tiling I  ↔  PFDMDec (F2 (FB N m D) col).toSpec (K·T + P_max + 3)
EndToEnd.F2_FB_sso, ThmB.FB_sso : both filters are SSO (the second has 2 colours)
```

The parameters are:
- `K = 2·4^n·2^β`;
- `T = |words of length ≤ D| = 2^{D+1}−1`;
- `P_max = Σ_{t≤m} 3^t`;
- the hypothesis is `P_max + 1 < T`. `NonVacuity.hT_ok` proves it holds for `D = 2m+2`.

This chains the following results, each proved for arbitrary sizes rather than for instances:
- Lemma N.1, the antipodal gadget;
- the exact-budget argument (`h ≥ K`, and `h = K` iff satisfiable) over genuine points (not only over the
  (address, block) abstraction of sso-upper's `Gadget.lean`);
- the Tiling ↔ CNF semantics of P2–P5, with Gray-code x/y addresses and binary k (as in the paper);
- Theorem B in threshold form (both bounds);
- SSO-ness of `F_N`;
- sso-hard's two-colour compression.

**Not machine-checked.** These gaps separate this from a fully formal NEXP-hardness proof:
1. **Lemma N.2 (succinctness), which is what makes the reduction a NEXP-hardness proof.** Lemma N.2 says some
   NFA/DFA with **polynomially many states** recognises `𝓕(I)` and can be computed in polynomial time. Without
   it, the checked theorem is a correctness theorem for an explicitly exponential instance, and says nothing in
   complexity-theoretic terms.
   - Its combinatorial content is the Gray-code facts G1, G3 and G4, which *are* proved (`GrayFacts.lean`).
   - The automaton itself, its language-equality proof and its size bound are paper-only.
   - The theorem takes "`L(N) = 𝓕(I)`" as a hypothesis `hN`. `NonVacuity.tiling_iff_pfdm_trie` discharges it
     with an exponential-size trie NFA. That gives a hypothesis-free statement, but not a polynomial reduction.
   - **New evidence.** `n2check/lean_family_vs_nfa.py` (§4.1) checks on 144 random instances (n ≤ 3, b ≤ 4,
     m ≤ 56) that the round-1 Lemma N.2 automaton of `supplement/subcube-hit/nexp/subcube_nexp.py` accepts exactly the
     Lean family, under an explicit coordinate bijection `e`. So the paper automaton is, empirically, a valid
     `N` for `hN`. This needed the round-2 change from Gray-coded to binary `k`: the round-1 Lean family (Gray
     `k`) does **not** match the paper automaton once b = 4 (mutant run in §4.1).
   - For a polynomial reduction, `β` must be `O(log log d)`, i.e. `b = 2^β = O(log d)`. The paper takes b to be
     the least power of 2 ≥ ⌈log₂ d⌉. `Inst` allows any `β`; the constraint belongs to Lemma N.2, not to N1.
2. Polynomial running time of every map. Nothing about complexity classes is formalised.
3. NEXP-hardness of Exp-Tiling (Fürer 1984 / van Emde Boas 1997), and NEXP membership of SSO PFDM-DEC.
4. The reduction to **two observations** (pfdm.tex `thm:B`, Bin). Theorem C(ii) and DISJOINT-SEP. The two-colour
   result is obtained here through sso-hard's `compress_iff`, not through Theorem C.

Context for gap 2: transferring resource bounds is a known main obstacle in mechanised complexity theory. It was
cited by refuter 3 from a 2026 survey, arXiv:2612.18470, which I did not re-read. Polynomial-time Cook–Levin
formalisations exist (Gäher–Kunze, ITP 2021, in Coq; Balbach's Isabelle AFP entry). Nothing comparable is
attempted here.

**One-line summary for citation:** *machine-checked correctness of the combinatorial reduction Exp-Tiling →
SUBCUBE-HIT → SSO PFDM-DEC for arbitrary sizes. NEXP-hardness itself is not formalised: the succinct presentation
(Lemma N.2) and the polynomial-time bounds are missing.*

## 1. Files, and what each proves

| file | content | main theorems |
|---|---|---|
| `SubcubeCore.lean` (316 lines) | SUBCUBE-HIT over coordinates `AB ⊕ (J × Fin 3)`, with `Hits`/`HitsAll` on arbitrary points `ι → Bool` and patterns `ι → Option Bool`. Clauses are address subcubes with one literal per address. P1 gadget patterns: active block `γ`, every other block `111`. | `lower_bound` (every hitting set has ≥ 2·\|Addr\| points). `reduction` (a hitting set with ≤ 2·\|Addr\| points exists ⇔ the well-formed clause set is SAT). `exact_budget` (`h ≥ 2|Addr|`, and `h = 2|Addr|` ⇔ SAT). The Lemma N.1 facts are checked by `decide`. |
| `Gray.lean` (118) | Reflected Gray code `gray n : ℕ → {0,1}^n`, MSB first. Binary code `binF n k i = testBit k i` | `grayF_bijective`; `gray_adj` (consecutive codewords differ in exactly one coordinate); `binF_bijective` |
| `GrayFacts.lean` (207) | the facts the automaton of Lemma N.2 uses | `gray_parity` (G1: weight parity = x mod 2). `edge_form` (G3 + G4: `sub(g(x),g(x+1)) = u * tail` with `tail ∈ {ε, 10^{k−1}}`, and x odd ⇔ `*` not last). `edge_complete` (every `u * tail` is an edge pattern) |
| `Tiling.lean` (417) | `Inst` (2^n × 2^n grid, `Fin d` tiles, `Rh`, `Rv`, `t0`, injective code into `{0,1}^{2^β}`). Addresses are Gray codes of x and y and the binary code of k (round 1 used Gray for k). `act = (x mod 2, y mod 2, k)`. The clause families P2–P5, with P3 = "word ∉ range code", P4/P5 address part `sub(g(x),g(x+1)) g(y) *^β`. | `sat_iff_tiling`; `clauses_wf`; **`N1`**: every hitting set has ≥ K points, and (∃ H, \|H\| ≤ K) ⇔ Tiling. `N1_exact`; `budget_eq : K = 2·2^{2n+β}` |
| `ThmBDefs.lean` (252) | NFA, the observations, vertices and `Step` of `F_N` (rules of sso-upper §3, written as an inductive relation); colours | `reach_pre` (exact prefix cells); `reach_str` (exact trie cells `S(p#v)`) |
| `ThmBUpper.lean` (260) | closed monochromatic cover from a hitting set | `upper : PFDMDec F_N (P_max + |H|·T + 2)`; `card_WIdx`, `card_PIdx` (closed-form sums) |
| `ThmBLower.lean` (340) | fooling-set lower bound on an *arbitrary* deterministic simulator | `lower : PFDMDec F_N k → ∃ H hitting 𝓕, |H|·T + 3 ≤ k`; **`thmB`** (threshold form); `thmB_bounds` |
| `ThmBSSO.lean` (165) | shape invariant for all reached sets | **`FB_sso`**; `tiling_iff_pfdm2` (two colours, via `compress_iff`); `F2_FB_sso` |
| `EndToEnd.lean` (77) | moving hitting sets along a coordinate order `e : ι ≃ Fin m` | **`tiling_iff_pfdm`**; `card_coords : m = 2n + β + 12·2^β` |
| `NonVacuity.lean` (108) | the hypotheses are satisfiable | `hT_ok` (D = 2m+2); `trieNFA`, `trie_acc`; `tiling_iff_pfdm_trie` (hypothesis-free, exponential N); a tileable and an untileable `Inst` |
| `Audit.lean` | axioms of all main statements; `gray` equals `x ⊕ ⌊x/2⌋` for n = 4 (by `decide`) | |
| `ThmBFin.lean` (84, new) | `Valid` (prefix depth ≤ m, trie depth ≤ D), closed under `Step` and containing `V0`; `FBfin := (FB N m D).restrict Valid`; injective code into `Fin 7 × Fin (m+D+1) × Option Q × Option (Fin m) × Option (Fin D) × Bool` | `FBfin_toSpec` (same spec, via the repo's `restrict_toSpec`); `instance [Finite Q] : Finite {v // Valid m D v}`; **`tiling_iff_pfdm_fin`** |

Total: 2,378 lines of my own Lean, plus the 508-line copy `SSOCover.lean`.

**Build** (2m06s wall clock; the log is in `build_log_v2.txt` and the 35 distinct axiom lines are in
`lean_output_v2.txt`; the round-1 logs `build_log_full.txt` and `lean_output.txt` are not kept in this folder):
```
cd supplement/lean-subcube-chain
rm -rf out && mkdir out
./build.sh SSOCover SubcubeCore Gray GrayFacts Tiling ThmBDefs ThmBUpper ThmBLower EndToEnd ThmBSSO NonVacuity Audit ThmBFin
```
`build.sh` runs `lake env` inside `lean` (Lean 4.38.0-rc2, the Mathlib
pinned there), adds `out/` to `LEAN_PATH`, and compiles each file to `out/<File>.olean`.
- `grep -c error build_log_v2.txt` gives `0`.
- `grep -nE "sorry|admit|native_decide|^axiom|implemented_by|extern" *.lean` gives nothing.
- All 35 distinct `#print axioms` lines depend only on a subset of `[propext, Classical.choice, Quot.sound]`.
  Three sso-hard lemmas use a strict subset.

## 2. The proofs (informal mirror of the Lean)

### 2.1 Exact budget over genuine points (`SubcubeCore`)
Points are arbitrary vectors `σ : AB ⊕ (J×Fin 3) → Bool`. Write `addr σ` for its address part.

*Lower bound.* The P1 patterns `0**` and `1**` at address `a` fix the address bits to `a` and are disjoint in block
`act a`. So every hitting set has two distinct points with address `a`. The fibres over addresses partition `H`.

*Size ≤ K ⇒ SAT.* Every fibre then has exactly two points `x, y`; the Lean uses `Finset.sum_eq_sum_iff_of_le`. Every
P1 pattern at `a` is hit inside the fibre. So the active blocks of `x` and `y` jointly hit Γ, and Lemma N.1(b)
classifies them as `pair(ℓ_a)`. A clause pattern hit by `σ` forces `addr σ ∈ α` and, using `act` injective on `α`,
puts block `act(addr σ)` of `σ` in `T(lit(addr σ))`. Lemma N.1(c) then gives `ℓ_{addr σ} = lit`.

This direction never reads the non-active blocks. The sso-upper paper proof (README.md §4.3) was already
domination-free: it shows that the points of `H_a` have `111` outside `act`. The Lean argument is slightly simpler
because it never needs that fact. What is new is only that the formal proof now covers genuine points, closing the
gap between sso-upper's `Gadget.lean`, which abstracted points to (address, block) pairs, and the paper proof.

*SAT ⇒ size ≤ K.* Take `mkPt a w` (active block `w`, all others `111`) for `w ∈ pair(σ a)`. It hits a clause pattern
because the tests fix only ones (Lemma N.1(d), `T_only_ones`).

### 2.2 Tiling semantics (`Tiling`, `Gray`)
`gray_adj` with `gray_sub_iff` shows the following. The subcube that is fixed where `g(x)` and `g(x+1)` agree, and
`*` at the single place where they differ, contains exactly those two words. So the P4 address set is
`{(x,y,k),(x+1,y,k)}`; P5 is symmetric. `act` is injective on these sets because x and x+1 have different
parities.

- SAT ⇒ tiling: P3 forces every word `σ(x,y,·)` into `range code`; decode it to a tile `τ(x,y)`. P2 and the
  injectivity of the code give `τ(0,0) = t0`. P4/P5 give `Rh`/`Rv` by contradiction.
- Tiling ⇒ SAT: put `σ := code ∘ τ`. Each P4 clause `(t,u) ∉ Rh` differs from `(τ(x,y), τ(x+1,y))` in some code
  bit.

### 2.3 Theorem B (`ThmB*`)
Write `F_N` for the filter of sso-upper §3. One deliberate change: the NFA copies and tokens carry their depth
`t ≤ m`. This makes `F_N` acyclic for every `N` (the "layered" case) and keeps the size polynomial (`m·|Q|`
copies).
- `reach_pre` / `reach_str`: by reverse induction on the string, with `reach_concat` and inversion of `Step`, the
  cells are exactly:
  - `S(w) = {clk |w|} ∪ {z |w| q : q ∈ run w} ∪ {tok |w| q i a : q ∈ run w, w_i = a}`;
  - `S(p#v) = {λ_{|v|}} ∪ {ℓ(|v|,i,b) : p ∈ 𝓕, p_i = b} ∪ {reg(|v|,j,v_j)}`.
- *Upper bound* (`ThmB.upper`, hypothesis `H.Nonempty`, automatic when `L(N) ≠ ∅`, since then every hitting set
  is nonempty). The members are:
  - `S(w)` for each string `|w| ≤ m`. These are indexed by strings rather than by distinct cells, so there are
    exactly `P_max` of them.
  - `M_{σ,v}` for `σ ∈ H` and `|v| ≤ D`.
  - `{o₀}` and `{o₁}`.

  Closure is checked letter by letter. For example, `S(w)·#` with `|w| = m` lies in `M_{σ,ε}` for a `σ ∈ H` that
  hits `w` when `w ∈ 𝓕`. Then `pfdmDec_of_cover` applies, which needs neither SSO nor a normal form.
- *Lower bound.* Let `F'` be any deterministic simulator and `β(s)` the state reached by `s`.
  `Simulates.reach_ne` separates incompatible strings, with these probes:
  - `κ_{|v|}` separates different lengths of `v`;
  - `ρ_j` separates different `v` of the same length;
  - `q_i` separates patterns that clash at position `i`, for the same `v`;
  - `K`, or the empty probe, separates `ε`, `K` and `p₀#K` from everything else and from each other.

  For each `v`, define a point from each state: bit `i` is true iff some accepted `p` reaching that state has
  `p_i = 1`. These points form a hitting set `H_v` with `|H_v| ≤ |Img_v|`, because clashing patterns never share a
  state. The `Img_v` are pairwise disjoint. Taking `v*` with `|Img_v|` minimal gives
  `|V'| ≥ Σ_v |Img_v| + 3 ≥ T·|H_{v*}| + 3`.
- *Threshold.* `T > P_max + 1` turns `hT+3 ≤ min ≤ hT+P_max+2` into `h ≤ K ⇔ min ≤ KT+P_max+2`.
- *SSO.* Every reached set is contained in a prefix cell, a trie cell, or one sink. This invariant is preserved
  by `post`. The probe `q_i` on a trie cell gives only `o_{p_i}` because `p` is a single pattern.

### 2.4 Gray facts (`GrayFacts`)
The proofs use the recursion `gray (n+1) x = [x ≥ 2^n] :: gray n (x or 2^{n+1}−1−x)`.
- The edge pattern of the middle pair `(2^n−1, 2^n)` is `* :: g_n(2^n−1) = * 1 0^{n−1}`, since `gray n 0 = 0^n`.
- Edges in the low half prepend `0`; edges in the high half prepend `1`, with the reflected index. Parities are
  preserved because `2^{n+1}` is even.
- G1 follows from the same recursion.

**Correction to the round-1 statement of Theorem B(a).** It must read: *a **nonempty** hitting set H gives
PFDMDec(F_N, P_max + |H|·T + 2)*. This is what `ThmB.upper` has always stated (`hne : H.Nonempty`). Without it the
prose claim is false. Refuter 2's counterexample (`refute2/empty_fam.py`): `L(N) = ∅`, `H = ∅`, m = 1, D = 2,
T = 7, P_max = 4. The claimed bound is 6, but the true minimum is 10, because the T trie cells stay pairwise
incompatible. Parts (b)–(d), and (c) in particular, are unaffected; (c) assumes `L(N) ≠ ∅`.

### 2.5 The finite input filter (`ThmBFin`, new)
`Valid` bounds the clock, NFA-copy and token depths by `m`, and the `λ`, literal and register depths by `D`.
Every `Step` rule preserves `Valid`, since each depth increment carries a strict guard `t < m` or `e < D`
(`cases h <;> omega`). Every initial vertex is valid. The repo's `Filter.restrict_toSpec` therefore gives
`(FBfin N m D).toSpec = (FB N m D).toSpec`. `vcode` is injective (`cases <;> simp_all`), so `{v // Valid m D v}`
is `Finite` whenever `Q` is. The end-to-end theorem transfers verbatim to `FBfin`.

The trie NFA of `NonVacuity` has an infinite state type `List (Option Bool)`, so the hypothesis-free trie
corollary is stated only for `FB`. Restricting the trie to lists of length ≤ m would make it finite as well; I did
not do this.

## 3. Deviations from subcube-hit/README.md, all harmless and all stated
- (Round 2) The bit index `k` is now encoded in binary, `binF β k i = testBit k i`, as in the paper. Bit order is
  LSB-at-index-0, a coordinate permutation absorbed by `e`. Round 1 used the Gray code here. As refuter 2 noted,
  that is a bijection on points, not a coordinate permutation, so the paper automaton did not literally discharge
  `hN`. Since β ≤ 1 makes the two codes coincide, the mismatch first appears at b = 4, and the `grayk` mutant in
  §4.1 confirms it.
- P3 is "word ∉ range code" for an arbitrary injective code. With the paper's code (t in binary, MSB first) this
  is exactly README.md's `t ∈ [d, 2^b)`; §4.1 checks this too.
- `F_N` has depth-indexed NFA copies, as above. The vertex type uses ℕ depths, so it is formally infinite.
  Round 2: `ThmBFin.lean` gives the finite restriction with the same specification.
- The family is the set of accepted words of length exactly `m`. `N` may accept other lengths; this is
  irrelevant, because only depth-`m` tokens move on `#`.

## 4. Hostile-referee checks I did

### 4.1 Lean family = language of the round-1 Lemma N.2 automaton (new, computational)
`n2check/lean_family_vs_nfa.py` is my own from-scratch transcription of `TilingN1.family I`, using Lean's `gray`
recursion (not `x^(x>>1)`), `binF`, `act`, `gadPat`, `clausePat` (with a WF assertion), and P2–P5 exactly as in
`Tiling.clauses`. It maps each pattern through an explicit coordinate bijection `e`:
- x, y bits in order;
- k bits reversed, because the paper writes k MSB first;
- block `(px,py,k)` to paper block `(2px+py)·b+k`.

It asserts set equality with both `family_semantic` and `nfa_language` from
`supplement/subcube-hit/nexp/subcube_nexp.py`. The latter is the paper's layered
automaton, which never evaluates `g`.

| command (in `n2check/`) | result |
|---|---|
| `python3 lean_family_vs_nfa.py 1 40 1 4` | OK: 40 instances |
| `python3 lean_family_vs_nfa.py 2 40 1 6` | OK: 40 |
| `python3 lean_family_vs_nfa.py 3 30 2 4` | OK: 30 |
| `python3 lean_family_vs_nfa.py 4 20 2 6` | OK: 20 |
| `python3 lean_family_vs_nfa.py 5 10 3 4` | OK: 10 |
| `python3 lean_family_vs_nfa.py 6 4 3 6` | OK: 4 |
| `MUTANT=grayk python3 lean_family_vs_nfa.py 2 10 1 6` (round-1 Gray-k) | AssertionError at the first b = 4 instance (|F| = 200 on both sides but different sets); the 3 earlier b ≤ 2 instances agree |
| `MUTANT=noP5 python3 lean_family_vs_nfa.py 2 10 1 6` | AssertionError (34 vs 36 patterns) |

Coverage: 144 instances, n ∈ {1,2,3}, d ≤ 6, b ∈ {1,2,4}, m up to 56, NFA up to a few thousand states. Outputs are
in `n2check/run_*.txt` and `n2check/mut_*.txt`. This is evidence, not proof, that hN holds for the paper
automaton. It also checks, for n ≤ 3, that Lean's `gray` agrees with `x ⊕ ⌊x/2⌋` as used by the paper code.

### 4.2 Other checks
- *Is the threshold hypothesis satisfiable?* Yes, `hT_ok`. Are `Inst` and `Tiling` non-trivial? Yes: `tiny` is
  tileable and `bad` is untileable (`bad_not_tiling`). Is `hN` satisfiable? Yes, `trie_acc`.
- *Could `PFDMDec` be trivially true or false?* It is the repo's audited definition. Both directions of `thmB` are
  used, and `lower` is proved against an arbitrary `Fintype` deterministic filter with partial transitions and
  multi-output vertices allowed.
- *Is `gray` really the BRGC used by the automaton argument?* For n = 4, `decide` checks it equals
  `x ⊕ ⌊x/2⌋` bit for bit. For general n this is only folklore here; the Lean proofs use only `gray`'s own
  properties.
- *Does Lemma N.2 hold for the Lean family (binary k, arbitrary injective code)?* With binary k and the paper's
  code it is literally the paper's family (§4.1). For an arbitrary injective code, on paper, yes:
  - The automaton reads `X, Y, κ` and then the 4b blocks.
  - It gets the parities from G1/G4 and the shape of the P4/P5 address part from G3.
  - It remembers κ (b ≤ 2·max(1,⌈log₂ d⌉) values).
  - The non-codewords number `2^b − d = O(d²)` and the forbidden pairs ≤ d², so the union of components has
    poly(n,d) states.

  This is **not** machine-checked.

## 5. Prior work and literature check
- arXiv export API, logs in `lit/`. I queried `formalization AND NEXP`,
  `abs:Lean AND abs:NP-hardness AND abs:formalized`, `abs:"covering array" AND abs:automaton` and
  `abs:"machine-checked" AND abs:"NP-complete"`. None of the results formalises a succinct/NEXP reduction or
  filter minimisation.
- Mechanised complexity reductions exist in general: Cook–Levin in Coq (Gäher–Kunze, ITP 2021) and in
  Isabelle/AFP (Balbach). I cite these from memory; they were not re-fetched.
- The mathematics formalised here is from round 1:
  - sso-upper N1, Lemma N.1 and Theorem B;
  - sso-hard Lemmas 2.1–2.3 and 7.1, reused as `SSOCover.lean`;
  - the Zhang–Shell definitions from the repo's `Pfdm/Filter.lean`.

  The new artefact is the machine-checked chain, not new mathematics.

## 6. Honest assessment
- **What it buys.** The whole combinatorial argument behind the sso-upper route is now checked end to end, at
  every size. Two parts of it were previously only paper proofs plus small instance checks (Theorem B could not be
  checked by computer at tiling sizes, since T > 3^{m+1}/2): the exact-budget core over genuine points and
  Theorem B itself. Checked:
  - Tiling ⇔ hitting number = K ⇔ min(F_N) ≤ KT+P_max+2;
  - F_N is SSO;
  - the two-colour version.

  One of the three independent routes to "SSO PFDM-DEC is NEXP-complete" therefore now rests on:
  - (a) Lemma N.2: a poly-size automaton whose combinatorial core, G1/G3/G4, is checked;
  - (b) standard complexity facts: Exp-Tiling is NEXP-hard, and the maps run in polynomial time.

  The checked part also gives **unconditionally** that the hitting number of 𝓕(I) is ≥ K, with equality iff a
  tiling exists, for every size.
- **What it does not buy.** It is not "NEXP-hardness is machine-checked". Gaps 1–4 of §0 remain. The largest is
  Lemma N.2 as a Lean object: an explicit automaton with a proved state bound. I estimate several hundred more
  lines, mostly bookkeeping between list positions and the `Coord` layout. The 2-observation (Bin) reduction is
  also unformalised.
- **Weak points.**
  - The vertex type: resolved in round 2 by `ThmBFin.lean`, except for the trie corollary, whose `Q` is infinite.
  - The BRGC identification `gray n x = x ⊕ ⌊x/2⌋` is checked by `decide` for n = 4 and by Python (§4.1) for
    n ≤ 3. It is not proved for all n. No Lean proof depends on it; only the link to the paper's automaton code
    does.
  - `SSOCover.lean` is a copy of sso-hard's file; the copy and the original were compiled with the same toolchain
    and give the same axioms.

## 7. Round-2 changes in response to the refuters
| refuter point | action |
|---|---|
| R1, R2: Theorem B(a) wording omits `H` nonempty (R2 gave a counterexample) | **Fixed in the prose** (§2.3, §2.4 note). The Lean `ThmB.upper` was always correct. |
| R2: Gray-coded k means the paper's Lemma N.2 automaton does not literally discharge `hN` | **Fixed in Lean**: `enc` now uses `binF` (binary k); `Gray.binF_bijective` is new. All downstream files rebuild unchanged. Confirmed by the §4.1 cross-check plus the `grayk` mutant. |
| R2, R3: infinite vertex type | **Fixed**: `ThmBFin.lean` (`FBfin_toSpec`, `Finite` instance, `tiling_iff_pfdm_fin`). |
| R3: "removes an informal domination step" overclaims; the paper proof was already domination-free | **Withdrawn and reworded** (§2.1, results list). |
| R3: "apart from the size of the automaton" undersells the gap | **Reworded** (§0 gap 1, one-line summary). |
| R1: β must be O(log log d) for polynomiality | Stated in §0 gap 1. |
| R3: gray = BRGC for all n | Not done. Extra Python evidence for n ≤ 3 (§4.1). |
| R3: literature (arXiv:2612.18470 survey) | Cited as context for gap 2, from the refuter's report; not re-read by me. |
