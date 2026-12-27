# The Lean theorem behind the NEXP-hardness proof (`Headline.MAIN`)

> **Supports:** theory paper Thm 7.1 and §7.2; the Lean parts of Thms 4.4, 5.2, 6.2, 3.1 and Lemma 5.4.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Lemma N.2 = Lemma 4.3 (an alternative NFA); Theorem B / `ThmB` = Thm 5.2; `Bin` = Thm 6.2; Theorem C = Thm 3.1; `lean-subcube` = [`../lean-subcube-chain/`](../lean-subcube-chain/); `lean-bin` = [`../lean-binary-alphabet/`](../lean-binary-alphabet/).
>
> **Quick check** (from the repository root): `(cd supplement/lean-headline/work && ./build.sh)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track lean-rest: closing the remaining Lean gaps of the SSO headline (revised after review)

All files are under `supplement/lean-headline`.
The workspace `work/` contains copies of the round-2 lean-subcube files (unchanged), the round-2 lean-bin
development split into importable modules (`BinMod.lean` = `Compose2.lean` lines 515–1478, `ExtraMod.lean` =
`Extra.lean`), and **eleven new files** (about 1,900 lines). The pre-review version of this report,
`FINAL_preReview.md`, is not kept in this folder; superseded, see docs/PROCESS.md. §7 lists what the three refuters found and what changed.

## 0. Bottom line

### 0.1 What is machine-checked (and what it does and does not mean)

**Correctness and size of an explicitly defined construction are machine-checked. That the construction is a
polynomial-time reduction is not.** This distinction is essential. Refuter 3 proved
(`refute3/lean/Cheat.lean`, `TRIVIAL_MAIN`, sorry-free, standard axioms) that the iff, SSO, acyclicity and size
conjuncts of `MAIN` are *also* satisfied by a trivial non-uniform map R ↦ (2-vertex filter whose colour function
decides `R.Tileable` classically, k = 1). So the statement of `MAIN` alone certifies nothing about hardness.
What makes `finalFilter` a reduction is:
- (i) the definitions of `NX`, `FBfin`, `F2`, `binFin`, `sepOf`, which are checked to be uniform **only by reading
  them** (none mentions `Tiling`/`Tileable` or case-splits on them; refuters 2 and 3 grepped this independently);
- (ii) `LEMMA_N2`, which **does** have non-trivialisable content: an NFA with ≤ 2368·X⁵ states whose length-m
  language is exactly the SUBCUBE-HIT family. Polynomially many states cannot encode an arbitrary subset of
  {0,1,*}^m, so this bound plus exact acceptance is a genuine combinatorial statement;
- (iii) a running-time argument, which is on paper only.

Correct grade: *"correctness of the explicitly defined construction is machine-checked; uniformity /
reduction-hood is not."*

`Headline.MAIN` (`work/Main.lean`), for every Exp-Tiling instance `R = (n, d, R_h, R_v, t₀)`, `X = n + d + 1`,
canonical bit width β (least with `d ≤ 2^(2^β)`) and canonical binary tile code:

1. `R.Tileable ↔ PFDMDec (finalFilter R).toSpec (finalK R)`, where `finalFilter R : Filter (VFinal R) Bin.Bit Bool`
   has **2 observations** `{a,b}` and **2 colours** by its type; `PFDMDec` is the repo's audited definition
   (`lean/Pfdm/Filter.lean`).
2. `finalFilter R` is single-coloured, **SSO** and **acyclic**.
3. **Size:** `|VFinal R| ≤ 10^12 · X^13`, `finalK R < 2^(200·X²)` (`finalK_eq` gives the closed form).
4. **DISJOINT-SEP:** `R.Tileable ↔ SepDec (sepX R) (K·T + P_max + 2)`, `L₁ ∩ L₀ = ∅`, ≤ `10^9·X^11` NFA states,
   ≤ `90·X²` letters (the alphabet grows with the instance; it is **not** a fixed or bit-encoded alphabet).

**New after review** (`work/Finite.lean`, `Headline.sepX_len`, `sepX_finite`, `MAIN'`): every word of
`L₁ ∪ L₀` has length ≤ `m + D + 3 ≤ 1000·X²`, so **both languages are finite** — "disjoint *finite* NFA
languages" is now machine-checked rather than asserted. Proof: the rank `rk0` of lean-subcube's `F_N` strictly
increases along edges and is ≤ m + D + 2, so any reachable word has length ≤ m + D + 2 (`reaches_rank`,
`reach_len`); words of `L_b` are `s·c` with `s` reachable (`L1_sepOf`, `L0_sepOf`); and
`List.finite_length_le`.

`Headline.LEMMA_N2`: the explicit automaton `NX R` has ≤ `2368·X^5` states, `m ≤ 15·X²`, and for every `p` of
length `m`, `Acc (NX R) m p ↔ p ∘ eX R ∈ family R`. **Precise wording:** the dependency of the headline on the
paper's Lemma N.2 is *discharged by an alternative automaton* (a branch NFA, §2). The paper's own DFA
construction remains checked only computationally (round 2, `n2check`). `family` is lean-subcube's definition;
but since `MAIN` is end-to-end (Tileable ↔ PFDMDec), `family` need not be trusted for the headline.

**"Explicit"** means: closed Lean terms, *explicit up to a classical choice of letter enumeration*
(`Fintype.equivFin` in `binFin`) and `Fintype.ofFinite` cardinality instances. The enumeration is arbitrary but
fixed; it does not depend on tileability.

### 0.2 Audit
- `Headline.MAIN`, `LEMMA_N2`, `MAIN'`, `sepX_finite`, `pfdm_iff_sep` depend only on
  `[propext, Classical.choice, Quot.sound]`; `sep_disjoint` on `[propext, Quot.sound]`.
- **Sweep fixed after review.** The old `Audit2` selected by namespace prefix (refuter 1: incomplete). The new
  `work/Audit3.lean` selects by **defining module** over all 23 workspace modules (incl. `BinMod`, `ExtraMod`,
  `Finite`): `checked 1399 theorem/def declarations (incl. auxiliary) in 23 modules; non-standard axioms: []`
  (log `work/audit3.log`). The only declarations flagged as non-safe are compiler auxiliaries
  `ThmB.Vx.ctorIdx._impl`, `ThmB.Obs.ctorIdx._impl`, `Pfdm.Bin.Bit.ctorIdx._impl`, `Gray.gray._unsafe_rec`,
  `Pfdm.ClosedCover.idx._unsafe_rec` — code-generation artefacts of compiled definitions, not used by the kernel
  and not appearing in any axiom list.
- `grep -nE "sorry|admit|native_decide|^axiom|implemented_by|extern|unsafe"` on the sources matches only a docstring.
- Clean rebuild after review: all 23 source modules (incl. `Finite`) plus `Audit3`, from an empty `out/` in `rebuild3/` (fresh copies of `work/*.lean`); log `rebuild3/build.log`: 0 errors, same axiom lists, same sweep output.

### 0.3 Not machine-checked (open, with concrete routes — *not* barriers)

The pre-review report called these a "barrier". **That was overstated and is withdrawn.** Refuter 2 found that
Senellart's Lean 4 library *DescriptiveComplexity* (arXiv:2609.18261, extended in arXiv:2612.18682;
github.com/PierreSenellart/descriptive-complexity, Lean v4.37 + Mathlib) already contains
`wideTiling_NEXPTIME_hard`/`wideTiling_NEXPTIME_complete` (`Problems/Wide/TilingHard.lean:181,191`) for a
2ⁿ×2ⁿ square-tiling problem, plus `wideAccept_…`, `wideRegAccept_…` and `epr_mem_NEXPTIME`. I inspected the
downloaded copy (`refute2/dl/dc/`): `NEXPTIME := NP.exp` is defined descriptively (`Exponential/Classes.lean:99`;
∃SO over an exponential expansion, reductions first-order), and `WideTiling` has an FO-described bottom row and
accepting tiles, unlike our `Raw.Tileable` (origin tile only). A grep of that library finds no automaton-
minimisation, consistent-DFA or filter problem. So:

1. **NEXP-hardness of a 2ⁿ×2ⁿ tiling problem is already formalised in Lean** (not by us). Missing: a bridge
   `WideTiling → Raw.Tileable` (forcing the bottom row from an origin tile, handling the accepting mark).
2. **Reduction-hood of R ↦ (finalFilter R, finalK R) / sepX R** is not formalised. Route: express it as a
   first-order reduction in that framework. Difficulties (unverified): the threshold `finalK` is a binary number
   of ~X² bits, the observations are bit-encoded via `binFin`, and the instance would have to be presented as a
   finite structure; also our development uses Lean 4.38/new Mathlib vs. the library's v4.37, so a port is needed.
   A cheaper intermediate step is making the definitions computable (Decidable `R_h`, `R_v`, a concrete
   enumeration instead of `equivFin`) and proving a cost bound in some model.
3. **NEXP membership** of SSO PFDM-DEC and DISJOINT-SEP (pfdm.tex `thm:nexp`): not formalised; the library's
   `mem_NEXPTIME_iff_sigmaSONewExpDefinable` is a possible route.
4. **Unchanged scope:** Theorem C(ii) (DISJOINT-SEP → 2-colour SSO) is not formalised; neither is the bit-letter
   version of C(i).

**One-line summary for citation.** For explicitly defined, polynomially bounded instances, Lean checks that
Exp-Tiling instance R is tileable iff the 2-observation 2-colour acyclic SSO filter `finalFilter R` has a
≤ `finalK R`-state deterministic simulator, and iff two disjoint *finite* NFA languages are separated by a
≤ k-state complete DFA; Lemma N.2's role is discharged by a verified polynomial-size NFA. Uniformity /
polynomial-time computability of the map, and the hardness of the source tiling variant, are not formalised —
the latter exists in a neighbouring Lean library for a slightly different tiling variant.

## 1. Files (new, in `work/`)

| file | lines | content | main results |
|---|---|---|---|
| `Machine.lean` | 203 | A generic layered NFA. It guesses a *branch* `b` and then checks letter constraints position by position, plus two parity counters on two coordinate regions. State = (branch, position, parity, parity). | `run_M` (run invariant), `acc_M` (language), `card_St` = \|B\|·(m+1)·4 |
| `EdgeIdx.lean` | 96 | G3/G4 restated in index form: `shp s bits` is the word `u * 1 0…0` with `*` at position s | `edge_shp`, `edge_shp_complete`, `shp_unique` |
| `LemmaN2.lean` | 560 | **Lemma N.2.** Five branch families: P1 (πx, πy, k, gadget g), P2 (k), P3 (πx, πy, non-codeword w), P4 (`*`-position s, πy, forbidden (t,u)), P5 (πx, s, (t,u)) | `good_of_mem`, `mem_of_good`, **`N2_lang`**, `card_Br`, **`N2_card`** |
| `TheoremC.lean` | 297 | DISJOINT-SEP: `SepInst`, `CDFA`, `SepDec`; the reduction `sepOf` | **`pfdm_iff_sep`** (k ≥ 2), **`sep_disjoint`** |
| `Headline.lean` | 251 | The explicit order `eX`, the `Raw` instances, canonical β and code, `FBfin` SSO, the composition with `compress_iff` and `binFin` | `tiling_iff_final`, **`headline`**, `final_sso`, `finalK_eq`, **`headline_sep`** |
| `Size.lean` | 200 | Polynomial bounds | `pow_beta_le` (2^b ≤ X²), `NX_card_poly`, `coords_poly`, **`final_card_poly`**, `sep_card_poly`, **`finalK_bits`** |
| `Acyclic.lean` | 94 | Rank functions; uses lean-bin's `bin_acyclic`; non-vacuity | **`final_acyclic`**; `rawTiny_yes` (a YES instance), `rawBad_no` (a NO instance) |
| `Main.lean` | 57 | The bundled statements | **`MAIN`**, **`LEMMA_N2`** |
| `Audit2.lean` | 35 | old prefix-based axiom sweep (superseded) | `checked 931 declarations; non-standard axioms: []` |
| `Finite.lean` | 80 | **new after review**: bounded length and finiteness of L₁, L₀ | `reaches_rank`, `sepX_len`, **`sepX_finite`**, **`MAIN'`** |
| `Audit3.lean` | 40 | **new after review**: module-based axiom sweep | `checked 1399 … non-standard axioms: []` |

**Build.** Toolchain lean-4.38.0-rc2, with the Mathlib in `lean`. The log is `work/build_full.log`;
a clean build of all 23 modules took 13m21s wall clock on this (loaded) machine, with 0 errors.
```
cd supplement/lean-headline/work
rm -rf out && mkdir out
./build.sh SSOCover SubcubeCore Gray GrayFacts Tiling ThmBDefs ThmBUpper ThmBLower EndToEnd ThmBSSO \
  NonVacuity ThmBFin BinMod ExtraMod Machine EdgeIdx LemmaN2 TheoremC Headline Size Acyclic Main Finite Audit3
grep -c error build_full.log      # 0
```

## 2. Lemma N.2: statement and proof (mirrors the Lean)

**Family.** The coordinates are `ι = AB ⊕ (J × Fin 3)`, with `AB = Fin n ⊕ Fin n ⊕ Fin β` (X bits, Y bits, k bits)
and `J = Bool × Bool × Fin b`. `family I = P1 ∪ {clausePat c : c ∈ P2…P5}` exactly as in lean-subcube's
`Tiling.lean`. Every family member is described by position-wise constraints plus at most two parity constraints:

| branch | X bits | Y bits | k bits | data block `(a′,b′,k′)`, row r | parity |
|---|---|---|---|---|---|
| P1 `(πx,πy,k,g)` | any bit | any bit | bin(k) | `γ_g r` if `(a′,b′,k′)=(πx,πy,k)`, else `1` | X ≡ πx, Y ≡ πy |
| P2 `k` | 0 | 0 | bin(k) | `T(code t₀)_k` if `(a′,b′,k′)=(0,0,k)`, else `*` | none |
| P3 `(πx,πy,w)` | any bit | any bit | `*` | `T(¬w_{k′})` if `(a′,b′)=(πx,πy)`, else `*` | X ≡ πx, Y ≡ πy |
| P4 `(s,πy,(t,u))` | shape: bit for i<s, `*` at s, then `1 0…0` | any bit | `*` | if `b′=πy`: `T(¬code(t)_{k′})` when `a′=[s+1<n]`, else `T(¬code(u)_{k′})`; if `b′≠πy`: `*` | Y ≡ πy |
| P5 `(πx,s,(t,u))` | any bit | shape | `*` | symmetric | X ≡ πx |

**Proof of `N2_lang`.** By `acc_M`, the automaton accepts p iff some branch admits `p∘e`.

*Family ⇒ branch* (`good_of_mem`). Write the address as `enc x y k` (`enc_surj`); then
`act(enc x y k) = (x mod 2, y mod 2, k)`.
- X/Y parity is `x mod 2` by **G1** (`gray_parity`, via `List.count_ofFn`).
- For P4, the X part of `α4` is the edge pattern `edge n x`. By **G3/G4** (`edge_shp`) it equals `shp s bits`
  for some `s < n`, with `x odd ⇔ s+1 < n`.
- Data blocks are evaluated with `cp_some`/`cp_none`. These say that `clausePat` at block j is `T(lit a)` for the
  unique address `a ∈ α` with `act a = j`, using WF; otherwise it is `*`. For P4/P5, the second address of the
  edge has the opposite parity (`par_nxt`), so every block of the right Y-parity is hit by exactly one of the two
  addresses.

*Branch ⇒ family* (`mem_of_good`). Recover x and y from the X/Y bits by surjectivity of the Gray code.
- The parity constraint together with G1 gives `x mod 2 = πx`.
- For P4, **G3 completeness** (`edge_shp_complete`) yields an x with `edge n x = shp s bits`. Then `shp_unique`
  shows the `*` position of x's edge pattern is the branch's s, so `x mod 2 = [s+1<n]`.
- The pattern then equals the corresponding `gadPat`/`clausePat`, checked coordinate by coordinate.

**Size.** `|Br| = 28b + b + 4|NC| + 2n|NR_h| + 2n|NR_v| ≤ 29·2^β + 4·2^(2^β) + 4nd²`, so
`|states| ≤ |Br|·(m+1)·4`. For the canonical β (`Size.pow_beta_le`): if β = 0 then 2^b = 2; otherwise
minimality gives `2^(2^(β−1)) < d`, hence `2^b < d²`. In both cases `2^b ≤ max(2, d²) ≤ X²`, which gives
`≤ 2368·X^5`.

Differences from the paper's Lemma N.2:
- My automaton is a union of position-constraint branches (an NFA), not the paper's DFA.
- P3 has one branch per non-codeword, rather than a prefix description of `[d, 2^b)`. This keeps it valid for an
  arbitrary injective code.

Both differences are harmless for polynomiality.

## 3. Theorem C(i) (DISJOINT-SEP from SSO)

`sepOf F col` has:
- states `V ⊕ {acc₀, acc₁}` and letters `Y ⊕ C`;
- transitions `v →^y w` for `y ∈ τ(v,w)`, and `v →^c acc_{[col v = c]}`;
- final sets `F₁ = {acc₁}` and `F₀ = {acc₀}`.

**Deviation from sso-upper Theorem C(i).** There is one query letter per colour instead of `2⌈log₂|C|⌉` bit
letters. This is fine for NEXP-hardness, since |C| is part of the input. Our instance has |C| = 3.

The language characterisation (`L1_sepOf`, `L0_sepOf`): `w ∈ L_b` iff `w = s·c` with `s ∈ L(F)` and some
`v ∈ V_F(s)` has `[col v = c] = b`.

**Disjointness** follows from SSO (`sep_disjoint`).

**⇒** (`sep_of_pfdm`, needs k ≥ 2).
- The simulator `F'` gives a transition function `detδ` (by choice). `det_run_mem` shows its run lies in
  `V_{F'}(s)` for `s ∈ L(F')`.
- The DFA states are `V' ⊕ Fin(k−|V'|)`, which has exactly k elements. Since k ≥ 2, it contains two distinct
  states a₁ (accepting) and a₀.
- On query c from state q, go to a₁ iff `c ∈ c_{F'}(q)`. By SSO and simulation, `c_{F'}(q) = {col(V_F(s))}`.

**⇐** (`pfdm_of_sep`). The DFA's restriction to `Y` becomes a `DetFilter`. Its colour at q is
`{c : δ(q,c) ∈ acc}`, which is exactly `{col(V_F(s))}` on reachable states. This needs `Nonempty C` only for
unreachable states.

**Consequence** (`headline_sep`). Tileable ⇔ `SepDec(sepOf(F_N), K·T+P_max+2)`. Since `K·T+P_max+2 ≥ 2`, the
k ≥ 2 side condition holds.

## 4. Composition (Bin ∘ F2 ∘ F_N as one theorem)

`tiling_iff_final` composes three results:
- `tiling_iff_pfdm_fin` (lean-subcube; Theorem B on the finite restriction `FBfin`);
- `compress_iff` (sso-hard 7.1);
- `Bin.binFin_iff` (lean-bin).

The needed side conditions are proved here:
- `FBfin` is single-coloured and SSO (`FBfin_sso`). Reach sets of the restriction project into those of `FB`.
- V₀ is nonempty.
- `Fintype` instances for the observations (`obsEquiv`, `|Obs| = m+2D+6`) and for the valid vertices
  (`card_valid`, via lean-subcube's injective `vcode`).

`final_sso` reuses lean-bin's `bin_sso` and `bin_singleColour'`. `final_acyclic` uses explicit ranks: on `FBfin`,
clk/z/tok at depth t have rank t, trie vertices `m+1+e`, and sinks `m+D+2`. These ranks lift to `F2`, and
lean-bin's `bin_acyclic` finishes.

**Non-vacuity.** `rawTiny_yes` and `rawBad_no` use `headline` in both directions on concrete instances. Two
mutants of `LemmaN2.lean` were also tried (`mutants/`). The first flips one literal in the P4 data. The second
moves the boundary of the P4 shape constraint. Both fail to compile: 2 and 3 errors respectively
(`mutants/mutant_errors.txt`).

**Concrete sizes** (`code/sizes.py`, with output in `code/sizes_out.txt`). The formulas are transcribed from the
Lean definitions and are consistent with the Lean bounds. The upper bound on the final vertex type is:
- about 1.1·10^11 for n = d = 1;
- about 1.5·10^20 for (n, d) = (20, 100).

The automaton itself is small: 2,220 states for n = d = 1, and 4.5·10^8 states at (20, 100).

The final-filter bound has degree 13. It is crude: it counts the full typed vertex space, in which token vertices
carry both an NFA state and a position. It is polynomial but far from tight.

## 5. Hostile self-review (revised)

- **Does MAIN certify a reduction?** No (refuter 3, `TRIVIAL_MAIN`). See §0.1. The non-trivialisable machine-checked
  content is: LEMMA_N2 (polynomial NFA for an explicit family), Theorem C(i) as a statement about *all* SSO
  filters, Theorem B/N1 for the explicit trie construction, and the Bin/compress steps as general theorems.
  The composition MAIN is correct for the explicit construction, whose uniformity is by inspection.
- **Is `family` the right family?** It is lean-subcube's `TilingN1.family`; `MAIN` is end-to-end so this does not
  matter for the headline. Round-2 `n2check` matched it to the paper automaton on 144 instances.
- **Hidden exponential in a type?** `Br` contains `{w : Fin b → Bool // w ∉ range code}`, exponential in b = 2^β,
  but `pow_beta_le` proves `2^b ≤ X²` for the canonical β. For the generic `headline_inst` (arbitrary β) the bound
  contains `2^(2^β)`; the polynomial theorems are stated for `Raw` only.
- **Threshold polynomial?** `finalK_bits`: `finalK < 2^(200 X²)`.
- **2 observations, 2 colours** are in the type `Filter (VFinal R) Bin.Bit Bool`.
- **Finite languages** — previously asserted, now proved (`sepX_finite`).
- **Alphabet of DISJOINT-SEP** is `Obs ⊕ Option Bool`, ≤ 90X² letters, growing with the instance. Hardness for a
  *fixed* alphabet is not formalised here (it would need the bit-letter C(i) or a Bin-style compression of the NFA).
- **Axiom sweep** now module-based (§0.2).
- **Prior-work claim** "no prior formalisation of a succinct (NEXP) reduction" was **false** and is withdrawn (§6).

## 6. Literature (revised)

- arXiv API queries logged in `lit/arxiv_round3.txt`, abstracts in `lit/abstracts_round3.txt` (fetched abstracts, not kept) (5 keyword queries —
  too few; they missed the item below).
- **Senellart, *Descriptive Complexity in Lean*** (arXiv:2609.18261) and Senellart–Gnatenko et al.
  (arXiv:2612.18682, mechanising PODS/ICDT hardness results): Lean 4 library with complete problems for many
  classes including **NEXPTIME** (`wideTiling_NEXPTIME_complete`, `wideAccept_NEXPTIME_complete`,
  `wideRegAccept_NEXPTIME_complete`, `epr_mem_NEXPTIME`), with first-order reductions and bridges to machines.
  This is prior Lean work on NEXP-hard succinct tiling; my earlier claim of no prior formalisation of a succinct
  (NEXP) reduction is withdrawn. Checked by reading the downloaded source (`refute2/dl/dc/`), not by building it.
  Its problem catalogue (grep) contains no DFA-separation, consistent-DFA or filter-minimisation problem, so the
  *specific* results here (SSO PFDM-DEC, DISJOINT-SEP) are, as far as that grep shows, not formalised there.
- Kreuzer–Nipkow (Isabelle NP-hardness reductions, arXiv:2306.08375); the Rocq Cook–Levin development with cost
  analysis in the λ-calculus L (via survey arXiv:2612.18470).
- DFAMiner (arXiv:2405.18871), L#-separating automata (arXiv:2605.15294): algorithmic, no complexity formalisation.
- Gold 1978: minimum consistent DFA is NP-complete for explicit samples; DISJOINT-SEP is its succinct (NFA-given)
  form.

## 7. Review response (round 3)

| refuter point | action |
|---|---|
| R1: Audit2 sweep is prefix-based, may miss namespaces | Replaced by module-based `Audit3` (1399 decls, 23 modules, no non-standard axioms) |
| R1/R2: "explicit" too strong | Reworded: explicit up to a classical choice of letter enumeration |
| R1/R2: Lemma N.2 "closed" | Reworded: dependency discharged by an alternative verified NFA; paper DFA computationally checked only |
| R2/R3: L₁, L₀ finiteness not proved | **Fixed**: `sepX_len`, `sepX_finite`, `MAIN'` (`work/Finite.lean`) |
| R2/R3: alphabet not fixed | Stated explicitly (§0.1 item 4, §5) |
| R2: "no prior formalisation of succinct NEXP reduction" false | **Withdrawn**; DescriptiveComplexity cited (§6) |
| R2/R3: "barrier" overstated | **Downgraded** to "open, with concrete route" (§0.3) |
| R3: MAIN satisfied by a trivial classical map | **Accepted**; grading changed to "correctness of explicit construction machine-checked, reduction-hood not" (§0.1) |
| R2: C(i) brute force (6000 random SSO filters, 0 mismatches for k ≥ 2; 28 on non-SSO) | Independent confirmation; recorded |

