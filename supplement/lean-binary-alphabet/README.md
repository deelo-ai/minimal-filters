# The alphabet reduction Bin(G) in Lean

> **Supports:** theory paper Thm 6.2 and Lemmas 6.3–6.6 (now also built as part of [`../lean-headline/`](../lean-headline/)).
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem `thm:B` of `pfdm.tex` = Thm 6.2; `con:bin` = Construction 6.1; `lem:bin-reach`, `lem:bin-upper`, `lem:bin-phases`, `lem:bin-extract` = Lemmas 6.3–6.6.
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track lean-bin (round 2, after refutation): Theorem thm:B of pfdm.tex in Lean 4

## 0. Headline, stated precisely

The following clauses of Theorem `thm:B` of the earlier report `pfdm.tex` (not included in this repository) (the theorem on Bin in the theory paper) (exact alphabet reduction) are machine-checked in
Lean 4 + Mathlib:
- the min identity `min(Bin(G)) = (|Y|+1)·min(G) + 1`;
- the vertex count `2(|Y|+1)|V|+2`;
- `|V₀^B| = |V₀|`;
- the colours (Bin uses only colours of `G` plus `γ0, γ1`);
- vertex single-output preservation;
- **acyclicity preservation**, new in round 2;
- determinism preservation, new in round 2 and needed by the param track;
- string single-output (SSO) preservation.

There is no `sorry`, `admit` or `native_decide`, and no new axiom. Every declaration depends only on
`propext`, `Classical.choice` and `Quot.sound`.

**Not** machine-checked:
- the polynomial-time clause of thm:B;
- the degenerate cases of cor:binary;
- the exact `L_ρ` form of lem:bin-reach(b);
- the variant constructions `Bin'` (sso-hard) and `Bin_sep` (intermediate) used downstream (§5).

Round-1 wording corrected. Round 1 said "thm:B fully machine-checked in its literal form". That was an
overstatement, because acyclicity and polynomial time were missing (refuter 3). Acyclicity is now proved.
Polynomial time is still on paper only, so I do not claim the whole theorem statement.

The Compose.lean section heading said "machine-checked end to end". That was wrong and is fixed in
`v2/Compose2.lean`. Only the correctness (not the running time) of one reduction step is machine-checked.
The NEXP-hardness source reductions are not.

## 1. Files

All files are under `supplement/lean-binary-alphabet`.

| file | content |
|---|---|
| `Bin.lean` | Round-1 file, unchanged. 1011 lines, sha256 `9b52d391…0c21`, 122 decls. |
| `v2/Extra.lean` | Round-2 additions: acyclicity, determinism, `ncard V₀`, colours, (non-)vacuity examples. |
| `v2/Bin2.lean` | **The current file**: `import Mathlib.Data.Set.Card` + `Bin.lean` up to `end Pfdm` + `Extra.lean` + the audit tail. 1170 lines, sha256 `c2078908c661327b9ce1594ba0fa1f7e4a615c755c45b278ff1fb5fab7556c40`. |
| `v2/lean_output2.txt` | Compiler output for Bin2.lean. |
| `v2/Compose2.lean`, `v2/compose_output2.txt` | Composition with sso-hard's SSO.lean, with the corrected heading. sha256 `064d33a8…6c40`. |
| `v2/BinMut.lean`, `v2/mutation_output.txt` | Mutation tests (§4). |
| `v2/py/binsep.py`, `v2/py/binsep_control.py` | Exact spec-equality check of `Bin` vs `Bin_sep` (§5). |
| `refute1/`, `refute2/`, `refute3/` | The refuters' independent reruns and SAT checks (they did not edit the Lean files). |

Commands, using toolchain v4.38.0-rc2 and Mathlib 28937b8 (the same as `lean/`):
```
cd lean
# needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH (e.g. via elan)
lake env lean ../supplement/lean-binary-alphabet/v2/Bin2.lean     > ../supplement/lean-binary-alphabet/v2/lean_output2.txt      # ~15 s
lake env lean ../supplement/lean-binary-alphabet/v2/Compose2.lean > ../supplement/lean-binary-alphabet/v2/compose_output2.txt
python3 ../supplement/lean-binary-alphabet/v2/py/binsep.py {1,2,3} 3000
```

Output:
- `lean_output2.txt` has 0 errors and 7 warnings (deprecations and an unused-tactic linter).
- Every `#print axioms` line is a subset of `[propext, Classical.choice, Quot.sound]`.
- The sweep reports `checked 149 declarations in namespace Pfdm.Bin; non-standard axioms: []` and
  `axioms/opaque/unsafe/partial decls in Pfdm.Bin: []`.
- `compose_output2.txt` has 0 errors. `bin_F2_iff` and `bin_F2_sso` depend on
  `[propext, Classical.choice, Quot.sound]`.

The definitions `Filter`, `reach`, `out`, `L`, `Simulates`, `IsDeterministic`, `PFDMDec` and `toSpec` are
those of `lean/Pfdm/Filter.lean`, unchanged. Refuters 1 and 2 verified that this file is byte-identical to
the repo's `lean/Pfdm`.

## 2. Statements (Lean names)

**Setting.**
- `G : Filter V Y C`, with `e : Y → Fin n` injective and `n ≥ 1`.
- `γ0 ≠ γ1` and `V₀ ≠ ∅`.
- `binFin G γ0 γ1 := bin G (Fintype.equivFin Y) γ0 γ1`, so `n = |Y|`.

**Construction.** `bin G e γ0 γ1` is Construction `con:bin` taken literally:
- vertices `(V × Bool × Fin (n+1)) ⊕ Bool`;
- transitions `τB` = (B1)–(B4), and `∅` otherwise;
- colours `c(v)` at phase 0, `{γ0}` at phases 1..n, `{γ1}` at `X` and `X'`;
- `V₀^B = {[v,0,0] : v ∈ V₀}`.

`minStates S := sInf {k | PFDMDec S k}`. This is 0 if no simulator exists, which cannot happen for finite
`V` (`Filter.pfdmDec_det`).

| Lean | Paper |
|---|---|
| `bin_upper : PFDMDec G k → PFDMDec (Bin G) ((n+1)k+1)` | lem:bin-upper |
| `Q_disjoint`, `xhat_not_mem` | lem:bin-phases |
| `ext_isDeterministic`, `ext_simulates` | lem:bin-extract |
| `bin_lower : PFDMDec (Bin G) N → PFDMDec G ((N-1)/(n+1))` | thm:B, lower bound |
| `bin_iff : PFDMDec (Bin G) ((n+1)k+1) ↔ PFDMDec G k` | |
| `bin_pfdmDec_iff : PFDMDec (Bin G) N ↔ 1 ≤ N ∧ PFDMDec G ((N-1)/(n+1))` (all `N`) | full threshold table |
| `minStates_binFin` (finite `V : Type`, `[Fintype Y] [Nonempty Y]`): `minStates (binFin G γ0 γ1) = (card Y+1)·minStates G + 1` | thm:B identity, literal |
| `card_BV` : `card = 2(n+1)|V|+2` | size clause |
| `bin_V0` (image) and **`bin_V0_ncard` : `ncard V₀^B = ncard V₀`** (new) | "\|V₀\| initial vertices" |
| **`bin_colours` : `c^B(u) ⊆ ⋃_v c(v) ∪ {γ0,γ1}`** (new) | "with the colours of G" |
| `bin_singleColour`, `bin_singleColour'` | vertex single-output clause |
| **`bin_acyclic : Acyclic G → Acyclic (Bin G)`** (new) | acyclicity clause |
| **`bin_isDeterministic : e injective → G det. → Bin G det.`** (new) | used in param Thm D |
| `reach_shape`, `bin_sso` | lem:bin-reach(b), weak form; SSO preservation |
| `binG1_min : minStates (binFin G1 false true) = 3` | non-vacuity of the identity |
| **`G0_acyclic`, `binG0_acyclic`, `G1_not_acyclic`, `binG1_not_acyclic`** (new) | non-vacuity of `Acyclic` (it is neither trivially true nor trivially false) |
| `bin_F2_iff`, `bin_F2_sso` (Compose2.lean) | sso-hard `compress_iff` composed with Bin: SSO with C colours → SSO over {a,b}, 2 colours, threshold `(\|Y⊕C\|+1)(k+1)+1` |

`Acyclic F := ∀ v, ¬ TransGen (fun u w => (F.τ u w).Nonempty) v v`. This says the transition graph has no
cycle, with self-loops counting as cycles. It is pfdm.tex l.415.

## 3. Proofs

### 3.1 Identity (unchanged from round 1; reviewed by three refuters, none broke it)

Write `ρ = a^n b`, `h(y) = a^{e y} b` and `code(s) = h(ρ y₁ ρ y₂ ⋯)`.

**One-step post lemmas.**
- `post(S(R,ι,j),a) = S(R,ι,j+1)` for `j<n`.
- `post(S(R,ι,n),a) = {X}` if `R≠∅`.
- `post({X},a) = {X'}`.
- `post(S(R,ι,e y),b) = S(post_G(R,y),0,0)`. This uses injectivity of `e`.
- `post(S(R,0,n),b) = S(R,1,0)`.
- All other steps give `∅`.

These give `V_B(code s·a^j) = S(V_G(s),0,j)`.

**Upper bound.** Take the simulator `H` on `(Q'×Fin m) ⊕ {x̂}` and prove the invariant `upH_inv` by
induction on `w`.

**Lower bound.** For any deterministic `H` with `N` states:
- Put `Q_t = {δ_H(code s·a^t) : s ∈ L(G)}`.
- The sets `Q_t` are pairwise disjoint: the suffix `a^{m-t'}` gives `{γ0}` on one side and `{γ1}` on the
  other.
- `x̂ = δ(a^m)` lies outside every `Q_t`. For `t = 0` use the suffix `a`; this needs `n≥1`.
- Each `Q_t` carries a deterministic simulator `G^{(t)}` of `G`, with transitions
  `p –y→ δ(p, a^{n-t} b h(y) a^t)` and colour `c_H(δ(p,a^{n-t}b))`.
- Hence `(n+1)·min_t|Q_t| + 1 ≤ N`.

Full details are in the comments of Bin.lean.

### 3.2 Acyclicity preservation (new; `bin_acyclic`)

Let `rk(ι,j) = [ι]·(n+1) + j`. Define the relation `Rel` on `V^B`:
- `Rel([v,ι,j],[v',ι',j'])` holds iff `v ⇝⁺_G v'` (a non-empty path in G), or `v = v'` and
  `rk(ι,j) < rk(ι',j')`.
- `Rel([·],X^{(')})` is always true.
- `Rel(X,X')` is true; `Rel(X,X)`, `Rel(X',·)` and `Rel(X^{(')},[·])` are false.

**Every edge satisfies Rel (`rel_of_edge`).**
- (B1) keeps `v` and `ι` and increases `j`.
- (B3) is a G-edge `v→w` with `y ∈ τ(v,w)`.
- (B4) keeps `v` and goes from `rk = n` to `rk = n+1`.
- (B2) enters `{X,X'}`, and `X→X'`.

**Rel is transitive (`rel_trans`).** Concatenate the G-paths, or compare the ranks. Nothing leaves
`{X,X'}` back into the phase vertices.

**Conclusion.** Every non-empty path satisfies Rel (`rel_of_transGen`). A cycle at `[v,ι,j]` would then give a
G-cycle at `v`, or `rk < rk`. A cycle at `X` would give `false = true`. ∎

This is exactly the paper's argument at pfdm.tex l.1584–1587: a cycle cannot visit X or X'; (B1) and (B4)
keep the V-component and increase (ι,j) lexicographically; (B3) steps project to a closed walk in G.
Here it is made precise.

### 3.3 Determinism preservation (new; `bin_isDeterministic`)

**Initial vertex.** If `V₀ = {v₀}` then `V₀^B = {[v₀,0,0]}`.

**Out-edges with the same label have the same target.**
- *Label a.* Only (B1) or (B2) applies, and which one depends on whether `j<n` or `j=n`. Both are functional.
  From `X` the only a-edge is `X→X'`.
- *Label b, two (B3) targets.* They need `e y₁ = j = e y₂`, so `y₁ = y₂` by injectivity. Then `w₁ = w₂` by
  determinism of G.
- *Label b, (B3) against (B4).* This is impossible: (B3) needs `j = e y < n` and (B4) needs `j = n`.
- *Label b, two (B4) targets.* Both are `[v,1,0]`.
- *Mixed target kinds.* An a-edge into a phase vertex together with one into `X` needs `j<n` and `j=n`, which
  is impossible.

∎ This also confirms the param track's bullet list (param FINAL l.367–372).

## 4. Hostile-referee checks

1. **Refutation round.** Three independent refuters recompiled `Bin.lean`/`Compose.lean`, diffed the
   definitions and compared τB/cB with (B1)–(B4) line by line. None broke anything.
   - Two wrote independent SAT-based exact solvers: `refute1/check_bin.py` and `refute2/check.py`/`hard.py`.
     The second was validated against brute force on 157 cases.
   - They checked `min(Bin G) = (n+1)min(G)+1` on 59 + 76 + 30 random instances with 0 mismatches. Most
     have `min(G)` ≤ 3, so this evidence is weak but consistent.
   - Refuter 3 tested acyclicity and determinism preservation computationally on 20000 random G, with 0
     violations (`refute3/acyc.py`). These clauses are now proved.
2. **Mutation tests** (`v2/BinMut.lean`, `v2/mutation_output.txt`; 2 errors, as intended).
   - Weakening the hypothesis of `bin_isDeterministic` to only `∃ v₀, V₀={v₀}` makes the proof fail at
     l.1038.
   - Trying to derive `Acyclic (Bin G)` for an arbitrary G, without the acyclicity hypothesis, fails
     (`omega` error).
   - Trying it for the cyclic `G1` can only be "proved" with `sorry`, and the sweep then flags
     `mut_acyc`, `mut2` and `bin_isDeterministic` with `sorryAx`. So the sweep really detects sorry.
   - Refuter 3 also mutated `binG1_min` to the value 4 and Lean rejected it.
3. **Non-vacuity.**
   - `binG1_min` instantiates every hypothesis of the identity.
   - `G0_acyclic`/`binG0_acyclic` show that the hypothesis of `bin_acyclic` is satisfiable.
   - `binG1_not_acyclic` shows that `Acyclic` is not trivially true for Bin instances.
4. **Necessity of hypotheses** (hand arguments; the refuters confirmed the last one computationally).
   - `n ≥ 1`: for `Y=∅` the identity fails.
   - `V₀≠∅`: otherwise `min(Bin G)=1`.
   - `γ0≠γ1`: otherwise the minimum drops to 1 (refuter 2).

## 5. What each downstream round-1 result now gets (corrected significance)

SYNTHESIS.md listed Bin as the top unverified load-bearing lemma. Per dependent:

| dependent | Bin facts it uses | now machine-checked? |
|---|---|---|
| approx B*2 | identity only | **fully covered** |
| sso-upper N2 (SSO NEXP-hardness, binary/2-colour form) | identity, SSO, single colour, acyclicity | **covered** (acyclicity is now proved). The upstream N1/N2 reductions are not machine-checked. |
| sso-hard Lemma 7.2 (Bin') | identity for **Bin'** ((B2) only from spine vertices), acyclicity, spine exactness | **not covered**: Bin' is a variant. Its proof reduces min(Bin') to min(Bin) via "same reached sets", and that step is on paper only. The Bin part of the chain is covered. |
| intermediate Thm 3 (Bin_sep) | identity for **Bin_sep** (separate X_i, X'_i per DFA), parameter preservation | **not covered in Lean.** Computational support: `v2/py/binsep.py` checks exact specification equality of Bin(G) and Bin_sep(G) by joint subset construction over all words. It found 0 mismatches on 9000 random unions of 1–3 partial DFAs (seeds 1–3, 3000 each). The control `binsep_control.py`, which recolours X_i for i≥1, gives 1991/3000 mismatches, so the checker is sensitive. Equal specs give equal min, so the identity for Bin_sep follows from the Lean theorem once spec equality is granted. That step is a short paper argument (X_i are all coloured γ1, so the union output is unchanged). Parameter preservation (r DFAs) is not formalised. |
| param Thm D | identity, acyclicity, determinism | **fully covered** for the Bin step (identity + `bin_acyclic` + `bin_isDeterministic`). The 3-SAT tree `T_φ` and the ETH argument are not machine-checked. |

Composition (`bin_F2_iff`, `bin_F2_sso`) machine-checks the **correctness of the threshold map** of the step
"SSO with C colours ⟶ SSO over {a,b} with 2 colours". It does not check its running time or the
NEXP-hardness of the source problem. **This is not an end-to-end machine-checked NEXP-hardness proof.**

## 6. Still not formalised

1. The polynomial-time clause of thm:B, and the many-one framing of cor:binary with its degenerate cases
   (`V₀=∅`, `Y=∅`, `|C|=1`).
2. lem:bin-reach(b) in its exact `L_ρ` form. Only the weaker `reach_shape` is proved; it suffices for
   thm:B and SSO.
3. The fooling-set lifting remark and the cyclic variant (rem:bin).
4. The variants Bin' and Bin_sep (§5), and the parameter-preservation claims of intermediate Lemma 7.1.
5. Semantics. As in the whole development, `Simulates` checks outputs only on `L_I(G)` (reading R1).
   Simulator state types live in `Type`. This is harmless for a cardinality minimum.
6. Engineering. Bin2.lean and Compose2.lean are concatenations, not lake modules, so the source text is
   duplicated. They should be turned into modules before they go into `lean/`.

## 7. Literature

This is a formalisation of the repository paper's own lemma; no novelty of the construction is claimed.
Binary encodings with phase counters are standard in automata-minimisation hardness proofs.

Refuter 3 searched arXiv for "combinatorial filter(s)" together with "formal", and for "procrustean filter"
(`refute3/arxiv_search.txt`). They also searched GitHub for "combinatorial filter", "procrustean filter" and
"filter minimization lean" (`refute3/gh_search.txt`). Neither search found a prior mechanised treatment of
combinatorial filters. I ran no further search.
