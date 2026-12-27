# Minimal combinatorial filters: an answer to Zhang and Shell's ICRA 2022 question

Dylan Lowry, December 2026

Zhang and Shell (*On nondeterminism in combinatorial filters*, ICRA 2022, §V-B) asked whether PFDM-DEC lies
in PSPACE. PFDM-DEC asks: given a filter F and a number k, is F output simulated by a deterministic filter
with at most k states? The answer depends on how k is written. With k polynomially bounded the problem is
PSPACE-complete. With k in binary it is NEXP-complete, so it lies in PSPACE if and only if PSPACE = NEXP. The
NEXP-hardness holds even for exact (string-single-output) specifications.

## Read this first

- **[`papers/theory.pdf`](papers/theory.pdf)** (51 pages). *Minimising combinatorial filters with a
  binary budget is NEXP-complete, even for exact specifications.* It proves the answer above, and that the equivalent
  minimal separating-DFA problem is NEXP-complete (a succinct Gold theorem). It also covers approximation,
  fixed k and bounded nondeterminism.
- **[`papers/robotics.pdf`](papers/robotics.pdf)** (28 pages). *What does a minimal estimator cost?* It
  settles the smo problem of Zhang and Shell's WAFR 2022 paper, studies how aliasing in robot worlds
  changes the complexity, gives closed forms for doorway-beam sensing, and reports certified minima on
  public building maps.

**Short on time?** Theory §1 (pp. 1–4, with Table 1) states every result and how it was verified;
robotics §1 (pp. 2–5, with its contributions table and running example) does the same. The appendices
give the status of each theorem.

Each paper ends with a verification-status table and a reproducibility appendix. The LaTeX sources are in
`papers/src/`.

## Main results

The statements are taken from the papers, in shortened form.

| Result | Statement | How it was checked |
|---|---|---|
| Theory, Thm 1.1 | PFDM-DEC with k in binary is NEXP-complete. It is NEXP-hard already for string-single-output filters that are acyclic, have two observations and two colours, and give every vertex one colour. | Lean proves the explicit construction correct and polynomial in size (Thm 7.1, `Headline.MAIN`). Polynomial running time is argued on paper. The NEXP-hardness of tiling is cited. |
| Theory, Thm 2.4 | For every polynomial p, PFDM-DEC restricted to k ≤ p(n) is PSPACE-complete, and it is PSPACE-hard already for k = 1. | Paper. This is essentially implicit in Zhang–Shell. |
| Theory, Thm 1.2(i) | DISJOINT-SEP (is there a DFA with at most k states that separates two NFAs with disjoint languages?) with k in binary is NEXP-complete. It is NEXP-hard already for acyclic NFAs over {a, b}. | Lean for a growing alphabet. The two-letter alphabet is handled on paper. |
| Theory, Thm 4.4 | SUBCUBE-HIT (how few points hit every subcube in an automaton-presented family?) is NEXP-complete. | Lean for the explicit family. Membership in NEXP is on paper. |
| Theory, Thm 9.2 | Assume Hypothesis H. Then for every fixed ε ∈ (0, 1), GapPFDM with ratio 2^(n^(1−ε)) is NEXP-hard (union specifications). | Paper and computation. Hypothesis H rests on cited PCP and parallel-repetition theorems. |
| Theory, Thm 9.5 | For exact specifications only NP-hardness is shown: for every δ < 1/3 it is NP-hard to approximate the minimal separating DFA within 2^(N^δ). Appendix C explains why the natural routes to a NEXP-hard gap fail. | Paper, Lean cores, cited colouring gap. |
| Robotics, Thms 3.3 and 3.4 | The WAFR 2022 problem fm(df → smo) is PSPACE-complete under both readings of output simulation. | Paper, Lean cores, computation. |
| Robotics, Problem 3.12 | fm(df → sso) under the relaxed reading R1 is NP-hard and in PSPACE; whether it is PSPACE-hard is open. Exact-budget reductions of the known kind collapse to a deterministic NP question (Thm 3.11). | Lean (probe collapse). |
| Robotics, Thm 7.3 | Unique doorway beams, a connected building with n ≥ 3 rooms: a deterministic estimator needs exactly n states if and only if the room graph is triangle-free. | Lean, except the upper bound n + t + 1 for graphs with triangles. |
| Robotics, §8 | Certified minimal deterministic estimators were computed on 20 annotated building maps (8 of them laser scans) and 1,000 HouseExpo plans. They save about one bit of memory over the belief tracker. | Certificates were checked by an independent checker and `drat-trim`. No robot was run and no sensor noise is modelled. |

## How far to trust this

I (Dylan Lowry) used Claude (Anthropic) for all of this work: it did the research and wrote the proofs, code and text, working as a research team of AI agents. It was
checked in three ways: by other AI agents of the same model family (*checking agents*), by exact computation on small
instances, and in part by Lean 4 with Mathlib. **No human expert has checked any of it.**

The Lean proofs establish that the explicit constructions are correct and have the stated sizes. They do
not establish that a construction is a polynomial-time reduction. That part is argued on paper, and the
theory paper explains why the Lean statement alone does not settle it (§7.2).

Two papers that may overlap the main result could not be read in full:

- Moreira, Pighizzini and Reis (SOFSEM 2015 and TCS 2017), on minimising automata with partially
  specified behaviour;
- Shimakawa et al. (2015), on bounded realizability.

Suppose the don't-care automata of Moreira, Pighizzini and Reis forbid a word to reach both accepting and
rejecting states, and they prove NEXP-hardness (or a similar bound) for binary k. Then Thm 1.2 and the
exact-specification part of Thm 1.1 are theirs.

Results checked less thoroughly are marked in each paper's status appendix. Examples are the
approximation results and robotics Thm 5.11, whose corrected proof has not been re-checked.

## Supplement

The folder [`supplement/`](supplement/) holds the evidence for every numbered result:

- full proofs, where a paper gives only a sketch;
- Lean files, scripts and run logs;
- the independent checks by the checking agents, in each folder's `refute1/`–`refute3/` subfolders (raw
  working material; the folder README summarises what they found).

Each topic folder has a `README.md` with the final statement of its results and the commands behind its
numbers. The index **[`supplement/INDEX.md`](supplement/INDEX.md)** maps each numbered theorem in both
papers to its proof, its Lean file, its check script and its status.

## Reproducing

You need Python 3 with `python-sat`, `numpy` and `scipy`. For the Lean checks you need
[elan](https://github.com/leanprover/elan), which installs the pinned toolchain (`lean/lean-toolchain`,
Lean v4.38.0-rc2). All commands run from the repository root.

```sh
# 1. Set up the Lean project once. This fetches the pinned Mathlib and its build cache (several GB).
(cd lean && lake exe cache get && lake build)          # "Build completed successfully"

# 2. The Lean main theorem (Headline.MAIN) and its 23 modules, with an axiom audit (about 3-5 minutes).
(cd supplement/lean-headline/work && ./build.sh)
#    prints: checked 1399 theorem/def declarations (incl. auxiliary) in 23 modules; non-standard axioms: []
#    then per-module counts and five compiler-generated names (*_unsafe_rec, *.ctorIdx._impl). These are
#    code-generation helpers that the kernel does not use; see supplement/lean-headline/README.md.

# 3. One Lean file: the unique-beam theorem of the robotics paper.
(cd lean && lake env lean ../supplement/real-building-maps/lean/IdBeamsFull.lean)

# 4. Two computational checks.
(cd supplement/subcube-hit/nexp && python3 -B subcube_nexp.py 3 20 1 3)
#    OK: 20 instances (tiling exists: 5, not: 15); NFA language == semantic family; h>=K always; h==K iff tiling exists
(cd supplement/subcube-hit && python3 -B equiv_check.py)
#    Theorem C identities verified on 120 random instances
```

`supplement/INDEX.md` gives a command for each result. The map datasets are not included in this
repository, because of their licences. [`docs/DATA.md`](docs/DATA.md) explains how to obtain them, and
lists what can and cannot be re-run without them.

## How this was produced

The work ran in three research rounds. In each round a team of AI agents explored a question. Three
independent checking agents then tried to refute each write-up. The results were then deepened, corrected or
withdrawn, and a final agent graded what survived. The papers were written from these results and
checked again. [`docs/PROCESS.md`](docs/PROCESS.md) records the process: what each round established,
what was withdrawn, and what was left out of this repository.
