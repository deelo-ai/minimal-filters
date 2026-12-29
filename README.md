# Minimal Combinatorial Filters: Answering Zhang and Shell's ICRA 2022 Question

**Dylan Lowry, December 2026**

In *On Nondeterminism in Combinatorial Filters* (ICRA 2022, §V-B), Yulin Zhang and Dylan A. Shell asked whether the decision problem **PFDM-DEC** lies in **PSPACE**. Given a combinatorial filter $F$ and a state budget $k$, PFDM-DEC asks whether $F$ can be output-simulated by a deterministic filter with at most $k$ states.

This repository shows that the answer depends on how the budget $k$ is encoded:

- When $k$ is **polynomially bounded** (equivalently, written in unary), the problem is **PSPACE-complete**.
- When $k$ is written in **binary**, the problem is **NEXP-complete** — so it lies in PSPACE if and only if $\text{PSPACE} = \text{NEXP}$. Moreover, NEXP-hardness holds even for **exact** (string-single-output, or SSO) specifications, where every valid observation string maps to a single required output.

## Where to Start

- **[`papers/theory.pdf`](papers/theory.pdf)** (51 pages) — *Minimising combinatorial filters with a binary budget is NEXP-complete, even for exact specifications.* Proves the complexity results above, establishes that the equivalent minimal separating-DFA problem is also NEXP-complete (a succinct version of Gold's theorem), and analyzes approximation, fixed $k$, and bounded nondeterminism.
- **[`papers/robotics.pdf`](papers/robotics.pdf)** (28 pages) — *What does a minimal estimator cost?* Settles the `smo` problem from Zhang and Shell's WAFR 2022 paper, examines how sensor aliasing in robotic environments affects complexity, derives closed-form bounds for doorway-beam sensing, and reports certified minimal estimators on public building maps.

**Short on time?** Section 1 of the theory paper (pp. 1–4, with Table 1) and Section 1 of the robotics paper (pp. 2–5, with its contributions table and running example) summarize every main result and how it was verified. Each paper also ends with a verification-status appendix and a reproducibility appendix. The LaTeX sources live in [`papers/src/`](papers/src/).

## Summary of Main Results

Below is a concise overview of the headline theorems from both papers, along with how each was verified.

| Result | Statement | Verification |
|---|---|---|
| Theory, Thm 1.1 | PFDM-DEC with binary $k$ is NEXP-complete. Hardness holds even for acyclic string-single-output (SSO) filters with two observations, two colours, and one colour per vertex. | Lean 4 verifies correctness and polynomial size of the explicit construction (Thm 7.1, `Headline.MAIN`). Polynomial running time is argued on paper; NEXP-hardness of tiling is cited. |
| Theory, Thm 2.4 | For every polynomial $p$, PFDM-DEC restricted to $k \le p(n)$ is PSPACE-complete, and it is already PSPACE-hard for $k = 1$. | Paper proof (essentially implicit in Zhang–Shell). |
| Theory, Thm 1.2(i) | DISJOINT-SEP — deciding whether a DFA of at most $k$ states separates two NFAs with disjoint languages — is NEXP-complete for binary $k$, even for acyclic NFAs over $\{a, b\}$. | Lean 4 for a growing alphabet; reduction to the binary alphabet $\{a, b\}$ is proved on paper. |
| Theory, Thm 4.4 | SUBCUBE-HIT (finding the smallest set of points hitting every subcube in an automaton-presented family) is NEXP-complete. | Lean 4 for the explicit family; NEXP membership is proved on paper. |
| Theory, Thm 9.2 | Assuming Hypothesis H, for every fixed $\varepsilon \in (0, 1)$, GapPFDM with ratio $2^{n^{1-\varepsilon}}$ is NEXP-hard (under union specifications). | Paper proof and computation. Hypothesis H relies on cited PCP and parallel-repetition theorems. |
| Theory, Thm 9.5 | For exact specifications, only NP-hardness is established: for every $\delta < 1/3$, it is NP-hard to approximate the minimal separating DFA within $2^{N^\delta}$. Appendix C explains why standard approaches to a NEXP-hard gap fail. | Paper proof, Lean 4 cores, and cited graph-colouring inapproximability. |
| Robotics, Thms 3.3 & 3.4 | The WAFR 2022 problem $\mathrm{fm}(\mathrm{df} \to \mathrm{smo})$ is PSPACE-complete under both readings of output simulation. | Paper proof, Lean 4 cores, and computation. |
| Robotics, Problem 3.12 | Under the relaxed reading R1, $\mathrm{fm}(\mathrm{df} \to \mathrm{sso})$ is NP-hard and in PSPACE; whether it is PSPACE-hard remains open. Exact-budget reductions of the standard form collapse to a deterministic NP question (Thm 3.11). | Lean 4 (probe collapse). |
| Robotics, Thm 7.3 | For unique doorway beams in a connected building with $n \ge 3$ rooms, a deterministic estimator requires exactly $n$ states if and only if the room graph is triangle-free. | Lean 4, except for the $n + t + 1$ upper bound when triangles are present. |
| Robotics, §8 | Certified minimal deterministic estimators were computed for 20 annotated building maps (including 8 laser scans) and 1,000 HouseExpo floor plans. On average, they save roughly one bit of memory over the full belief tracker. | Verified with an independent certificate checker and `drat-trim`. No physical robots were run and no sensor noise is modelled. |

## Scope, Verification, and Caveats

**AI-assisted research disclosure.** I (Dylan Lowry) used Claude (Anthropic) for all of this work: it carried out the research and wrote the proofs, code, and text as an orchestrated team of AI agents. The results were checked in three ways: by separate AI agents from the same model family (*checking agents*), by exact computational checks on small instances, and in part by Lean 4 with Mathlib. **No human expert has reviewed or verified this work.**

**What Lean proves — and does not prove.** The Lean 4 formalizations verify that the explicit constructions are mathematically correct and satisfy their stated size bounds. They do *not* formalize polynomial-time computability of the reductions; that part is argued on paper, and §7.2 of the theory paper explains why the formal Lean statement alone does not settle reduction-hood.

**Unread prior work.** Two papers that may overlap the main result were not accessible in full during this work:

- Moreira, Pighizzini, and Reis (SOFSEM 2015 and TCS 2017), on minimizing automata with partially specified behaviour;
- Shimakawa et al. (2015), on bounded realizability.

If the don't-care automata of Moreira, Pighizzini, and Reis forbid any word from reaching both accepting and rejecting states and establish NEXP-hardness (or a comparable bound) for binary $k$, then Theorem 1.2 and the exact-specification portion of Theorem 1.1 should be credited to them.

**Varying levels of review.** Results that received lighter verification are explicitly flagged in each paper's status appendix — for example, the approximation results and Theorem 5.11 of the robotics paper (whose corrected proof has not yet been re-checked).

## Supplement Overview

The [`supplement/`](supplement/) directory gathers the supporting evidence for every numbered result in both papers:

- Complete proofs where the main papers give sketches or outlines;
- Lean 4 formalizations, Python/C verification scripts, and saved run logs;
- Independent verification attempts by checking agents, preserved in each topic folder's `refute1/`–`refute3/` subdirectories (these contain raw working notes; each folder's `README.md` summarizes their findings and resolutions).

Each topic folder includes a `README.md` recording the final statements and the commands behind its numbers. For quick navigation, **[`supplement/INDEX.md`](supplement/INDEX.md)** maps every numbered theorem, lemma, and open problem in both papers to its proof, Lean file, check command, and verification status.

## Reproducing the Results

To run the scripts, you will need Python 3 with `python-sat`, `numpy`, and `scipy`. To run the Lean checks, install [elan](https://github.com/leanprover/elan), which automatically fetches the pinned toolchain specified in `lean/lean-toolchain` (Lean `v4.38.0-rc2`). Run all commands from the repository root:

```sh
# 1. One-time Lean setup: download the pinned Mathlib build cache (several GB) and build.
(cd lean && lake exe cache get && lake build)          # expects "Build completed successfully"

# 2. Verify the headline Lean theorem (Headline.MAIN) across all 23 modules, including the axiom audit (~3–5 min).
(cd supplement/lean-headline/work && ./build.sh)
#    Prints: checked 1399 theorem/def declarations (incl. auxiliary) in 23 modules; non-standard axioms: []
#    Followed by per-module counts and five compiler-generated helper names (*_unsafe_rec, *.ctorIdx._impl)
#    not used by the Lean kernel; see supplement/lean-headline/README.md for details.

# 3. Check a single standalone Lean file: the unique doorway-beam theorem from the robotics paper.
(cd lean && lake env lean ../supplement/real-building-maps/lean/IdBeamsFull.lean)

# 4. Run two representative computational checks.
(cd supplement/subcube-hit/nexp && python3 -B subcube_nexp.py 3 20 1 3)
#    OK: 20 instances (tiling exists: 5, not: 15); NFA language == semantic family; h>=K always; h==K iff tiling exists
(cd supplement/subcube-hit && python3 -B equiv_check.py)
#    Theorem C identities verified on 120 random instances
```

See [`supplement/INDEX.md`](supplement/INDEX.md) for per-result reproduction commands. The two external building-map datasets are omitted from this repository due to their licences; [`docs/DATA.md`](docs/DATA.md) explains how to download them and clarifies which experiments can be re-run without them.

## How This Project Was Produced

The research unfolded over three structured rounds. In each round, a team of AI agents investigated a set of focused questions, after which three independent checking agents attempted to refute each write-up. Surviving claims were then corrected, strengthened, or withdrawn, and a synthesis agent graded what remained. Both papers were written from those surviving results and checked again. [`docs/PROCESS.md`](docs/PROCESS.md) documents the full workflow, what each round established, what was withdrawn along the way, and what was intentionally left out of the repository.
