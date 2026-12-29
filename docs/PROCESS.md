# How This Work Was Produced

This document gives a factual account of how the two papers in [`papers/`](../papers/) were developed and verified. All research, adversarial checking, and writing were carried out with Claude (Anthropic), orchestrated as a multi-agent research workflow. Independent verification was performed by separate agents from the same model family — referred to as *checking agents* in the papers and *refuters* in the working notes. No human expert participated in the research or the refereeing.

## Objective

The project began with a single question raised by Zhang and Shell (ICRA 2022, §V-B): does **PFDM-DEC** lie in **PSPACE**? Once that question was answered, the focus expanded to understand what the complexity landscape implies for robotic combinatorial filters in practice.

## Research Workflow

Work was organized into focused *tracks*, each dedicated to a single research question. Every track followed the same four-stage cycle:

1. **Explore.** A research agent investigates the question, develops proofs and experiments, and produces a draft report.
2. **Refute.** Three independent checking agents (*refuters*) audit the draft from complementary angles: proof correctness, independent computational re-implementation and counterexample search, and literature/novelty review. Their raw working notes are preserved under `refute1/`, `refute2/`, and `refute3/` inside each track folder.
3. **Deepen.** The exploring agent responds to every critique, repairs or withdraws flawed claims, and writes the track's final report. That report is preserved as the `README.md` inside each [`supplement/`](../supplement/) folder and includes a log of what changed and why.
4. **Synthesize.** At the close of each round, a synthesis agent reviews all track reports, re-runs a sample of the Lean proofs and scripts from scratch, and assigns grades to each surviving result. The three synthesis reports and their spot-check logs are archived in [`docs/internal-reviews/`](internal-reviews/).

## Background: The Earlier Version

This repository builds upon an earlier draft of the project produced by a previous multi-agent run, which showed that PFDM-DEC with binary $k$ is NEXP-complete under union semantics. That earlier draft underwent an intentionally strict review (eight review tracks followed by twelve refuters, three on each of four central claims). The review confirmed that the headline theorem was sound and that its core reduction had been machine-checked against faithful definitions, while uncovering several other claims that were false or overstated.

The two papers in `papers/` supersede that earlier draft, which is therefore omitted here. Appendix B of the theory paper restates the earlier union-semantics reduction and its consequences in full, incorporating the review's corrections. Some working notes, scripts, and Lean comments still refer to the earlier draft as `pfdm.tex`; the section ["Labels of the earlier report"](../supplement/INDEX.md#labels-of-the-earlier-report-pfdmtex) in `supplement/INDEX.md` maps those legacy labels to the current theory paper. The original Lean project remains in [`lean/`](../lean/), and the shared Python utilities live in [`supplement/lib/`](../supplement/lib/).

## Round 1 (10 Tracks)

**Established:**

- **Exact-specification NEXP-completeness:** SSO PFDM-DEC with binary $k$ is NEXP-complete, even for acyclic filters with 2 observations and 2 colours. Equivalently, minimal complete DFA separation of two disjoint finite NFA languages is NEXP-complete. Three independent reductions confirmed this.
- **SUBCUBE-HIT:** Proved NEXP-complete.
- **Unambiguous vs. deterministic presentations:** Hardness extends to unambiguous automata (UFAs), while the problem drops into NP when one side is a DFA.
- **Union inapproximability:** Proved hard to approximate within $2^{n^{1/2-\varepsilon}}$.
- **Fine-grained regimes:** Established the $n^{\Theta(g)}$ classification for bounded nondeterminism and ETH-tight bounds for fixed $k$.
- **WAFR 2022 (`smo`, literal reading):** Proved $\mathrm{fm}(\mathrm{df} \to \mathrm{smo})$ is PSPACE-complete under the literal reading of WAFR 2022.
- **Corridors:** Proved the $2^{n-1}$ state bound for monotone corridors.
- **Beam worlds:** Classified the $k = 1$ case and proved universality of planar beam worlds.
- **Certified exact solver:** Certified optima on 218 of 218 test instances (though without a speed-up over a strong eager baseline).

**Withdrawn in Round 1:**

- A claimed $\Sigma_2^P$ collapse;
- "One undirected label is coNP-complete" (replaced by the bound $\min \le 2$);
- Speed-up claims for the certified solver, which had been measured against a weak baseline;
- The equivalence "compatible iff union consistent";
- A side track claiming the first untimed NEXP bounded-synthesis result with a $2^m$ state bound, after a refuter constructed a counterexample (neither paper uses this track, and it is omitted from the repository).

## Round 2 (10 Tracks)

**Established:**

- Improved the union-semantics inapproximability exponent from $1/2$ to $1 - \varepsilon$.
- Proved that a two-letter ring requires $2^n - 1$ states, and verified tightness of the $2^{n-1}$ corridor bound for $n \le 28$ and $n = 30$ (computer-assisted).
- Formalized in Lean 4 both the binary-alphabet reduction and the chain $\text{Tiling} \to \text{SUBCUBE-HIT} \to \text{SSO}$.
- Proved binary-$k$ minimization remains NEXP-complete on reversible, alias-free beam worlds.
- Showed that coset automata are optimal in permutation worlds.
- Proved the corridor-with-offices theorem and ran a certified study across 761 synthetic floor plans.
- Extended PSPACE-completeness of $\mathrm{fm}(\mathrm{df} \to \mathrm{smo})$ to the relaxed reading R1 (leaving the `sso` half open).
- Developed a second, independent proof of UFA separation hardness.

**Withdrawn or corrected in Round 2:**

- Overstated novelty claims relative to Moreira, Pighizzini, and Reis (whose paper remained unread and was recorded as a blocker for publication);
- "End-to-end" phrasing for the Lean chain;
- "Machine-checked" and "sharp" wording for a gap ceiling;
- A parameter slip in the approximation proof;
- "One-way doors are monotone" (refuted by a $2 \to 7$ state counterexample);
- Claims of "settling O1".

## Round 3 (7 Tracks)

Round 3 addressed the two main gaps remaining after Round 2: approximation gaps for exact specifications were only additive, and there was no evaluation on real building maps.

**Established:**

- Unified the entire chain $\text{Tiling} \to \text{SUBCUBE-HIT} \to \text{SSO (2 observations, 2 colours, acyclic)} \to \text{separation}$ into a single Lean theorem, `Headline.MAIN`, complete with polynomial size bounds.
- Classified alias-free (injective) worlds: verification is in coNP, small-estimator existence is in $\Sigma_2^P$, and $k = 1$ is coNP-complete.
- Proved NP-hardness of approximating minimal separating DFAs within $2^{N^\delta}$ for exact specifications, alongside a suite of barriers explaining why standard approaches fail to yield multiplicative NEXP-hard gaps.
- Derived closed-form estimator sizes for unique doorway beams (core formalized in Lean) and computed certified minima across 20 `ipa` building maps and 1,000 HouseExpo floor plans.
- Formalized the probe-collapse theorem for the open `sso` half in Lean, while refuting the proposed "tracker" route to PSPACE-hardness.

**Withdrawn or downgraded in Round 3:**

- The claim that "`MAIN` certifies the reduction": a refuter constructed `TRIVIAL_MAIN`, showing that a trivial non-uniform map satisfies the formal statement, so uniformity and polynomial-time computability rest on inspecting the definitions and on the paper argument.
- "No prior formalization of a succinct NEXP reduction" (found to be false).
- A false proposition on wildcard designs, whose cap was corrected from $3/2$ to $5/4$.
- "First multiplicative inapproximability" (polynomial-ratio NP-hardness was already known).
- Referring to the deterministic minimum as "$U =$ Zhang–Shell minimum" (corrected to $U_{\mathrm{det}}$).
- Framing "real buildings are easy" as evidence against NEXP or PSPACE worst-case hardness.

No track from Rounds 1–3 was withdrawn in its entirety. Some Round 1 headlines were superseded by later rounds but remain cited as dependencies. All 26 tracks used by the papers appear as folders under [`supplement/`](../supplement/); [`supplement/INDEX.md`](../supplement/INDEX.md) maps their descriptive folder names to the internal track names used in the logs.

## Writing and Verifying the Papers

Following the Round 3 synthesis recommendation, the surviving results were organized into two standalone manuscripts: one focused on complexity theory and one on robotics. Separate checking agents rebuilt both PDFs, re-ran the Lean proofs and all commands marked `✓` in the theory paper's reproducibility appendix, and cross-checked every claim against the track reports and synthesis reviews.

All withdrawals and qualifications listed above were carried into the final prose — for instance, saying "correctness of the explicit construction" rather than "machine-checked reduction", using $U_{\mathrm{det}}$, and flagging the unread prior papers in the abstract. For this release, the theory paper was made fully self-contained (removing any dependency on the earlier draft), and both papers underwent an editorial pass for readability without altering their mathematical content.

## Computational Effort

The table below gives approximate subagent totals compiled from orchestrator run summaries (the earlier draft's review did not record comparable figures).

| Stage | Subagents | Subagent tokens | Wall-clock time |
|---|---:|---:|---:|
| Round 1 | 51 | ~4.5M | ~5.6 h |
| Round 2 | 51 | ~8.2M | ~2.4 h |
| Round 3 | 36 | ~6.0M | ~3.1 h |
| Papers | 17 | ~3.4M | ~1.1 h |
| Repository preparation | ~3 workflows | – | – |

## What Is Included — and What Was Left Out

**Included:** Every file cited by either paper, any synthesis report, or any track `README.md`, together with everything those files need to run (imports, input data, Lean dependencies, and build scripts). This includes each track's code, Lean developments, run logs, certificates, and refuter subdirectories.

Run logs are preserved verbatim and were not edited; they may therefore print historical working paths (`<workdir>/deep*/<track>`, `results/<track>`) or internal track names (see [`supplement/INDEX.md`](../supplement/INDEX.md) for the name mapping).

**Intentionally omitted:**

- *The earlier draft and its review*, superseded by the current papers as described above.
- *Superseded draft reports*, whose final content lives in each track's `README.md` (with one exception: `supplement/real-building-maps/earlier-report.md` is retained because the final report refers back to its data-derivation sections).
- *Withdrawn benchmarks*: the Round 1 solver comparison against a weak baseline.
- *Duplicates*: byte-identical copies created by refuters, as well as temporary rebuild folders whose findings are recorded in the reports.
- *Scratch material*: uncited probe scripts, temporary outputs, debug logs, and smoke tests.
- *Build artefacts*: compiled C binaries and Lean `.olean` outputs.
- *The unused Round 1 side track* referenced in neither paper.
- *Third-party files*: other authors' papers, raw API dumps, fetched abstracts, external map datasets, large DRAT proofs, and the `drat-trim` binary (see [`docs/DATA.md`](DATA.md)).

To keep the repository lightweight, the 2,194 per-instance JSON and log files from the synthetic floor-plan study are archived in `supplement/synthetic-floor-plans/runs.tar.xz`.
