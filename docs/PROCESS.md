# How this work was done

This is a factual record of how the two papers in `papers/` were produced. All research, refereeing and
writing was done with Claude (Anthropic), working as a team of AI agents run by orchestration scripts. The
checks were made by other agents of the same model family, called *checking agents* in the papers and
*refuters* in the folder notes. No human expert took part in the research or the
refereeing.

## Goal

The aim was to answer the question of Zhang and Shell (ICRA 2022, §V-B): is PFDM-DEC in PSPACE? After that,
the aim was to find out what the answer means for robot filters in practice.

## Method

The research was split into *tracks*, one question per track. Every track went through the same four steps:

1. **Explore.** One agent works on the question and writes up its results.
2. **Refute.** Three independent checking agents (refuters) attack the write-up. Between them they cover the correctness of
   the proofs, computation (independent re-implementations and counterexample searches) and the
   literature (prior work and novelty). Their work is kept in `refute1/`, `refute2/` and `refute3/` in
   the track's folder.
3. **Deepen.** The explorer answers the refuters, fixes or withdraws claims, and writes the track's final
   report. This is now the `README.md` of the folder in `supplement/`, and it lists what changed and why.
4. **Synthesise.** At the end of each round, one agent reads all the reports. It re-runs a sample of the
   Lean files and computations itself, and grades every result. The three syntheses, and the
   synthesis agents' own spot checks, are kept in `docs/internal-reviews/` as the record of these grades.

## The earlier version

The work started from an earlier version of this project, written by an earlier team of AI agents. It
proved PFDM-DEC NEXP-complete for binary k under union semantics. An independent review was deliberately
harsh: eight review tracks, then twelve refuters, three on each of four central claims. It found the
headline theorem correct, and its core reduction machine-checked against faithful definitions. It also
found several other claims false or overstated. The present papers supersede that version, and it is not
included here. The theory paper restates the earlier reduction and its consequences, with proofs, in its
Appendix B, taking the review's corrections into account. Folder notes, scripts and Lean comments still
cite it as `pfdm.tex`; `supplement/INDEX.md` ("Labels of the earlier report") maps its labels to the
theory paper. The earlier Lean project lives on as `lean/`,
and its Python library as `supplement/lib/`.

## Round 1 (10 tracks)

**Established:**

- SSO PFDM-DEC with binary k is NEXP-complete, already for acyclic filters with 2 observations and
  2 colours. Equivalently, minimal DFA separation of two disjoint finite NFA languages is NEXP-complete.
  Three independent routes gave this.
- SUBCUBE-HIT is NEXP-complete.
- Hardness for unambiguous automata, and NP membership when one side is a DFA.
- Union inapproximability within 2^(n^(1/2−ε)).
- The n^Θ(g) classification for bounded nondeterminism, and ETH-tight bounds for fixed k.
- fm(df → smo) is PSPACE-complete under the literal reading of WAFR 2022.
- The corridor bound 2^(n−1).
- The k = 1 classification for beam worlds, and the universality of planar beam worlds.
- A certified exact solver: 218 of 218 optima certified, but no speed-up over a strong eager baseline.

**Withdrawn:** a Σ₂P collapse; "one undirected label is coNP-complete", replaced by min ≤ 2; the solver's
speed claims, which came from a weak baseline; "compatible iff union consistent"; and a side track's
claim to the first untimed NEXP bounded-synthesis result, with its 2^m state bound, to which a refuter
found a counterexample. Neither paper uses that track, and it is not kept.

## Round 2 (10 tracks)

**Established:**

- The union inapproximability exponent was raised from 1/2 to 1 − ε.
- The ring needs 2^n − 1 states, and the corridor bound is tight for n ≤ 28 and n = 30 (computer-assisted).
- The binary-alphabet reduction and the chain Tiling → SUBCUBE-HIT → SSO were checked in Lean.
- Binary-k minimisation is NEXP-complete on reversible, alias-free beam worlds.
- Coset automata are optimal in permutation worlds.
- The corridor-with-offices theorem, and a certified study on 761 synthetic floor plans.
- fm(df → smo) is PSPACE-complete under the relaxed reading too. The sso half stays open.
- A second, independent proof of the unambiguous-automata hardness.

**Withdrawn or corrected:** novelty estimates for Moreira–Pighizzini–Reis (their paper was still unread
and was recorded as a blocker for submission); "end to end" wording for the Lean chain; "machine-checked"
and "sharp" wording for a gap ceiling; a parameter slip in the approximation proof; "one-way doors are
monotone" (a 2 → 7 counterexample); "settles O1".

## Round 3 (7 tracks)

Round 3 attacked the two weaknesses left after round 2. The gaps for exact specifications were only
additive, and there were no real robotics data.

**Established:**

- The whole chain Tiling → SUBCUBE-HIT → SSO (2 observations, 2 colours, acyclic) → separation became one
  Lean theorem, `Headline.MAIN`, with polynomial size bounds.
- In alias-free worlds, verification is in coNP, small-estimator existence is in Σ₂P, and k = 1 is
  coNP-complete.
- For exact specifications, NP-hardness of approximation within 2^(N^δ), and a package of barriers to
  multiplicative NEXP-hard gaps.
- Closed forms for unique doorway beams (the core in Lean), and certified minima on 20 ipa maps and
  1,000 HouseExpo plans.
- The probe collapse for the sso half (in Lean). The "tracker" route to the sso half was refuted.

**Withdrawn or downgraded:**

- "MAIN certifies the reduction". A refuter's `TRIVIAL_MAIN` showed that a trivial non-uniform map also
  satisfies the statement, so reduction-hood rests on reading the definitions and on paper.
- "No prior formalisation of a succinct NEXP reduction". This was false.
- A false proposition about wildcard designs, whose cap was corrected from 3/2 to 5/4.
- "First multiplicative inapproximability". Polynomial-ratio NP-hardness was already known.
- "U = Zhang–Shell minimum", which became U_det, the deterministic minimum.
- "Real buildings are easy", offered as evidence about NEXP or PSPACE.

No track was withdrawn as a whole. Some round-1 headlines are superseded by later rounds but are still
cited as dependencies. The 26 tracks that the papers use are the folders of `supplement/`.
`supplement/INDEX.md` gives their descriptive names and the internal names used in the logs.

## Papers and their verification

The two papers were written from the track reports and the three syntheses, following the round-3
synthesis's advice to write one theory paper and one robotics paper. Separate checking agents rebuilt
both PDFs, re-ran the Lean files and the commands marked ✓ in the theory paper's reproducibility appendix,
and compared every claim with the track reports and syntheses.

The withdrawals above are reflected in the wording. Examples: "correctness of the explicit construction"
in place of "machine-checked reduction"; U_det; the unread papers flagged in the abstract.

For the hand-off the theory paper was made self-contained, so it no longer depends on the earlier version.
Both papers were then edited for readability, with no change to their mathematical content.

## Effort

The figures are approximate. They count subagents only, and come from the orchestrator's run summaries.

| Stage | Agents | Subagent tokens | Wall-clock time |
|---|---|---|---|
| Round 1 | 51 | ~4.5M | ~5.6 h |
| Round 2 | 51 | ~8.2M | ~2.4 h |
| Round 3 | 36 | ~6.0M | ~3.1 h |
| Papers | 17 | ~3.4M | ~1.1 h |
| Repository preparation | ~3 workflows | – | – |

No figures were recorded for the review of the earlier version.

## What this repository keeps, and what it leaves out

**Kept:** every file that a paper, a synthesis or a track `README.md` cites, and what those files need to
run (imports, input data, Lean dependencies, build scripts). This includes each track's code, Lean files,
run logs and certificates, and the refuters' folders.

Run logs were not edited. They may still print old working paths (`<workdir>/deep*/<track>`,
`results/<track>`) or internal track names. `supplement/INDEX.md` translates the names.

**Left out on purpose:**

- *The earlier version and its review*, superseded as described above.
- *Superseded drafts* of track reports. Their content is in the `README.md` files. One exception is kept,
  `supplement/real-building-maps/earlier-report.md`, because the final report defers to its sections on
  data derivation.
- *Withdrawn data*: the round-1 solver benchmark against a weak baseline.
- *Duplicates*: byte-identical copies made by refuters, and rebuild folders whose findings are in the
  reports.
- *Scratch*: uncited probe scripts and outputs, debug files, smoke tests.
- *Build outputs*: C binaries and Lean build products.
- *The round-1 side track* that neither paper uses.
- *Third-party material*: other people's papers, raw API responses and fetched abstracts, the map
  datasets, DRAT proofs and the `drat-trim` build. See `docs/DATA.md`.

To keep the repository small, the 2,194 per-instance files of the synthetic study were packed into
`supplement/synthetic-floor-plans/runs.tar.xz`.
