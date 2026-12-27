# Literature and novelty checks behind the related-work section

> **Supports:** theory paper §11 (related work) and the caveats of §1.4 on unread papers.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** N1 = Thm 4.4; N2 = Thm 1.1 for SSO filters (in the notes of `../subcube-hit/`).
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track novelty2 (revised after refutation): novelty check of the round-1 headline results

Folder: `supplement/literature-check`. Search date: 2026-12-27.
This file replaces the first version, `FINAL_round2_v1.md` (not kept in this folder; superseded, see docs/PROCESS.md). Changes made in response to the three refuters are listed in §0.1.

**Labels.**
- **[read]**: I hold the full text, which is in `dl/`, `dl2/` or `refute*/dl/`, and I quote it.
- **[secondary]**: the source is an abstract, a citing paper, or a WebSearch summary.
- **[memory]**: recalled and not re-read; treat as unverified.
- **[not accessed]**: the proxy blocked it.

**Access.**
- Reachable: arXiv, the Semantic Scholar Graph API (heavily rate-limited), and WebSearch summaries.
- Blocked: sciencedirect, springer, doi.org, air.unimi.it (hosts the `tcsrestivo.pdf` preprint, very probably MPR 2017), dcc.fc.up.pt, drops.dagstuhl.de, numdam, eccc, core.ac.uk, researchgate, cs.huji.ac.il, unpaywall, zenodo. I re-checked this round (`curl` probe); the proxy log reports `connect_rejected 403` for air.unimi.it, drops.dagstuhl.de, numdam and eccc.

"Novel" in this file always means **not found in the sources listed, under these access limits**. It never means "no prior result exists".

## 0. Verdicts at a glance

| Headline | Verdict (revised) | Main change from v1 |
|---|---|---|
| H1. DISJOINT-SEP and SSO PFDM-DEC are NEXP-complete (binary k) | **Novel as far as checked; MPR must be cited.** The hard instances (sso-hard Thm 4) are don't-care NFAs in Moreira–Pighizzini–Reis's (MPR's) sense under *any* reading of MPR's definition. Whether MPR's model is exactly the disjoint variant is unverified. What MPR's "PSPACE-hard in the nondeterministic case" refers to is unknown, and the more natural reading is minimising a dcNFA, not finding a compatible DFA. A conflicting SOFSEM listing says "nondeterministic and deterministic ... NP-complete". | "Coincides exactly" dropped. The 60% estimate dropped and reversed. Conflicting listing promoted to the summary. Bounded-synthesis and NFA-separability neighbours added. Logical direction made explicit: hardness of a *generalisation* does not threaten novelty. |
| H2. DFA/UFA dichotomy | **Both-DFA NP case: prior (Pfleeger 1973 via Neider 2012, as KLS state; KLS 2021 Thm 3 with the binary-k remark; MPR for one deterministic dcDFA).** The one-DFA/one-NFA case of Thm 5(a) is a routine extension, not a citation. **UFA NEXP-hardness (Thm 4): novel as far as checked.** | Credit re-attributed; "Thm 5(a) is literally KLS" withdrawn. |
| H3. SUBCUBE-HIT NEXP-complete for DFA-presented families | **The statement was not found in the literature. Its conceptual novelty is weak.** The v1 argument ("not covered by the OBDD meta-theorems") was **wrong**. A DFA over {0,1,\*} of length-m words *is* a natural-order OBDD of the characteristic vector (Lemma 3.1). So DFA-SUBCUBE-HIT is OBDD-succinct SUBCUBE-HIT, and NEXP membership is subsumed. Hardness plausibly follows from a Veith-style upgrade lemma applied to a projection-type NP-hardness of explicit SUBCUBE-HIT, and N1's address-plus-local-data construction is exactly that template. | Withdrawn: "not covered by meta-theorems". Kept: "explicit reduction; precise meta-theorem hypotheses not verified". |
| H4. 2^{n^{1/2−ε}} inapproximability | **The exponent was not found for automaton-presented samples. That some 2^{n^c} gap exists for NEXP-hard succinct colouring is folklore** (FGLSS scaled to MIP=NEXP). | Added Condon–Feigenbaum–Lund–Shor, the Marathe–Hunt–Stearns line and Gruber–Holzer as background. |
| H5. n^{Θ(g)} classification | **The size bound D(F) ≤ (|V|+1)^{w(F)} is of descriptional-folklore type.** Attributions to Goldstine–Kintala–Wotschke, Ravikumar–Ibarra, Holzer–Salomaa–Yu and Palioudakis–Salomaa–Akl are unread. **No completeness result was found.** It should be presented as a natural interpolation, not a headline. | Attribution narrowed; significance downgraded. |
| H6. ETH-tight fixed k | **Overlap with Fernau–Heggernes–Villanger (FHV) 2015 is possible but unverified.** FHV15 treats explicit-sample DFA consistency, a different problem from filters with colour sets. Its binary-alphabet hardness proof (Lemma 15) is refuted by Lingg–de Oliveira Oliveira–Wolf 2022 [read]. The deterministic-input claims should **not** be conceded pre-emptively. | The "likely substantial overlap" claim is withdrawn. |

### 0.1 Changes after refutation (summary)
1. H1: "the model coincides exactly with MPR's dcNFA" is withdrawn. The only evidence is footnote 5 of arXiv 2507.11209, which describes *one* automaton B and does not define MPR's model. The "~60% reading (a)" estimate is withdrawn: refuters 1 and 2 argued that reading (b) is more natural, and I agree (§1.2).
2. H2: the one-sided case is a routine extension. KLS itself credits the result to Pfleeger via Neider.
3. H3: the v1 dismissal of the OBDD meta-theorems was false. It is corrected by Lemma 3.1 together with a 1880-level brute-force check (`r2/dfa_obdd.py`) and refuter 1's width check (`refute1/obdd_width.py`).
4. H4, H5, H6: missing related work added, and the FHV overlap claim corrected.
5. Status labels: H1 and H2's UFA side are "not found"; nothing here is "no prior result implies".

---

## 1. H1: DISJOINT-SEP / SSO PFDM-DEC are NEXP-complete

**Claims under review** (sso-hard Thm 1, Cor 2, Thm 4; sso-upper N2; semantics Thm 1; pfdm.tex `cor:sep` for the union variant):
- The least complete DFA separating two disjoint languages given by acyclic NFAs (or by one NFA with two final sets), with k in binary, is NEXP-complete.
- SSO filter minimisation with k in binary is NEXP-complete.

### 1.1 The logical shape of a threat
A prior result threatens H1 only if:
- (i) it proves NEXP-hardness for a problem that is a **special case** of H1's problem, or equal to it; or
- (ii) it proves hardness for a more general problem **with hard instances that already have H1's form**.

NEXP-hardness of a generalisation (bounded synthesis against arbitrary specifications, LTL realizability) does not imply H1. H1 instead implies hardness for those generalisations. Upper bounds transfer in the opposite direction. I apply this test to every source below.

### 1.2 Moreira–Pighizzini–Reis (MPR): SOFSEM 2015 (LNCS 8939) and TCS 658 (2017) 235–245 [secondary; full text not accessed]

**What the sources say.**
- **Abstract** (ScienceDirect page via WebSearch, consistent across several searches, and seen independently by refuters 2 and 3): "Nondeterministic finite automata with don't care states, namely states which neither accept nor reject, are considered. A characterization of deterministic automata compatible with such a device is obtained. Furthermore, an optimal state bound for the smallest compatible deterministic automata is provided. ... the problem of minimizing deterministic don't care automata is NP-complete and PSPACE-hard in the nondeterministic case."
- **Conflicting listing.** A ResearchGate/SOFSEM rendering instead says "the problem of minimizing nondeterministic and deterministic don't care automata is NP-complete". It is not obvious how to read this. Under the compatible-DFA reading with binary k, it would contradict the repository's NEXP-hardness unless P = NP = NEXP, or unless k is unary (then NP membership is correct). So **the MPR text is essential**, not just desirable.

**Model.** The only description I hold is GPT 2507.11209 [read], footnote 5, line 517: "B is actually a don't-care automaton [MPR], namely an automaton with the self-verifying property on inputs from a restricted domain." That sentence describes a particular automaton. It does not say whether, in MPR's definition, a word *outside* the domain may reach both an accepting and a rejecting state.
- If it may not, MPR's model is DISJOINT-SEP's input form (sso-hard Cor 2).
- If it may, MPR's model is the union variant (pfdm.tex `cor:sep`).

**Either way the NEXP-hardness transfers.** sso-hard Thm 4 builds an N whose combined final set is unambiguous, so no word reaches both final sets. Its hard instances are therefore dcNFAs under every reading. Only two-colour SSO and DISJOINT-SEP are dcNFA problems. SSO PFDM-DEC with more than two colours is not, so "the model of SSO PFDM-DEC = dcNFA" was loose.

**Which problem MPR's "nondeterministic case" is: unresolved. Reading (b) is the more natural one.** The two readings:
- (a) the smallest compatible **DFA** for a dcNFA;
- (b) minimising a **dcNFA**, i.e. the smallest dcNFA or NFA compatible with it.

Reasons that favour (b):
- the parallel wording "minimizing deterministic don't care automata ... in the nondeterministic case";
- under (b), PSPACE-hardness is immediate from Jiang–Ravikumar (NFA minimisation is the special case with no don't-cares), which explains a bare "PSPACE-hard";
- under (a) with unary k the problem is in NP, so a PSPACE lower bound would need binary k and a non-trivial reduction, which an abstract would probably highlight.

I give no probability.

Consequences for the paper:
- Under (b), MPR does not address the compatible-DFA decision problem for dcNFAs, and H1 is new *in MPR's model*.
- Under (a), MPR proved a PSPACE lower bound, and the repository raises it to NEXP-complete.
- **In neither reading does any accessible source state NEXP-hardness.**

**Present MPR as the origin of the model (dcNFA) and of the compatible-DFA characterisation, not as having posed an open gap.**

**Overlap risk, sso-upper Thm A.** MPR's "optimal state bound for the smallest compatible deterministic automata" very probably covers or overlaps sso-upper Thm A (min ≤ #MIS ≤ 3^{|R|/3}). Jirásková–Pighizzini 2011 already gives the self-verifying analogue. Treat Thm A as known or as a re-proof until MPR is read.

### 1.3 Kupferman–Lavee–Sickert (KLS), ATVA 2021, arXiv 2107.01566 [read]
- Only DFA inputs (`dl/2107.01566.txt` lines 575–586). Quote: "Theorem 3. Given DFAs A1 and A2, and a bound k ≥ 1, deciding whether ⟨A1, A2⟩ is k-DFA-separable is NP-complete. ... if k ≥ index(L(A1)), then ⟨A1,A2⟩ is k-DFA-separable by A1 ... membership in NP applies also for the case k is given in binary."
- Line 575 says the theorem "is considered by the literature (e.g., [Neider 2012]) to be a consequence of [Pfleeger 1973]".
- "NFA" and "nondetermin" occur 0 times (refuter 1's grep). No threat to H1.

### 1.4 Other separation and identification literature (DFA or explicit inputs)
- **Gold 1978.** Semantic Scholar lists 901 citing papers. I fetched all titles (`s2/gold_cit.json`) and screened the 148 that matched a keyword regex by hand (§8). None concerns automaton- or compressed-presented samples, and none claims NEXP-hardness.
  - Gold and Angluin work with Mealy machines, and DFA transfers need care (Lingg et al. 2022 [read], `refute1/dl/2206.10025.txt` lines 44–72). This does not affect H1.
  - The closest titles: Pitt–Warmuth; Hirata–Shimozono–Shinohara (explicit OBDD / acyclic DFA); Creignou 1996 (incompletely specified automata, explicit) [secondary].
- **Pfleeger 1973**: 71 citing papers; none uses NFA or succinct inputs.
- **Laumen–Snel–Vaandrager**, arXiv 2605.15294 (2026) [read], p. 1. They cite only NP-hardness ("Pfleeger, Gold") for "does a separating DFA with k states exist" between regular languages. This is the 2026 state of the art as written by active authors.
- **Dell'Erba–Li–Schewe (DFAMiner)**, arXiv 2405.18871 [read]: SAT encodings from 3DFAs/3NFAs. Complexity is cited only as NP-complete (Pfleeger).
- **Other [read] sources, all with DFA inputs**: Martens arXiv 2306.03533 (min distinguishing DFA, NP-complete); Löding–Stachon arXiv 2211.08787 (ω, NP-hard).
- **Zhang–Shell filter papers.** Refuters 1 and 3 [read] 2002.07153, 2107.07111, 2204.00184, 2209.04567, 2309.06664, 2011.03471 and 1807.08856. They found 0 hits for Pfleeger, Paull–Unger, Grasselli, Kam, incompletely specified, don't-care and Moreira. **The filter and don't-care literatures have not met.**

### 1.5 Neighbours: bounded synthesis and NFA-input separability
- **Bounded synthesis.** DISJOINT-SEP is a bounded-synthesis instance:
  - synthesise a k-state Moore machine (k in binary) reading Σ and outputting {0,1};
  - the safety specification is given by an NFA of bad prefixes (w ∈ L₁ with output 0, or w ∈ L₀ with output 1);
  - the environment is unrestricted.

  So H1 **implies** NEXP-hardness of bounded synthesis with binary bound for nondeterministic safety (bad-prefix NFA) specifications, even with acyclic specifications. What I found in that literature:
  - Kupferman–Lustig–Vardi–Yannakakis, STACS 2011 [secondary, abstract via WebSearch]: synthesis with **bounded system and bounded environment** is Σ₂^P-complete in the bounds for deterministic-automaton specifications. This is a different problem (the environment is bounded too) and has no NEXP statement.
  - Raju–Ehlers–Topcu, arXiv 2109.08316 [read, `dl2/2109.08316.txt` lines 21–22, 270]: for bounded environments, KLVY "provide NP and 2-EXPTIME lower and upper bounds"; they add PSPACE-hardness. Again bounded environments, not ours.
  - Schewe–Finkbeiner 2007 (bounded synthesis, SAT encodings, unary-type bound) [memory]: no NEXP lower bound.
  - Shimakawa–Hagihara–Yonezaki, RP 2015 [secondary]: bounded LTL realizability is NEXPTIME-complete. LTL specifications generalise ours (by §1.1 this is no threat), **unless their hard instances use only polynomial-size, finite-language safety specifications**. I could not read the paper. It is the main remaining unread *threat-type (ii)* source in this direction. It should be read and cited as the synthesis analogue.
- **NFA-input separability by other separator classes.** Hofman–Martens ICDT 2015 (separability by subsequences/subwords) and Place–Zeitoun (piecewise-testable and related separability, with bounds up to co-NEXPTIME) [memory]. The separator class there is a logical or combinatorial fragment, not "DFAs with at most k states". These should be cited as adjacent NFA-input separation problems with NEXP-range bounds. No implication either way.
- **Succinct meta-theorems** (Papadimitriou–Yannakakis 86, Balcázar–Lozano–Torán 92, Veith 96/98) [memory/secondary]. These present the *instance string* by a circuit or OBDD. In H1 the sample is the *language* of an NFA. A nondeterministic presentation is not an OBDD or circuit index function of a Gold instance, and membership in an NFA language is not a deterministic projection. No meta-theorem gives H1 directly. (Contrast H3, §3, where the presentation *is* deterministic and the argument changes.)

**Verdict H1: novel as far as checked.** Mandatory citations:
- MPR (model and compatible-DFA characterisation; possibly Thm A);
- KLS, Neider, Pfleeger and Gold (DFA case);
- Shimakawa et al. and KLVY (synthesis analogues).

Blockers before submission: read MPR (the SOFSEM and TCS versions disagree in their listings) and Shimakawa et al.

## 2. H2: the DFA/UFA dichotomy (sso-hard Thm 4/5)

**Thm 5(a), the NP side, as stated in sso-hard: "if at least one of A₀, A₁ is a DFA".**
- Both inputs DFAs: prior. It is folklore from Pfleeger 1973, made explicit by Neider 2012 and by KLS 2021 Thm 3, including the remark that k in binary is harmless. For one deterministic dcDFA it is MPR's "deterministic case NP-complete" [secondary].
- One DFA and one arbitrary NFA: **not literally in any source I hold**, but it is the same argument.
  - If A₁ is a DFA with n₁ states and k ≥ n₁, answer YES (A₁ itself separates, given disjointness). Otherwise guess a DFA D with k < n₁ states and check two conditions in polynomial time:
    - L(A₁) ⊆ L(D): product of two DFAs;
    - L(D) ∩ L(A₀) = ∅: product with an NFA, then emptiness.
  - Symmetrically, if A₀ is the DFA, use its complement.
  - Refuter 2 checked this on 425 random instances (`refute2/idx_check.py`), with 0 violations of min-sep ≤ min(index L₁, index co-L₀).

  Present it as "a routine extension of KLS Thm 3", with no claim of novelty.
- NP-hardness uses Gold-type explicit samples via prefix-tree DFAs. Thm 5(a) claims no binary-alphabet hardness, so the Mealy/DFA subtlety (Lingg et al.) does not bite.

**Thm 4 (NEXP-hard already when both samples are given by one *unambiguous* NFA).** Searches:
- WebSearch;
- arXiv abstract queries (`arx*.txt`, `refute3/arx*.txt`);
- the 51 Semantic Scholar citers of Björklund–Martens JCSS 2012 (`s2/bm_cit.json`).

None addresses compatible or separating DFA size for UFA-presented samples. Background: Stearns–Hunt 1985 (UFA inclusion in P) [memory]; Leung (UFA → DFA blow-up) [memory]; Björklund–Martens 2012 (min UFA from UFA/DFA NP-complete; min NFA from DFA PSPACE-complete) [secondary].

**Verdict: the both-DFA NP side is prior work; the one-sided extension is routine; Thm 4 is novel as far as checked and is the real content of the dichotomy.**

## 3. H3: SUBCUBE-HIT for DFA-presented families (sso-upper N1)

The problem: a set F ⊆ {0,1,\*}^m of patterns, given by a DFA, and K in binary. Do K points of {0,1}^m hit every pattern? This is equivalent to χ of the inconsistency graph, by the Helly property.

### 3.1 Correction: DFA presentation is an OBDD presentation
**Lemma 3.1.** Code each symbol by two bits, 0 ↦ 00, 1 ↦ 01, \* ↦ 10, with 11 invalid. Let χ_F : {0,1}^{2m} → {0,1} be the characteristic vector of F (0 on invalid codes).
1. If F is accepted (restricted to length m) by a DFA with state set Q, then χ_F has a quasi-reduced OBDD in the natural variable order. Its width is at most |Q|+1 at even levels and 2|Q|+1 at odd levels, so its size is O(m|Q|).
2. Conversely, a natural-order OBDD of size s for χ_F, read two levels at a time, is a DFA over {0,1,\*} with at most s states accepting F.

*Proof.*
1. At bit-level 2i the subfunction is determined by the DFA state reached after the first i symbols, or it is the 0-sink if an invalid code was read. At level 2i+1 it is determined by that state and the pending first bit, or the sink.
2. Take as states the nodes at even levels. A symbol moves a node to the node reached after its two bits. ∎

*Evidence.* `r2/dfa_obdd.py` computes exact subfunction counts at every level for random DFAs ((|Q|,m) ∈ {(3,3),(4,4),(5,4),(6,5),(8,5)}, 20 each). It also checks the converse language equality.
```
cd supplement/literature-check/r2 && python3 -I dfa_obdd.py 1 && python3 -I dfa_obdd.py 2
levels checked 940 violations 0
levels checked 940 violations 0
```
Refuter 1 (`refute1/obdd_width.py`) also showed that the *inconsistency graph* of a DFA-presented family has an interleaved-order OBDD of width ≤ 2|Q|², with measured widths within that bound.

**Consequences.**
- **v1's claim** that "the inconsistency graph has 3^m vertices and no evident small OBDD adjacency, so the meta-theorems do not apply" **is false and is withdrawn.**
- DFA-presented SUBCUBE-HIT is literally the OBDD-succinct version (natural order) of explicit SUBCUBE-HIT in characteristic-vector encoding, where m = O(log instance size). NEXP membership is subsumed by generic OBDD-succinct membership.
- **Hardness via upgrading.** Veith (ECCC TR95-048 [secondary]; CCC 1998, "How to encode a logical structure by an OBDD" [title only]) and Balcázar–Lozano–Torán give upgrade lemmas: NP-hardness of A under (quantifier-free / monotone) projection reductions gives NEXP-hardness of the succinct version, and for OBDDs in Veith's CCC'98 paper as I recall it [memory].
  - The N1 construction (sso-upper FINAL §4.2) has binary/Gray addresses, constant-size active data blocks selected by address parity, and clause patterns per address subcube. This is exactly the address-local template those lemmas formalise.
  - Its scaled-down version (n = log of the grid / CNF size) is plausibly a projection-type NP-hardness proof for explicit SUBCUBE-HIT with logarithmic m. The Lean `SubcubeGadget.reduction` is the combinatorial core, stated for CNFs.
  - So **N1 is plausibly a corollary of an upgrade lemma**, provided its precise hypotheses (the logical encoding of the output, the fixed variable order, uniformity of the projection) are met. I have not verified those hypotheses because the papers are blocked.
- **Partial words.** Holzer–Jakobi–Wendlandt 2016 and Blanchet-Sadri–Goldner–Shackleton 2017 [titles only, `s2/bm_cit.json`; not accessed]. Compatibility of partial words *is* the hitting relation. These still need reading.

**Verdict H3: the exact statement was not found. Its conceptual novelty is weak.** Present N1 as "an explicit, machine-checked-core reduction showing that a natural covering problem under sequential (DFA) presentation is NEXP-complete; it is an instance of the succinct-upgrade paradigm". Do not present it as escaping that paradigm. It remains the right tool for H1's upper bound (sso-upper N2), which is where its value lies.

## 4. H4: 2^{n^{1/2−ε}} inapproximability (approx B*)

- **Explicit samples, conditional on P ≠ NP:**
  - Pitt–Warmuth JACM 1993 (opt^k for every k);
  - Chalermsook–Laekhanukit–Nanongkai, arXiv 1408.0828 (n^{1−ε});
  - Hirata–Shimozono–Shinohara (OBDD/acyclic DFA versions).
- **Exact languages:**
  - Baburin–Cotterell, arXiv 2407.09891 [read]: "computing the state complexity of an NFA within polynomial precision is PSPACE-hard". This is the closest analogue, with a different problem, class and ratio.
  - Gramlich–Schnitger JCSS 2007 [memory] and Gruber–Holzer DLT 2007 and related papers [memory]: NFA/DFA minimisation inapproximability. These were missing from v1 and should be added.
- **Succinct and periodic specifications:**
  - Condon–Feigenbaum–Lund–Shor, CJTCS 1995 [memory]: probabilistically checkable debates; PSPACE non-approximability.
  - Marathe–Hunt–Stearns–Radhakrishnan, arXiv cs/9809064 [read by refuter 1]: approximation algorithms for PSPACE/NEXP-hard hierarchical and periodic specifications. Its open question 1 (line 1228) asks whether PCDS can yield non-approximability. So no exponential-ratio succinct inapproximability is stated there.
  - Hunt–Marathe–Stearns: NEXP-hard 2-D periodic problems [memory].
- **Folklore:** FGLSS combined with MIP = NEXP gives *some* 2^{n^c} gap for succinct clique and colouring. The Yale CS468 notes contain the standard MIP-CLIQUE gap [secondary]. I found no paper stating the exponent 1/2−ε or treating automaton-presented samples.

**Verdict H4:** "the existence of some 2^{n^c} gap is folklore; the exponent 1/2−ε and the barrier for automaton-presented samples were not found." Claim the exponent and the presentation, not the method.

## 5. H5: n^{Θ(g)} classification (intermediate)

- The determinisation-size bound D(F) ≤ (|V|+1)^{w(F)} (intermediate Facts 1.3–1.4) is elementary and of the limited-nondeterminism / k-entry type. Candidate sources, all [memory/title only, unread]:
  - Goldstine–Kintala–Wotschke (measures of nondeterminism);
  - Ravikumar–Ibarra 1989 (finite ambiguity versus succinctness, relevant to the ambiguity class 𝒜[g]);
  - Holzer–Salomaa–Yu (k-entry DFAs);
  - Palioudakis–Salomaa–Akl 2012–15;
  - Câmpeanu–Salomaa 2015 (tree width).

  The paper should say "bounds of this type are standard in descriptional complexity (e.g. ...)", and someone must read at least one of them before citing.
- The guess-and-verify membership n^{O(g)} uses pfdm's own verifier and is not in that literature.
- **Hardness/completeness:** not found anywhere. Significance caveat: completeness for ∪_t NTIME(n^{t·g(n^t)}) is a padding-style interpolation between NP and NEXP once NEXP-hardness is known. A referee may well call it routine, so present it as a natural refinement, not a headline.

## 6. H6: ETH-tight fixed k (param)

- **FHV, JCSS 81(4):747–765 (2015)** and LATA 2013 [abstract only, secondary]: explicit-sample DFA consistency and synchronising words. "Rather simple FPT algorithms can be shown to be optimal, mostly assuming the (Strong) ETH."
  - Problem mismatch: param's deterministic-input results (k=1 in P; fixed k ≥ 2 NP-complete with colour sets; k ≤ 2 in P for SSO) concern **filters with colour sets** and nondeterministic sample presentations, not explicit-sample DFA consistency. The overlap is therefore possible but unverified.
  - **FHV15's binary-alphabet NP-hardness proof (Lemma 15) is invalid.** Lingg–de Oliveira Oliveira–Wolf 2022 [read, `refute1/dl/2206.10025.txt` lines 56–71, 213–292] give an explicit counterexample and a new construction. FHV15 cannot be cited wholesale for binary-alphabet statements.
- **Fernau–Krebs** (CIAA 2016; Algorithms 2017): source of the k=1 gadget, already credited by param §9.
- **Verdict:** do not concede the deterministic-input statements. Write: "FHV15 (explicit-sample DFA consistency; its binary-alphabet lemma was corrected by Lingg et al. 2022) studies related parameterisations; overlap with our colour-set filter statements is possible and must be checked." Reading FHV15's parameter table remains a pre-submission task.

## 7. Robotics-side citation graph (unchanged from v1)

- 2107.07111 has 1 S2 citation (ZS22b, 2204.00184). ZS22b has 2 citations, both by Zhang–Shell (2309.06664, 2209.04567).
- The 21 references of 2107.07111 include no don't-care, Gold, Pfleeger, MPR or KLS entries (`s2/zs22_ref.json`). Refuters 1 and 3 confirmed this by full-text grep.
- **Main bibliographic finding for the paper:** MPR, KLS, Pfleeger and Gold are absent from the combinatorial-filter literature.

## 8. Method, commands and evidence

All code was written from scratch in this folder.
- `arx.py`: arXiv export API (`python3 arx.py 'abs:"separating DFA"'`). Outputs: `arx1.txt`–`arx3.txt`.
- `sweep.py`: Semantic Scholar sweep with 429 backoff (10–60 s) over `jobs*.tsv`.
  - Raw JSON was in `s2/`; `python3 show.py s2/*.json` gives `s2_all_listing.txt` (1107 lines). Both are raw third-party API data and are not kept in this folder; rerun `sweep.py` to regenerate them.
  - Completed: MPR (record, citations), ZS22 (record, citations, references), ZS22b citations, KLS (record, citations, references), all 901 Gold 1978 citers, 71 Pfleeger citers, 51 Björklund–Martens citers, the FHV15 record.
  - Not completed: the 15 free-text S2 searches, because the endpoint stayed rate-limited.
  - Gold screen regex: `NEXP|succinct|compress|separat|don.?t.?care|incomplete|partial|NFA|nondetermin|unambig|regular (sample|set)|exponential|grammar|bounded|complexity|hardness|minimal|minimum`. It selected 148 of 901 titles, read by hand.
- `r2/dfa_obdd.py`: Lemma 3.1 check (output in §3.1).
- `dl2/2109.08316.txt`: Raju–Ehlers–Topcu (bounded-environment synthesis), grepped for complexity statements.
- Refuter artefacts used: `refute1/obdd_width.py`, `refute1/dl/2206.10025.txt` and `cs9809064.txt`; `refute2/idx_check.py`; `refute3/arx*.txt`.
- Full texts read: KLS 2107.01566; GPT 2507.11209; 2605.15294; 2405.18871; 2306.03533; 2211.08787; 2407.09891; 2109.08316; and, via refuters, 2206.10025, cs/9809064 and the Zhang–Shell papers.

## 9. Hostile self-review

1. **MPR is still the single largest risk**, and it is now sharper:
   - The two listings of its result disagree ("PSPACE-hard nondeterministic" versus "nondeterministic and deterministic NP-complete").
   - If MPR claims NP-completeness for the compatible-DFA problem from dcNFAs with binary k, then MPR and the repository contradict each other unless P = NEXP. One of them would be wrong, and the repository's proofs are partly machine-checked.
   - More likely the NP claim concerns unary k or explicit inputs. This cannot be settled without the text.
   - Remedy: obtain MPR through an allowed mirror, a library, or the authors.
2. **Shimakawa et al. 2015**: unread. It is a threat only if its NEXP-hard instances are polynomial-size finite safety specifications, which I consider unlikely for an LTL-based reduction but have not checked.
3. **H3** was the main v1 error. It is now conceded to the upgrade paradigm, except that the precise hypotheses of Veith's OBDD theorem are unverified (blocked). If the hypotheses fail for subtle reasons, such as the variable order or the encoding of K, N1 regains some novelty. I do not claim that.
4. **Unread attributions**: FHV15, the partial-word papers, the descriptional-complexity papers (H5), Gruber–Holzer and CFLS. All are labelled [memory] or [secondary].
5. **Search coverage**: Semantic Scholar is incomplete for 1970s–90s and workshop papers, the screen was by title, and the free-text S2 searches did not run.
6. Nothing here is machine-checked. The only code is a sanity check of an elementary lemma.
