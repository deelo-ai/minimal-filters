# Unique doorway beams and certified minima on real building maps

> **Supports:** robotics paper Lemma 7.2, Thms 7.3, 7.4, 7.6, Cor 7.5 (proofs in [`theorem_idbeams.md`](theorem_idbeams.md)) and §8.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** in `theorem_idbeams.md`: Theorem 1 = Thm 7.3, Theorem 3 = Thm 7.4, Corollary 1 = Cor 7.5, Theorem 2 = Thm 7.6.
>
> **Quick check** (from the repository root): `(cd supplement/real-building-maps/code && python3 -I idbeam_small.py 5)`

*Original title of the working report:* Track robot-real (round 3, revised after refutation): minimal deterministic estimators on public building maps

All paths are relative to `supplement/real-building-maps`.
- **Data.** No dataset is included in this folder (see `docs/DATA.md`).
- **Code.** Everything in `code/` and `lean/` was written for this track.
- **Solver and checker.** I used the round-1 certified solver and checker (`supplement/certified-solver`: LazyMin,
  `gen_cert`, the independent `check_cert.py`, drat-trim) unchanged. Every certified number below is
  printed by `check_cert.py`, not taken from a solver's claim.
- **Superseded versions.** The pre-refutation report is kept as `earlier-report.md`. The proofs
  are in `theorem_idbeams.md`, which was revised in round 3.

---

## 0. What changed after refutation

Three refuters checked the round-3 draft. None found a mathematical error, and none found a wrong
number. All three found overclaims and two small gaps. Each point is resolved below.

| refuter point | resolution |
|---|---|
| "U = Zhang–Shell minimum" is mislabelled. ZS allow nondeterministic output filters, so their minimum is ≤ n for every graph and the triangle effect disappears. | **Accepted.** The quantity is renamed **U_det**: the minimum over complete *deterministic* single-output filters, which is what the solver and checker compute. Remark 0 states the ZS bound explicitly; I re-read the abstract of 2107.07111. |
| "Machine-checked" overclaims: Lemma 0 was a hypothesis and the "iff" was not stated in Lean. | **Fixed by formalising.** `lean/IdBeamsFull.lean` proves Lemma 0 (`loc`) and `exists_n_iff`: for a connected building with ≥ 3 rooms, a valid n-state deterministic estimator exists **iff** the room graph is triangle-free. It also proves `min_ge` (every valid estimator has ≥ n states) and `min_gt_of_triangle`. 0 errors, no `sorry`, standard axioms only. Still paper-only: the n+t+1 upper bound, reach = 1+P+n, Theorem 3 and Theorem 2. |
| Theorem 1′ upper-bound sketch: rule T3 could jump to a nonexistent state of a 2-room component. | **Fixed.** Theorem 1′ is replaced by **Theorem 3** (multigraphs with loops and any number of components), with a full proof. Rule (P) sends every door of a 2-room component to that component's pair state. |
| Corollary 1 "= number of localisable zones" is false: a loop-free 2-zone component costs 1, and the case with no localisable zone is wrong too. The summary also dropped the zone-triangle hypothesis. | **Fixed.** The exact formula is max(1, Σ_C w(C)), with w = \|C\| for components with ≥ 3 zones or with a loop, 1 for loop-free 2-zone components, and 0 otherwise. The no-zone-triangle hypothesis is now stated everywhere. Refuter 1's counterexample is reproduced in the text. |
| lab_f `id` U was open at [65,66] but missing from the list of unsolved instances; a simple SAT encoding closes it. | **Closed and certified: U_det(lab_f, id) = 65 = n + 2.** This is a new direct certificate (`code/idcert.py`): a DRAT-verified UNSAT at k = 64 and a 65-state DFA, both accepted by the independent `check_cert.py` as `OPTIMUM` (§4). |
| NLB and office_e lower bounds are weak (refuters, without proofs: NLB ≥ 61, office_e ≥ 37–39). | office_e: **certified ≥ 39** (DRAT, `check_cert.py`). NLB: my direct CNF has 28M clauses and runs out of memory. NLB stays at **[57, 71]** proved: 57 from the Lean-checked triangle bound, 71 from the explicit Theorem-1(3b) DFA verified by `check_ub`. The refuter's ≥ 61 is reported as an uncertified solver result. |
| "Real buildings are easy instances" / "first evidence … against NEXP/PSPACE worst cases" / "routine at realistic sizes" overclaim. | **Withdrawn.** P1 is restated (§1). Easiness comes from the sensing models: closed forms hold for *every* graph. The certified door-event instances are small (median reach 22, max 134 on ipa; median 8, max 63 on HouseExpo). I added a random-topology control (§6) and dropped the NEXP/PSPACE contrast entirely. "First" is restricted to "not found in the arXiv filter-minimisation literature". |
| "94.8% < 10 s" was computed over certified optima only. | Now reported both ways: 494/521 certified (94.8%), which is 494/560 = 88.2% of **all** ipa instances. |
| "Solver handles thousands of beliefs" is instance-dependent: the pipeline fails on 118-belief id filters. | **Restricted.** Thousands of beliefs were handled only for the exact (L) task on deterministic contact-robot trackers. On id/U the pipeline was beaten by a direct encoding. |
| Bitset comparison "26 → 5 bits" is a strawman. | **Dropped** as a saving; mentioned only as a representation remark. |
| Data-description inconsistencies (scan list, lab_ipa). | Fixed: the scans are lab_a/b/c/d/f (there is no lab_e map); lab_ipa is a drawn plan, so there are 12 plans. |

---

## 1. Results (status after revision)

### R1. Theorem 1, connected buildings, identity beams (status: core machine-checked)

Setting: a room multigraph G that is connected, loop-free, with n ≥ 3 rooms. Every doorway has a
unique undirected beam and the start is unknown.

U_det is the minimum number of states of a complete deterministic estimator whose output is a room
consistent with every history. For it:
1. U_det ≥ n;
2. U_det = n iff G is triangle-free;
3. with a triangle, n + 1 ≤ U_det ≤ n + t + 1, where t is the number of adjacent pairs that lie in a
   triangle.

The belief tracker has exactly 1 + P + n states, where P is the number of adjacent pairs.

- **Lean** (`lean/IdBeamsFull.lean`, output `lean/full_output.txt`):
  - `loc` (Lemma 0), `min_ge` (1), `upper` (2), `min_gt_of_triangle` (3, lower bound);
  - `exists_n_iff`: ∃ valid `Est α δ (Fin |α|)` ↔ `TriFree`.
  - All depend only on [propext, Classical.choice, Quot.sound].
- **Paper only:** the n+t+1 upper bound and the reach count.
- **Computational checks of the n+t+1 construction:** the explicit DFA M′ was verified by the
  independent `check_ub` product search on all 20 ipa maps (`code/thm3b_check.py`,
  `r3/thm3b_check.txt`: 20/20 VALID). The exhaustive enumeration also found min ≤ n + t on all 112
  connected triangle graphs with ≤ 6 rooms.
- **Open:** the exact value with triangles. The observed gap is always in [2, t]; only ≥ 1 is proved.

### R2. Theorem 3 (any multigraph, loops allowed) and Corollary 1 (partial instrumentation) (status: proved on paper)

**Theorem 3.**
- Call a component *rich* if it has ≥ 3 rooms or a loop.
- Let N = Σ_rich |C| + #(loop-free 2-room components).
- Then U_det ≥ max(1, N), with equality iff no three rooms are pairwise adjacent ("iff" in the sense
  that a triangle forces ≥ N + 1).

**Corollary 1.** With beams on a subset of doors, contract the silent doors into zones. Then
U_det = max(1, Σ_C w(C)) whenever no three zones are pairwise beam-joined, where w(C) is:
- |C| if C has ≥ 3 zones or a loop beam;
- 1 if C is a loop-free 2-zone component;
- 0 otherwise.

The reduction lemma (beliefs are unions of zones and commute with contraction) is proved in full.

**Evidence:**
- 1,141/1,141 triangle-free real partial-instrumentation instances are exact (105 with loops);
- refuters' independent SAT minimisers found 0 mismatches on about 2,300 random multigraphs;
- the round-3 random-topology control adds 54 certified, often disconnected, rewired real graphs with
  0 mismatches (§6).

### R3. Theorem 2: exact localisation-status reporter (status: proved on paper)

L = N3 + χ'_s(G3) + 1, where χ'_s is the strong chromatic index.

The lower bound is the standard conflict-graph colouring bound of deterministic filter reduction,
specialised to beams. Its conflict graph contains the square of the line graph.

**Evidence:** 0 mismatches on all 141 connected graphs with ≤ 6 rooms, on 1,019/1,019 certified
real rows, and in three refuter checks (114 + 239 + 588 random graphs).

**Consequence:** corridor-centred (star-like) buildings admit **no** compression of the exact
reporter (L = reach). Examples: Freiburg101, lab_a, office_g, office_h.

### R4. Empirical: certified minima on public building maps (status: algorithm with experiments)

Restated:
> For door-event sensing on 20 annotated ipa buildings and 1,000 HouseExpo houses, the certified
> deterministic minima are small and, for unique beams, **given by closed forms on any graph**. The
> certified solver reproduces them. It is fast on the small instances that dominate the data, but
> slow, or failing, on several 50–60-room instances whose answer the theorems pin down or nearly pin
> down.

| set | instances | U certified | L certified | certified in < 10 s (U), over ALL | reach of certified U instances: median / p90 / max |
|---|---|---|---|---|---|
| ipa (20 maps) | 560 | 521 (+ lab_f id, closed in round 3) | 550 | 494/560 = 88.2% | 22 / 52 / 134 |
| HouseExpo (1,000 houses) | 8,000 | 7,975 | 8,000 | 7,966/8,000 = 99.6% | 8 / 16 / 63 |

- **Certificate types.** 419 of the 521 certified ipa U optima have the trivial lower bound: pairwise
  colour-disjoint reachable beliefs. 98 needed DRAT. On L: 543/550 used the trivial clique.
- **Sizes.** No certified door-event instance has a tracker with more than 134 beliefs. Every larger
  door-event instance is open:
  - ipa compass lab_f: [74, 460] with 560 beliefs;
  - office_e compass: 5,141 beliefs.
- **Where the closed forms do the work.** Unique beams (`id`, `idP`) with the room task: 200 of the
  560 ipa instances and 2,000 of the 8,000 HouseExpo instances. The `place`/`cat` tasks and the
  anonymous models have no closed form. There the theorems give the
  optimum, or bracket it when a triangle is present, without search.

### R5. Negative findings (status: negative)

**(a) Door-event sensing saves about 1 bit over the belief tracker.**
- The median of ⌈log2 reach⌉ − ⌈log2 U_det⌉ is 1 (0 for directional beams).
- Theorem 1 explains this: reach = 1 + P + n against U_det = n.
- Calibration (Remark 0): the *given* n-vertex filter F_id is already as small as the deterministic
  minimum. All the deterministic saving is relative to the determinised tracker.

**(b) Union semantics degenerates for contact (crash) robots.**
- U = 1 on 6/19 maps at 1 m and on 14/18 at 0.5 m.
- Results flip with the cell size.
- These runs show solver scale on deterministic exact tasks, not facts about buildings.

**(c) The exact reporter compresses little.** Median L/reach is 0.95 for unique beams and 0.67
overall.

**(d) Unit-step bump robots exceed 2·10^5 beliefs on all 9 maps tried.**

---

## 2. Data and derivation (unchanged from the draft; details in `earlier-report.md` §1)

### ipa_room_segmentation test maps

- **Source:** `github.com/ipa320/ipa_coverage_planning`, `noetic_dev`.
- **Licence:** LGPL, academic and non-commercial use (from `package.xml`). Reference: Bormann et al.,
  ICRA 2016.
- **Maps:** 20, with ground-truth room segmentations.
  - 8 laser scans: Freiburg 52/79/101 and lab_a/b/c/d/f.
  - 12 drawn plans: Intel lab, lab_ipa, NLB, office_a–i.
- **Derivation:**
  - rooms are ground-truth components of at least 1 m²;
  - doorways are contact components between room labels at least 0.4 m wide (`code/regions.py`).

### HouseExpo

- **Source:** `github.com/TeaganLi/HouseExpo`. The repository is MIT-licensed, but the plans are
  SUNCG-derived, and SUNCG was withdrawn and has restrictive terms. The data were used locally and not
  redistributed.
- **Segmentation:** my own distance-transform heuristic. It under-segments: median 5 regions against a
  median `room_num` of 7.
- **Sample:** 1,000 houses with ≥ 3 regions, drawn from a random 3,000-plan sample.
- **Certificates:** checked during the run, then deleted to save disk. Only checker verdicts are kept
  (`csv/he.jsonl`). The refuter independently re-solved 267 sampled checks (k SAT and k−1 UNSAT with
  their own solver): 0 mismatches.

## 3. Sensing models and the minimised quantity

Robot model: motion inside rooms is unobserved, observations happen at doorway crossings, and the
start is unknown (`code/sensing.py`).

| model | observation on crossing a door |
|---|---|
| `id` | the door's identity |
| `iddir` | door identity and direction |
| `compass` | crossing heading |
| `place` | class of the entered room |
| `pcompass` | heading and class of the entered room |
| `cat` | semantic category of the entered room (HouseExpo) |
| `ccompass` | category and heading |
| `idP@q` | beams on a random fraction q of doors, with ε-closure over silent doors |
| `crash` | grid robot, "drive until contact" |
| `step` | grid robot, unit steps with bump detection |

The two tasks:
- **U_det** (room or place task): the least complete deterministic filter whose output after each
  history is consistent with it (identity or class colours). This is Zhang–Shell output simulation
  **restricted to deterministic output filters**; with nondeterministic output filters, the given
  filter is itself a candidate (Remark 0 in `theorem_idbeams.md`).
- **L**: the least deterministic filter that outputs the room exactly when the belief is a single room
  and "?" otherwise, with don't-cares off L(F). This is the O'Kane–Shell problem on the tracker. For
  `place`, it is my stricter definition.

## 4. The 20 ipa buildings, room task

Entries are reach / U_det / L. Certified intervals are in brackets. Data: `csv/fig1_ipa_overview.csv`,
with round-3 updates in **bold**.

| map | kind | n | doors | tri | id | compass | place | pcompass | idP@0.5 |
|---|---|---|---|---|---|---|---|---|---|
| Freiburg101_scan | scan | 10 | 9 | 0 | 20 / 10 / 20 | 6 / 3 / 5 | 5 / 4 / 2 | 8 / 7 / 5 | 10 / 5 / 10 |
| Freiburg52_scan | scan | 10 | 11 | 2 | 22 / 13 / 21 | 13 / 5 / 10 | 9 / 4 / 5 | 12 / 8 / 10 | 12 / 6 / 12 |
| Freiburg79_scan | scan | 18 | 15 | 0 | 32 / 16 / 32 | 12 / 6 / 5 | 11 / 7 / 7 | 15 / 10 / 8 | 18 / 9 / 14 |
| NLB | plan | 56 | 67 | 6 | 118 / **[57, 71]** / – | 113 / [20,56] / 88 | 22 / 9 / 10 | 47 / 23 / 29 | 52 / 26 / 47 |
| lab_a_scan | scan | 46 | 45 | 0 | 92 / 46 / 92 | 11 / 5 / 7 | 9 / 6 / 7 | 11 / 9 / 6 | 46 / 23 / 46 |
| lab_b_scan | scan | 24 | 24 | 0 | 49 / 24 / 36 | 108 / 20 / [90,94] | 33 / 12 / 20 | 47 / 22 / 31 | 24 / 12 / 15 |
| lab_c_scan | scan | 17 | 17 | 0 | 34 / 17 / 34 | 18 / 7 / 13 | 9 / 6 / 5 | 13 / 10 / 10 | 16 / 8 / 16 |
| lab_d_scan | scan | 15 | 21 | 2 | 34 / 18 / 27 | 83 / [19,21] / 71 | 32 / 15 / 31 | 28 / 15 / 21 | 13 / 8 / 11 |
| lab_f_scan | scan | 63 | 68 | 1 | 131 / **65** / 84 | 560 / [74,460] / [464,465] | 134 / [32,58] / 82 | 107 / [40,42] / 69 | 60 / 31 / 35 |
| lab_intel | plan | 26 | 27 | 1 | 51 / 27 / 51 | 12 / 5 / 8 | 6 / 4 / 2 | 13 / 10 / 8 | 26 / 13 / 24 |
| lab_ipa | plan | 10 | 12 | 0 | 21 / 10 / 19 | 25 / 7 / 20 | 12 / 7 / 9 | 13 / 9 / 11 | 10 / 5 / 8 |
| office_a | plan | 27 | 36 | 3 | 58 / 31 / 53 | 76 / [20,70] / 74 | 14 / 4 / 5 | 31 / 13 / 20 | 23 / 13 / 21 |
| office_b | plan | 30 | 37 | 1 | 64 / 32 / 61 | 62 / [15,36] / 40 | 10 / 4 / 2 | 24 / 10 / 13 | 24 / 12 / 22 |
| office_c | plan | 34 | 34 | 1 | 69 / 36 / 48 | 58 / [20,27] / 38 | 18 / 8 / 8 | 30 / 16 / 11 | 36 / 18 / 21 |
| office_d | plan | 25 | 29 | 3 | 53 / 29 / 45 | 26 / 6 / 16 | 12 / 6 / 2 | 30 / 16 / 20 | 24 / 12 / 16 |
| office_e | plan | 32 | 62 | 26 | 95 / **[39, 65]** / 71 | 5141 / [4,–] / [18,4803] | 26 / 6 / 3 | 97 / 32 / [52,56] | 10 / 5 / 8 |
| office_f | plan | 27 | 28 | 0 | 54 / 27 / 51 | 30 / 9 / 19 | 10 / 5 / 2 | 19 / 10 / 12 | 26 / 13 / 22 |
| office_g | plan | 36 | 38 | 0 | 72 / 36 / 72 | 10 / 3 / 5 | 3 / 2 / 2 | 6 / 3 / 2 | 36 / 18 / 36 |
| office_h | plan | 21 | 20 | 0 | 42 / 21 / 42 | 10 / 5 / 7 | 3 / 2 / 2 | 6 / 5 / 2 | 22 / 11 / 22 |
| office_i | plan | 27 | 30 | 0 | 54 / 27 / 53 | 24 / 9 / 22 | 7 / 3 / 2 | 14 / 7 / 8 | 30 / 15 / 28 |

### Round-3 certificates for the open id/room instances

These come from `code/idcert.py` and are checked by `supplement/certified-solver/check_cert.py`.

The certificate is built as follows:
- X = all reachable beliefs, with BFS access strings;
- certified incompatibilities: all pairs of reachable beliefs with disjoint colour sets (witness ε);
- the checker's own CNF P_k(X), with the n singletons pinned;
- CaDiCaL 1.5.3 with a DRAT proof for UNSAT;
- for SAT, the DFA is read off the model (with the initial state renumbered to 0) and checked by
  `check_ub`'s exact product search.

| map | n | t | reach | result | check_cert output | time |
|---|---|---|---|---|---|---|
| lab_f_scan | 63 | 3 | 131 | **U_det = 65 = n + 2** | `clique 63 OK`; `sat UNSAT (291008 vars, 13070819 clauses) DRAT VERIFIED -> lb 65`; `ub witness with 65 states OK (198 product pairs)`; `CERTIFIED 65 <= min(F) <= 65 (OPTIMUM)` (`r3/lab_f.check`) | UNSAT 10 s, SAT 7 s, check 38 s |
| office_e | 32 | 58 | 95 | **U_det ≥ 39** | `sat UNSAT (94392 vars, 3782553 clauses) DRAT VERIFIED -> lb 39` (`r3/oe38.check`) | UNSAT 151 s |
| office_e | | | | k = 42 (UNSAT attempt) and k = 45, 50 (SAT attempts): no answer after about 9.5 CPU-minutes each (48 min wall time on an oversubscribed machine); stopped | – | – |
| NLB | 56 | 14 | 118 | **[57, 71]** proved; the checker certifies only [56, 71] | lb 57 is `min_gt_of_triangle` (Lean) applied to NLB's connected triangle graph. ub 71: the explicit Theorem-1(3b) DFA, `check_ub` VALID (`r3/thm3b_check.txt`). My direct CNF (≈ 28M clauses at k = 60) failed twice: std::bad_alloc under a 5 GB limit, then the 11 GB run died silently while building the CNF, probably killed for memory on the shared machine. Uncertified: refuter 2's SAT shows k ≤ 60 UNSAT (no proof), and the round-1 solver alone reported ub 66 (no DFA kept). | – |

**Why the round-1 pipeline failed here.** The `gen_cert` SAT stage keeps the DRAT proof in memory.
The direct encoding above sidesteps LazyMin's lazy refinement: X is complete, so a single SAT call
decides the bound. That is cheap for reach ≈ 100–130 when k² · |doors| · reach stays below about
15M clauses, and it fails beyond that (NLB).

**What lab_f = 65 adds.** It is the first certified exact value on a *real laser scan* with a
triangle, and it equals n + 2. That matches the gap of 2 seen on every certified triangle instance
and on every small graph with a triangle.

## 5. Size and timing, stated honestly

Computed by `code/r3stats.py` (output in `csv/r3stats.txt`):
- **ipa, U.** 521/560 certified at 60 s.
  - Reach among certified instances: median 22, p90 52, max 134; only 4 exceed 100.
  - 494 certified in < 10 s: 94.8% of certified, 88.2% of all instances.
- **ipa, L.** 550/560 certified; 545 in < 10 s (97.3% of all).
- **HouseExpo.** Median n = 6, median reach 8, max 81.
  - U: 7,975/8,000 certified; L: 8,000/8,000.
  - Under 10 s: 99.6% of all instances.
  - Most HouseExpo houses are tiny. The count of 8,000 mostly reflects easy cases and should not be
    read as evidence of scale.
- **Contact robots.**
  - L is certified on all 20 maps at 1 m, up to 3,639 beliefs (NLB: 3,639 → 2,519).
  - These are deterministic exact tasks (DFA minimisation with don't-cares), where a clique of
    singletons usually certifies the bound.
  - Solver scale is therefore **not monotone in tracker size**: the same pipeline failed on a
    118-belief id/U instance (NLB).

## 6. Random-topology control (new in round 3)

Question: is the easiness a property of real buildings, or of the sensing models?

Setup:
- For each ipa map I generated 3 degree-preserving random rewirings of the room graph (`code/rewire.py`,
  double-edge swaps without loops). Rooms, areas and degrees are unchanged, so the place classes are
  identical.
- I ran the same pipeline at 60 s on `id`, `place` and `idP@0.5` (`csv/control.jsonl`, comparison by
  `code/control_cmp.py`, output `r3/control_cmp.txt`).

Aggregates. "Real" counts the 20 maps; "rewired" counts 60 graphs (3 per map). U and L columns
count certified instances.

| sensing | set | U cert | L cert | median reach | max reach | certified U in < 10 s |
|---|---|---|---|---|---|---|
| id | real | 17/20 | 18/20 | 52 | 95 | 8 |
| id | rewired | 51/60 | 54/60 | 47.5 | 107 | 33 |
| place | real | 19/20 | 20/20 | 10.5 | 134 | 19 |
| place | rewired | 56/60 | 60/60 | 15 | 141 | 55 |
| idP@0.5 | real | 20/20 | 20/20 | 24 | 60 | 20 |
| idP@0.5 | rewired | 60/60 | 60/60 | 22 | 49 | 60 |

The real rows here are the 60 s pipeline runs (`csv/ipa.jsonl`). lab_f id is counted as uncertified,
as it was before the round-3 closure.

Reading:
- **Certification rates and instance sizes are essentially the same on random topologies.** The
  "easy instances" observation is a property of the sensing models and sizes, not of real buildings.
  This confirms the refuters' point, and P1 of the draft is withdrawn accordingly.
- **One real-topology effect survives, for the place sensor:**
  - real buildings give smaller trackers (total reach 1,155 vs 1,583 over matched pairs);
  - and smaller U (U_rewired > U_real in 29 of 53 matched certified pairs, < in 8).
  - A plausible reading is that real corridors are hubs whose class observation is informative in a
    structured way. This is an observation, not a tested hypothesis.
- **Unique beams.** Rewiring often disconnects the graph: 18/20 real graphs are connected against
  8/20 on average for the rewirings. It also changes the triangle count. U changes exactly as
  Theorem 3 predicts.
- **Theorem 3 on the rewired graphs** (`code/control_thm3.py`, `r3/control_thm3.txt`). 54 certified
  rewired id instances (many disconnected, with 2-room components and isolated rooms):
  - all 30 triangle-free exact optima equal max(1, N);
  - all 21 exact optima with a triangle are ≥ N + 2;
  - all 3 intervals are consistent.
  - This is a fresh out-of-sample check of the disconnected case, which matters because the old
    Theorem 1′ proof had the gap.

## 7. Contact-sensing robots

Unchanged; the table is in `earlier-report.md` §7 and `csv/fig3_grid_contact.csv`.

| map, cell | reach | U | L |
|---|---|---|---|
| Freiburg101, 1 m | 1,728 | 33 | 990 |
| Freiburg101, 0.5 m | 5,255 | 1 | 1 |
| lab_f, 1 m | 2,371 | 52 | 2,018 |
| NLB, 1 m | 3,639 | [8, 2985] | 2,519 |

U = 1 on 6 of 19 certified maps at 1 m and on 14 of 18 at 0.5 m, which is the union degeneracy.
Results flip with cell size.

## 8. Literature (arXiv API; Semantic Scholar returned 429; Crossref and IEEE blocked)

- **Zhang–Shell, arXiv:2107.07111.** Re-read in round 3 (abstract): minimisers may be
  nondeterministic, and computing them is PSPACE-hard. This is why U_det is named as it is.
- **Other filter papers checked:** Zhang–Shell 2002.07153, 2209.04567, 2309.06664, 2204.00184;
  Zhang–Rahmani–Shell–O'Kane 2011.03471 (random filters only; source checked); Saberifar et al.
  1703.00812 (synthetic beam annulus, comparing naive and reduced beam filters).
- **Not read:** IEEE/WAFR versions, Rahmani–O'Kane ILP/bisimulation, O'Kane–Shell ICRA 2013.
- **Prior benchmark.** The repository's own round-1/2 robot-case track already certified union
  minimisation on 761 synthetic plans.
- **Novelty claim, narrowed.** Certified minimal estimators on *public annotated real building maps*
  were not found in the arXiv filter-minimisation literature I could read. I do not claim "first
  evidence of routine certified minimisation".
- **Theorems 1–3.** Novelty is low to moderate. They are elementary, and the Theorem 2 lower bound is
  the textbook conflict-graph colouring bound. Their value is that they are exact and explain the data.
- **Strong edge colouring.** NP-hardness is from Mahdian, *Discrete Applied Mathematics* (2002),
  cited from memory; the bibliographic details were not re-checked.

## 9. Hostile self-review (round 3)

1. **Is anything still overclaimed?**
   - The robotics message is modest. For unique beams the optimum is the obvious room register plus
     extra states for triangles. The saving over the tracker is about 1 bit, and the given n-vertex
     filter is already that small.
   - The contribution is exactness, certification, a one-feature explanation, and a Lean-checked
     core. It is **not** compression and **not** algorithmic scalability.
2. **Lean.**
   - The statements use my own definitions: `V`, `Valid` and `Est`, a complete DFA with one output.
   - `Valid` asks for output ∈ belief whenever the belief is nonempty, which is the solver's
     `check_ub` condition. The correspondence is by inspection, not formal.
   - `TriFree` also excludes loops, which is harmless because the Lean setting is loop-free (`hdist`).
   - The n+t+1 bound, reach = 1+P+n, Theorems 2 and 3 and Corollary 1 are paper proofs. They are
     backed by exhaustive small-graph enumeration and by independent refuter code.
3. **Certificates.**
   - lab_f = 65 and office_e ≥ 39 pass the trusted checker.
   - `idcert.py` imports the checker's CNF builder so that DRAT variable numbers agree. The checker
     rebuilds the CNF itself, so a bug in `idcert.py` could only make the check fail, not pass falsely.
   - NLB's interval [57, 71] uses a Lean theorem for the lower bound, not the checker.
4. **Data.**
   - Only 8 maps are real laser scans. There are no robot runs and no sensor noise.
   - HouseExpo is segmented by my heuristic, and its SUNCG provenance is restrictive.
   - Place-class thresholds are arbitrary.
5. **Control.** Degree-preserving rewiring often disconnects the graph, so it is a crude null model
   (§6). It tests whether the *numbers* depend on real topology, not whether real buildings are
   special in every respect.
6. **Open problems.**
   - The exact U_det with triangles: the conjecture "gap = 2 per …" has no formula; the observed gap
     ranges over 2..t.
   - NLB and office_e exact values.
   - Compass instances with large trackers.

## 10. Reproduction (new round-3 commands; older ones are in `earlier-report.md` §10)

```
cd supplement/real-building-maps/code
# Lean (Theorem 1 incl. Lemma 0 and the iff)
# (needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH, e.g. via elan)
(cd ../../../lean && lake env lean ../supplement/real-building-maps/lean/IdBeamsFull.lean)
# certified closure of lab_f and office_e bound
python3 idcert.py lab_f_scan 64 65 ../r3/lab_f
python3 -I ../../certified-solver/check_cert.py ../r3/lab_f/filter.json ../r3/lab_f/cert.json
python3 idcert.py office_e 38 - ../r3/oe38 3000
python3 -I ../../certified-solver/check_cert.py ../r3/oe38/filter.json ../r3/oe38/cert.json
# explicit n+t+1 estimator verified on all 20 maps
python3 -I thm3b_check.py
# statistics and control
python3 -I r3stats.py
python3 -I rewire.py && python3 batch.py ../specs/control.jsonl ../csv/control.jsonl 60 1 ul
python3 -I control_cmp.py
```
