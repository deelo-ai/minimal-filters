# Track robot-real: certified minimal estimators on real building maps

> **Superseded pre-refutation version.** The authoritative statement is `README.md`. This file is kept only
> because `README.md` §2 and §9 refer to its §1 (data derivation) and §7 (grid table). Files it names that
> were later replaced (for example `lean/IdBeams.lean`, replaced by `lean/IdBeamsFull.lean`) are not kept,
> nor are the map renders in `fig/` (images of third-party map data) or the data folder `data/`.

All files are under `supplement/real-building-maps`.
- **Repository.** Nothing in the repository was edited, and no dataset was copied into it.
- **Code.** All code in `code/` and `lean/` is new and my own.
- **Solver.** The certified solver and checker of round 1 (`supplement/certified-solver`: LazyMin, `gen_cert.certify`,
  the independent `check_cert.py`, drat-trim) are used unchanged. Every "min = k" below is the
  **number printed by the independent checker**, not the solver's claim.

## 0. Summary

**Data.** Two public map collections: real occupancy maps with human-made ground-truth room
segmentations, and a large sample of residential floor plans (§1). From them I derived combinatorial
filters for six standard sensing models (§2):
- unique beam detectors at doorways (Tovar et al.);
- anonymous doorway crossing with a compass;
- place-class (room/corridor/size) recognition on entry;
- semantic room-category recognition;
- partial beam instrumentation;
- contact-sensor "drive until bump" robots (O'Kane–LaValle);

plus unit-step bump robots. The start is always unknown (global localisation).

I computed certified bounds for two tasks:
- **U**: the Zhang–Shell union-semantics minimal estimator, "always report a room consistent with the
  history";
- **L**: the minimal *exact localisation-status reporter*, "report the room exactly when it is
  determined, else ?".

### Positive findings

**P1. Real buildings are easy instances.** These are certified minima, not heuristics. The numbers for
the 20 ipa buildings (10–63 rooms, 9–68 doorways, door-event sensing), 560 instances in all:
- belief trackers have at most 560 states, except one plan (5141 states for anonymous compass
  crossings in a pentagonal building);
- the checker certified the exact optimum U for 521 instances and L for 550 (60 s budget);
- 94.8% of certified U optima took under 10 s, with median 0.6 s.

On HouseExpo (1 000 random houses with ≥ 3 regions, 8 000 instances), U is certified for 7 975/8 000
and L for 8 000/8 000; 99.9% of the certified U optima took under 10 s, with median 0.3 s (§5).

**P2. The optimum is usually certified by a trivial lower bound.** In 419 of the 521 certified ipa U
optima, the lower bound is a family of reachable beliefs with **pairwise disjoint colour sets**: the
L1 bound, needing no SAT. A further 98 needed a DRAT-checked SAT refutation (§6).

**P3. Closed forms for identity beams (Theorems 1 and 2, §3).** With a unique undirected beam on every
doorway, for a connected building with n ≥ 3 rooms:
- **Theorem 1.** min U = n **iff the room-adjacency graph has no triangle**; otherwise
  n + 1 ≤ U ≤ n + t + 1. The upper bound, the lower bound and the triangle lower bound are
  **machine-checked in Lean 4** (`lean/IdBeams.lean`, standard axioms only), with the
  localisation lemma as a hypothesis.
- **Theorem 2.** The exact reporter has L = n + 1 + χ'_s(G), where χ'_s is the strong chromatic index.
  This is a paper proof.
- **Corollary.** With beams on only some doors, U = the number of localisable beam-delimited zones,
  unless three zones are pairwise beam-adjacent.

Verification:
- **Theorem 1′.** Exact on all 976 triangle-free real instances (10 ipa + 966 HouseExpo). All 41
  certified instances with triangles lie in [prediction + 1, prediction + t + 1]; 2 more are
  unsolved but consistent.
- **Corollary.** Exact on all 1 141 triangle-free partial-instrumentation instances.
- **Theorem 2.** Exact on all 1 019 certified real id instances.
- **Small graphs.** Exact over an exhaustive enumeration of all connected graphs with ≤ 6 rooms.

The **building features that force memory** are therefore explicit:
- for U, triangles of mutually adjacent rooms (connecting doors between offices that share a corridor,
  open-plan triples);
- for L, high-degree corridors, since χ'_s ≥ deg u + deg v − 1.

**P4. Contact-sensing robots: the solver scales to thousands of beliefs, but the compression is
largely an artefact of the task.** For the
O'Kane–LaValle robot (compass + bump sensor, "drive until contact") on 1 m grids of the 20 buildings,
belief trackers reach up to 3 639 states, yet certified union-minimal estimators have 1–52 states.
Examples: Freiburg 101, 1 728 → 33; Intel lab, 1 663 → 37; lab_f, 2 371 → 52.

The exact reporter is also certified on all 20 maps at 1 m. Examples: NLB 3 639 → 2 519; lab_f
2 371 → 2 018; office_h 1 768 → 1 299. So the solver handles trackers of several thousand states,
but the honest reading is N2.

### Negative findings and failures, plainly

**N1. The memory saving for door-event sensing is about one bit.**
- For the room task, the median of ⌈log2 reach⌉ − ⌈log2 U⌉ is 1 bit in every door-sensing model on ipa
  and on HouseExpo, except where nothing is gained: 0 bits for directional beams (`iddir`) and for
  category + compass (`ccompass`). For the coarser place task it is 1.5–4 bits.
- Median reach/U is about 2. This is exactly what Theorem 1 predicts (reach = 1 + P + n against
  U = n).
- Against a *bitset* belief (n bits, the usual implementation), the saving is about 26 → 5 bits on ipa.

Both are tiny in absolute terms. The practical value is certification, interpretability and closed
forms, not memory.

**N2. Union semantics degenerates for sensorless and contact robots, and the grid results depend
on the discretisation.**
- Among the crash instances with a certified U, U = 1 on 6 of 19 at 1 m and 14 of 18 at 0.5 m. Then a
  *constant* room is consistent with every history, and the estimator localises nothing.
- The meaningful exact reporter is much larger where the robot can localise: Freiburg 101 at 1 m has
  L = 990 against U = 33 and reach 1 728.
- L = 1 (the room is *never* determined by crash moves alone) on 8 of 20 maps at 1 m and 13 of 18 at
  0.5 m.
- The same map can flip between the two cases with the cell size: Freiburg 101 has L = 990 at 1 m and
  L = 1 at 0.5 m, while lab_ipa has L = 1 at 1 m and 204 at 0.5 m.
- So the grid results show **solver scale**, not robust facts about the buildings. "Small minimal
  filter" claims under union semantics must be read with the task in mind.

**N3. Exact localisation-status reporting compresses little.**
- With identity beams, Theorem 2 gives L = reach for star-shaped (corridor-centred) buildings.
- Measured on ipa, L/reach has median 0.95 for `id`, 0.92 for `idP@0.5`, 0.70 for `compass` and
  0.67 over all 550 certified L instances. The union estimator gives U/reach ≈ 0.5.

**N4. Unsolved at realistic sizes.**
- Anonymous compass crossings on the large ipa plans (NLB, lab_f, office_a/b/c/e) and the
  "identity beams, place task" combination leave gaps after 60 s, e.g. lab_f compass U ∈ [74, 460].
- Re-runs with a 300 s budget are reported in §6.
- Unit-step bump robots exceed **2·10^5 beliefs on every one of the 9 maps tried** (1 m cells). The
  belief tracker itself is impractical there, and certified minimisation is out of reach.
- Crash robots at 0.5 m exceed 2·10^5 beliefs on lab_f and office_e.

**N5. The data are maps, not robot runs.** No robot was driven and sensors are assumed noise-free. The
place-class sensor is a geometric proxy computed from ground truth, i.e. a perfect classifier.
HouseExpo layouts come from SUNCG designs and are segmented by my own heuristic (§1.2).

---

## 1. Data, licences, derivation

### 1.1 ipa_room_segmentation test maps (real buildings)

**Source.** `github.com/ipa320/ipa_coverage_planning`, branch `noetic_dev`, folder
`ipa_room_segmentation/common/files/test_maps/`. Downloaded as a codeload tarball into
`data/ipa/` (not committed).

**Licence.** `package.xml` says "LGPL for academic and non-commercial use; for commercial use, please
contact Fraunhofer IPA". Cite Bormann, Jordan, Li, Hampp, Hägele, *Room Segmentation: Survey,
Implementation, and Analysis*, ICRA 2016.

**Contents.** 20 maps at 0.05 m/pixel, each with a hand-made ground-truth segmentation
(`*_gt_segmentation.png`: the map with black lines drawn across doorways).
- 8 are laser scans (`*_scan`): Freiburg 52/79/101 and lab_a/b/c/d/f.
- 12 are floor-plan drawings: the Intel Research Lab layout, lab_ipa, NLB, office_a–i.

The file names and the scan-like noise support the scan/plan split; I did not read the paper's
description of each map. The resolution is confirmed by doorway widths of 0.75–1.2 m after
derivation.

**Derivation** (`code/regions.py: load_ipa`).
- **Rooms.** The connected components of the ground-truth free space of area ≥ 1 m².
- **Free pixels.** Every free map pixel joins the nearest room label (Euclidean). Free components
  containing no room are dropped as scan noise.
- **Doorways.** The connected components of the 4-contact between two room labels inside the free
  space, with width ≥ 0.4 m.
- **Door normals.** These give crossing headings.
- **Sanity checks.** Renders are in `fig/lab_intel.png`, `fig/office_e.png` and
  `fig/Freiburg79_scan.png`. Doorway widths have a median of about 0.9 m.

**Known artefacts.**
- office_e (pentagon) contains a centre split into two labels, giving many short contacts (26
  triangles).
- Two maps have isolated rooms whose doorway was narrower than 0.4 m in the scan (Freiburg79: 2;
  Intel: 1).

### 1.2 HouseExpo (large residential sample)

**Source.** `github.com/TeaganLi/HouseExpo` (MIT licence for the repository), 35 126 JSON plans
(Li et al., arXiv:1903.09845). The plans derive from SUNCG, whose own terms of use are restrictive;
SUNCG was withdrawn. The data were used locally for research only and not redistributed.

**Annotation problem.** The room annotation is a list of category bounding boxes. On the first 5 000
plans the box count disagrees with `room_num` in 64% of plans (it agrees in only 35.7%), so I did
**not** use boxes as rooms.

**Segmentation.** I used my own implementation of distance-transform segmentation (Bormann et al.'s
algorithm 2):
- choose the wall-distance threshold in [0.25, 1.5] m that maximises the number of cores;
- grow cores geodesically;
- merge regions under 1 m²;
- assign each region the category of the smallest box covering most of it ("Unlabelled" if boxes
  cover < 50%).

**Quality.** 15% of regions are "Unlabelled". The median number of regions per plan is 5, against a
median `room_num` of 7 (median ratio 0.8): the segmentation under-segments, merging rooms joined by
wide openings. Spot renders (`fig/he_b.png`) show plausible
segmentations with some merged rooms: e.g. 5 regions where `room_num` is 8. **This is an approximate,
automatic segmentation**, so HouseExpo results are statistics over *realistic residential topologies*,
not exact statements about the designed houses.

**Sample.** 3 000 random plans (seed 0, `code/he_graphs.py`), of which 2 539 have ≥ 3 regions. The
first 1 000 of these, in random order, were analysed (8 sensing×task combinations each, 8 000
instances). Region counts in the 3 000 range from 1 to 29, with median 5 overall and median 6 among
the analysed houses.

---

## 2. Sensing models and tasks

Robot model (Tovar et al. 2014; LaValle 2012; O'Kane–LaValle 2007): motion inside a room is
unobserved, observations occur at doorway crossings, and the start is unknown (V0 = all regions).

Observation on crossing door e from room u into room v (`code/sensing.py`):

| model | observation |
|---|---|
| `id` | e (unique undirected beam) |
| `iddir` | (e, v), a unique directional beam; trivially localising, used as a baseline |
| `compass` | heading of the crossing (N/E/S/W): anonymous doorway detection plus compass |
| `place` | class of v ∈ {corridor, S < 12 m², M < 30 m², L} (perfect geometric place classifier) |
| `pcompass` | heading + class |
| `cat`, `ccompass` | HouseExpo category of v (semantic room recognition), optionally with heading |
| `idP@q` | unique beams on a random fraction q of doors (3 seeds); silent crossings by ε-closure |
| `crash` | grid robot, actions N/E/S/W "drive until contact"; observation = action (O'Kane–LaValle) |
| `step` | grid robot, unit steps; observation = (action, bumped?) |

**Tasks.**
- `room` (identity colours) and `place` (class/category colours), both under union semantics: U.
- **L**: the deterministic exact reporter, "room if the belief is a single room, else ?", minimised
  with don't-cares outside L(F). This is the O'Kane–Shell problem on the belief tracker.

  For the `place` task, L is *also* defined by singleton beliefs: it outputs the class only when the
  room itself is known. That is stricter than "class determined", and it is my definition. For grid
  robots, "single room" means that all cells of the belief lie in one room.
- `reach`: the number of nonempty reachable beliefs, i.e. the naive belief tracker.

---

## 3. Theorems for identity beams (full proofs in `theorem_idbeams.md`)

**Theorem 1.** Let the room graph G be connected, n ≥ 3, with identity beams and the room task:
1. min U ≥ n;
2. if G is triangle-free, min U = n;
3. if G has a triangle, n + 1 ≤ min U ≤ n + t + 1 (t = number of adjacent pairs lying in a triangle).

The belief tracker has exactly 1 + P + n states (P = number of adjacent pairs).

- **Theorem 1′.** For arbitrary G the formula is max(1, N3 + N2): rooms in components with ≥ 3
  rooms, plus the 2-room components.
- **Corollary 1.** Partial instrumentation reduces to Theorem 1′ on the zone multigraph.
- **Theorem 2.** The exact reporter has L = N3 + χ'_s(G3) + 1.

Status:

| claim | proof | Lean | exhaustive n ≤ 6 | real maps |
|---|---|---|---|---|
| Thm 1(1) | paper | `IdBeams.lower` (given reachability of singletons) | 141 graphs, 0 violations | all solved id rows |
| Thm 1(2) | paper | `IdBeams.upper` | 29/29 triangle-free give n | 10/10 ipa + 966/966 HouseExpo triangle-free rows exact |
| Thm 1(3a) n+1 | paper | `IdBeams.lower_tri` | observed gap always ≥ 2 | all 41 solved triangle rows: gap 2–4 |
| Thm 1(3b) n+t+1 | paper | no | min ≤ n + t on all 112 triangle graphs | consistent |
| Cor. 1 (zones, loops) | paper (loops: sketch) | no | — | 144 ipa + 997 HouseExpo triangle-free instances: exact; 105 with loop doors |
| Thm 2 | paper | no | 141 graphs, 0 mismatches | 1 019 solved rows (19 ipa + 1 000 HouseExpo), 0 mismatches |

The real-map counts are final; commands are in §10.

**Open.** The exact value of U for graphs with triangles. On all graphs with ≤ 6 rooms the gap min − n
is ≥ 2 and ≤ t. Neither the number of triangles nor Σ_c (χ(G[N(c)]) − 1) equals it.

**Why this matters for robotics.**
- **The optimum is known before computing anything.** For identity beams, the certified-minimal
  "plausible room" estimator of a triangle-free building is the n-state "current room" register with a
  three-line update rule (T1–T3 in the proof).
- **Design rule.** Every triangle of mutually adjacent rooms costs at least one extra state; with
  partial instrumentation, each additional *zone* costs exactly one state.
- **For exact status reporting** the cost is the strong chromatic index. A corridor with D doors
  forces ≥ D "?"-states, so corridor-centred buildings admit **no** compression of the exact reporter
  (L = reach on Freiburg101, lab_a, office_g, office_h).
- **Limits.** The theorems are elementary. Their value is that they are exact, cover every map, and
  pin down the features that force size. The Lean part covers the core combinatorics; the reduction
  from maps to graphs is computational.

---

## 4. The 20 ipa buildings (room task; 60 s per certificate)

Entries are reach / U / L. A bracket is a certified interval; "crash" means the solver process ran out
of memory (§6). Data: `csv/fig1_ipa_overview.csv`.

The 60 s budget applies except for the five instances re-run at 300 s (§6), whose longer results
replace the 60 s ones, e.g. lab_f `id`.

| map | kind | n | doors | tri | id: reach / U / L | compass: reach / U / L | place: reach / U / L | pcompass: reach / U / L | idP@0.5: reach / U / L |
|---|---|---|---|---|---|---|---|---|---|
| Freiburg101_scan | scan | 10 | 9 | 0 | 20 / 10 / 20 | 6 / 3 / 5 | 5 / 4 / 2 | 8 / 7 / 5 | 10 / 5 / 10 |
| Freiburg52_scan | scan | 10 | 11 | 2 | 22 / 13 / 21 | 13 / 5 / 10 | 9 / 4 / 5 | 12 / 8 / 10 | 12 / 6 / 12 |
| Freiburg79_scan | scan | 18 | 15 | 0 | 32 / 16 / 32 | 12 / 6 / 5 | 11 / 7 / 7 | 15 / 10 / 8 | 18 / 9 / 14 |
| NLB | plan | 56 | 67 | 6 | crash | 113 / [20,56] / 88 | 22 / 9 / 10 | 47 / 23 / 29 | 52 / 26 / 47 |
| lab_a_scan | scan | 46 | 45 | 0 | 92 / 46 / 92 | 11 / 5 / 7 | 9 / 6 / 7 | 11 / 9 / 6 | 46 / 23 / 46 |
| lab_b_scan | scan | 24 | 24 | 0 | 49 / 24 / 36 | 108 / 20 / [90,94] | 33 / 12 / 20 | 47 / 22 / 31 | 24 / 12 / 15 |
| lab_c_scan | scan | 17 | 17 | 0 | 34 / 17 / 34 | 18 / 7 / 13 | 9 / 6 / 5 | 13 / 10 / 10 | 16 / 8 / 16 |
| lab_d_scan | scan | 15 | 21 | 2 | 34 / 18 / 27 | 83 / [19,21] / 71 | 32 / 15 / 31 | 28 / 15 / 21 | 13 / 8 / 11 |
| lab_f_scan | scan | 63 | 68 | 1 | 131 / [65,66] / 84 (300 s) | 560 / [74,460] / [464,465] | 134 / [32,58] / 82 | 107 / [40,42] / 69 | 60 / 31 / 35 |
| lab_intel | plan | 26 | 27 | 1 | 51 / 27 / 51 | 12 / 5 / 8 | 6 / 4 / 2 | 13 / 10 / 8 | 26 / 13 / 24 |
| lab_ipa | plan | 10 | 12 | 0 | 21 / 10 / 19 | 25 / 7 / 20 | 12 / 7 / 9 | 13 / 9 / 11 | 10 / 5 / 8 |
| office_a | plan | 27 | 36 | 3 | 58 / 31 / 53 | 76 / [20,70] / 74 | 14 / 4 / 5 | 31 / 13 / 20 | 23 / 13 / 21 |
| office_b | plan | 30 | 37 | 1 | 64 / 32 / 61 | 62 / [15,36] / 40 | 10 / 4 / 2 | 24 / 10 / 13 | 24 / 12 / 22 |
| office_c | plan | 34 | 34 | 1 | 69 / 36 / 48 | 58 / [20,27] / 38 | 18 / 8 / 8 | 30 / 16 / 11 | 36 / 18 / 21 |
| office_d | plan | 25 | 29 | 3 | 53 / 29 / 45 | 26 / 6 / 16 | 12 / 6 / 2 | 30 / 16 / 20 | 24 / 12 / 16 |
| office_e | plan | 32 | 62 | 26 | 95 / [33,65] / 71 | 5141 / [4,-] / [18,4803] | 26 / 6 / 3 | 97 / 32 / [52,56] | 10 / 5 / 8 |
| office_f | plan | 27 | 28 | 0 | 54 / 27 / 51 | 30 / 9 / 19 | 10 / 5 / 2 | 19 / 10 / 12 | 26 / 13 / 22 |
| office_g | plan | 36 | 38 | 0 | 72 / 36 / 72 | 10 / 3 / 5 | 3 / 2 / 2 | 6 / 3 / 2 | 36 / 18 / 36 |
| office_h | plan | 21 | 20 | 0 | 42 / 21 / 42 | 10 / 5 / 7 | 3 / 2 / 2 | 6 / 5 / 2 | 22 / 11 / 22 |
| office_i | plan | 27 | 30 | 0 | 54 / 27 / 53 | 24 / 9 / 22 | 7 / 3 / 2 | 14 / 7 / 8 | 30 / 15 / 28 |

**Aggregates.** Medians over maps, room task. `bits_*` = ⌈log2 ·⌉; bitset = n bits.

| sensing | inst (U solved) | med n = bitset bits | med ceil(log2 reach) | med ceil(log2 U) | med ceil(log2 L) | med table entries tracker (reach*|Y|) | med table entries U (U*|Y|) |
|---|---|---|---|---|---|---|---|
| id | 17 | 25.0 | 6.0 | 5.0 | 6.0 | 1377 | 729 |
| compass | 13 | 24.0 | 4.0 | 3.0 | 3.5 | 52 | 24 |
| place | 19 | 26.0 | 4.0 | 3.0 | 3.0 | 40 | 24 |
| pcompass | 19 | 26.0 | 4.0 | 4.0 | 4.0 | 182 | 110 |
| idP@0.5 | 60 | 26.5 | 5.0 | 4.0 | 5.0 | 362.0 | 181.0 |
| iddir | 20 | 26.5 | 5.0 | 5.0 | 5.0 | 1538.0 | 1481.0 |
| idP@0.25 | 60 | 26.5 | 4.0 | 3.0 | 4.0 | 87.0 | 43.5 |
| idP@0.75 | 53 | 25.0 | 6.0 | 5.0 | 5.0 | 780 | 396 |

Reading:
- `iddir` (directional unique beams) gives U ≈ n and reach ≈ n + 1: nothing to compress.
- `id` gives reach ≈ 2n against U = n (Theorem 1).
- Anonymous models (`compass`, `place`) give small trackers (median 10–26) and U = 3–10, but leave
  many rooms never localised.
- Partial beams give U ≈ number of zones (Corollary 1).

Full aggregate tables per sensing and task are in `csv/tables.md`.

---

## 5. HouseExpo statistics

### HouseExpo, task room, by #regions

| group | sensing | inst | U solved | L solved | med n | med reach | med U (all lb) | med U solved | med reach/U | med bits saved (tracker->U) | max reach | p95 time U [s] |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 03-05 | id | 484 | 484 | 484 | 4.0 | 8.0 | 4.0 | 4.0 | 2.0 | 1.0 | 11.0 | 0.54 |
| 03-05 | compass | 484 | 484 | 484 | 4.0 | 6.0 | 3.0 | 3.0 | 1.75 | 1.0 | 12.0 | 0.49 |
| 03-05 | cat | 484 | 484 | 484 | 4.0 | 5.0 | 4.0 | 4.0 | 1.33 | 0.0 | 9.0 | 0.5 |
| 03-05 | ccompass | 484 | 484 | 484 | 4.0 | 5.0 | 4.0 | 4.0 | 1.25 | 0.0 | 8.0 | 0.5 |
| 03-05 | idP@0.5 | 484 | 484 | 484 | 4.0 | 6.0 | 3.0 | 3.0 | 2.0 | 1.0 | 6.0 | 0.52 |
| 06-09 | id | 413 | 413 | 413 | 7.0 | 14.0 | 7.0 | 7.0 | 2.0 | 1 | 20.0 | 0.62 |
| 06-09 | compass | 413 | 413 | 413 | 7.0 | 12.0 | 6.0 | 6.0 | 2.0 | 1 | 36.0 | 0.77 |
| 06-09 | cat | 413 | 413 | 413 | 7.0 | 8.0 | 6.0 | 6.0 | 1.33 | 0 | 16.0 | 0.49 |
| 06-09 | ccompass | 413 | 413 | 413 | 7.0 | 8.0 | 7.0 | 7.0 | 1.25 | 0 | 19.0 | 0.5 |
| 06-09 | idP@0.5 | 413 | 413 | 413 | 7.0 | 8.0 | 4.0 | 4.0 | 2.0 | 1 | 10.0 | 0.5 |
| 10+ | id | 103 | 103 | 103 | 11.0 | 22.0 | 11.0 | 11.0 | 2.0 | 1 | 56.0 | 1.93 |
| 10+ | compass | 103 | 94 | 103 | 11.0 | 26.0 | 10.0 | 9.0 | 2.57 | 1.0 | 81.0 | 42.96 |
| 10+ | cat | 103 | 103 | 103 | 11.0 | 14.0 | 10.0 | 10.0 | 1.5 | 1 | 60.0 | 0.56 |
| 10+ | ccompass | 103 | 102 | 103 | 11.0 | 15.0 | 11.0 | 10.5 | 1.4 | 0.0 | 54.0 | 0.61 |
| 10+ | idP@0.5 | 103 | 103 | 103 | 11.0 | 12.0 | 6.0 | 6.0 | 2.0 | 1 | 30.0 | 0.59 |

### HouseExpo, task place, by #regions

| group | sensing | inst | U solved | L solved | med n | med reach | med U (all lb) | med U solved | med reach/U | med bits saved (tracker->U) | max reach | p95 time U [s] |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 03-05 | id | 484 | 484 | 484 | 4.0 | 8.0 | 4.0 | 4.0 | 2.0 | 1.0 | 11.0 | 1.02 |
| 03-05 | compass | 484 | 484 | 484 | 4.0 | 6.0 | 3.0 | 3.0 | 1.8 | 1.0 | 12.0 | 0.6 |
| 03-05 | idP@0.5 | 484 | 484 | 484 | 4.0 | 6.0 | 2.0 | 2.0 | 2.0 | 1.0 | 6.0 | 0.57 |
| 06-09 | id | 413 | 413 | 413 | 7.0 | 14.0 | 6.0 | 6.0 | 2.14 | 1 | 20.0 | 1.29 |
| 06-09 | compass | 413 | 413 | 413 | 7.0 | 12.0 | 5.0 | 5.0 | 2.29 | 1 | 36.0 | 1.09 |
| 06-09 | idP@0.5 | 413 | 413 | 413 | 7.0 | 8.0 | 3.0 | 3.0 | 2.5 | 1 | 10.0 | 0.81 |
| 10+ | id | 103 | 101 | 103 | 11.0 | 22.0 | 9.0 | 9.0 | 2.75 | 1 | 56.0 | 2.49 |
| 10+ | compass | 103 | 90 | 103 | 11.0 | 26.0 | 9.0 | 8.0 | 2.88 | 2.0 | 81.0 | 44.24 |
| 10+ | idP@0.5 | 103 | 103 | 103 | 11.0 | 12.0 | 4.0 | 4.0 | 3.33 | 2 | 30.0 | 1.24 |


Reading:
- Residential layouts are tiny: median 6 regions among the analysed houses, median tracker 5–14
  states.
- Everything is certified except 25 of 8 000 U instances (22 anonymous `compass`, 2 `id`/place,
  1 `ccompass`, all with ≥ 10 regions). All L instances are certified. U ≈ n − 1 to n.
- Semantic categories (`cat`) give U close to the number of regions with the smallest tracker; the
  saving is 0–1 bit.
- There is no exponential behaviour anywhere.

---

## 6. Where the certified solver stops, and what certifies the optimum

**Certificate types** (`code/certstats.py` on the kept ipa certificates; `csv/ipa_certstats.csv`).
- **U (521 certified).**
  - 419: a clique of beliefs with pairwise disjoint colour sets (ε witnesses), i.e. the L1 bound.
  - 2: clique with longer witnesses.
  - 98: SAT (DRAT).
  - 2: trivial (U = 1).
- **L (550 certified).** 543 clique, 3 SAT, 4 trivial.

**Unsolved after 60 s** (ipa; 43 of the 560 instances have U or L unsolved or crashed; listed in
`specs/ipa_long.jsonl`):
- anonymous `compass` on NLB, lab_b (L only), lab_d, lab_f, office_a/b/c/e;
- `id` + `place` task on 7 maps;
- `idP@0.75` on NLB and lab_f;
- two `id`/room crashes: the SAT/DRAT stage of `certify` exceeded 3 GB on NLB and lab_f (56 and 63
  rooms, with triangles). NLB crashes again at 4 GB. The solver alone, without certificates, reports
  [59, 66] for NLB in 60 s, consistent with Theorem 1's [57, 56 + 14 + 1].

**300 s re-runs** (room task, 4 GB). Only 5 of the 16 planned re-runs finished within the session's
time budget; the other 11 were stopped.

| map | sensing | reach | U (300 s) | L (300 s) |
|---|---|---|---|---|
| NLB | compass | 113 | [19,56] | 88 |
| NLB | id | - | MemoryError at 4 GB (certificate stage) | not reached |
| lab_b_scan | compass | 108 | 20 | [90,94] |
| lab_f_scan | id | 131 | [65,66] | 84 |
| lab_d_scan | compass | 83 | [19,21] | 71 |

Notes:
- The 300 s lower bound for NLB compass (19) is weaker than the 60 s one (20); the solver is
  randomised. The best certified interval is [20, 56].
- Longer budgets closed only lab_f `id`: U went from a crash to [65, 66], and L = 84, exactly the
  Theorem 2 value.

**Grid robots.**
- `step`: >2·10^5 beliefs on all 9 maps tried (Freiburg 52/79/101, NLB, lab_a/b/c/d/f). The other 11 were not run, to save time.
- `crash` 0.5 m: >2·10^5 beliefs on lab_f and office_e.
- `crash` 1 m, union: NLB is unsolved, [8, 2985] at 120 s.
- L for crash robots: certified on all 20 maps at 1 m (up to 3 639 beliefs), and on 18 of 20 at 0.5 m
  (the two failures are the >2·10^5-belief maps).

---

## 7. Contact-sensing ("crash") robots on real maps

`csv/fig3_grid_contact.csv`. The robot has a compass and a contact sensor; each action drives until
contact. Cells are 1 m or 0.5 m and the start is unknown.

| map | cell [m] | cells | rooms | reach | U | L |
|---|---|---|---|---|---|---|
| Freiburg52_scan | 1.0 | 359 | 10 | 27 | 1 | 1 |
| Freiburg79_scan | 1.0 | 316 | 18 | 84 | 14 | 57 |
| Freiburg101_scan | 1.0 | 689 | 10 | 1728 | 33 | 990 |
| lab_a_scan | 1.0 | 943 | 46 | 68 | 6 | 34 |
| lab_b_scan | 1.0 | 394 | 24 | 230 | 10 | 156 |
| lab_c_scan | 1.0 | 376 | 17 | 50 | 6 | 23 |
| lab_d_scan | 1.0 | 555 | 15 | 164 | 22 | 103 |
| lab_f_scan | 1.0 | 1020 | 63 | 2371 | 52 | 2018 |
| lab_intel | 1.0 | 797 | 26 | 1663 | 37 | 1274 |
| lab_ipa | 1.0 | 290 | 10 | 336 | 1 | 1 |
| office_a | 1.0 | 1565 | 27 | 41 | 1 | 1 |
| office_b | 1.0 | 1170 | 30 | 106 | 2 | 1 |
| office_c | 1.0 | 1220 | 34 | 97 | 1 | 1 |
| office_d | 1.0 | 940 | 25 | 59 | 12 | 29 |
| office_e | 1.0 | 831 | 32 | 427 | 7 | 137 |
| office_f | 1.0 | 962 | 27 | 123 | 2 | 1 |
| office_g | 1.0 | 2760 | 36 | 579 | 1 | 1 |
| NLB | 1.0 | 1305 | 56 | 3639 | [8,2985] | 2519 |
| office_i | 1.0 | 2937 | 27 | 133 | 1 | 1 |
| office_h | 1.0 | 1558 | 21 | 1768 | 30 | 1299 |
| Freiburg52_scan | 0.5 | 1333 | 10 | 31 | 1 | 1 |
| Freiburg79_scan | 0.5 | 1311 | 18 | 178 | 16 | 42 |
| Freiburg101_scan | 0.5 | 2773 | 10 | 5255 | 1 | 1 |
| lab_a_scan | 0.5 | 3628 | 46 | 829 | 3 | 291 |
| NLB | 0.5 | 4922 | 56 | 3596 | 1 | 1 |
| lab_b_scan | 0.5 | 1654 | 24 | 405 | 1 | 1 |
| lab_c_scan | 0.5 | 1435 | 17 | 90 | 16 | 51 |
| lab_d_scan | 0.5 | 2185 | 15 | 553 | 32 | 466 |
| lab_f_scan | 0.5 | 3907 | 63 | >200000 |  | - |
| lab_ipa | 0.5 | 1206 | 10 | 4613 | 1 | 204 |
| office_a | 0.5 | 6070 | 27 | 1377 | 1 | 1 |
| lab_intel | 0.5 | 3078 | 26 | 26754 | 1 | 1 |
| office_b | 0.5 | 4425 | 30 | 133 | 1 | 1 |
| office_c | 0.5 | 5025 | 34 | 87 | 1 | 1 |
| office_d | 0.5 | 3470 | 25 | 372 | 1 | 1 |
| office_f | 0.5 | 3660 | 27 | 53 | 1 | 1 |
| office_e | 0.5 | 3223 | 32 | >200000 |  | - |
| office_g | 0.5 | 11447 | 36 | 404 | 1 | 1 |
| office_h | 0.5 | 6224 | 21 | 1881 | 1 | 1 |
| office_i | 0.5 | 10866 | 27 | 159 | 1 | 1 |

Reading:
- **Trackers.** Belief trackers are large: hundreds to thousands of states, because crash moves map
  sets of cells to sets of wall cells.
- **U is tiny**, often 1: a room containing a cell reachable by every crash sequence is always a valid
  answer. This is the union-semantics degeneracy (N2).
- **L.** Where the robot can localise at all (L > 1), the exact status reporter is 0.24–0.85× the
  tracker. The one outlier is lab_ipa at 0.5 m, 204/4613 = 0.04×. Typically this is a real
  compression, but not orders of magnitude.
- **Resolution.** Results change qualitatively between 1 m and 0.5 m cells (N2). They illustrate
  solver scale, not properties of the buildings.

---

## 8. Literature check (arXiv API; Semantic Scholar returned 429 every time)

- **Union semantics and minimisation.**
  - Zhang–Shell, arXiv:2107.07111 (union semantics), 2002.07153 (cover filters), 2209.04567
    (efficient class), 2309.06664 (FPT), 2204.00184.
  - Zhang–Rahmani–Shell–O'Kane, arXiv:2011.03471: their experiments use *randomly generated*
    layered filters (source checked: §"Experimental results", random trees with parameters d, w, m,
    n, p).
  - Saberifar–Mohades–Razzazi–O'Kane, arXiv:1703.00812: beam annulus of Tovar et al.
- **Real maps.** In none of these did I find minimal filters computed on real building maps, under any
  semantics. "First certified minimal (union or exact) estimators on real building maps" is my
  claim, **not found contradicted under these access limits**. Not checked:
  - IEEE/Springer versions (blocked);
  - Rahmani–O'Kane's bisimulation/ILP papers (`rahmani2020integer`; cited in 2011.03471, not read);
  - the WAFR/IROS literature beyond arXiv.
- **Sensing models.**
  - Tovar, Cohen, Bobadilla, Czarnowski, LaValle (TOSN 2014): beams.
  - O'Kane–LaValle, T-RO 2007, *Localization with limited sensing*: compass + contact.
  - Erdmann–Mason: sensorless manipulation.
  - Mozos et al.: place classification.

  All cited from memory, not re-read.
- **Maps.** Bormann et al., ICRA 2016 (ipa dataset; not re-read; licence from `package.xml`). HouseExpo
  arXiv:1903.09845.
- **Strong edge colouring NP-hardness** (Mahdian 2000): from memory.
- **Theorem 1/2 novelty.** Not found. Both are elementary graph-theoretic characterisations, and an
  expert could derive them quickly. Their novelty is low-to-moderate; their usefulness is that they
  are exact and explain the real-map data.

---

## 9. Hostile self-review

1. **Is "real maps" overstated?**
   - Only the 8 `*_scan` ipa maps are laser scans. The other 12 are drawings of real or plausible
     buildings, and HouseExpo is user-designed (SUNCG).
   - All room segmentations come from humans (ipa) or my heuristic (HouseExpo).
   - No robot trajectories, no sensor noise, no false or missed detections.

   A noisy detector would break the combinatorial-filter model entirely (a missed beam is a silent
   crossing). This is a general limit of the framework, not addressed here.
2. **The positive message is modest.**
   - Door-event sensing saves about one bit over the belief tracker (N1), and Theorem 1 *explains*
     why: reach = 1 + P + n against U = n.
   - The compelling-looking crash-robot compressions are largely the union degeneracy (N2).
   - The robust positive claims are:
     - certification is fast and routine at realistic sizes, with a trivial certificate in 80% of
       cases;
     - for beam sensing the optimum has a closed form with a one-feature explanation.
3. **Theorem 1 is easy.** Yes. Theorem 2 is a clean but routine reduction to strong edge colouring. I
   claim exactness and machine-checking of the core of Theorem 1 only: the Lean file takes Lemma 0 as
   a hypothesis, and Theorems 1′/2/Corollary are paper-only, checked exhaustively for n ≤ 6 and on all
   real rows.
4. **Possible bugs in the pipeline.**
   - The minimum values come from the independent checker, which is trusted (round 1, three
     refuters).
   - The derived graphs could be wrong (segmentation artefacts, e.g. office_e's split centre). That
     changes what building the numbers describe, not their correctness for the derived filter.
   - The ε-closure model for partial beams is exact by construction, and Corollary 1's predictions
     match it.
5. **Selection effects.**
   - ipa: all 20 maps were used.
   - HouseExpo: the first 1 000 houses, in random order, of a random 3 000-plan sample. The
     certificates were checked by the independent checker during the run and then deleted to save
     disk; only the checker verdicts are kept in `csv/he.jsonl`. The ipa certificates are kept in
     `runs/ipa/`, and three were re-checked by hand: lab_intel 27, lab_a 46 and Freiburg52 13, all
     `OPTIMUM`.
   - Triangle frequency (only 34 of 1 000 houses have a triangle) is biased downward: the HouseExpo
     segmentation merges rooms joined by wide openings, and that is exactly where open-plan triangles
     would appear.
   - The 60 s medians include solved instances only. The unsolved ipa instances are listed and their
     lower bounds reported in the per-map table.
6. **Place-class thresholds** (12/30 m², corridor = elongation ≥ 3 with degree ≥ 3, or degree ≥ 6) are
   arbitrary. Results for `place` depend on them.

---

## 10. Reproduction

Everything runs from `code/` (Python 3 + numpy + scipy + PIL + python-sat; supplement/certified-solver on the path as in
`analyse_real.py`):

```
# data (not committed)
curl -L -o data/houseexpo/he.tar.gz https://codeload.github.com/TeaganLi/HouseExpo/tar.gz/master   # + untar, untar json.tar.gz
curl -L -o data/ipa/ipa.tar.gz https://codeload.github.com/ipa320/ipa_coverage_planning/tar.gz/noetic_dev
python3 he_graphs.py 3000 0 ../data/he_graphs                       # HouseExpo region graphs
# experiments
python3 batch.py ../specs/ipa.jsonl ../csv/ipa.jsonl 60 4 ul          # 560 ipa instances
python3 -I batch_inproc.py ../specs/he1000.jsonl ../csv/he.jsonl 30 2 ul
ULIM=4000000 python3 batch.py ../specs/ipa_long2.jsonl ../csv/ipa_long.jsonl 300 2 ul
./grid_batch.sh ; ./grid_batch05.sh ; ./grid_batch_l.sh               # contact robots
# theorems
python3 -I idbeam_small.py 6   > ../csv/idbeam_small6.jsonl           # Thm 1, exhaustive
python3 -I idbeam_small_L.py 6 > ../csv/idbeam_small_L6.jsonl         # Thm 2, exhaustive
python3 -I idbeam_formula.py ../csv/idbeam_small6.jsonl
python3 -I quotient_check.py ../csv/ipa.jsonl ; python3 -I quotient_check.py ../csv/he.jsonl   # Cor. 1
python3 -I strong_check.py ../csv/ipa.jsonl ../csv/he.jsonl           # Thm 2 on real maps
cd lean && lake env lean ../supplement/real-building-maps/lean/IdBeams.lean
# tables / figures
python3 -I summarize.py ../csv/ipa_rows.csv ../csv/ipa.jsonl ; python3 -I summarize.py ../csv/he_rows.csv ../csv/he.jsonl
python3 -I certstats.py ../runs/ipa ../csv/ipa.jsonl ../csv/ipa_certstats.csv
python3 -I figs.py ; python3 -I tables.py ; python3 -I maptable.py
```

**Figure-ready CSVs** (`csv/`):
- `fig1_ipa_overview.csv`: every ipa instance, with reach, U, L, bits and times;
- `fig2_houseexpo.csv`;
- `fig3_grid_contact.csv`;
- `fig4_theorem1_realmaps.csv`: id rows with graph invariants and the Theorem 1′ prediction;
- `fig5_idbeam_smallgraphs.csv`;
- `tables.md`.
