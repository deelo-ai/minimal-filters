# Corridors with offices, and certified minima on synthetic floor plans

> **Supports:** robotics paper Thm 6.4 and the synthetic study of §8.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem A = Thm 6.4.
>
> **Quick check** (from the repository root): `(cd supplement/synthetic-floor-plans/r2 && python3 -B thmA_full.py 4 300)`

*Original title of the working report:* Track robot-case (round 2): certified minimal estimators on robot floor plans

All code, data and logs are in `supplement/synthetic-floor-plans`.
This file supersedes the round-1 report of this track, `FINAL_round1.md` (not kept in this folder; superseded, see docs/PROCESS.md).

- **New code.** The world builders, analysis and batch runner are new code for this track.
  `r2/` and `lean/` are new in round 2.
- **Certified solver.** Round-1 `supplement/certified-solver` (LazyMin, plus its independent certificate checker
  and drat-trim), used unchanged.
- **Cross-check solvers.** The repository's `supplement/lib/minimize.py` (`sat_min_det`), and my own direct SAT
  encoding `r2/nopair_exact.py`.
- **Repository.**

## What changed in round 2

Three referees attacked the round-1 claims. They agreed on the following.

**Withdrawn.**
- **"One-way doors shrink estimators; I found no realistic map where they make estimators
  larger."** It is false. The referees found:
  - a single one-way door taking the certified minimum from 2 to 7 in a strongly connected
    10-room building (re-checked here);
  - a strongly connected single-door sweep in which min goes up 19 times and down 2 times.

  My E6 "trend" came mostly from random one-way doors creating sinks and DAGs. The contrast I drew
  with robot Theorem R is dropped. See §7.
- **"Compass makes every instance easy."** False: 12 of 218 compass instances are unsolved.
- **"2–3 detector types contain all unsolved cases."** False: 6 types has 2 unsolved instances.
- **"First quantitative answer."** Overstated. Saberifar et al. (arXiv:1703.00812) already compare
  naive and reduced filters on beam worlds. See §11.

**Corrected.**
- The calibration wording (§3).
- L2 is now a definitional remark, not a finding.
- "Near L1" is now a reported distribution.
- E7 room-coloured rows are reclassified as coarse.
- The safety section is reframed as a choice of *task encoding*, not of semantics, with range
  4.5–42.5.
- The smallest unsolved instance has 41 beliefs, not 46.
- Medians of lower bounds that include unsolved instances are now reported.

**Strengthened.**
- Proposition A becomes **Theorem A**: a complete classification min(F) ∈ {1, 2, 3} for
  anonymous undirected detectors in *generalised* corridor-with-offices worlds. The new exact
  value 3 in the no-pair case is proved with a new 3-state estimator.
- Parts 1–2 are machine-checked in Lean 4 + Mathlib.
- Part 3 and the full classification are verified against exact minima on 36 866 worlds
  (§2, `propA.md`).

---

## 0. Summary of findings

I built about 760 robot instances from drawn floor plans. For each one I computed:
- the naive belief tracker;
- its Moore minimisation;
- the exact-output minimum with don't-cares;
- for safety tasks, the minimal conservative alarm;
- the certified Zhang–Shell (union-semantics) minimal estimator.

The instances are hand-drawn offices, a warehouse, a hospital wing, random BSP buildings with
8–20 rooms, segmented loop versus straight corridors, symmetric buildings, and grid robots with
bump and crash moves. Throughout, n is the number of regions.

1. **Belief spaces on these maps are small.** Under global localisation with doorway or beam
   detectors, the subset construction reaches 1–281 beliefs on 5–28 regions (691 beam-world
   rows). The median reach/n is 2.0. The largest is a 16-room BSP building with 3 anonymous
   types (251 beliefs). The exponential behaviour of the worst-case theorems does not appear.
   The exception is grid robots with step/bump actions: 1 444 to 83 682 beliefs.
2. **Exact minimisation saves states, but few bits, and the medians are biased.**
   - **Solved instances.** The median saving is 1.3 bits (577 solved union instances; max
     8 bits, on coarse tasks where min is 1).
   - **Room task, solved instances.** The certified minimum is median 1.8–4.7x below the belief
     tracker on BSP buildings.
   - **Bias.** These medians are over solved instances only. Including unsolved ones, the
     median *lower bound* for 16/20-room BSP buildings with anonymous detectors is 13.5/15.5,
     against solved-only medians of 5/6 (§5).
   - **Relation to L1.** For the room task the certified lower bound divided by the number of
     localisable regions (L1) has median 1.12 over 398 rows. But 111 of the 398 rows have ratio
     ≥ 1.5, e.g. certified min 17 vs L1 = 11, and lb 30 vs L1 = 12.
   - **Moore minimisation.** On the room task it cannot help, by definition (L2). On coarse
     tasks it helps little: BSP restricted task median 37 → 31 (Moore), → 13 (exact with
     don't-cares), → 4 (union).
3. **Theorem A (proved; Lean for Parts 1–2).** Take any corridor-with-offices world with
   anonymous undirected detectors and unknown start:
   - arbitrary corridor multigraph;
   - offices with any number of doors;
   - several offices per segment allowed.

   Then the minimal estimator has **2** states if two office segments are adjacent, **3** if an
   office segment has a corridor door but no two are adjacent, and 1–2 in the degenerate
   remaining case. This holds at every building size. *It does not extend to general buildings:*
   BSP buildings with anonymous detectors have certified minima up to 17 and certified lower
   bounds up to 30.
4. **Map and sensor features (empirical; corrected).**
   - **(a) Compass sensing.** It gives smaller and easier instances in the medians, but 12 of
     218 compass instances are unsolved, up to [30, 95].
   - **(b) Aliasing is non-monotone for undirected detectors.** One type gives min 1. 2, 3 and
     6 types contain the unsolved cases. Distinct ids give about n.
   - **(c) Symmetric buildings have size-independent estimators.** This is immediate from
     bisimilarity of identical rooms, not a deep finding.
   - **(d) One-way doors.** Their effect on min goes **both ways**. In fair (strongly
     connected) single-door experiments a one-way door **increases** min far more often than it
     decreases it. Only heavy, random irreversibility, which creates sinks, shrinks estimators.
     The round-1 "irreversibility helps" claim is withdrawn (§7).
   - **(e) Loop versus straight corridor.** Under directional detectors the straight corridor
     usually has the larger belief tracker: about 2x at nseg = 16. The effect is not uniform:
     at nseg = 8, seed 1, the counts are 51 vs 46.
5. **Safety tasks: encoding matters.** Colour the *nondeterministic* filter with in/out-of-X and
   use union semantics. Then "always answer out" is valid whenever every belief contains a
   non-X region, so the median minimum is 1 with anonymous detectors. That follows directly
   from the definition.

   If one instead colours the *determinised* tracker by "X possible?" (a conservative alarm, my
   task definition) and minimises it, the medians are 4.5–42.5 states with anonymous detectors.
   One case needs 109 states out of 114 beliefs.
6. **Feasibility of exact certification, for this solver with a 30–60 s budget.**

   | beliefs | certified / total |
   |---|---|
   | < 25 | 369/369 |
   | 25–49 | 132/137 |
   | 50–99 | 62/98 |
   | 100–199 | 12/41 |
   | 200–499 | 2/8 |
   | ≥ 500 | 0/4 |

   The smallest unsolved instance has 41 beliefs (BSP 12 rooms, 3 types, [14, 15]). Some
   46–85-belief instances stay unsolved at 300–600 s. The FPT algorithm (arXiv:2309.06664) and
   the constraint-repair algorithm (arXiv:2209.04567) were not tried.
7. **Negative: the statecx Theorem C corridor estimator is not a practical estimator.** On grid
   corridors with landmarks it is 0.81–1.8x the belief tracker, and larger in 40 of 48. On beam
   corridors it is 0.62–10.4x. The certified minimum on the 48 grid corridors is exactly n.
   Theorem C is a worst-case bound and never claimed instance optimality. For the landmark-free
   left/right corridor, min = n was already proved in statecx §3.2.
8. **Calibration.** On the Zhang–Shell Fig. 1 donut, the raw determinisation has 12 states and
   the bisimulation quotient 6. The certified min is 4, matching ZS22's final value. ZS22 report
   9 → 6 by determinising; my raw subset construction gives 12 before quotienting.

Every "min = k" in the CSVs with `union_lb == union_ub` is certified by an independent checker:
- the upper bound by product search;
- the lower bound by a clique of string-witnessed incompatible pairs plus DRAT-checked UNSAT.

Cross-checks:
- the repository's `sat_min_det` agrees on 242/242 solved instances with at most 40 beliefs;
- referee 2's from-scratch solver agrees on 221/247 rows, with 26 timeouts and 0
  contradictions.

---

## 1. Models

### 1.1 Beam/doorway worlds (Model A)

This is the standard combinatorial-filter model:
- Tovar, Cohen, Bobadilla, Czarnowski, LaValle, TOSN 2014;
- LaValle, IEEE RAM 2012;
- Zhang–Shell arXiv:2107.07111 Fig. 1;
- O'Kane–Shell T-ASE 2017.

**ASCII plan** (`worlds.py`):
- `#` is wall and `.` is floor;
- an uppercase letter is floor with a zone tag;
- a lowercase letter is a doorway with a detector of that type;
- `> < ^ v` are one-way gates.

**Regions** are the flood-fill components of floor minus doorways. Each physically possible
crossing of doorway d from R to R' gives a transition R → R', labelled by the sensor reading.

Sensing variants:

| `sensing` | observation on a crossing |
|---|---|
| `id` | door identity + heading |
| `compass` | door type + world heading |
| `directional` | door type + crossing sense w.r.t. the installed orientation |
| `type` | door type only (anonymous, undirected) |

The start is unknown: V0 = all regions. Tasks:
- `room`: identity colours;
- `zone`: a zone tag;
- `restricted`: in X or not.

### 1.2 Grid robot with bump and crash moves (Model B, `grid_crash.py`)

- Cells are free grid cells.
- Actions: `n/e/s/w` is one step (or stay, with a bump bit); `N/E/S/W` is a crash move (drive
  until blocked).
- An optional zone sensor is available.
- V0 = all cells.
- E7 rows labelled `task=room` colour cells *by room*. They are coarse tasks, not identity tasks,
  so L2 does not apply to them.

### 1.3 Quantities (`analyse.py`)

| column | meaning |
|---|---|
| `reach` | nonempty beliefs reachable by the subset construction (naive belief tracker) |
| `moore` | Moore-minimal partial DFA outputting the exact colour set C(S) |
| `exact_lb/ub` | min deterministic filter outputting exactly C(S) on L(F), with don't-cares outside (FM problem on the determinisation) |
| `mon_lb/ub` | (restricted) min conservative alarm: `alarm` iff X ∈ C(S) |
| `union_lb/ub` | Zhang–Shell min(F) (union semantics) |

`*_lb/ub` are the **numbers printed by the independent checker** `check_cert.py`, not by the
solver.

---

## 2. Bounds and Theorem A

**L1.** For the room task, min(F) ≥ the size of any family of pairwise disjoint reachable beliefs.
In particular, min(F) ≥ the number of reachable singleton beliefs.

How close the certified lower bound is to that count (`n_singleton`), over 398 room rows:

| statistic | value |
|---|---|
| median `union_lb / n_singleton` | 1.12 |
| rows with ratio ≥ 1.5 | 111 of 398 |

Named exceptions:
- BSP 12 rooms, 6 types, seed 1, `type`: certified min 17 vs L1 = 11;
- BSP 12 rooms, 1 type, seed 4, `compass`: lb 30 vs L1 = 12.

**L2 (definitional remark, not a finding).** For identity colours the exact colour set is the
belief itself, so exact = Moore = reach. Any saving on the room task comes from union freedom.

**Theorem A (anonymous undirected detectors in corridor-with-offices worlds).** The full
statement and proof are in `propA.md`.
- **Setting.**
  - Segments are joined by `c`-doors forming an arbitrary multigraph G: disconnected, isolated
    segments, parallel doors and self-loops are all allowed.
  - Each `o`-door joins a segment and an office. Offices may have several doors.
  - P is the set of office segments.
  - Sensing reports only `c` or `o`. V0 = all regions. The task is the identity task.
- **Classification.**
  1. If a `c`-door joins two office segments (possibly a self-loop), min = 2. The witness is
     "answer office ma after an odd trailing o-run, else segment a".
  2. Otherwise, if some office segment has a `c`-door, min = 3.
     - Lower bound: the histories coo, co, cooc have pairwise disjoint beliefs (offices / office
       segments / non-office segments).
     - Upper bound: the 3-state estimator D3. It answers p, q or mp according to the parity of
       the trailing c-run or o-run, where p is an endpoint of a **shortest odd walk** between
       office segments.
     - The proof rests on two facts. The anchor invariant: p and p' stay in every belief taken
       after an even o-run. Back-and-forth walks: x ∈ N^j(S) ⇒ x ∈ N^{j+2}(S).
     - The shortest-odd-walk choice is necessary. Some other choices of p fail in 60 of 7 502
       small connected worlds.
  3. Otherwise min = 2 if P ≠ ∅ and G has a door, else min = 1.

**Status.**
- **Lean.** `lean/PropA.lean` compiles under Lean 4 + Mathlib with no `sorry`. It proves:
  - the self-sustaining lemma;
  - validity of the 2-state estimator;
  - the lower bounds 2 and 3;
  - validity of D3, under the shortest-odd-walk hypothesis H;
  - H for the shortest-odd-walk pair.

  The axioms used are ⊆ {propext, Classical.choice, Quot.sound}.
- **Paper only.** Part 3, and the existence of the pair (least odd walk length plus walk
  reversal).
- **Exact check, exhaustive.** The predicted min equals the exact min from my own SAT encoding on
  all 33 866 worlds with ≤ 5 segments: every simple graph and every office set.
- **Exact check, random.** 3 000 random worlds with ≤ 9 segments, self-loops and multi-door
  offices: 0 mismatches.
- **Witnesses.** The D2/D3 witnesses are also verified by product search on 32 278 + 9 050
  worlds.
- **Commands** are in `propA.md`.

**Honest significance.** This is an exact, size-independent answer for one natural family. It
explains all 54 E4 `type` rows: 44 with a pair give 2, 10 without a pair give 3. The mathematics
is elementary. It is a two-letter extension of round-1 robot Prop U, with a self-sustaining pair
or set as the mechanism. The genuinely new part is the exact value 3 via the shortest-odd-walk
estimator. It says nothing about general buildings, where anonymous detectors with 2–6 types
give certified minima up to 17 and certified lower bounds up to 30.

---

## 3. Calibration: Zhang–Shell Fig. 1 (Tovar et al. donut)

`instances.ring_agents(3, 2, 'together', known start)` gives two agents in a 3-sector ring, with
the task "same sector?". Results:
- 9 vertices;
- raw subset construction: 12 beliefs;
- after the colour-respecting bisimulation quotient: 6;
- certified min: 4.

ZS22 (arXiv:2107.07111; local text copy `lit/2107.07111` not kept; around lines 404–417) report 9 → 6 by determinisation and then 4. Only
the final 4 and the quotient 6 match my pipeline; the raw count differs (12).

Variants:

| instance | n | reach_q | min |
|---|---|---|---|
| 4 sectors, 2 agents | 16 | 10 | 4 |
| 3 sectors, 3 agents | 27 | 25 | 3 |
| distinct-start version | 9 | 10 | 1 |

---

## 4. Hand-drawn buildings (E2)

The table is unchanged from round 1 (`csv/table_maps.md`). TL is 60 s and every entry is
certified optimal.

| map | sensing | regions | naive | Moore | room min | zone exact / min | restricted exact / monitor / min |
|---|---|---|---|---|---|---|---|
| office | id | 12 | 13 | 13 | 12 | 12 / 11 | 3 / 2 / 2 |
| office | compass | 12 | 13 | 13 | 7 | 13 / 7 | 4 / 4 / 1 |
| office | directional | 12 | 13 | 13 | 7 | 13 / 7 | 4 / 4 / 1 |
| office | type | 12 | 10 | 10 | 5 | 10 / 5 | 6 / 6 / 1 |
| office_loop | id | 13 | 14 | 14 | 13 | 11 / 10 | 3 / 2 / 2 |
| office_loop | compass | 13 | 27 | 27 | 12 | 27 / 12 | 17 / 17 / 9 |
| office_loop | directional | 13 | 27 | 27 | 10 | 27 / 10 | 22 / 19 / 8 |
| office_loop | type | 13 | 3 | 3 | 2 | 3 / 2 | 3 / 3 / 1 |
| warehouse | id | 9 | 10 | 10 | 9 | 3 / 2 | n/a |
| warehouse | compass | 9 | 15 | 15 | 7 | 3 / 2 | n/a |
| warehouse | directional | 9 | 15 | 15 | 7 | 3 / 2 | n/a |
| warehouse | type | 9 | 12 | 12 | 5 | 3 / 2 | n/a |
| hospital | id | 13 | 14 | 14 | 13 | 12 / 11 | 3 / 2 / 2 |
| hospital | compass | 13 | 19 | 19 | 10 | 18 / 9 | 4 / 3 / 2 |
| hospital | directional | 13 | 19 | 19 | 10 | 18 / 9 | 4 / 3 / 2 |
| hospital | type | 13 | 17 | 17 | 8 | 17 / 8 | 4 / 3 / 2 |

---

## 5. Random buildings (E3, E5): size, sensing, aliasing

There are 5 BSP buildings per size (seeds 0–4, loops 0.3), with 2 or 3 random detector types;
12-room buildings also get an aliasing sweep. TL is 30 s.

The table now also reports the median lower bound over **all** instances, including unsolved
ones:

| rooms | sensing | inst. | solved | median reach | max reach | median min (solved only) | median lb (all) | max lb |
|---|---|---|---|---|---|---|---|---|
| 8 | compass | 10 | 10 | 13.5 | 20 | 8 | 8 | 8 |
| 8 | type | 10 | 10 | 9.5 | 21 | 3.5 | 3.5 | 7 |
| 12 | compass | 30 | 28 | 23 | 109 | 12 | 12 | 30 |
| 12 | type | 30 | 23 | 27 | 114 | 11 | 11.5 | 24 |
| 16 | compass | 10 | 7 | 41 | 65 | 16 | 16.5 | 26 |
| 16 | type | 10 | 5 | 70.5 | 251 | **5** | **13.5** | 30 |
| 20 | compass | 10 | 8 | 51.5 | 87 | 20.5 | 21 | 26 |
| 20 | type | 10 | 3 | 100 | 228 | **6** | **15.5** | 28 |

The solved-only medians for 16 and 20 rooms with anonymous detectors are strongly biased
downward. The round-1 "1.8–4.7x" savings ratios are subject to the same bias.

**Aliasing sweep** (12 rooms, 5 buildings each; median reach / median solved min / solved count):

| detector types | 1 | 2 | 3 | 4 | 6 | distinct |
|---|---|---|---|---|---|---|
| compass | 41 / 13 / 3 of 5 | 27 / 12 / 5 | 21 / 12 / 5 | 22 / 12 / 5 | 21 / 12 / 5 | 13 / 12 / 5 |
| type (undirected) | 1 / 1 / 5 | 39 / 5 / 3 | 41 / 6 / 2 | 32 / 11 / 5 | 39 / 12 / 3 | 25 / 12 / 5 |

- **Undirected, one type.** It carries no information: min = 1. This is robot Prop U.
- **Undirected, 2, 3 and 6 types.** These contain unsolved cases:
  - 6 types, seed 0: [19, 22];
  - 6 types, seed 4: [24, 46].

  Distinct ids give about 2n beliefs and min about n.
- **Compass with one type is not easy.** Seed 4 is [30, 95] with 109 beliefs; seed 0 is [25, 49].
- **All compass instances.** Overall, 12 of 218 compass instances with a union run are unsolved.
  The unsolved ones are BSP with 12, 16 and 20 rooms, plus 5 restricted-task rows.

---

## 6. Loop vs straight corridor (E4), symmetric buildings (E8)

`ringcorr.py` builds a rectangular corridor loop split by identical `c` beams into nseg segments,
with side offices on a random pattern (3 seeds). In `closed=False`, one wall cell turns the loop
into a straight corridor. TL is 60 s. Reach and min per seed, directional detectors:

| nseg | line n | line reach | line min | ring n | ring reach | ring min |
|---|---|---|---|---|---|---|
| 4 | 6 | 16, 16, 18 | 6, 6, 7 | 5 | 7, 7, 13 | 5, 5, 6 |
| 6 | 9 | 34, 32, 31 | 10, 9, 9 | 8 | 20, 12, 17 | 9, 8, 8 |
| 8 | 13 | 51, 53, 64 | 12, 13, [20,22] | 12 | 46, 24, 26 | [19,23], 11, 12 |
| 10 | 15 | 104, 89, 90 | [22,26], [20,23], [20,23] | 14 | 54, 26, 29 | [21,27], 14, 15 |
| 12 | 19 | 150, 123, 153 | [23,88], [24,30], [29,51] | 18 | 93, 48, 64 | [24,47], 18, 19 |
| 16 | 25 | 281, 242, 251 | [48,73], [39,75], [39,93] | 24 | 141, 137, 133 | [47,84], [37,101], [45,60] |

**Anonymous `type` detectors give min 2 or 3 at every size, exactly as Theorem A predicts.**
- 44 rows have an adjacent office pair, and all have min 2.
- 10 rows have no pair, and all have min 3.

**Directional detectors.**
- The straight corridor has the larger tracker in most cells, about 2x at nseg = 16.
- Exceptions are close: nseg = 8, seed 1 gives 51 vs 46.
- The line has one more region than the ring, so "closing the loop reduces the estimator"
  compares slightly different maps. I keep it only as a tendency.
- Reach on lines grows roughly quadratically (16 → 281) while certified lower bounds grow
  roughly linearly (6 → 48).

**Compass.** All 54 compass rows solved, with min ≈ n. This holds on corridors only (cf. §5).

**One-way beams.**
- On the straight corridor they cut reach 2–3x and raised solved instances from 13/27 to 24/27.
- On the loop they change nothing.

**Symmetric buildings (E8).** In uniform office corridors and uniform warehouses, the tracker and
the certified minimum do not depend on m or on the number of aisles:
- offices with 0 / 1 / 3 corridor beams under compass: 3 / 6 / 12;
- warehouses: 7.

This follows immediately from the fact that identical offices or aisles are bisimilar: the
quotient does not depend on m. It is a sanity check, not a deep finding. The 3-beam office
*tracker* is not fully constant: it is 27 at m = 3 and 33 for m ≥ 4.

---

## 7. One-way doors (E6): withdrawn claim, corrected picture

**Round-1 claim (withdrawn).** "One-way doors shrink estimators and make them easy; I found no
realistic map where they make estimators larger; irreversibility helps on realistic maps,
opposite to Theorem R."

**What is true.**
1. **My E6 data already contradicted it.** It has 5 BSP buildings with 12 rooms and 3 types, with
   a random fraction f of doors made one-way:
   - seed 2 `type`: min 4 (f = 0) → 6 (f = 0.5);
   - seed 0 `type`: 6 (f = 0.75) → 8 (f = 1);
   - seed 3 compass: 9 → 11;
   - seed 0 compass: 9 → 10.

   The f = 0 `type` median of 6 is over 2 of 5 solved instances. The 3 unsolved ones have
   lower bounds 14, 19 and 25.
2. **Confound.** `worlds.make_oneway` does not enforce connectivity. Referee 3 (`refute3/e6scc.py`)
   found two things:
   - every E6 building loses strong connectivity already at f = 0.25, with 2–4 SCCs and
     single-room sinks;
   - at f = 1, three of the five buildings are DAGs.

   The median shrinkage at large f is mainly "the robot gets trapped and histories end".
3. **Fair experiment (referee 3, `refute3/one_door.py`; my tally of `refute3/one_door.txt`).**
   - Setup: BSP 12-room buildings, seeds 2, 3, 6, 8, 9 and 11, with 2 or 3 types, `type`
     sensing, room task.
   - One two-way door is made one-way, and **only strongly connected results are kept**.
   - Over 88 variants with certified minima, min **increases in 19, decreases in 2, and is equal
     in 67**.
   - Examples: seed 11, 3 types: 13 → 16 (certified OPTIMUM 16). Seed 9, door 12: reach drops
     20 → 13 while min rises 3 → 4.
4. **Single-door counterexample (referee 2; re-checked here).**
   - Instance: BSP 10 rooms, seed 0, 2 types, `type` sensing, room task. Door 1 is replaced by
     a one-way gate.
   - Effect: the tracker goes 10 → 30 and the certified min goes 2 → 7.
   - I re-ran `check_cert.py` on both certificates in `refute2/cert_10_0_1True_{base,oneway}`:
     `CERTIFIED 2 <= min(F) <= 2 (OPTIMUM)` and `CERTIFIED 7 <= min(F) <= 7 (OPTIMUM)`.
   - I also checked with `refute3/e6scc.sccs` that the one-way variant is still strongly
     connected: 1 SCC on 10 regions.
5. **Unconstrained single-door sweeps (referee 2, `refute2/oneway_stats.py`).**
   - 10 rooms, 2 types: 22 increases, 4 decreases, 88 unchanged.
   - 8 rooms, 3 types: 9 increases, 23 decreases, 49 unchanged.
6. **Many one-way doors with strong connectivity kept** (`refute3/e6fair_min.txt`, seeds 0–1,
   f = 0.1–0.3): min dropped from [14, 15] to 8–11 and from [19, 69] to 9–14.

**Corrected statement.**
- A single one-way door in a strongly connected building changes the minimal estimator in either
  direction. In the fair sweep it increases min far more often than it decreases it.
- Many one-way doors can shrink it, partly by removing histories.
- There is no monotone law. The round-1 mechanistic story ("reversibility keeps hypotheses alive,
  so irreversibility helps") is withdrawn. Theorem A's self-sustaining pair is a *sufficient*
  mechanism for small estimators under reversibility, not evidence that irreversibility shrinks
  them.
- The comparison with robot Theorem R (k = 1 decision complexity) is dropped: it concerns a
  different quantity.

---

## 8. Safety monitoring: a task-encoding remark (E9)

Task `restricted`: one room X per building. Medians of the certified minima:

| rooms | sensing | naive | union on in/out colouring | conservative alarm | max alarm | alarm solved |
|---|---|---|---|---|---|---|
| 8 | compass | 13.5 | 3 | 3 | 9 | 10/10 |
| 8 | type | 9.5 | 1 | 4.5 | 11 | 10/10 |
| 12 | compass | 25.5 | 3 | 4.5 | 9 | 10/10 |
| 12 | type | 40 | 1 | 21 | 109 (of 114 beliefs) | 10/10 |
| 16 | compass | 41 | 5 | 7 | 27 | 10/10 |
| 16 | type | 70.5 | 1 | 34.5 | 225 | 8/10 |
| 20 | compass | 51.5 | 6 | 10.5 | 21 | 10/10 |
| 20 | type | 100 | 1 | 42.5 | 177 | 8/10 |

**Reading (corrected).**
- **Union minimum of 1.** Under the in/out colouring of the *nondeterministic* filter, the union
  minimum is 1 whenever every reachable belief contains a non-X region. This follows directly
  from ZS22's definition, not from experiment.
- **The conservative alarm is not a new semantics.** It is the *same kind* of minimisation
  applied to a *different encoding*: the determinised tracker coloured by "X possible?". That is
  the classical deterministic filter-minimisation problem of O'Kane–Shell. Equivalently it is
  union minimisation of that deterministic, singly coloured filter.
- **The practical point.** If conservative monitoring is wanted, encode it on the
  determinisation; do not colour the nondeterministic filter with in/out.
- **Cost.** Anonymous detectors give medians of 4.5–42.5 states, against 3–10.5 with a compass.
  The maximum is 109 of 114 beliefs; referee 2 independently confirmed lb ≥ 109.
- **Caveats.** The 16- and 20-room medians are over 8 of 10 solved instances. The alarm task is
  my own definition.

---

## 9. Grid robots (E7) and statecx Theorem C

| plan | actions | sensor | cells | naive | min (certified) |
|---|---|---|---|---|---|
| office | crash only | none | 89 | 13 | 1 |
| office | crash only | zone | 89 | 108 | 12 |
| office | step + bump | none | 89 | 1 444 | [103, 1158] |
| office | step + bump | zone | 89 | 1 027 | [48, 740] |
| office | step + crash | any | 89 | 22 887 | MemoryError at 4 GB |
| warehouse | crash | none / zone | 56 | 15 / 21 | 1 / 6 |
| hospital | crash | none / zone | 118 | 19 / 128 | 1 / 13 |
| hospital | step | zone | 118 | 36 521 | [17, —] |
| hospital | step + crash | zone | 118 | 83 682 | [23, —] |

Crash moves synchronise, the classical sensorless-localisation phenomenon (Erdmann–Mason; Eppstein
on monotonic automata; cited from memory). Moore reduces the room-coloured rows (office 13 → 6,
hospital 128 → 56). That is consistent with L2, because those rows are coarse tasks.

**1-D corridors.** Landmarks have density 0.3, with step/bump plus optional crash moves and the
identity task (3 seeds × 8 sizes × 2 action sets = 48).

| n | 6 | 8 | 10 | 12 | 16 | 20 | 24 | 32 |
|---|---|---|---|---|---|---|---|---|
| belief tracker (seed 0) | 16 | 27 | 38 | 53 | 60 | 83 | 109 | 148 |
| Thm C estimator (seed 0) | 13 | 26 | 47 | 80 | 94 | 127 | 187 | 267 |
| certified min (all seeds) | 6 | 8 | 10 | 12 | 16 | 20 | 24 | 32 |

- The Thm C estimator is 0.81–1.8x the tracker, and larger in 40 of 48 instances.
- On beam-world straight corridors it is 0.62–10.4x (median 1.56x directional, 1.10x compass).
- The certified min is exactly n in all 48. The lower bound is L1, since all singletons are
  reachable. The upper bound is certified per instance only.
- Prior result: statecx §3.2 (round 1) proves min = n for the landmark-free left/right corridor,
  because the right end-point evolves deterministically. With landmarks that argument does not
  apply directly, and I have no proof.
- Reading: Theorem C is a worst-case bound (2^{n−1}) and never claimed instance optimality. On
  these corridors the bound is vacuous, and the true minimum is linear.

---

## 10. Where exact minimisation stops (this solver, 30–60 s)

| belief-space size | instances | certified optimal |
|---|---|---|
| < 25 | 369 | 369 |
| 25–49 | 137 | 132 |
| 50–99 | 98 | 62 |
| 100–199 | 41 | 12 |
| 200–499 | 8 | 2 |
| ≥ 500 | 4 | 0 |

- **Smallest unsolved:** 41 beliefs (BSP 12 rooms, seed 1, 3 types, `type`: [14, 15]).
- **Long runs at 300–600 s** did not move these intervals:
  - BSP 12 rooms, seed 4, 2 types, 85 beliefs: [15, 23];
  - ring, nseg 8, seed 1, 46 beliefs: [19, 23];
  - line, nseg 8, seed 1, 64 beliefs: [20, 22].
- **Plain SAT** at k = 15, 16, 18 did not finish in 200 s.
- **Grid robots with step actions:** 7 memory failures at 4 GB and 1 belief-cap failure.
- **Other solvers.** Referee 2's independent encoding was weaker, not stronger: it timed out on
  26 rows of 27–56 beliefs that this solver certified.
- **Scope.** These are statements about one solver. The FPT algorithm (2309.06664),
  constraint-repair (2209.04567), better encodings, or symmetry breaking might move the
  frontier.

---

## 11. Prior work and literature check

- **Naive versus reduced filters on beam worlds: not new.** Saberifar, Mohades, Razzazi, O'Kane,
  *Improper Filter Reduction*, arXiv:1703.00812, §"exp1". They compare an "unreduced naïve
  filter, formed by directly computing the sets of possible states" with its O'Kane–Shell
  reduction on Tovar's two-robot annulus with 3–9 beams. I verified this in the source, lines
  1189–1203 of their `.tex`. ZS22 Fig. 1 is itself a naive-to-minimum example under union
  semantics.

  So my contribution is narrower: a **union-semantics benchmark on many floor plans**, with
  certificates. I found no prior instance of that. arXiv API queries: "combinatorial filter",
  "filter reduction" AND robot, "minimal filter", "sensor beams", "combinatorial filters" AND
  localization. Semantic Scholar returned 429.
- **Minimal sufficient information spaces.** Sakcak, Weinstein, Timperi, LaValle,
  arXiv:2212.00523, 2308.09041 and 2502.13852. They are related conceptually: minimal
  information-transition systems. I did not compare with them. Titles and authors were checked
  through the arXiv API.
- **Efficient classes and FPT.** Zhang–Shell, arXiv:2209.04567 and arXiv:2309.06664. I did not
  test whether my instances fall into their efficiently minimisable classes; that is a missing
  comparison.
- **Localisation with limited sensing.** O'Kane–LaValle, T-RO 2007, cited from memory. Their
  results concern feasibility, not estimator size.
- **Round-1 internal results.** Robot Prop U and Lemma R1, which Theorem A extends.
  Statecx §3.2: min = n on the landmark-free corridor.
- **Theorem A.** I did not find it stated in the literature. It is elementary, and an expert
  would likely find it easy.

---

## 12. Hostile self-review (round 2)

- **The maps are synthetic.** They are ASCII plans, with no real scans and no robot data.
  Everything assumes global localisation.
- **Medians over solved instances.** They are biased toward easy cases. §5 now shows the
  all-instance lower-bound medians, which can be roughly 3x larger.
- **Theorem A is narrow** (§2). It is proved: Lean covers Parts 1–2 given the shortest-walk
  pair, and the paper proof covers the rest. Exhaustive checks pass. It explains only the E4
  `type` rows and corridor-like maps.
- **One-way doors.** The round-1 claim is withdrawn. The corrected picture relies on the
  referees' experiments; I re-verified one certificate pair and the strong connectivity of that
  counterexample.
- **The empirical "features" (§0.4) are descriptive.** Cell sizes are small (5 buildings, 3
  pattern seeds). Every trend has counterexamples.
- **The safety section is a remark about task encoding**, and the alarm task is my own
  definition.
- **The feasibility frontier belongs to one solver.**
- **"Corridor min = n" with landmarks** is certified per instance only.

---

## 13. Reproduction

All commands run from `supplement/synthetic-floor-plans`. Each instance
runs with `ulimit -v 4000000`.

```
# round-1 experiments (unchanged)
python3 batch.py specs_e2.jsonl     csv/e2.jsonl     60 3
python3 batch.py specs_e3room.jsonl csv/e3room.jsonl 30 3 u
python3 batch.py specs_e3restr.jsonl csv/e3restr.jsonl 30 3 eu
python3 batch.py specs_e4.jsonl     csv/e4.jsonl     60 3
python3 batch.py specs_e6.jsonl     csv/e6.jsonl     30 1 u
python3 batch.py specs_e7.jsonl     csv/e7.jsonl     60 1 u
python3 batch.py specs_e8.jsonl     csv/e8.jsonl     30 2 u
python3 batch.py specs_e9mon.jsonl  csv/e9mon.jsonl  30 2 m
python3 batch.py specs_long.jsonl   csv/elong.jsonl  600 2 u
python3 thmc.py > csv/thmc.jsonl
python3 crossval.py csv/e2.jsonl csv/e4.jsonl csv/e6.jsonl
python3 tocsv.py csv/all.csv csv/*.jsonl ; python3 summarize.py csv/all.csv > csv/summary.md

# round 2: Theorem A
cd r2
python3 thmA_full.py 5 3000      # classification vs exact min: 33 866 exhaustive + 3 000 random, 0 mismatches
python3 thmA_exh.py 5            # D2/D3 witnesses + exact lower bound, exhaustive <= 5 segments
python3 thmA_check.py 1 3000 12  # random, seeds 1-3; seed 4 with 'loops' and max 9 segments
python3 scheme_all.py 5          # necessity of the shortest-odd-walk choice (60 failures for other p)
(cd ../../../lean && \
  lake env lean ../supplement/synthetic-floor-plans/lean/PropA.lean)
#   (lean/lake v4.38.0-rc2 on PATH, e.g. via elan; output in lean/lean_output.txt)

# round 2: one-way re-check
cd ..
python3 ../certified-solver/check_cert.py \
   refute2/cert_10_0_1True_oneway/filter.json refute2/cert_10_0_1True_oneway/cert.json
```

**Files.**
- `propA.md`: Theorem A, with full proofs.
- `lean/PropA.lean`.
- `r2/*.txt`: outputs.
- `csv/all.csv`: 761 rows.
- `csv/summary.md`.
- `refute{1,2,3}/`: the referees' code and outputs, used in §7.
