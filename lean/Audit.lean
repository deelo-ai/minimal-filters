import Pfdm

/-!
# Audit of the formalization

Run with `lake env lean Audit.lean` after `lake build`. It prints the statements of the main
theorems and the axioms they depend on. Every theorem below depends only on the three standard
axioms of Lean/Mathlib, `propext`, `Classical.choice` and `Quot.sound`.
-/

open Pfdm

-- Theory paper §2 (Lemma 2.2): definitions and general lemmas
#check @Filter.Simulates.reach_ne
#check @Filter.card_le_of_fooling
#check @Filter.exists_reach_eq_of_fooling
#check @pfdmDec_comap_iff
#check @Filter.restrict_toSpec

-- Theory paper App. B.2, specification level: the output table (Lemma B.7) and the core theorem
#check @row_iff
#check @Row.unique
#check @rowSet_disjoint
#check @row_prefix
#check @card_KIdx
#check @kstr_incompatible
#check @lower_bound
#check @coloring_of_simulator
#check @Fchi_simulates
#check @core_theorem
#check @core_theorem_conflict
#check @core_theorem_fin
#check @min_size

-- Theory paper App. B.2, the explicit filter F of Construction B.5, rules (T1)-(T13)
#check @tr_iff
#check @reach_eq
#check @filterF_toSpec
#check @reduction_correct
#check @reduction_min_size
#check @FV.finite_valid
#check @Obs.card
#check @CF.card
#check @theFilter_toSpec
#check @main_reduction
#check @main_min_size

-- Theory paper §2: determinization and the upper bound
#check @Filter.det_run
#check @Filter.det_toSpec
#check @Filter.outputSimulates_det_iff
#check @Filter.pfdmDec_det
#check @Filter.pfdmDec_of_two_pow_le

-- Non-vacuity: a YES instance and a NO instance of the core theorem (output-table level)
#check @Examples.yes_example
#check @Examples.no_example
#check @Examples.no_example_min_size

-- Non-vacuity of the top-level statements: finite NFAs giving a YES and a NO instance of
-- `main_reduction` / `main_min_size` for the literal filter of the Construction
#check @ExamplesTop.yes_top
#check @ExamplesTop.yes_top_card_eq
#check @ExamplesTop.no_top
#check @ExamplesTop.no_top_min_size
#check @ExamplesTop.eqNFA_conflict
#check @ExamplesTop.eqNFA_filter_finite

#print axioms Filter.Simulates.reach_ne
#print axioms Filter.card_le_of_fooling
#print axioms Filter.exists_reach_eq_of_fooling
#print axioms pfdmDec_comap_iff
#print axioms Filter.restrict_toSpec
#print axioms row_iff
#print axioms Row.unique
#print axioms rowSet_disjoint
#print axioms row_prefix
#print axioms card_KIdx
#print axioms kstr_incompatible
#print axioms lower_bound
#print axioms coloring_of_simulator
#print axioms Fchi_simulates
#print axioms core_theorem
#print axioms core_theorem_conflict
#print axioms core_theorem_fin
#print axioms min_size
#print axioms tr_iff
#print axioms reach_eq
#print axioms filterF_toSpec
#print axioms reduction_correct
#print axioms reduction_min_size
#print axioms FV.finite_valid
#print axioms Obs.card
#print axioms CF.card
#print axioms theFilter_toSpec
#print axioms main_reduction
#print axioms main_min_size
#print axioms Filter.det_run
#print axioms Filter.det_toSpec
#print axioms Filter.outputSimulates_det_iff
#print axioms Filter.pfdmDec_det
#print axioms Filter.pfdmDec_of_two_pow_le
#print axioms Examples.yes_example
#print axioms Examples.no_example
#print axioms Examples.no_example_min_size
#print axioms ExamplesTop.yes_top
#print axioms ExamplesTop.yes_top_card_eq
#print axioms ExamplesTop.no_top
#print axioms ExamplesTop.no_top_min_size
#print axioms ExamplesTop.eqNFA_conflict
#print axioms ExamplesTop.eqNFA_filter_finite

-- Further theorems cited in README.md (supporting lemmas)
#check @kstr_mem
#check @exists_simulator_card_eq
#check @Row.exists_rowSet
#check @row_of_mem_rowSet
#check @tr_valid
#check @V0_valid
#check @filterFin_toSpec
#check @Filter.detChoice_outputSimulates
#check @Filter.card_nonempty_set
#check @Filter.pfdmDec_of_V0_empty
#check @Filter.IsDeterministic.reach_subsingleton
#check @DetFilter.toFilter_isDeterministic
#check @DetFilter.toFilter_simulates_iff
#check @Filter.outputSimulates_iff_simulates_toSpec
#check @ExamplesTop.eqNFA_refl
#check @ExamplesTop.eqNFA_states_finite
#print axioms kstr_mem
#print axioms exists_simulator_card_eq
#print axioms Row.exists_rowSet
#print axioms row_of_mem_rowSet
#print axioms tr_valid
#print axioms V0_valid
#print axioms filterFin_toSpec
#print axioms Filter.detChoice_outputSimulates
#print axioms Filter.card_nonempty_set
#print axioms Filter.pfdmDec_of_V0_empty
#print axioms Filter.IsDeterministic.reach_subsingleton
#print axioms DetFilter.toFilter_isDeterministic
#print axioms DetFilter.toFilter_simulates_iff
#print axioms Filter.outputSimulates_iff_simulates_toSpec
#print axioms ExamplesTop.eqNFA_refl
#print axioms ExamplesTop.eqNFA_states_finite

/-! ## Full axiom sweep

The `#print axioms` lines above cover the theorems cited in `README.md`. The command below
checks *every* theorem and definition in namespace `Pfdm` (including all intermediate lemmas)
and reports any axiom other than `propext`, `Classical.choice`, `Quot.sound`, as well as any
`axiom`, `opaque` or non-`safe` declaration in the namespace (compiler-generated internal
auxiliaries such as `*._unsafe_rec` are skipped; the kernel never uses them).
Expected output: `non-standard axioms: []` and `axioms/opaque/unsafe/partial decls in Pfdm: []`.
-/

open Lean Elab Command in
elab "#pfdm_axiom_sweep" : command => do
  let env ← getEnv
  let mut cnt : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  let mut odd : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if (`Pfdm).isPrefixOf n && !n.isInternal then
      match ci with
      | .thmInfo _ | .defnInfo _ =>
        let axs ← liftCoreM <| Lean.collectAxioms n
        cnt := cnt + 1
        let extra := axs.toList.filter fun a => a ∉ [``propext, ``Classical.choice, ``Quot.sound]
        if !extra.isEmpty then bad := bad.push (n, extra)
      | _ => pure ()
      match ci with
      | .axiomInfo _ | .opaqueInfo _ => odd := odd.push n
      | .defnInfo d => if d.safety != .safe then odd := odd.push n
      | _ => pure ()
  logInfo m!"checked {cnt} declarations in namespace Pfdm; non-standard axioms: {bad}"
  logInfo m!"axioms/opaque/unsafe/partial decls in Pfdm: {odd}"

#pfdm_axiom_sweep
