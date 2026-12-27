import Main

/-! Axiom sweep over every declaration of the files of this round and of the files it builds on. -/

open Lean Elab Command in
elab "#axiom_sweep" : command => do
  let env ← getEnv
  let prefixes : List Name := [`Machine, `LemmaN2, `Headline, `Gray, `TilingN1, `SubcubeHit,
    `ThmB, `EndToEnd, `NonVacuity, `Pfdm]
  let mut cnt : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  let mut odd : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if prefixes.any (fun p => p.isPrefixOf n) && !n.isInternal then
      -- only declarations from modules of this workspace (not the repo's Pfdm/*.lean)
      match env.getModuleIdxFor? n with
      | some idx =>
        let mod := env.header.moduleNames[idx.toNat]!
        if (`Pfdm).isPrefixOf mod then continue
      | none => pure ()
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
  logInfo m!"checked {cnt} declarations; non-standard axioms: {bad}"
  logInfo m!"axiom/opaque/unsafe/partial declarations: {odd}"

#axiom_sweep
