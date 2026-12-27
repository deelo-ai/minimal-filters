import Finite

/-! Round-3 fix of the axiom sweep: select declarations by *defining module* (every module of
this workspace), not by namespace prefix, so no namespace can be missed. -/

open Lean Elab Command in
elab "#axiom_sweep_mods" : command => do
  let env ← getEnv
  let mods : List Name := [`SSOCover, `SubcubeCore, `Gray, `GrayFacts, `Tiling, `ThmBDefs,
    `ThmBUpper, `ThmBLower, `EndToEnd, `ThmBSSO, `NonVacuity, `ThmBFin, `BinMod, `ExtraMod,
    `Machine, `EdgeIdx, `LemmaN2, `TheoremC, `Headline, `Size, `Acyclic, `Main, `Finite]
  let mut cnt : Nat := 0
  let mut perMod : Std.HashMap Name Nat := {}
  let mut bad : Array (Name × List Name) := #[]
  let mut odd : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if !(mods.contains mod) then continue
    match ci with
    | .axiomInfo _ | .opaqueInfo _ => odd := odd.push n
    | .defnInfo d => if d.safety != .safe then odd := odd.push n
    | _ => pure ()
    match ci with
    | .thmInfo _ | .defnInfo _ =>
      let axs ← liftCoreM <| Lean.collectAxioms n
      cnt := cnt + 1
      perMod := perMod.insert mod (perMod.getD mod 0 + 1)
      let extra := axs.toList.filter fun a => a ∉ [``propext, ``Classical.choice, ``Quot.sound]
      if !extra.isEmpty then bad := bad.push (n, extra)
    | _ => pure ()
  logInfo m!"checked {cnt} theorem/def declarations (incl. auxiliary) in {mods.length} modules; non-standard axioms: {bad}"
  logInfo m!"per module: {perMod.toList.map fun (a, b) => s!"{a}:{b}"}"
  logInfo m!"axiom/opaque/unsafe/partial declarations: {odd}"

#axiom_sweep_mods
