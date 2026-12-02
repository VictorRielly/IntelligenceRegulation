open Lean in
/-- Axioms check for the modules named in `mods`: every declaration the module itself adds (internal and private
auxiliary names skipped) may depend only on `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`, no
`Lean.ofReduceBool`, and the module may declare no `axiom` of its own. Throws (so Lean exits non-zero) otherwise. -/
def checkAxioms (mods : List Name) : CoreM Unit := do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} is not in the environment"
    let names := env.header.moduleData[idx.toNat]!.constNames
    let mut seen : List Name := []
    let mut n := 0
    for c in names do
      if c.isInternal then continue
      n := n + 1
      match env.find? c with
      | some (.axiomInfo _) => throwError "{m} declares the axiom {c}"
      | some _ =>
        let axs ← collectAxioms c
        let bad := axs.filter (fun a => !allowed.contains a)
        if !bad.isEmpty then throwError "{m}: {c} depends on {bad}"
        for a in axs do
          if !seen.contains a then seen := a :: seen
      | none => pure ()
    IO.println s!"AXIOMS {m}: {n} declarations, axioms {seen.map toString}"
    total := total + n
  IO.println s!"AXIOMS OK: {mods.length} modules, {total} declarations, only propext / Classical.choice / Quot.sound"
