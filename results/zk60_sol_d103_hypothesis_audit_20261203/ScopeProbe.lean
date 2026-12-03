import Lean
import ZK60Formal.FSPathCodec
import ZK60Formal.FSRbr

/- A deliberately scoped prototype for the report design. No integration in
   cargo zk lean. Run from the pinned workspace's `formal` Lake environment. -/
open Lean Meta

namespace D103HypothesisProbe

structure InlineOnly where
  bit : Bool

structure Candidate (flag : Bool) where
  ok : flag = true

abbrev AsCandidate (flag : Bool) := Candidate flag

theorem namedTrue : Candidate true := ⟨rfl⟩

theorem takesFalse (_x : AsCandidate false) : True := trivial

theorem takesInline (x : InlineOnly) : x.bit = true ∨ x.bit = false := by
  cases x.bit <;> simp

theorem inlineUse : (true : Bool) = true ∨ (true : Bool) = false :=
  takesInline ⟨true⟩

private def structureHead? (env : Environment) (t : Expr) : MetaM (Option Name) := do
  let t ← withTransparency .reducible (whnf t)
  match t.getAppFn with
  | .const c _ => pure (if isStructure env c then some c else none)
  | _ => pure none

private def localDecls (env : Environment) (mods : List Name) : MetaM (Array Name) := do
  let mut names := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "probe module absent: {m}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if env.getModuleIdxFor? n == some idx then names := names.push n
  return names

private def producerHead? (env : Environment) (ci : ConstantInfo) : MetaM (Option Name) := do
  match ci with
  | .defnInfo _ | .opaqueInfo _ | .thmInfo _ =>
    if env.isProjectionFn ci.name then return none
    forallTelescopeReducing ci.type fun _ result => do
      let some h ← structureHead? env result | return none
      let ctor := (getStructureCtor env h).name
      if ci.name == mkFlatCtorOfStructCtorName ctor &&
         (ci.value? true).any (fun body => body.getUsedConstants.contains ctor) then
        return none
      return some h
  | _ => pure none

private def closure (env : Environment) (roots : Array Name) : MetaM NameSet := do
  let mut todo := roots
  let mut seen : NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.find? n | throwError "constant unavailable while following {n}"
    seen := seen.insert n
    todo := todo ++ ci.type.getUsedConstants
    if let some v := ci.value? true then
      todo := todo ++ v.getUsedConstants
  return seen

private def headOfBinder (env : Environment) (thm : Name) (ord : Nat) : MetaM Name := do
  let ci ← getConstInfo thm
  forallTelescopeReducing ci.type fun xs _ => do
    let some x := xs[ord]? | throwError "no binder {ord} of {thm}"
    let some h ← structureHead? env (← inferType x) | throwError "not a structure binder: {thm} {ord}"
    return h

private def probe : MetaM Unit := do
  let env ← getEnv
  let names ← localDecls env [`ZK60Formal.FSRbr, `ZK60Formal.FSChainRbr, `ZK60Formal.FSCodec, `ZK60Formal.FSCodecBytes]
  let names := names.push `D103HypothesisProbe.namedTrue
  let heads := #[`ZK60.Sound.FSEnc, `ZK60.Sound.ChainEnc, `D103HypothesisProbe.InlineOnly, `D103HypothesisProbe.Candidate]
  let mut producers : Array (Name × Name) := #[]
  for n in names do
    let some ci := env.find? n | throwError "export unavailable: {n}"
    if let some head ← producerHead? env ci then
      if heads.contains head then producers := producers.push (head, n)
  let byHead (h : Name) := (producers.filter (·.1 == h)).map (·.2)
  unless (byHead `ZK60.Sound.FSEnc).isEmpty do
    throwError "unexpected FSEnc producers in probe scopes: {byHead `ZK60.Sound.FSEnc}"
  unless !(byHead `ZK60.Sound.ChainEnc).isEmpty do throwError "ChainEnc producer lost"
  unless (byHead `D103HypothesisProbe.InlineOnly).isEmpty do throwError "generated constructor counted as named producer"
  unless (byHead `D103HypothesisProbe.Candidate).contains `D103HypothesisProbe.namedTrue do throwError "named producer lost"
  unless (← headOfBinder env `D103HypothesisProbe.takesFalse 0) == `D103HypothesisProbe.Candidate do throwError "abbreviation head missed"
  unless (← headOfBinder env `D103HypothesisProbe.takesInline 0) == `D103HypothesisProbe.InlineOnly do throwError "inline input head missed"
  let onPath ← closure env #[`D103HypothesisProbe.inlineUse]
  unless onPath.contains `D103HypothesisProbe.takesInline && onPath.contains `D103HypothesisProbe.InlineOnly.mk do
    throwError "in-line constructor at call site missed"
  for h in heads do
    IO.println s!"STRUCTURE {h}: nominal named producers in probe scope = {byHead h}"
  IO.println "CONTROL Candidate false has no witness here: a nominal Candidate true producer is not type compatibility."
  IO.println "CONTROL InlineOnly has no named producer but the chosen top reaches the constructor."
  IO.println "D103 HYPOTHESIS PROBE OK (scoped fixture and four module inventories)"

#eval probe

end D103HypothesisProbe
