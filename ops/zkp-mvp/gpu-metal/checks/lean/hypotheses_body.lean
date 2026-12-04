/- The Rust driver prepends imports of exactly one compiled object batch.
   These diagnostic records are joined across batches by the Rust driver. -/
open Lean Meta

namespace ZkHypotheses

private def esc (s : String) : String :=
  ((s.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n" |>.replace "\r" "\\r"

private def field (n : Name) : String := esc n.toString

private def structureHead? (env : Environment) (ty : Expr) : Option Name :=
  match ty.getAppFn with
  | .const head _ => if isStructure env head then some head else none
  | _ => none

-- These distinct cases have checked mathematical arguments, not inferred
-- emptiness from the absence of constants. Details are printed by the driver.
private def family? (ty : Expr) : Option String :=
  match ty with
  | .app (.app (.app (.app (.const ``ZK60.Sound.FSEnc _) _) _) _) _ => some "FSEnc"
  | .app (.app (.app (.const ``ZK60.Sound.ChainEnc _)
         (.app (.app (.const ``ZK60.Sound.PItem _) _) _)) _) _ => some "PItemChainEnc"
  | _ => none

private def describe (ty : Expr) : MetaM String := do
  let rendered := (← ppExpr ty).pretty
  let brief := if rendered.length > 1400 then (rendered.take 1400).toString ++ "…[truncated]" else rendered
  return esc brief

private def mode (binders : Array Expr) (head : Name) (ci : ConstantInfo) : MetaM String := do
  if let .axiomInfo _ := ci then return "axiom"
  if binders.isEmpty then return "closed"
  let env ← getEnv
  for x in binders do
    let ty ← withTransparency .reducible (whnf (← inferType x))
    if structureHead? env ty == some head then return "requires-same-head"
  return "conditional"

private structure Inspection where
  records : Array String := #[]
  inputs : Nat := 0
  deriving Inhabited

private def inspect (env : Environment) (owner : Name) (ci : ConstantInfo) : MetaM Inspection := do
  match ci with
  | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ =>
    let n := ci.name
    -- Do not unfold arbitrary computational conclusions while exposing a
    -- telescope. The reducible aliases are enough for a nominal census.
    withTransparency .reducible <| forallTelescopeReducing ci.type fun xs result => do
      let mut found := 0
      let mut records := #[]
      if (match ci with | .thmInfo _ => true | _ => false) && !n.isInternal &&
         !n.toString.startsWith "_private." then
        for i in [0:xs.size] do
          let binder ← xs[i]!.fvarId!.getDecl
          let ty ← withTransparency .reducible (whnf binder.type)
          if let some h := structureHead? env ty then
            let family := (family? ty).getD "-"
            records := records.push s!"HYP\t{field owner}\t{field n}\t{i}\t{field binder.userName}\t{field h}\t{family}\t{← describe ty}"
            found := found + 1
          else if ty.getAppFn.isFVar || ty.isForall || ty.hasMVar then
            records := records.push s!"HYP_UNKNOWN\t{field owner}\t{field n}\t{i}\t{field binder.userName}\t{← describe ty}"
      let result ← withTransparency .reducible (whnf result)
      if !env.isProjectionFn n then
        if let some h := structureHead? env result then
          let ctor := (getStructureCtor env h).name
          -- A generated flat constructor is an adapter, not independent
          -- inhabitation evidence. Require the structure's actual kernel
          -- ctor and its use in the generated body in addition to the name.
          unless n == mkFlatCtorOfStructCtorName ctor &&
              (ci.value? true).any (fun v => v.getUsedConstants.contains ctor) do
            records := records.push s!"PRODUCER\t{field owner}\t{field n}\t{field h}\t{← mode xs h ci}\t{← describe result}"
      return ⟨records, found⟩
  | _ => pure {}

def inventory (modules : List Name) : MetaM Unit := do
  let env ← getEnv
  let mut n := 0
  let mut skipped := 0
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "object not loaded: {m}"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      if env.getModuleIdxFor? c != some idx then continue
      let some ci := env.find? c | throwError "object constant not present: {m}.{c}"
      -- A single large declaration cannot monopolize the advisory stage.
      -- Emit records only after this declaration finishes, so no partial
      -- rows can disagree with the batch footer if a resource limit fires.
      let result ← tryCatchRuntimeEx
        (Core.withCurrHeartbeats <| withTheReader Core.Context
          (fun ctx => { ctx with maxHeartbeats := 100000000 }) <| some <$> inspect env m ci)
        (fun e => do
          unless e.isRuntime do throw e
          let limit := if e.isMaxHeartbeat then "heartbeat" else "recursion-depth"
          IO.println s!"HYP_DECL_UNKNOWN\t{field m}\t{field c}\t{limit}"
          return none)
      if let some report := result then
        for row in report.records do IO.println row
        n := n + report.inputs
      else
        skipped := skipped + 1
    IO.println s!"HYP_MODULE\t{field m}"
  IO.println s!"HYP_BATCH_DONE\t{modules.length}\t{n}\t{skipped}"

private def objOwner (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  return env.header.modules[i.toNat]!.module

private def rootWalk (env : Environment) (id : String) (moduleName top : Name) : MetaM Unit := do
  unless objOwner env top == some moduleName do
    throwError "production root {top} is not owned by {moduleName}"
  let mut todo := #[top]
  let mut seen : NameSet := {}
  let mut missing := 0
  let mut count := 0
  let mut constructors : NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | missing := missing + 1; continue
    count := count + 1
    let body := ci.value? true
    let typeRefs := ci.type.getUsedConstants
    let bodyRefs := (body.map Expr.getUsedConstants).getD #[]
    todo := todo ++ typeRefs ++ bodyRefs
    if let some owner := objOwner env n then
      if owner.toString.startsWith "ZK60Formal." then
        IO.println s!"HYP_REACH\t{id}\t{field owner}\t{field n}"
        if n == ``ZK60.Sound.FSEnc || typeRefs.contains ``ZK60.Sound.FSEnc ||
           bodyRefs.contains ``ZK60.Sound.FSEnc then
          IO.println s!"HYP_ROOT_FAMILY\t{id}\tFSEnc\t{field n}"
        let mayBePItem (refs : Array Name) := refs.contains ``ZK60.Sound.ChainEnc &&
          refs.contains ``ZK60.Sound.PItem
        let isPItem (e : Expr) := (e.find? (fun t => family? t == some "PItemChainEnc")).isSome
        if (mayBePItem typeRefs && isPItem ci.type) ||
           (mayBePItem bodyRefs && body.any isPItem) then
          IO.println s!"HYP_ROOT_FAMILY\t{id}\tPItemChainEnc\t{field n}"
        if let some v := body then
          for used in bodyRefs do
            -- Only an applied constructor in a body counts as this kind of
            -- evidence, not a generated constructor listed by an inductive
            -- declaration or one mentioned in an imported theorem's type.
            if let some (.ctorInfo ctor) := env.find? used then
              if !constructors.contains ctor.induct &&
                 ((objOwner env ctor.induct).any fun m => m.toString.startsWith "ZK60Formal.") &&
                 isStructure env ctor.induct &&
                 (v.find? (fun t => t.getAppFn.isConstOf used &&
                    t.getAppNumArgs >= ctor.numParams + ctor.numFields)).isSome then
                constructors := constructors.insert ctor.induct
                IO.println s!"HYP_ROOT_CTOR\t{id}\t{field ctor.induct}\t{field n}"
  IO.println s!"HYP_ROOT_DONE\t{id}\t{count}\t{missing}"

def roots (entries : List (String × Name × Name)) : MetaM Unit := do
  let env ← getEnv
  for (id, m, n) in entries do
    rootWalk env id m n

end ZkHypotheses
