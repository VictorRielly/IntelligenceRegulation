import ZK60Formal.JBlockVerify
import ZK60Formal.JRunAccept

set_option autoImplicit false
set_option Elab.async false

namespace BlockChecks

open ZK60.Exec ZK60.Exec.Block ZK60.J.Blk

inductive Reason where
  | revision | parameters | compactMissing | legacyOpening
  | maskPath (index : Nat)
  | tower | functionalCount | leftoverClaims | trailer
  deriving DecidableEq, Repr

def pathCheck (depth : Nat) : Nat → List Nat → Except Reason Unit
  | _, [] => .ok ()
  | i, n :: ns => if n = depth then pathCheck depth (i + 1) ns else .error (.maskPath i)

def entryCheck (revision parameters compact legacy tower : Bool)
    (depth : Nat) (paths : List Nat) : Except Reason Unit :=
  if !revision then .error .revision
  else if !parameters then .error .parameters
  else if !compact then .error .compactMissing
  else if !legacy then .error .legacyOpening
  else match pathCheck depth 0 paths with
    | .error e => .error e
    | .ok _ => if !tower then .error .tower else .ok ()

def countCheck (fs host expected : Nat) : Except Reason Unit :=
  if fs + host = expected then .ok () else .error .functionalCount

def finishCheck {α : Type} [DecidableEq α] (ic oc : Nat) (actual expected : α) : Except Reason Unit :=
  if ic ≠ 0 ∨ oc ≠ 0 then .error .leftoverClaims
  else if actual = expected then .ok () else .error .trailer

theorem pathCheck_ok (depth i : Nat) (paths : List Nat) :
    pathCheck depth i paths = .ok () ↔ ∀ n ∈ paths, n = depth := by
  induction paths generalizing i with
  | nil => simp [pathCheck]
  | cons n ns ih => by_cases h : n = depth <;> simp [pathCheck, h, ih]

theorem pathsDepth_ok (depth i : Nat) (columns : List Column) :
    pathsDepth "M" depth i columns = .ok () ↔ ∀ c ∈ columns, c.path.length = depth := by
  induction columns generalizing i with
  | nil => simp [pathsDepth]
  | cons c cs ih => by_cases h : c.path.length = depth <;> simp [pathsDepth, h, ih]

theorem pathCheck_model (depth i : Nat) (columns : List Column) :
    (pathCheck depth i (columns.map (fun c => c.path.length))).toBool =
      (pathsDepth "M" depth i columns).toBool := by
  induction columns generalizing i with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.path.length = depth
    · simpa only [List.map_cons, pathCheck, pathsDepth, h, ne_eq, not_true_eq_false, ite_false, ite_true] using ih (i + 1)
    · simp [pathCheck, pathsDepth, h, Except.toBool]

theorem entryCheck_ok (revision parameters compact legacy tower : Bool) (depth : Nat) (paths : List Nat) :
    entryCheck revision parameters compact legacy tower depth paths = .ok () ↔
      revision = true ∧ parameters = true ∧ compact = true ∧ legacy = true ∧
      (∀ n ∈ paths, n = depth) ∧ tower = true := by
  cases revision <;> cases parameters <;> cases compact <;> cases legacy <;>
    simp [entryCheck]
  cases h : pathCheck depth 0 paths with
  | error e => simp [h, ← pathCheck_ok depth 0 paths]
  | ok u => cases u; cases tower <;> simp [h, ← pathCheck_ok depth 0 paths]

def entryModel {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (b6b : Option (List UInt8)) :=
  entryCheck J.revision2 J.P.preChecks.toBool b6b.isSome
    (legacyEmpty core.aOpen && legacyEmpty core.hOpen) J.towerOk J.P.maskPath
    (core.maskOpen.columns.map (fun c => c.path.length))

/-- The body after the fixed checks; no slot, mask or tower acceptance is assumed here. -/
def blockTail {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP) (k : Nat)
    (core : Core) (bytes : List UInt8) (t : Tr) : Option (List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr) := do
  let (_, _, acc, ios, t) ← (jBlockSlots H J k core t).toOption
  guard ((acc.fs ++ acc.hostFs).length = J.P.nFunctionals)
  let t ← (J.P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen t).toOption
  let t ← towerStep H J core.aRoot core.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t
  guard (acc.claims.inp.isEmpty = true ∧ acc.claims.out.isEmpty = true)
  pure (ios, t)

theorem entryModel_ok {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (b6b : Option (List UInt8)) :
    entryModel J core b6b = .ok () ↔
      J.revision2 = true ∧ J.P.preChecks.toBool = true ∧ b6b.isSome = true ∧
      (legacyEmpty core.aOpen = true ∧ legacyEmpty core.hOpen = true) ∧
      (pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns).toBool = true ∧ J.towerOk = true := by
  rw [entryModel, entryCheck_ok]
  have hp : (pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns).toBool = true ↔
      ∀ c ∈ core.maskOpen.columns, c.path.length = J.P.maskPath := by
    rw [← pathsDepth_ok]
    cases h : pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns with
    | error e => simp [Except.toBool]
    | ok u => cases u; simp [Except.toBool]
  simp [hp]

def preflight {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (b6b : Option (List UInt8)) :
    Option (List UInt8) := do
  guard (J.revision2 = true)
  guard (J.P.preChecks.toBool = true)
  let bytes ← b6b
  guard (legacyEmpty core.aOpen = true ∧ legacyEmpty core.hOpen = true)
  guard ((pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns).toBool = true)
  guard (J.towerOk = true)
  pure bytes

theorem preflight_some {SrcC FP : Type} (J : JParams SrcC FP) (core : Core)
    (b6b : Option (List UInt8)) (bytes : List UInt8) :
    preflight J core b6b = some bytes ↔ b6b = some bytes ∧ entryModel J core b6b = .ok () := by
  rw [entryModel_ok]
  cases b6b <;> simp [preflight, Option.bind_eq_some_iff,
    and_assoc, and_left_comm, and_comm]

/-- Exact cut of the existing block verifier; the interior remains unchanged. -/
theorem block_cut {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP) (k : Nat)
    (core : Core) (b6b : Option (List UInt8)) (t : Tr) :
    jBlockVerify H J k core b6b t = (preflight J core b6b >>= fun bytes => blockTail H J k core bytes t) := by
  simp only [jBlockVerify, preflight, blockTail, bind_assoc, pure_bind]

theorem block_cut_some {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP) (k : Nat)
    (core : Core) (b6b : Option (List UInt8)) (t : Tr) (out : List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr) :
    jBlockVerify H J k core b6b t = some out ↔
      ∃ bytes, b6b = some bytes ∧ entryModel J core b6b = .ok () ∧ blockTail H J k core bytes t = some out := by
  rw [block_cut]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, preflight_some, and_assoc]

theorem countCheck_acc (acc : Acc) (expected : Nat) :
    countCheck acc.fs.length acc.hostFs.length expected = .ok () ↔
      (acc.fs ++ acc.hostFs).length = expected := by
  simp [countCheck]

theorem finishCheck_ok {α : Type} [DecidableEq α] (ic oc : Nat) (actual expected : α) :
    finishCheck ic oc actual expected = .ok () ↔ ic = 0 ∧ oc = 0 ∧ actual = expected := by
  by_cases hi : ic = 0 <;> by_cases ho : oc = 0 <;> by_cases he : actual = expected <;>
    simp [finishCheck, hi, ho, he]

end BlockChecks

#print axioms BlockChecks.pathCheck_model
#print axioms BlockChecks.entryCheck_ok
#print axioms BlockChecks.countCheck_acc
#print axioms BlockChecks.finishCheck_ok
#print axioms BlockChecks.entryModel_ok
#print axioms BlockChecks.preflight_some
#print axioms BlockChecks.block_cut_some
