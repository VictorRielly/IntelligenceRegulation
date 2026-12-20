import ZK60Formal.ExecBlockFS
import ZK60Formal.JBlockVerify

set_option autoImplicit false

namespace SlotVerify.Routed

open ZK60.Exec (HIn Dig Tr)
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (selected routeOk routeCheck jSlotStep jSlotClaims)

/-- The route is checked on the definition that will drive this step. -/
def routeDefined (lane : Option Lane) (df : SlotDef) : Except String Unit :=
  match lane with
  | none => .ok ()
  | some ln =>
    if routeOk ln df.tabs then .ok () else .error "joint boundary: unexpected block terminal layout"

/-- At the successful builder boundary, the route check, shared step, and claim
walk use the same definition on the same ordered draws. -/
theorem step_of_definition (H : HIn → Dig) (P : BlockParams) (k s : Nat) (hist : Hist)
    (proof : SlotProof) (acc : Acc) (t : Tr) (df : SlotDef)
    (defined : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df) :
    jSlotStep H P k s hist proof acc t = (do
      routeDefined (selected k s) df
      let (r, acc', t') ← slotStep H P s hist proof acc t
      let (cl, records) ← jSlotClaims P (selected k s) r.rho r.es r.terms df.tabs 0 acc.claims []
      pure (r, { acc' with claims := cl }, records, t')) := by
  have route : routeCheck H P k s hist t = routeDefined (selected k s) df := by
    unfold routeCheck routeDefined
    cases selected k s <;> simp [defined]
  unfold jSlotStep
  rw [route]
  cases checked : routeDefined (selected k s) df with
  | error reason => rfl
  | ok passed =>
    cases checkedSlot : slotStep H P s hist proof acc t with
    | error reason => rfl
    | ok accepted =>
      obtain ⟨r, acc', t'⟩ := accepted
      obtain ⟨_, _, _, _, _, same, _, _, _⟩ := slotStep_ok H P s hist proof acc t r acc' t' checkedSlot
      simp only [Bind.bind, Except.bind, same, defined]

/-- If the builder refuses, neither the route check nor the slot computation
continues beyond that definition. -/
theorem step_of_refused_definition (H : HIn → Dig) (P : BlockParams) (k s : Nat) (hist : Hist)
    (proof : SlotProof) (acc : Acc) (t : Tr) (reason : String)
    (refused : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .error reason) :
    jSlotStep H P k s hist proof acc t = .error reason := by
  unfold jSlotStep routeCheck
  cases selected k s <;> simp [slotStep, refused, Bind.bind, Except.bind]

end SlotVerify.Routed

#print axioms SlotVerify.Routed.step_of_definition
#print axioms SlotVerify.Routed.step_of_refused_definition
