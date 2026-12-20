import SlotRoutedModel
import SlotWholeRefinement

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Fp2)
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (ioLane recordOf routeOk jSlotClaims)
open SlotVerify.Accumulate (privateTables)
open SlotVerify.Whole (modelDefinition DefinitionMatches)

/-- The native builder is consulted only on the words that this call draws. -/
def BuilderAgreesOnDraws {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (P : BlockParams) (entry : slot_step.Entry) (hist : Hist) (before : Transcript) : Prop :=
  ∀ words after, slot_step.definition_draws hashFn before hash entry.draw_count = ok (words, after) →
    ∃ result, builderFn.define builder entry.slot words.deref = ok result ∧
      DefinitionMatches P entry.slot.val hist (SlotIrEval.values words.deref) (modelDefinition names result)

def wanted (lane : Lane) (table : Priv) : Bool := decide (ioLane table.cm = some lane)

def wrongLane (lane : Lane) (table : Priv) : Bool :=
  match ioLane table.cm with
  | some other => decide (other ≠ lane)
  | none => false

def privateRouteOk (lane : Lane) (tables : List Priv) : Bool :=
  decide ((tables.filter (wanted lane)).length = 1) && !tables.any (wrongLane lane)

private theorem wanted_count (lane : Lane) (tabs : List Tab) :
    (tabs.filter (fun
      | .priv p => decide (ioLane p.cm = some lane)
      | _ => false)).length = ((privateTables tabs).filter (wanted lane)).length := by
  induction tabs with
  | nil => rfl
  | cons head tail ih =>
    have earlier := ih
    unfold privateTables at earlier
    cases head with
    | eq | pub => simpa [privateTables, List.filter_cons] using earlier
    | priv p =>
      by_cases found : ioLane p.cm = some lane <;> simp [privateTables, wanted, found, earlier]

private theorem wrong_lane_any (lane : Lane) (tabs : List Tab) :
    (tabs.any (fun
      | .priv p => wrongLane lane p
      | _ => false)) = (privateTables tabs).any (wrongLane lane) := by
  induction tabs with
  | nil => rfl
  | cons head tail ih =>
    have earlier := ih
    unfold privateTables at earlier
    cases head <;> simp [privateTables, List.any_cons, earlier]

theorem routeOnPrivate (lane : Lane) (tabs : List Tab) :
    routeOk lane tabs = privateRouteOk lane (privateTables tabs) := by
  exact congrArg₂ (fun count wrong => decide (count = 1) && !wrong)
    (wanted_count lane tabs) (wrong_lane_any lane tabs)

def claimsPrivate (P : BlockParams) (lane : Option Lane) (rho es terms : List Fp2) :
    List Priv → Nat → Claims4 → List (Lane × TermClaim) → Except String (Claims4 × List (Lane × TermClaim))
  | [], _, claims, records => .ok (claims, records)
  | table :: rest, offset, claims, records =>
    let point := claimPoint table rho
    let cd := oneMinusProd es
    let cm := maskCoef es table.extRound
    let value := terms.getD offset Fp2.zero
    let deeper := fun claims records => claimsPrivate P lane rho es terms rest (offset + 1) claims records
    let ordinary := fun _ : Unit => deeper (claims.push table.cm (buildClaim P table point cd cm value)) records
    match lane with
    | none => ordinary ()
    | some chosen =>
      if ioLane table.cm = some chosen then
        match recordOf table point cd cm value with
        | some record => deeper claims (records ++ [(chosen, record)])
        | none => .error "joint boundary: terminal record"
      else ordinary ()

theorem claimsOnPrivate (P : BlockParams) (lane : Option Lane) (rho es terms : List Fp2)
    (tabs : List Tab) (offset : Nat) (claims : Claims4) (records : List (Lane × TermClaim)) :
    jSlotClaims P lane rho es terms tabs offset claims records =
      claimsPrivate P lane rho es terms (privateTables tabs) offset claims records := by
  induction tabs generalizing offset claims records with
  | nil => rfl
  | cons table rest ih =>
    cases table with
    | eq => exact ih offset claims records
    | pub => exact ih offset claims records
    | priv p =>
      have peel : privateTables (.priv p :: rest) = p :: privateTables rest := rfl
      rw [peel]
      cases lane with
      | none => exact ih _ _ _
      | some chosen =>
        by_cases found : ioLane p.cm = some chosen
        · simp only [jSlotClaims, claimsPrivate, found, ↓reduceIte]
          cases recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
              (terms.getD offset Fp2.zero) <;> simp only [ih]
        · simp only [jSlotClaims, claimsPrivate, found, ↓reduceIte, ih]

end SlotVerify.Routed

#print axioms SlotVerify.Routed.routeOnPrivate
#print axioms SlotVerify.Routed.claimsOnPrivate
