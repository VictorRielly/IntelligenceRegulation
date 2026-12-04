/-
J8's honest slot adapter for IN-C and OUT-C. Use the existing arithmetic
prover and J's actual routing, record extraction, and claim update.
-/
import ZK60Formal.Lib.SegmentRun.JHonest
import ZK60Formal.JRunStage
import ZK60Formal.StageVerifyExecComplete

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest

open ZK60.Exec ZK60.J
open ZK60.Exec.Block ZK60.HonestClassify ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)

section HonestStageSlot

variable (H : HIn → Dig) (P : BlockParams)

/-- Prove a J stage slot with the shared arithmetic prover but J's actual
routing and claim transition. The selected lane exits as a census record,
not as a pending independent boundary opening. This function does not
prove or verify a wire frame, or sample the census pair. -/
def jStSlotProve (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) :
    Except Unit (SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr) :=
  match jStRoute H P sel s hist t with
  | .error _ => .error ()
  | .ok _ =>
    match slotProve H P D s hist acc t with
    | .error _ => .error ()
    | .ok (sp, r, acc', t') =>
      match P.define s hist r.draws with
      | .error _ => .error ()
      | .ok df =>
        match jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims [] with
        | .error _ => .error ()
        | .ok (cl, new) => .ok (sp, r, { acc' with claims := cl }, new, t')

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- The prover's slot, under its local arithmetic premise, has exactly
the verifier's claims, selected records, and ending transcript. -/
theorem jStSlotStep_of_prove (hU : U ^ 2 = algebraMap GF K 7)
    (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (sp : SlotProof) (r : SlotRec) (acc' : Acc) (new : List (Lane × TermClaim)) (t' : Tr)
    (hd : 1 ≤ slotD P s) (hdp : slotD P s < gP)
    (hsum : ∀ df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df →
      SlotSum P U D s hist acc df (slotC H P s t))
    (hp : jStSlotProve H P D sel s hist acc t = .ok (sp, r, acc', new, t')) :
    jStSlotStep H P sel s hist sp acc t = .ok (r, acc', new, t') := by
  unfold jStSlotProve at hp
  split at hp
  · cases hp
  · rename_i u hroute
    cases u
    split at hp
    · cases hp
    · rename_i sp₁ r₁ a₁ t₁ hslot
      split at hp
      · cases hp
      · rename_i df hdf
        split at hp
        · cases hp
        · rename_i cl found hclaims
          have hstep := slotStep_of_prove H P U hU D s hist acc t sp₁ r₁ a₁ t₁ hd hdp hsum hslot
          cases hp
          simp [jStSlotStep, hroute, hstep, hdf, hclaims, Bind.bind, Except.bind, pure, Except.pure]

end HonestStageSlot

namespace StageSlot

/-- Closed diagnostic oracle with Fp2 challenge (2, 0). Not an entropy
source or an oracle assumption for the installed protocol. -/
def fixtureHash : HIn → Dig := fun _ =>
  ⟨2 :: List.replicate 31 0, by decide⟩

def fixtureStart : Tr := Tr.new fixtureHash []

/-- A single private output table, one extension round, and a zero
arithmetic relation. Only the slot is exercised, not the opening callbacks. -/
def fixtureParams : BlockParams where
  geom := ⟨[(0, 1, 1)], [1], 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
  logCols := 0
  endpointLogN := 0
  aRows := 0
  hRows := 0
  aPath := 0
  hPath := 0
  maskPath := 0
  preChecks := .ok ()
  kind _ := .priv
  name _ := "J stage diagnostic slot"
  draws _ := 0
  define _ _ _ := .ok ⟨[.priv ⟨.out, [(0, Fp2.one)], 0, [], 0, 0⟩], fun _ => Fp2.zero, []⟩
  nFunctionals := 0
  logupSumClaim := ⟨[], Fp2.zero⟩
  maskVerify _ _ _ _ _ := .error "not part of the slot fixture"
  checkOpening _ _ _ _ := .error "not part of the slot fixture"
  pcsVerify _ _ _ _ _ _ := .error "not part of the slot fixture"

private def zeroRounds : (n : ℕ) → WProver n
  | 0 => PUnit.unit
  | n + 1 => ([Fp2.zero, Fp2.zero], fun _ => zeroRounds n)

def fixtureData : SlotData fixtureParams where
  scalar _ _ _ _ _ := Fp2.zero
  strat s _ _ _ _ := zeroRounds (slotN fixtureParams s)
  terms _ _ _ _ _ _ := [Fp2.zero]

/-- The nonzero data coefficient is 1 - 2 and the mask coefficient is 2. -/
def fixtureRecord : TermClaim := ⟨0, 0, (gP - 1, 0), [], (2, 0), (0, 0)⟩

private def fixtureHistory := histOf Fp2.zero Fp2.zero Fp2.zero []

private def fixtureRead (lane : Lane) : Option (List (Lane × TermClaim)) :=
  match jStSlotProve fixtureHash fixtureParams fixtureData (some lane) 0 fixtureHistory {} fixtureStart with
  | .error _ => none
  | .ok (sp, _, _, found, _) =>
    match jStSlotStep fixtureHash fixtureParams (some lane) 0 fixtureHistory sp {} fixtureStart with
    | .error _ => none
    | .ok (_, _, actual, _) => if actual = found then some actual else none

set_option maxRecDepth 4096 in
theorem fixture_accepts_output : fixtureRead .output = some [(.output, fixtureRecord)] := by decide

theorem fixture_refuses_wrong_lane : fixtureRead .input = none := by decide

/-- The single-slot prover and the actual verifier both reach the same
nonempty list of routed records. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Lane
  premises lane := lane = .output
  honestAccepts lane := fixtureRead lane = some [(.output, fixtureRecord)]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨.output, rfl, fixture_accepts_output⟩

end StageSlot

end ZK60.Lib.SegmentRun.JHonest
