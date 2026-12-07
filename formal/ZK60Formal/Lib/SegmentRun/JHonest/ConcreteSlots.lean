/-
Use the installed circuit's `define` and `df.poly` to produce the real
masked sumcheck scalar and round messages, not a free strategy. On the
selected lane the polynomial reads the same terminal formula as the
wire writer, including its consumed J pair, rather than a legacy
endpoint mask table. The ordinary claims still read their own tables.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
import ZK60Formal.HonestOpenM
import ZK60Formal.RunStgAlgPoly
import ZK60Formal.SlotPolyInstMask

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ConcreteSlots

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Circuit (GF)
open ZK60.HonestClassify (SlotData slotN slotD polySlotData ofK)
open ZK60.Sound (cubeSum)
open ZK60.ProtocolClassify (stgPrivVals stgWords)
open ZK60.HonestOpen (MTable pairK)

/-- The private-word ordinal counts neither public tables nor equality
tables. A width/length refusal remains the selected slot's responsibility. -/
def patchSelected (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2)
    (tabs : List Tab) (rho es words : List Fp2) : List Fp2 :=
  match sel with
  | none => words
  | some lane =>
    match OwnedSlot.selectedPrivate lane 0 tabs with
    | none => words
    | some (idx, p) =>
      match OwnedSlot.terminalFor (plane lane) p rho es with
      | none => words
      | some t => words.set idx (t.value pair)

theorem patchSelected_idempotent (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2)
    (tabs : List Tab) (rho es words : List Fp2) :
    patchSelected sel plane pair tabs rho es (patchSelected sel plane pair tabs rho es words) =
      patchSelected sel plane pair tabs rho es words := by
  cases sel with
  | none => rfl
  | some lane =>
    unfold patchSelected
    cases hp : OwnedSlot.selectedPrivate lane 0 tabs with
    | none => simp [hp]
    | some a =>
      obtain ⟨i, p⟩ := a
      cases ht : OwnedSlot.terminalFor (plane lane) p rho es with
      | none => simp [hp, ht]
      | some t => simp [hp, ht, List.set_set]

section Polynomial
variable {K : Type} [Field K] [Algebra GF K] (U : K)
variable (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

noncomputable def committedMaskWords (M : MTable) (s j : ℕ) : K := (pairK U M (2 * s) (2 * s + 1)).eval (algebraMap GF K (rootFp 9).toGF ^ j)

/-- `assign` supplies the ordinary A/H and token table reads for the
current transcript history. The only redirected terminal is the one
named by the native selected slot schedule. -/
noncomputable def privateWords (P : BlockParams) (assign : Block.Cm → Block.ZClaim → K)
    (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (df : SlotDef) (rho es : List Fp2) : List Fp2 :=
  patchSelected sel plane pair df.tabs rho es (stgPrivVals U hbij P assign rho es df.tabs)

noncomputable def slotPolynomial (P : BlockParams) (assign : Block.Cm → Block.ZClaim → K)
    (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (s : ℕ) (df : SlotDef)
    (x : Fin (slotN P s) → K) : K :=
  let words := stgWords U hbij x
  let n := (slotShape P s).1
  let rho := words.take n
  let es := words.drop n
  match tabVals (oneMinusProd es) rho (privateWords U hbij P assign sel plane pair df rho es) df.tabs 0 with
  | .ok vals => (df.poly vals).toK U
  | .error _ => 0

/-- Reuse the W16R2 honest scalar convention and generic sumcheck
round writer, but with the circuit polynomial on J's routed source
cells. Public/equality tables and the committed M mask are unchanged. -/
noncomputable def slotData (P : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → K)
    (select : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (pair : Fp2) : SlotData P :=
  let mask := fun s => ZK60.Exec.Link.maskPoly (committedMaskWords U M) s (slotN P s) (slotD P s)
  let G := fun s => cubeSum (mask s)
  let poly := fun s hist df => slotPolynomial U hbij P (assign hist) (select s) plane pair s df
  polySlotData P U hbij
    (fun s hist acc df c => ofK U hbij <| match P.kind s with
      | .standalone => c.toK U * G s
      | .priv => cubeSum (poly s hist df) + c.toK U * G s
      | .host => c.toK U * G s - (df.hosted.map fun hk =>
          hk.2.toK U * (acc.cs.getD hk.1 Fp2.zero).toK U * G hk.1).sum)
    (fun s hist _ df c x => poly s hist df x + c.toK U * mask s x)
    (fun s hist _ df _ point =>
      let n := (slotShape P s).1
      privateWords U hbij P (assign hist) (select s) plane pair df (point.take n) (point.drop n))

end Polynomial

/-- Recover the data from the prepared source at the deployed schedule's
site. Successful `LivePairs.take` has this exact same ordinal. -/
def scheduledPlane (source : PreparedPairSource) (stage : Stage) (ln : Lane) : List Fp :=
  match stage.site ln with
  | none => []
  | some site => OwnedSlot.sourcePlane source site

theorem scheduledPlane_agrees (src : PreparedPairSource) (st : Stage) (ln : Lane) (p q : LivePairs) (x : Fp2)
    (ha : p.agrees src) (ht : p.take st ln = some (x, q)) :
    scheduledPlane src st ln = OwnedSlot.sourcePlane src p.next := by
  simp only [scheduledPlane, (LivePairs.take_from_source src p q st ln x ha ht).1]

private def fixture (x : UInt64) : List Fp2 :=
  let h := histOf Fp2.zero Fp2.zero Fp2.zero []
  let p := StageSlot.fixtureParams
  let t := (p.define 0 h []).toOption.map SlotDef.tabs |>.getD []
  patchSelected (some .output) (fun _ => [Fp.new 5]) (Fp2.fromBase (Fp.new x)) t [] [Fp2.fromBase (Fp.new 2)] [Fp2.zero]

set_option maxRecDepth 8192 in
theorem circuitSelected_fixture : fixture 3 = [Fp2.one] ∧ fixture 5 = [Fp2.fromBase (Fp.new 5)] := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := UInt64
  premises x := x = 3
  honestAccepts x := fixture x = [Fp2.one]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(3 : UInt64), rfl, circuitSelected_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.ConcreteSlots
