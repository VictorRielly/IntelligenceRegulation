/-
FINDING 13 (ii) of the J8 lane record: **the slot prover does not read the opening-check fields.**

For a SYMBOLIC block parameter record `Q`, `swapV Q m c p` replaces its three opening-check fields (`maskVerify`,
`checkOpening`, `pcsVerify`). Every slot-prover function the IN-C sample clause reads (`jStRoute`, `slotProve`,
`jStSlotProve`, `ownSlotData`, `checkSelected`, `OwnedSlot.proveFromPrepared`, `OwnedSchedule.advance`, `proveLoop`,
`proveSlotCursor`, `EdgeArithmetic`, `LoopArithmetic`, `ConcreteSlots.slotData`) takes the same value at `swapV Q m c p`
as at `Q`, with the slot data re-typed by `swapCast` (`SlotData` depends on its record only through `slotN`, which reads
`geom`). Each equation is stated and proved at a symbolic record, so no concrete stage record ever meets another in a
definitional-equality check (the FINDING 13 hazard rule); the concrete records enter only through single-sided
normal-form lemmas elsewhere.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a concrete record the swap changes the `maskVerify` field (a fixture
where it refuses where the original accepted) while `slotShape` is unchanged; failure control: the swapped and
original `maskVerify` differ at the fixture.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base
import ZK60Formal.Lib.SegmentRun.JHonest.ConcreteSlots

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestClassify (SlotData slotProve SlotSum)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- `Q` with its three opening-check fields replaced. -/
def swapV (Q : BlockParams)
    (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) : BlockParams :=
  { Q with maskVerify := m, checkOpening := c, pcsVerify := p }

section Swap

variable {Q : BlockParams}
  (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
  (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- Re-type slot data along the swap (`SlotData` reads its record only through `slotN`). -/
def swapCast (D : SlotData Q) : SlotData (swapV Q m c p) := ⟨D.scalar, D.strat, D.terms⟩

theorem atLog_swap (e : ℕ) : StageV.atLog (swapV Q m c p) e = swapV (StageV.atLog Q e) m c p := rfl

theorem atLog_swap_define (e : ℕ) : (StageV.atLog (swapV Q m c p) e).define = (StageV.atLog Q e).define := rfl

theorem atLog_swap_draws (e : ℕ) : (StageV.atLog (swapV Q m c p) e).draws = (StageV.atLog Q e).draws := rfl

theorem atLog_swap_slotShape (e s : ℕ) : slotShape (StageV.atLog (swapV Q m c p) e) s = slotShape (StageV.atLog Q e) s :=
  rfl

theorem atLog_swap_slotD (e s : ℕ) :
    ZK60.HonestClassify.slotD (StageV.atLog (swapV Q m c p) e) s = ZK60.HonestClassify.slotD (StageV.atLog Q e) s := rfl

theorem slotDefChecks_swap (s : ℕ) (acc : Acc) (df : SlotDef) :
    slotDefChecks (swapV Q m c p) s acc df = slotDefChecks Q s acc df := rfl

theorem slotClaims_swap (rho es terms : List Fp2) :
    ∀ (ts : List Tab) (k : ℕ) (cl : Claims4),
      slotClaims (swapV Q m c p) rho es terms ts k cl = slotClaims Q rho es terms ts k cl
  | [], _, _ => rfl
  | .priv pr :: ts, k, cl => by
    simp only [slotClaims]
    exact slotClaims_swap rho es terms ts (k + 1) _
  | .pub _ :: ts, k, cl => by simp only [slotClaims]; exact slotClaims_swap rho es terms ts k cl
  | .eq _ _ :: ts, k, cl => by simp only [slotClaims]; exact slotClaims_swap rho es terms ts k cl

theorem jSlotClaims_swap (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (ts : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)),
      jSlotClaims (swapV Q m c p) sel rho es terms ts k cl rs = jSlotClaims Q sel rho es terms ts k cl rs
  | [], _, _, _ => rfl
  | .priv pr :: ts, k, cl, rs => by
    cases sel with
    | none => simp only [jSlotClaims]; exact jSlotClaims_swap none rho es terms ts (k + 1) _ rs
    | some ln =>
      simp only [jSlotClaims]
      split
      · split
        · exact jSlotClaims_swap (some ln) rho es terms ts (k + 1) cl _
        · rfl
      · exact jSlotClaims_swap (some ln) rho es terms ts (k + 1) _ rs
  | .pub _ :: ts, k, cl, rs => by simp only [jSlotClaims]; exact jSlotClaims_swap sel rho es terms ts k cl rs
  | .eq _ _ :: ts, k, cl, rs => by simp only [jSlotClaims]; exact jSlotClaims_swap sel rho es terms ts k cl rs

theorem slotAcc_swap (s : ℕ) (acc : Acc) (df : SlotDef) (a b g : Fp2) (r t : List Fp2) :
    slotAcc (swapV Q m c p) s acc df a b g r t = slotAcc Q s acc df a b g r t := by
  simp only [slotAcc, slotClaims_swap]; rfl

variable (H : HIn → Dig)

theorem jStRoute_swap (sel : Option Lane) (s : ℕ) (hist : Hist) (t : Tr) :
    jStRoute H (swapV Q m c p) sel s hist t = jStRoute H Q sel s hist t := rfl

theorem slotProve_swap (D : SlotData Q) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) :
    slotProve H (swapV Q m c p) (swapCast m c p D) s hist acc t = slotProve H Q D s hist acc t := by
  unfold slotProve; simp only [slotAcc_swap]; rfl

theorem jStSlotProve_swap (D : SlotData Q) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) :
    jStSlotProve H (swapV Q m c p) (swapCast m c p D) sel s hist acc t = jStSlotProve H Q D sel s hist acc t := by
  unfold jStSlotProve; simp only [slotProve_swap, jSlotClaims_swap, jStRoute_swap]; rfl

theorem ownSlotData_swap (D : Fp2 → SlotData Q) (lane : Lane) (plane : List Fp) (pair : Fp2) :
    OwnedSlot.ownSlotData (swapV Q m c p) (fun z => swapCast m c p (D z)) lane plane pair =
      swapCast m c p (OwnedSlot.ownSlotData Q D lane plane pair) := rfl

theorem checkSelected_swap (plane : List Fp) (pair : Fp2) (lane : Lane) (s : ℕ) (hist : Hist)
    (r : OwnedSlot.SlotRun) :
    OwnedSlot.checkSelected (swapV Q m c p) plane pair lane s hist r =
      OwnedSlot.checkSelected Q plane pair lane s hist r := rfl

theorem proveOwnedSlot_swap (D : Fp2 → SlotData Q) (plane : List Fp) (stage : Stage)
    (lane : Lane) (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) :
    OwnedSlot.proveOwnedSlot H (swapV Q m c p) (fun z => swapCast m c p (D z)) plane stage lane s hist acc tr
      pairs census =
      OwnedSlot.proveOwnedSlot H Q D plane stage lane s hist acc tr pairs census := by
  unfold OwnedSlot.proveOwnedSlot
  simp only [ownSlotData_swap, jStSlotProve_swap, checkSelected_swap]

theorem proveFromPrepared_swap (D : Fp2 → SlotData Q) (prepared : PreparedPairSource) (stage : Stage)
    (lane : Lane) (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) :
    OwnedSlot.proveFromPrepared H (swapV Q m c p) (fun z => swapCast m c p (D z)) prepared stage lane s hist acc tr
      pairs census =
      OwnedSlot.proveFromPrepared H Q D prepared stage lane s hist acc tr pairs census := by
  unfold OwnedSlot.proveFromPrepared; exact proveOwnedSlot_swap m c p H D _ stage lane s hist acc tr pairs census

section Loop

variable (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2)

/-- Re-type a slot-data family along the swap. -/
abbrev swapFam (D : (s : ℕ) → Fp2 → SlotData (StageV.atLog Q (elog s))) :
    (s : ℕ) → Fp2 → SlotData (StageV.atLog (swapV Q m c p) (elog s)) :=
  fun s z => swapCast m c p (D s z)

variable (D : (s : ℕ) → Fp2 → SlotData (StageV.atLog Q (elog s)))

theorem advance_swap (s : ℕ) (cur : SlotCursor) :
    OwnedSchedule.advance H (swapV Q m c p) elog sel (swapFam m c p elog D) prepared stage b g a s cur =
      OwnedSchedule.advance H Q elog sel D prepared stage b g a s cur := by
  unfold OwnedSchedule.advance
  cases sel s with
  | none => exact congrArg (fun x => Except.map _ x) (jStSlotProve_swap m c p H (D s Fp2.zero) none s _ _ _)
  | some lane =>
    exact congrArg (fun x => Except.map _ x) (proveFromPrepared_swap m c p H (D s) prepared stage lane s _ _ _ _ _)

theorem proveLoop_swap : ∀ (n s : ℕ) (cur : SlotCursor),
    OwnedSchedule.proveLoop H (swapV Q m c p) elog sel (swapFam m c p elog D) prepared stage b g a n s cur =
      OwnedSchedule.proveLoop H Q elog sel D prepared stage b g a n s cur
  | 0, _, _ => rfl
  | n + 1, s, cur => by
    simp only [OwnedSchedule.proveLoop, advance_swap, proveLoop_swap n]

theorem proveSlotCursor_swap : ∀ (n s : ℕ) (cur : SlotCursor),
    InstalledCover28Base.proveSlotCursor H (swapV Q m c p) elog sel (swapFam m c p elog D) prepared stage b g a n s cur =
      InstalledCover28Base.proveSlotCursor H Q elog sel D prepared stage b g a n s cur
  | 0, _, _ => rfl
  | n + 1, s, cur => by
    simp only [InstalledCover28Base.proveSlotCursor, advance_swap, proveSlotCursor_swap n]

variable {K : Type} [Field K] [Algebra GF K] (U : K)

theorem edgeArithmetic_swap (s : ℕ) (cur : SlotCursor) :
    OwnedSchedule.EdgeArithmetic H (swapV Q m c p) elog sel (swapFam m c p elog D) prepared stage b g a U s cur ↔
      OwnedSchedule.EdgeArithmetic H Q elog sel D prepared stage b g a U s cur := Iff.rfl

theorem loopArithmetic_swap : ∀ (n s : ℕ) (cur : SlotCursor),
    OwnedSchedule.LoopArithmetic H (swapV Q m c p) elog sel (swapFam m c p elog D) prepared stage b g a U n s cur ↔
      OwnedSchedule.LoopArithmetic H Q elog sel D prepared stage b g a U n s cur
  | 0, _, _ => Iff.rfl
  | n + 1, s, cur => by
    simp only [OwnedSchedule.LoopArithmetic, edgeArithmetic_swap, advance_swap, loopArithmetic_swap n]

end Loop

theorem stgPrivVals_swap {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (cs : Block.Cm → Block.ZClaim → K) (rho es : List Fp2) :
    ∀ ts : List Tab, ZK60.ProtocolClassify.stgPrivVals U hbij (swapV Q m c p) cs rho es ts =
      ZK60.ProtocolClassify.stgPrivVals U hbij Q cs rho es ts
  | [] => rfl
  | .priv pr :: ts => by
    simp only [ZK60.ProtocolClassify.stgPrivVals, stgPrivVals_swap U hbij cs rho es ts]; rfl
  | .pub _ :: ts => by
    simp only [ZK60.ProtocolClassify.stgPrivVals]; exact stgPrivVals_swap U hbij cs rho es ts
  | .eq _ _ :: ts => by
    simp only [ZK60.ProtocolClassify.stgPrivVals]; exact stgPrivVals_swap U hbij cs rho es ts

theorem slotData_swap {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (assign : Hist → Block.Cm → Block.ZClaim → K)
    (select : ℕ → Option Lane) (plane : Lane → List Fp) (M : ZK60.HonestOpen.MTable) (pair : Fp2) :
    ConcreteSlots.slotData U hbij (swapV Q m c p) assign select plane M pair =
      swapCast m c p (ConcreteSlots.slotData U hbij Q assign select plane M pair) := by
  unfold ConcreteSlots.slotData ConcreteSlots.slotPolynomial ConcreteSlots.privateWords
  simp only [stgPrivVals_swap]
  rfl

end Swap

/-! ## Non-vacuity -/

/-- A mask check that accepts every opening. -/
def maskAcc : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr :=
  fun _ _ _ _ t => .ok t

/-- A mask check that refuses every opening. -/
def maskRef : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr :=
  fun _ _ _ _ _ => .error "refused"

/-- Non-vacuity. Fixture: a slot index; premise: it is slot `3`; conclusion: at every record `Q` the swap to the
accepting mask check and to the refusing one leaves the routing check and the schedule checks of that slot unchanged,
while (failure control) the two swapped records' `maskVerify` fields differ at every input. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 3
  honestAccepts n := ∀ (Q : BlockParams) (H : HIn → Dig) (sel : Option Lane) (hist : Hist) (t : Tr) (acc : Acc)
      (df : SlotDef),
    jStRoute H (swapV Q maskAcc Q.checkOpening Q.pcsVerify) sel n hist t =
        jStRoute H (swapV Q maskRef Q.checkOpening Q.pcsVerify) sel n hist t ∧
      slotDefChecks (swapV Q maskAcc Q.checkOpening Q.pcsVerify) n acc df =
        slotDefChecks (swapV Q maskRef Q.checkOpening Q.pcsVerify) n acc df ∧
      ∀ (d : Dig) (o : Block.MaskOpening),
        (swapV Q maskAcc Q.checkOpening Q.pcsVerify).maskVerify H d [] o t ≠
          (swapV Q maskRef Q.checkOpening Q.pcsVerify).maskVerify H d [] o t

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(3 : ℕ), rfl, fun Q H sel hist t acc df => ⟨?_, ?_, fun d o => ?_⟩⟩
  · rw [jStRoute_swap, jStRoute_swap]
  · rw [slotDefChecks_swap, slotDefChecks_swap]
  · change (Except.ok t : Except String Tr) ≠ Except.error "refused"
    intro h; cases h

end ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ
