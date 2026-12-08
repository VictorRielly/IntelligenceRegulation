/-
Profile J (`w16b6j-dev-v1`), the far case's query count: **IN-C's operation count at J, by closed evaluation**.

J's IN-C part is `jIncPart` of W16R2's IN-C profile `rcIncPart V 256 256` (J's two-absorb frame in place of W16R2's five
operations), at the stage IN-C verifier `shdP_incV` (`incVAt` at `lr = 2`, `elr = 3`, `q = eq = 256`; public numbers
`tiLog = 12`, `vocLog = 17`, `clog2 inEpWords = 8`, `rBits = 12`, rows `A = 41`, `H = 76`, endpoint `6`).

* `jIncLen_parts`: the part's operation count as a sum of its fields;
* `jInc_shapeLen_J`: the slot phase's count `shapeLen = (8 + 4 + 2·9) + (17 + 4 + 2·13) + (20 + 4 + 2·18) + (0 + 4 + 2·13)
  = 167`;
* **`jIncLen_J`**: `(jIncPart (rcIncPart (shdP_incV …) 256 256)).len = 602` (`pre = 12 + 15 + 167 − 3 = 191`, then `M`
  `2·4 + 69`, `A` `44 + 3 + 1 + 64`, `H` `80 + 4 + 1 + 64`, the endpoint `7 + 1 + 1 + 64`);
* **`jFarN_J`**: with the run header's `8` operations (`clsHdrOps_length`), the far case's replay count
  `1 + (8 + (2 + 602)) = 613`: the stage prover's budget is `qa + 613` (FINDING 18: `613 > 592`, so the far case's
  former per-query weight does not fit the constant margin; `FarTightJ` refines it).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the closed count; failure fixture `fxLen_fail`: at `q = 260` (one more
index-squeeze group per opening) the count is `605`, not `602` (the profile's query count is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunCoverStage
import ZK60Formal.RunShieldInstP
import ZK60Formal.JRunInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.InLenJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J.Run (jIncPart)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

/-- **A part's operation count, field by field** (`jIncPart` lowers `pre` by `3`). -/
theorem jIncLen_parts (p : RtPart) :
    (jIncPart p).len = (p.pre - 3) + (2 * p.S + 69) + (p.wA + p.gA) + (1 + p.mA) + (p.wH + p.gH) + (1 + p.mH)
      + (p.wX + p.gX) + (1 + p.mX) := by
  simp only [jIncPart, RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]

section J

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2)
  (bInRow : ℕ)

/-- IN-C's slot geometry at J. -/
theorem jInc_slots_J : (shdP_incV tag Rp embDigest embFold bInRow).geom.slots
    = [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] :=
  (shdP_incLay_nums Rp embDigest embFold).2.2.2

/-- **IN-C's slot phase at J: `167` operations.** -/
theorem jInc_shapeLen_J :
    shapeLen ((shdP_incV tag Rp embDigest embFold bInRow).bp rcCx0) 0
      (shdP_incV tag Rp embDigest embFold bInRow).geom.slots = 167 := by
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs Rp embDigest embFold
  have hep8 : clog2 (shdP_incPub Rp embDigest embFold).inEpWords = 8 := by rw [hep, shdP_clog2_256]
  have hd : ((shdP_incV tag Rp embDigest embFold bInRow).bp rcCx0).draws
      = incDraws (shdP_incPub Rp embDigest embFold) := rfl
  rw [jInc_slots_J]
  simp only [shapeLen, hd, incDraws, hep8, hti, hvoc]

/-- **IN-C'S OPERATION COUNT AT J: `602`.** -/
theorem jIncLen_J : (jIncPart (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)).len = 602 := by
  obtain ⟨-, -, -, -, hhd⟩ := shdP_incPub_logs Rp embDigest embFold
  obtain ⟨haR, hhR, -, -⟩ := shdP_incLay_nums Rp embDigest embFold
  have hsl := jInc_shapeLen_J tag Rp embDigest embFold bInRow
  have hhd' : incHeadDraws (shdP_incV tag Rp embDigest embFold bInRow).pub = 15 := hhd
  have haR' : (shdP_incV tag Rp embDigest embFold bInRow).lay.aRows = 41 := haR
  have hhR' : (shdP_incV tag Rp embDigest embFold bInRow).lay.hRows = 76 := hhR
  have hep' : (shdP_incV tag Rp embDigest embFold bInRow).geo.epRows = 6 := rfl
  rw [jIncLen_parts]
  simp only [rcIncPart, hsl, hhd', haR', hhR', hep', incAGroups, incHGroups]

/-- **The far case's replay count at J**: `1 + (|hdr| + (2 + inLen)) = 613` with the run header's `8` operations. -/
theorem jFarN_J {Hdr : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) :
    1 + ((clsHdrOf hw s).length + (2 + (jIncPart (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)).len))
      = 613 := by
  rw [jIncLen_J, clsHdrOf, clsHdrOps_length]

end J

/-! ## Non-vacuity -/

/-- The count at a part with J's fields; failure fixture at `q = 260`. -/
def fxPart (q : ℕ) : RtPart := ⟨194, 0, 4, 44, 3, (q + 3) / 4, 80, 4, (q + 3) / 4, 7, 1, (q + 3) / 4⟩

theorem fxLen_ok : (jIncPart (fxPart 256)).len = 602 := by decide

theorem fxLen_fail : (jIncPart (fxPart 260)).len ≠ 602 := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 256
  honestAccepts q := (jIncPart (fxPart q)).len = 602

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(256 : ℕ), rfl, fxLen_ok⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.InLenJ
