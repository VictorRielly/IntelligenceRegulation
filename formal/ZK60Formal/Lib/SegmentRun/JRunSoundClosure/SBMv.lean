/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `M` window core, part 5: **`M`'s window cover generic in
the later chain, the leaf rule and the column extractor** (twin of `WinCv.mCover`).

* **`EvMJFG`** (twin of `WinBF.EvMJF`): `SBMj.EvMJG` at the block prover, the slots' squeeze count as the shape's, and no
  item of J's run through `M` rekey-shaped; `evMJFG_v1` (`= EvMJF` at `cxV1`);
* **`mCoverG`**: on an acceptance at `SBVer.JAccWG LC` with `M`'s check `maskFieldR lr`, `M` false of the table `msX`
  reads (`SWExt.colsG cx` at the statement's cut) gives `EvMJFG` or the extraction failure `Xm` (given the link
  `SBMc.MExtL`; at S `SBMs.mExtL_S` with `Xm := SBMs.EvXJS`, at v1 `SBMc.mExtL_v1` with `Xm := JBlockM.EvXJ`).

Named premises: `mCover`'s (`hPm` at `maskFieldR lr`, `hgt`, `hgeomL`, `hms` at `colsG cx`, `hdec`, `hsq` at
`JBlockAccG LC`, `hlab`) and the link `hext`; none carries a conclusion. No probability bound; the constant is
untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinCv`'s (no item of `[absorb, squeeze]` is rekey-shaped under the empty
rekey predicate; failure fixture: under the full one a 32-byte absorb is).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMv

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxV1 colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj (EvMJG evMJG_v1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMc (MExtL jm_coverG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF (EvMJF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open scoped ENNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (cx : ColEx L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s bad event on the forest at the extractor `cx`** (twin of `WinBF.EvMJF`). -/
def EvMJFG (R : List UInt8 → Bool) (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  EvMJG U hbij pr L cx key domain hs hL A G
    ∧ Link.fullSq J.P 0 (A.run G).2.slots = Link.shapeSq J.P 0 J.P.geom.slots
    ∧ ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (A.run G))), ¬ rekeyShaped R t

theorem evMJFG_v1 (h64 : 64 ≤ L) (R : List UInt8 → Bool) (A : OC (QB L) Dig JOut) (G : QB L → Dig) :
    EvMJFG U hbij pr L (cxV1 pr.tag L h64) key domain hs hL R A G = EvMJF U hbij pr L h64 key domain hs hL R A G := by
  unfold EvMJFG EvMJF
  rw [evMJG_v1]

/-- **`M`'S WINDOW COVER AT ANY LATER CHAIN, LEAF RULE AND EXTRACTOR** (twin of `WinCv.mCover`). -/
theorem mCoverG (hU : U ^ 2 = algebraMap GF K 7) (LC : (HIn → Dig) → LaterCh) (lr : LeafRule) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (k : ℕ) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (colsG cx pr.S cu.2.1 rt.2.1) ts)
    (A : OC (QB L) Dig JOut) (Xm : (QB L → Dig) → Prop) (hext : MExtL lr cx pr.tag pr.S key domain hs hL A Xm)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain J k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hsq : ∀ G : QB L → Dig, JBlockAccG LC key domain J k pr.hdrLen G (A.run G) →
      Link.sqN (A.run G).1.1 = pr.hdrSq)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (A.run G)) → R l = false)
    (hev : ∃ bga rs acc, JAccWG LC key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)) :
    EvMJFG U hbij pr L cx key domain hs hL R A G ∨ Xm G := by
  obtain ⟨bga, rs, acc, hw, hnm⟩ := hev
  rcases jm_coverG U hU hbij LC lr cx pr hL20 hL64 key domain hs hL k hPm hgt hgeomL msX hms A Xm hext hdec hsq G
    ⟨bga, rs, acc, hw, hnm⟩ with h | h
  · exact Or.inl ⟨h, (Link.slots_shape J.P ((A.run G).1.1, (A.run G).2) (hdec G hw.1).2 hgt).2,
      noRekey R 0 _ hlab⟩
  · exact Or.inr h

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := WinCv.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := WinCv.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMv
