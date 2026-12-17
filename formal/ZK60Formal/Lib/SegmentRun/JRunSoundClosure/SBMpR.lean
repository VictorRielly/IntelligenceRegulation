/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 3 (ruling (a) on FINDING
J7b-blk1), `M`, part 2: **`M`'s cut root is the mask root, and it is absorbed in the block prover's log**, the input
`hMr` of `SBMpP.cbM_coverGP` from the run's own facts.

* **`absM_acc`**: on an acceptance at `JAccWG LC` with `M`'s check `maskFieldR lr` (canonical, shaped core, the
  header's squeeze count), the statement `chJ.take aM` absorbs the core's MASK ROOT at entry `hdrLen + 6`
  (`SBMj.run_accJG`'s chain, `rootsAtJ_trace`; no log is read);
* **`hMr_of`**: so `hMr` holds whenever the core's roots are absorbed in the prover's log (`SWIoP.RtAbs`; at S
  `SWRtS.hRt_S` on every accepted run).

Named inputs, none a conclusion: the acceptance and the core facts (at S `SBDc.hdecS_bi`, `SBHs2.hsqS_bi`), and the
absorption `RtAbs` (at S `SWRtS.hRt_S`). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWIoP`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMj
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMpR

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj
open scoped ENNReal

variable {L : ℕ} (LC : (HIn → Dig) → LaterCh) (lr : LeafRule)

/-- **`M`'s cut root on an accepted run is the core's mask root** (module header). -/
theorem absM_acc {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (G : QB L → Dig) (o : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k pr.hdrLen G o bga rs acc) (hcs : CoreCanon o.2 ∧ CoreShape J.P.geom o.2)
    (hsq : Link.sqN o.1.1 = pr.hdrSq) :
    absAt ((chJ pr L key domain hs hL G o).take pr.aM) (pr.hdrLen + 3 + 3) = some o.2.maskRoot.toList := by
  obtain ⟨tM, tA, R⟩ := run_accJG LC pr lr hL20 hL64 key domain hs hL k hPm hgt hgeomL G o bga rs acc hw hcs hsq
  have hlen : o.1.1.length = pr.hdrLen := hw.1.1
  have hroots := rootsAtJ_trace (liftH G) J.srcA J.srcH o.2 o.1.1 (fullOps J.P 0 o.2.slots)
    (Tr.newKeyed (liftH G) domain key)
  simp only [rootsAtJ, rootsOf, hlen, Prod.mk.injEq] at hroots
  have htkM : (chJ pr L key domain hs hL G o).take pr.aM = jSlotTrace J key domain G o := by
    rw [R.chain, List.take_left' R.len]
  rw [htkM]
  exact hroots.2.1

/-- **`hMr` from the run's facts** (module header): on an accepted run whose core roots are absorbed in the prover's
log, `M`'s cut root is absorbed in it. -/
theorem hMr_of {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k pr.hdrLen G (A.run G) bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2) (hsq : Link.sqN (A.run G).1.1 = pr.hdrSq)
    (hRt : SWIoP.RtAbs (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2)) :
    ∀ x, absAt ((chJ pr L key domain hs hL G (A.run G)).take pr.aM) (pr.hdrLen + 3 + 3) = some x →
      ∃ e ∈ (A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x := by
  intro x hx
  rw [absM_acc LC lr pr hL20 hL64 key domain hs hL k hPm hgt hgeomL G (A.run G) bga rs acc hw hcs hsq] at hx
  exact hRt.2.1 x hx

/-! ## Non-vacuity -/

/-- `SWIoP`'s (an absorbed root keeps its cut under extension; failure control: an unabsorbed one moves). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWIoP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWIoP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMpR
