/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), the reader fact at the block, part 2
(generic): **the plan, anchor and run chains behind an accepted bind, in the form `SBPrB.tsRead_chains` reads**.

`RungTrJ.rungTr_of_termW` builds the plan chain (from `jcContextOC`) and the anchor chain (from `jcBindBlockOC`) behind
a tower parent, with the anchor's position `1` read by the unlabelled `absAtR`. The block reader `SBRdB.parentRead`
reads that position only under the anchor's own keyed label (`SBRdB.anchorAt`). Here, for any computation `B` whose
log holds the run chain before the bind, the bind's queries and the context's queries:

* **`chains_of_bind`**: the plan chain (three items, last digest the context's state), the anchor chain (three items,
  its LABELLED position `1` the outer state after the bind's draws, `SBPrB.anchorAt_chain`) and the run chain through
  the bind's draws (its last digest that outer state), all three with their queries in `B`'s log, and the plan's
  position `0` absorbs the anchor's last digest (`RungChJ.jcContextOC_chain`, `RungChJ.jcBindBlockOC_chains`).

Premises: the bind's acceptance `hr`, the run chain before the bind (`hk`, `hsR`, `hpfx`, `hpre`), the bind's and the
context's logs in `B`'s (`hlB`, `hlC`), the plan and anchor items' fits (`hfP`, `hfA`), the plan and anchor roots
(`hcP`, `hcA`). These are exactly `RungTrJ.TermW`'s conjuncts without the window heads; at S they hold on every trace
(the next part). None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBPrB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPrB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungTrJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBChB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ctxOps anchorOps bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungChJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)

section Gen

variable {L : ℕ} {ι : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (st : ι → QB L) (hinj : Function.Injective st)
  (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **THE THREE CHAINS BEHIND AN ACCEPTED BIND** (module header). -/
theorem chains_of_bind (kO : Dig) (hkO : Ks (some kO)) (cR cA cP : ι)
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcP : st cP = (some kO, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcA : st cA = (some kO, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (H : QB L → Dig) {β : Type} (B : OC (QB L) Dig β)
    (Gm : LaterGeo) (r : Tr × Dig × List Fp2) (outer : Tr) (key aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool)
    (hdsR : List (ItF R Ks L)) (m : ℕ)
    (hr : (jcBindBlockOC (L := L) kO outer aRoot hRoot va vh z).run H = some r)
    (hk : outer.key = some key)
    (hsR : outer.state = ((forestJ R Ks L st hinj hst).toEnc cR).lastD H
      (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H [] (hdsR.take m)))
    (hpfx : (ZK60.Exec.opItems outer.counter
        (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze)).map (NIt.std (some key))
      <+: (hdsR.drop m).map (fun x => x.1.1))
    (hpre : ∀ y ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cR).chainOC (hdsR.take m)),
      y ∈ (OC.runLog H B).2.map Prod.fst)
    (hlB : ∀ y ∈ ((jcBindBlockOC (L := L) kO outer aRoot hRoot va vh z).runLog H).2.map Prod.fst,
      y ∈ (OC.runLog H B).2.map Prod.fst)
    (hlC : ∀ y ∈ ((jcContextOC (L := L) kO Gm r.2.1).runLog H).2.map Prod.fst, y ∈ (OC.runLog H B).2.map Prod.fst)
    (hfP : ∀ t ∈ ZK60.Exec.opItems 0 (ctxOps Gm r.2.1), (NIt.std (some kO) t).Fits R L)
    (hfA : ∀ t ∈ ZK60.Exec.opItems 0 (anchorOps key r.1), (NIt.std (some kO) t).Fits R L) :
    ∃ (τp τa : List (ItF R Ks L × Dig)) (qsp qsa qsr : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc cP).Chain H τp qsp
      ∧ ((forestJ R Ks L st hinj hst).toEnc cA).Chain H τa qsa
      ∧ ((forestJ R Ks L st hinj hst).toEnc cR).Chain H
          (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H [] (hdsR.take (m + (4 + (va.length + vh.length)))))
          qsr
      ∧ (∀ y ∈ qsp, y ∈ (OC.runLog H B).2.map Prod.fst) ∧ (∀ y ∈ qsa, y ∈ (OC.runLog H B).2.map Prod.fst)
      ∧ (∀ y ∈ qsr, y ∈ (OC.runLog H B).2.map Prod.fst)
      ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) 0 = some (((forestJ R Ks L st hinj hst).toEnc cA).lastD H τa)
      ∧ SBRdB.anchorAt kO (τa.map (toTE (toTFK R Ks L off)))
        = some (((forestJ R Ks L st hinj hst).toEnc cR).lastD H
          (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H [] (hdsR.take (m + (4 + (va.length + vh.length))))))
      ∧ ((forestJ R Ks L st hinj hst).toEnc cP).lastD H τp = (jcContextOC (L := L) kO Gm r.2.1).run H
      ∧ τp.length = 3 ∧ τa.length = 3
      ∧ r.1.state = ((forestJ R Ks L st hinj hst).toEnc cR).lastD H
          (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H [] (hdsR.take (m + (4 + (va.length + vh.length))))) := by
  set C := forestJ R Ks L st hinj hst with hC
  set hdsP := liftF R Ks L (some kO) hkO (ZK60.Exec.opItems 0 (ctxOps Gm r.2.1)) with hP
  set hdsA := liftF R Ks L (some kO) hkO (ZK60.Exec.opItems 0 (anchorOps key r.1)) with hA
  have hhP := liftF_full (some kO) hkO _ hfP
  have hhA := liftF_full (some kO) hkO _ hfA
  obtain ⟨p1, p2, p3, p4⟩ := jcContextOC_chain (hinj := hinj) (hst := hst) off H cP hdsP kO Gm r.2.1 hLP hcP hhP
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := jcBindBlockOC_chains (hinj := hinj) (hst := hst) off H cR cA hdsR hdsA kO key
    outer aRoot hRoot va vh z m (OC.runLog H B).2 hk hsR hpfx hpre hLA hcA r hr hhA
  have hanc := SBPrB.anchorAt_chain R Ks off st hinj hst H cA hdsA kO key r.1 hhA
  refine ⟨(C.toEnc cP).chainFrom H [] hdsP, (C.toEnc cA).chainFrom H [] hdsA, _, _, _, chain_full _ H _,
    chain_full _ H _, chain_full _ H _, fun y hy => hlC y (p1 y hy), fun y hy => hlB y (a3 y hy), ?_, ?_, ?_, p2,
    p4, a6, a1⟩
  · intro y hy
    have h1 := a2 y hy
    rw [List.map_append] at h1
    rcases List.mem_append.mp h1 with h | h
    · exact h
    · exact hlB y h
  · rw [p3, a4]
  · rw [hanc, a1]

end Gen

/-! ## Non-vacuity -/

/-- `SBPrB`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBPrB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBPrB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBChB
