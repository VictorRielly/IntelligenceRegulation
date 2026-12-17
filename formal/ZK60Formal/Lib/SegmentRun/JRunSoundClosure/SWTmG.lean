/-
Profile J v2 (D109), the S bundle's `hposN` with the anchor and plan listings of ruling J7c-pos1 (a), part 1: **the
terminal part's `PosOK` with the anchor and plan chains listed only where the code builds them**.

`TermPos.jcTermOCH_posOK` asks the anchor chain's prefix fact (`hpfxA`) unconditionally and the plan chain's under the
bind's acceptance only. A listing pinned to the actual run lists the anchor chain only when the tower wire decodes AND
the bind accepts (the code asks the anchor's queries only then), and the plan chain only when the tower wire decodes
and the bind accepts; elsewhere the listing is empty and the fact cannot be met. Here the same two theorems with those
facts guarded exactly as the code guards the queries:

* **`jcBindBlockOC_posOKG`**: the block's bind (`TermPos.jcBindBlockOC_posOK`) with the anchor chain asked only at an
  accepting bind `r`, over the anchor's operations at `r.1` (`anchorOps key r.1`, the transcript the bind returns);
* **`jcTermOCH_posOKG`**: the whole terminal part (`TermPos.jcTermOCH_posOK`) with the anchor fact asked under a decoded
  tower wire and an accepting bind, and the plan fact under a decoded tower wire and an accepting bind.

Named premises as in `TermPos` (none carries a conclusion). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `TermPos`'s (the fresh transcript and one draw meet `PosOK` with no counted
position; failure control: the same log without the replay chain does not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPos
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTmG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jOpsOC_run_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ posOK_allQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos

/-! ## 1. The bind -/

section Bind

variable {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **THE BLOCK'S BIND, THE ANCHOR LISTED ONLY WHERE IT IS ASKED**: as `TermPos.jcBindBlockOC_posOK`, with the anchor
chain's listing asked only at an accepting bind `r`, over `anchorOps key r.1`. No counted position. -/
theorem jcBindBlockOC_posOKG (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (kOpen key : Dig) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (z : Bool) (m : ℕ) (P : List (QB L × Dig)) (hk : outer.key = some key)
    (hs : outer.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx1 : (ZK60.Exec.opItems outer.counter (bindOps aRoot hRoot va vh)).map (NIt.std (some key))
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpfx2 : (ZK60.Exec.opItems outer.counter (List.replicate (va.length + vh.length) .squeeze)).map
      (NIt.std (some key)) <+: ((hds.flatMap S.items).drop (m + 4)).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst)
    (ca : ι) (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hpfxA : ∀ r, (jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).run H = some r →
      ∃ hdsA, (ca, hdsA) ∈ rep ∧ (ZK60.Exec.opItems 0 (anchorOps key r.1)).map (NIt.std (some kOpen))
        <+: (hdsA.flatMap S.items).map (fun x => x.1.1)) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P
      ((jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).runLog H).2 := by
  have eB := jcBindBlockOC_eq (L := L) kOpen outer key hk aRoot hRoot va vh z
  rw [eB]
  obtain ⟨o1, o2, o3, o4⟩ := jOpsOC_posOK S H rep c hds hc (some key) (bindOps aRoot hRoot va vh) outer m P hk hs
    hpfx1 hpre
  refine posOK_bind0 _ S H _ _ o1 ?_
  set t4 := (jOpsOC (L := L) outer (bindOps aRoot hRoot va vh)).run H with ht4
  have hlen : m + (bindOps aRoot hRoot va vh).length = m + 4 := rfl
  have hctr : t4.counter = outer.counter := by
    rw [ht4, jOpsOC_run, runOps_counter]
    rfl
  have hR := repP_drawFields H t4 (va.length + vh.length) z
  refine posOK_bind0 _ S H _ _ ?_ ?_
  · refine posOK_repP S H rep c hds hc (some key) hR (m + 4) _ o2 ?_ ?_ ?_
    · rw [← hlen]
      exact o3
    · rw [hctr]
      exact hpfx2
    · rw [← hlen]
      exact o4
  · rcases hD : (jcDrawFieldsOC (L := L) t4 (va.length + vh.length) z).run H with _ | ⟨ws, t⟩
    · exact posOK_nil _ S H rep ∅ _
    · dsimp only
      have hr : (jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).run H
          = some (t, ((jOpsOC (L := L) ((jcNewOC (L := L) (ascii "b6b-source-bat-outer-anchor") (some kOpen)).run H)
              (anchorOps key t)).run H).state, ws) := by
        rw [eB, OC.run_bind, OC.run_bind, ← ht4, hD]
        dsimp only
        rw [OC.run_bind, OC.run_bind]
        rfl
      obtain ⟨hdsA, hcA, hpA⟩ := hpfxA _ hr
      exact newOps_posOK S H rep ca hdsA hcA _ _ hLA hcstA _ hpA _ (fun _ => rfl) _

end Bind

/-! ## 2. The terminal part -/

section Term

variable {L : ℕ} {SrcC FP : Type} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **THE TERMINAL PART WITH THE ANCHOR AND PLAN LISTED ONLY WHERE THEY ARE ASKED**: as `TermPos.jcTermOCH_posOK`,
with the anchor chain's listing asked under a decoded tower wire and an accepting bind (over `anchorOps key r.1`), and
the plan chain's under a decoded tower wire and an accepting bind. No counted position. -/
theorem jcTermOCH_posOKG (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) (P : List (QB L × Dig))
    (hdec : ∀ s a h b, AllQ (fun z : QB L => ¬ Ks z.1) (F.dec s a h b))
    (c : ι) (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (key : Dig) (m : ℕ) (hk : tM.key = some key)
    (hs : tM.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx1 : (ZK60.Exec.opItems tM.counter (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2)).map (NIt.std (some key))
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpfx2 : (ZK60.Exec.opItems tM.counter (List.replicate (sc.2.1.length + sc.2.2.length) .squeeze)).map
      (NIt.std (some key)) <+: ((hds.flatMap S.items).drop (m + 4)).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst)
    (ca : ι) (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hpfxA : ∀ d, (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H = some d →
      ∀ r, (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H = some r →
      ∃ hdsA, (ca, hdsA) ∈ rep ∧ (ZK60.Exec.opItems 0 (anchorOps key r.1)).map (NIt.std (some cfg.kOpen))
        <+: (hdsA.flatMap S.items).map (fun x => x.1.1))
    (cp : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcstP : st cp = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hplan : ∀ d, (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H = some d →
      ∀ r, (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H = some r →
      ∃ hdsP, (cp, hdsP) ∈ rep ∧ (ZK60.Exec.opItems 0 (ctxOps cfg.later r.2.1)).map (NIt.std (some cfg.kOpen))
        <+: (hdsP.flatMap S.items).map (fun x => x.1.1))
    (htail : TailPos (hinj := hinj) (hst := hst) S H rep tags cfg F sc fr tM) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P ((jcTermOCH tags cfg F nB j fr sc tM).runLog H).2 := by
  unfold jcTermOCH
  split_ifs with hv
  swap
  · exact posOK_nil _ S H rep ∅ P
  refine posOK_bind0 _ S H _ _ ?_ (by exact posOK_nil _ S H rep ∅ _)
  unfold jcTermTowerOCH jcOBind
  refine posOK_bind0 _ S H _ _ (posOK_allQ S H rep P
    (jcDecTowerOC_allQ cfg.later _ (hdec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD []))) ?_
  have hdr := jcDecTowerOC_run H cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])
  rw [F.dec_fun H sc.1 fr.1.aRoot fr.1.hRoot] at hdr
  rcases hod : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H with _ | d
  · exact posOK_nil _ S H rep ∅ _
  rw [hod] at hdr
  dsimp only
  have hpre' : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ (P ++ ((jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).runLog H).2).map
        Prod.fst := fun z hz => by
    rw [List.map_append]
    exact List.mem_append_left _ (hpre z hz)
  refine posOK_bind0 _ S H _ _ (jcBindBlockOC_posOKG S H rep c hds hc cfg.kOpen key tM fr.1.aRoot fr.1.hRoot sc.2.1
    sc.2.2 cfg.allowZero m _ hk hs hpfx1 hpfx2 hpre' ca hLA hcstA (hpfxA d hod)) ?_
  have hbr := jcBindBlockOC_run (L := L) H cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero
  rcases hob : (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H
    with _ | r
  · exact posOK_nil _ S H rep ∅ _
  rw [hob] at hbr
  dsimp only
  obtain ⟨hdsP, hcP, hpfxP⟩ := hplan d hod r hob
  refine posOK_bind0 _ S H _ _ (jcContextOC_posOK S H rep cp hdsP hcP cfg.kOpen cfg.later r.2.1 hLP hcstP hpfxP _) ?_
  rw [jcContextOC_run]
  exact posOK_mono _ S H (fun _ h => h) (Finset.Subset.refl _) (fun _ h => by simp at h)
    (htail d r hdr.symm hbr.symm)

end Term

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): `TermPos`'s (the fresh transcript and one draw meet `PosOK` with no
counted position; failure control: the same log without the replay chain does not). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := TermPos.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := TermPos.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTmG
