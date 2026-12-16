/-
Profile J v2 (D109), lane J7b, the block window data at the SUV seal: **the output guard `hok` of a run-root block
window at ANY item offset `n` of J's root header, and the evidence that one shared head start cannot serve two item
starts** (the final family `RedGs.gBF` passes ONE head start `RedHk.sHS` to all five run-root kinds).

* **`okrb_sI_eq`** (generic): two `OKRB` guards at the same output, header parse and head start `sH` have the same item
  start `sI` (`OKR`'s count conjunct);
* **`okrbS_jo_n`**, **`hokS_n`**: `RedHk.okrbS_jo` / `RedHk.hokS` at item offset `n ≤ posH + 1` of J's root header:
  head start `(hdrLenS k − 265·k) + n`, item start `hdrLen + n` (at `n = posH + 1` these are `sHS` and IO's start);
* **`sHM`**, **`sHL`**, **`hokM_S`**, **`hokLk_S`** (ruling (a) on FINDING J7b-sH1): the per-kind head starts of `M`
  (`(hdrLenS k − 265·k) + 8`) and `Lk` (`(hdrLenS k − 265·k) + 1`) and their guards (`hokS_n` at `n = 8`, `n = 1`);
* **`hokM_sHS_false`**, **`hokLk_sHS_false`**: at the shared head start `sHS` the guard at `M`'s item start
  `hdrLenS k + 8` and at `Lk`'s `hdrLen + posA + 1` FAILS on every output meeting the guard's own antecedents (where
  `hokS` holds at IO's start `hdrLen + posH + 1 = hdrLenS k + 11`).

No premise carries a conclusion: the premises are `RedHk.hokS`'s (public). No probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedHk`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedHk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBShF

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh parseR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (BsJ hdrJ ownX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RedHk (ZhS sHS eIS)

/-! ## 1. One head start, one item start -/

section Gen

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH : ℕ)

/-- **Two guards at one head start have one item start** (`OKR`'s count conjunct). -/
theorem okrb_sI_eq (sI eI sI' eI' : ℕ) (jo : JOut)
    (h1 : OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo)
    (h2 : OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI' eI' jo) : sI = sI' :=
  h1.1.2.2.2.symm.trans h2.1.2.2.2

end Gen

/-! ## 2. The guard at any item offset of J's root header -/

section One

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ0 : ClsStmt Hdr)

/-- **`OKRB` AT ONE OUTPUT AT ITEM OFFSET `n`** (`RedHk.okrbS_jo` with `posH + 1` replaced by any `n ≤ posH + 1`). -/
theorem okrbS_jo_n (hL64 : Lq < 2 ^ 64) (k : Fin blocks) (n : ℕ)
    (hnH : n ≤ (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1) (jo : JOut)
    (hgood : GoodOJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq jo)
    (hsh : Link.fullSq (jpS cfg sJ0 k.1).P 0 jo.2.slots
      = Link.shapeSq (jpS cfg sJ0 k.1).P 0 (jpS cfg sJ0 k.1).P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) jo)),
      ¬ rekeyShaped (fun _ => false) t)
    (hcs : CoreShape (jpS cfg sJ0 k.1).P.geom jo.2)
    (hhd : ∃ (P0 : List Op) (bs : List BSh) (d : Dig), sqN P0 = cInS cfg ∧ bs.length = k.1 ∧ BsJ bs
      ∧ jo.1.1 = hdrJ P0 bs k.1 d) :
    OKRB (L := Lq) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
      cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) ((hdrLenS cfg sJ0 k.1 - 265 * k.1) + n)
      ((prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen + n) (eIS cfg sJ0 k) jo := by
  obtain ⟨P0, bs, d, hP0, hbs, hb, hjo⟩ := hhd
  have hk26 : k.1 < 26 := k.2
  have h64c : cInS cfg + 28366 < 2 ^ 64 := by
    have := SWSdP.h64cS cfg
    omega
  have hlen : jo.1.1.length = hdrLenS cfg sJ0 k.1 := hgood.1
  have hpar : ZhS cfg k jo = CBHdrJ.zhJ P0 bs k.1 d := by
    unfold ZhS
    rw [show (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (c + RedGs.oS cfg k))
        = fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
          (c + offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) cfg.key) from rfl,
      BatWR.WfS_run (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) cfg.P₀.blockKey cfg.key (BatWX.hkeyS cfg sJ0),
      hjo]
    exact CBHdrJ.zhJ_parse (cInS cfg) P0 bs k.1 d _ hP0 hbs hk26 hb h64c
  have hzl : (ZhS cfg k jo).length = hdrLenS cfg sJ0 k.1 - 265 * k.1 := by
    have h := CBHdrJ.zhJ_len P0 bs k.1 d hbs hb
    rw [← hjo, hlen] at h
    rw [hpar]
    omega
  have hokZ : Link.StpOK (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (c + RedGs.oS cfg k)) 0
      (ZhS cfg k jo) := by
    unfold ZhS
    exact BatWR.hokZ_WS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) cfg.P₀.blockKey cfg.key
      (BatWX.hkeyS cfg sJ0) P0 bs k.1 d hP0 hbs hk26 hb h64c jo.1.1 hjo
  have hgt := SBPar.jpS_hgt cfg sJ0 k.1
  have hn : n ≤ (ownX (J := jpS cfg sJ0 k.1) jo).length := by
    rw [BatGd.ownX_len (J := jpS cfg sJ0 k.1) jo hcs hgt]
    rw [(jRootHdr_pos _ _).2.2.1] at hnH
    omega
  have heI : (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) jo)).length ≤ eIS cfg sJ0 k := by
    rw [BatGd.vSJlen_S (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq jo hgood hcs hgt]
    unfold JMProf.aM eIS
    rw [SBHs2.prS_hdrLen, (SBHs2.jpS_shape cfg sJ0 k.1).1]
    show _ + (2 * 23 + 69) ≤ _
    omega
  exact CBEvR.okrb_of (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl) (RedGs.oS cfg k)
    hL64 (RedGs.hoffS cfg k) (ZhS cfg k) (hdrLenS cfg sJ0 k.1 - 265 * k.1) n (eIS cfg sJ0 k) jo hgood hsh
    (RedGs.hWrS cfg sJ0 k) (CBHdr.parseR_ops _ _) hokZ hzl hnr hn heI

end One

/-! ## 3. At `ApSE2`'s block outputs -/

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **THE RUN-ROOT WINDOW GUARD AT ITEM OFFSET `n`** (`RedHk.hokS` at head start `(hdrLenS k − 265·k) + n`, item
start `hdrLen + n`), at every block and oracle. -/
theorem hokS_n (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : Fin blocks) (n : ℕ)
    (hnH : n ≤ (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1) (G : QB Lq → Dig)
    (hgood : GoodOJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))
    (hsh : Link.fullSq (jpS cfg sJ0 k.1).P 0
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)).2.slots
      = Link.shapeSq (jpS cfg sJ0 k.1).P 0 (jpS cfg sJ0 k.1).P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))),
      ¬ rekeyShaped (fun _ => false) t) :
    OKRB (L := Lq) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
      cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) ((hdrLenS cfg sJ0 k.1 - 265 * k.1) + n)
      ((prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen + n) (eIS cfg sJ0 k)
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) := by
  have e := RedHk.jo_apSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A k.1 G
  generalize hb : (aProj s0 A).run G = b at e
  rw [e] at hgood hsh hnr ⊢
  have hlen : (fOutT o0 k.1 ((vOCS Lq cfg sJ0 decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ0 k.1 := hgood.1
  have hcs : CoreShape (jpS cfg sJ0 k.1).P.geom (fOutT o0 k.1 ((vOCS Lq cfg sJ0 decOut d0 o0 b).run G)).2 := by
    rcases SBDc.recQ_getD (SBDc.vOCS_rec Lq cfg sJ0 decOut d0 o0 b G) k.1 with ed | hq
    · exfalso
      have hl := hlen
      unfold fOutT at hl
      rw [ed, h0] at hl
      exact absurd hl (Nat.ne_of_lt (SBDc.hdrLenS_pos cfg sJ0 k.1))
    · exact hq.2
  obtain ⟨P0, bs, hP0, hbs, hb', hh⟩ := BatHd.vOCS_hdr Lq cfg sJ0 decOut d0 o0 hL20 hd0 h0 k.1 b G hlen
  exact okrbS_jo_n Lq cfg sJ0 hL64 k n hnH _ hgood hsh hnr hcs ⟨P0, bs, _, hP0, hbs, hb', hh⟩

/-- **`M`'s head start** (ruling (a) on FINDING J7b-sH1): the parse's length, then J's root header up to item `8`. -/
noncomputable def sHM (k : Fin blocks) : ℕ := (hdrLenS cfg sJ0 k.1 - 265 * k.1) + 8

/-- **`Lk`'s head start** (ruling (a) on FINDING J7b-sH1): the parse's length, then one item of J's root header. -/
noncomputable def sHL (k : Fin blocks) : ℕ := (hdrLenS cfg sJ0 k.1 - 265 * k.1) + 1

/-- **`M`'S WINDOW GUARD AT ITS OWN HEAD START** (`hokS_n` at `n = 8`): item start `hdrLenS k + 8`, `M`'s. -/
theorem hokM_S (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : Fin blocks) (G : QB Lq → Dig)
    (hgood : GoodOJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))
    (hsh : Link.fullSq (jpS cfg sJ0 k.1).P 0
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)).2.slots
      = Link.shapeSq (jpS cfg sJ0 k.1).P 0 (jpS cfg sJ0 k.1).P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))),
      ¬ rekeyShaped (fun _ => false) t) :
    OKRB (L := Lq) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
      cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) (sHM cfg sJ0 k) (hdrLenS cfg sJ0 k.1 + 8) (eIS cfg sJ0 k)
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) :=
  hokS_n Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A hL20 hL64 hd0 h0 k 8
    (by rw [(jRootHdr_pos _ _).2.2.1]; omega) G hgood hsh hnr

/-- **`Lk`'S WINDOW GUARD AT ITS OWN HEAD START** (`hokS_n` at `n = 1`): item start `hdrLen + posA + 1`, `Lk`'s. -/
theorem hokLk_S (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : Fin blocks) (G : QB Lq → Dig)
    (hgood : GoodOJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))
    (hsh : Link.fullSq (jpS cfg sJ0 k.1).P 0
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)).2.slots
      = Link.shapeSq (jpS cfg sJ0 k.1).P 0 (jpS cfg sJ0 k.1).P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))),
      ¬ rekeyShaped (fun _ => false) t) :
    OKRB (L := Lq) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
      cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) (sHL cfg sJ0 k)
      ((prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posA + 1) (eIS cfg sJ0 k)
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) := by
  rw [(jRootHdr_pos _ _).1, Nat.add_zero]
  exact hokS_n Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A hL20 hL64 hd0 h0 k 1
    (by rw [(jRootHdr_pos _ _).2.2.1]; omega) G hgood hsh hnr

/-- **AT THE SHARED HEAD START `sHS`, `M`'S GUARD FAILS** wherever the guard's antecedents hold (there `hokS` puts the
item start at `hdrLenS k + 11`, not `M`'s `hdrLenS k + 8`). -/
theorem hokM_sHS_false (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : Fin blocks) (G : QB Lq → Dig)
    (hgood : GoodOJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))
    (hsh : Link.fullSq (jpS cfg sJ0 k.1).P 0
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)).2.slots
      = Link.shapeSq (jpS cfg sJ0 k.1).P 0 (jpS cfg sJ0 k.1).P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))),
      ¬ rekeyShaped (fun _ => false) t) :
    ¬ OKRB (L := Lq) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
      cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) (sHS cfg sJ0 k) (hdrLenS cfg sJ0 k.1 + 8) (eIS cfg sJ0 k)
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) := by
  intro h
  have h2 := RedHk.hokS Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A hL20 hL64 hd0 h0 k G hgood hsh hnr
  have e := okrb_sI_eq (h1 := h) (h2 := h2)
  rw [SBHs2.prS_hdrLen, (jRootHdr_pos _ _).2.2.1] at e
  omega

/-- **AT THE SHARED HEAD START `sHS`, `Lk`'S GUARD FAILS** wherever the guard's antecedents hold (item start
`hdrLen + posA + 1 = hdrLenS k + 1`, not `hdrLenS k + 11`). -/
theorem hokLk_sHS_false (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : Fin blocks) (G : QB Lq → Dig)
    (hgood : GoodOJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))
    (hsh : Link.fullSq (jpS cfg sJ0 k.1).P 0
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)).2.slots
      = Link.shapeSq (jpS cfg sJ0 k.1).P 0 (jpS cfg sJ0 k.1).P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))),
      ¬ rekeyShaped (fun _ => false) t) :
    ¬ OKRB (L := Lq) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
      cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) (sHS cfg sJ0 k)
      ((prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posA + 1) (eIS cfg sJ0 k)
      (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) := by
  intro h
  have h2 := RedHk.hokS Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A hL20 hL64 hd0 h0 k G hgood hsh hnr
  have e := okrb_sI_eq (h1 := h) (h2 := h2)
  rw [(jRootHdr_pos _ _).1, (jRootHdr_pos _ _).2.2.1] at e
  omega

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `RedHk`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedHk.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedHk.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBShF
