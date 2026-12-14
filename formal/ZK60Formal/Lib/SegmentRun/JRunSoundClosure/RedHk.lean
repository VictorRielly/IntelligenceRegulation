/-
Profile J v2 (D109), the reduction lane: **the header data `Zh`, `sH`, `eI` pinned at S and the IO window's output guard
`hok` proved at `ApSE2`'s block outputs**.

* **`ZhS cfg k jo`**: the whole-step parse of block `k`'s recorded header under S's pinned rule read at `oS cfg k`
  (`CBHdr.parseR`);
* **`sHS cfg sJ0 k`** `:= (hdrLenS k − 265·k) + (posH + 1)` (the parse's length, then J's root header up to `H`);
* **`eIS cfg sJ0 k`** `:= hdrLenS k + 1389` (the verifier's steps through `M` on a core of the block's shape:
  `16 + 1258 + 115` after the header); **`eIS_le`**: `eIS k ≤ hiSJ k` (`hiSJ k = hdrLenS (k + 1) = hdrLenS k + 1553`);
* **`okrbS_jo`**: `OKRB` at one output from `GoodOJ`, the slot squeezes, no rekey item, the core's shape and the
  header form `hdrJ P0 bs k d` (`CBEvR.okrb_of` with `BatWR.hokZ_WS`, `CBHdrJ.zhJ_parse`, `zhJ_len`, `BatGd.vSJlen_S`);
* **`jo_apSE2`**: `ApSE2`'s block `k` output is S's recording pass's at the prover's output (`apSE2_run`, `apSE_run`,
  `outE` keeps the record);
* **`hokS`**: the guard at every block and oracle: the header form from `BatHd.vOCS_hdr` and the core's shape from
  `SBDc.vOCS_rec`, both from `GoodOJ`'s header length (a default output has an empty header, `h0`).

No premise carries a conclusion: `hokS`'s premises are public (`hL20`, `hL64`, `hd0`, `h0`). No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `eIS` is below the span end at every block (`eIS_le` at block `25`) and the
parse length is `sHS 0 = hdrLenS 0 + 11` at block `0`; failure control `eIS_fail`: one more item than the span allows
(`hdrLenS k + 1554`) is past `hiSJ k`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedD7
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXIn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBDc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBEvR
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedHk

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE outE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh parseR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (BsJ hdrJ ownX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)

/-! ## 1. The header data at S -/

section Data

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ0 : ClsStmt Hdr)

/-- **`Zh` at S**: block `k`'s recorded header parsed into whole steps under the pinned rule at `oS cfg k`. -/
noncomputable def ZhS (k : Fin blocks) (jo : JOut) : List Link.Stp :=
  parseR (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (c + RedGs.oS cfg k)) jo.1.1

/-- **`sH` at S**: the parse's length `hdrLenS k − 265·k`, then J's root header up to `H` (`posH + 1`). -/
noncomputable def sHS (k : Fin blocks) : ℕ :=
  (hdrLenS cfg sJ0 k.1 - 265 * k.1) + ((jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1)

/-- **`eI` at S**: the verifier's steps through `M` on a core of the block's shape. -/
noncomputable def eIS (k : Fin blocks) : ℕ := hdrLenS cfg sJ0 k.1 + 1389

/-- **`eI ≤ hiSJ`** (O's span end): `hiSJ k = hdrLenS (k + 1) = hdrLenS k + 1553`. -/
theorem eIS_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq) (k : Fin blocks) :
    eIS cfg sJ0 k ≤ SBRg.hiSJ Lq hL20 cfg hhf sJ0 k.1 := by
  rw [SBRg.hiSJ_eq]
  unfold eIS
  rw [SBHs2.hdrLenS_eq, SBHs2.hdrLenS_eq]
  ring_nf
  omega

/-- **Failure control**: one more item than the span allows is past `hiSJ k`. -/
theorem eIS_fail {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq) (k : Fin blocks) :
    ¬ (hdrLenS cfg sJ0 k.1 + 1554 ≤ SBRg.hiSJ Lq hL20 cfg hhf sJ0 k.1) := by
  rw [SBRg.hiSJ_eq, SBHs2.hdrLenS_eq, SBHs2.hdrLenS_eq]
  ring_nf
  omega

end Data

/-! ## 2. The guard at one output -/

section One

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ0 : ClsStmt Hdr)

/-- **`OKRB` AT ONE OUTPUT** of block `k`'s profile at S: from `GoodOJ`, the slot squeezes, no rekey item, the core's
shape and the header form `hdrJ P0 bs k d`. -/
theorem okrbS_jo (hL64 : Lq < 2 ^ 64) (k : Fin blocks) (jo : JOut)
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
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) (sHS cfg sJ0 k)
      ((prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1)
      (eIS cfg sJ0 k) jo := by
  obtain ⟨P0, bs, d, hP0, hbs, hb, hjo⟩ := hhd
  have hk26 : k.1 < 26 := k.2
  have h64c : cInS cfg + 28366 < 2 ^ 64 := by
    have := SWSdP.h64cS cfg
    omega
  have hlen : jo.1.1.length = hdrLenS cfg sJ0 k.1 := hgood.1
  -- the parse is J's header parse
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
  have hn : (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1 ≤ (ownX (J := jpS cfg sJ0 k.1) jo).length := by
    rw [BatGd.ownX_len (J := jpS cfg sJ0 k.1) jo hcs hgt, (jRootHdr_pos _ _).2.2.1]
    omega
  have heI : (Link.stpsOps (vSJ (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) jo)).length ≤ eIS cfg sJ0 k := by
    rw [BatGd.vSJlen_S (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) Lq jo hgood hcs hgt]
    unfold JMProf.aM eIS
    rw [SBHs2.prS_hdrLen, (SBHs2.jpS_shape cfg sJ0 k.1).1]
    show _ + (2 * 23 + 69) ≤ _
    omega
  have h := CBEvR.okrb_of (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl) (RedGs.oS cfg k)
    hL64 (RedGs.hoffS cfg k) (ZhS cfg k) (hdrLenS cfg sJ0 k.1 - 265 * k.1)
    ((jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1) (eIS cfg sJ0 k) jo hgood hsh
    (RedGs.hWrS cfg sJ0 k) (CBHdr.parseR_ops _ _) hokZ hzl hnr hn heI
  rw [← Nat.add_assoc] at h
  exact h

end One

/-! ## 3. At `ApSE2`'s block outputs -/

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- `outE` keeps the record. -/
theorem fOutT_outE (k v : ℕ) (out : SBHBr.OutS) : fOutT o0 k (outE cfg v out) = fOutT o0 k out := rfl

/-- **`ApSE2`'s block `k` output is the recording pass's at the prover's output.** -/
theorem jo_apSE2 (k : ℕ) (G : QB Lq → Dig) :
    fOutT o0 k ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)
      = fOutT o0 k ((vOCS Lq cfg sJ0 decOut d0 o0 ((aProj s0 A).run G)).run G) := by
  rw [OpnOutE2.apSE2_run, SWPassE.apSE_run, fOutT_outE, BatXIn.runP_run]

/-- **THE IO WINDOW'S OUTPUT GUARD AT S** (`hok`), at every block and oracle, with `Zh := ZhS`, `sH := sHS`,
`eI := eIS`. -/
theorem hokS (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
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
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (ZhS cfg k) (sHS cfg sJ0 k)
      ((prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1)
      (eIS cfg sJ0 k) (fOutT o0 k.1 ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) := by
  have e := jo_apSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A k.1 G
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
  exact okrbS_jo Lq cfg sJ0 hL64 k _ hgood hsh hnr hcs ⟨P0, bs, _, hP0, hbs, hb', hh⟩

end AtS

/-! ## Non-vacuity -/

/-- Premises (failure control): `hdrLenS k + 1554` is past the span end. Honest: `eIS k` is within it, at the deployed
configuration of the zero run, block `25`, the honest statement. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := ¬ (hdrLenS (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jDeployedConfigS
      ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jZeroRun) (honestStmt () zeroDig 0) k.1 + 1554
    ≤ SBRg.hiSJ (2 ^ 20) le_rfl (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jDeployedConfigS
      ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jZeroRun)
      (FarDepSJ.hhf_of_pinS _ (SWSdP.hpS_deployed _ (2 ^ 20) le_rfl).1 le_rfl) (honestStmt () zeroDig 0) k.1)
  honestAccepts k := eIS (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jDeployedConfigS
      ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jZeroRun) (honestStmt () zeroDig 0) k
    ≤ SBRg.hiSJ (2 ^ 20) le_rfl (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jDeployedConfigS
      ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jZeroRun)
      (FarDepSJ.hhf_of_pinS _ (SWSdP.hpS_deployed _ (2 ^ 20) le_rfl).1 le_rfl) (honestStmt () zeroDig 0) k.1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨25, by decide⟩, eIS_fail _ _ _ _ _, eIS_le _ _ _ _ _⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedHk
