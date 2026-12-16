/- Guarded stage-reader prefixes at the run-chain listing. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedGs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWFitO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosListS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosWinJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS tlWS twS offS_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps hdCnt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (headsOut OKOut)

/-- Refusing a guarded OUT reader leaves an empty prefix; an accepted reader uses its checked parse. -/
theorem guarded_out_prefix {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (o : UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
    (hW64 : ∀ k, W k ≤ 2 ^ 64) (key : Option Dig) (hk : Ks key)
    (sH sI N : ℕ) (ops allOps : List Op) (hp : ops <+: allOps) :
    headsOut R Ks L off o W hW hW64 key hk sH sI N ops <+:
      runHd R Ks L key hk (fun c => W (c + o)) allOps := by
  classical
  by_cases h : OKOut R Ks L off o W hW hW64 key hk sH sI N ops
  · exact CBOut.headsOut_pfx R Ks L off o W hW hW64 key hk sH sI N ops allOps hp h
  · rw [headsOut, ite_eq_right h]
    exact List.nil_prefix

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The installed IN windows' shared heads. -/
noncomputable def inHeads (out : OutS) :=
  liftF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq cfg.key (Or.inl rfl)
    (stpHeads 0 (opsStps (gOps (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
      (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
      (MS cfg) (opsIS (MS cfg) (cInS cfg)) out)))

/-- The installed OUT windows' guarded reader, with its chosen start counts. -/
noncomputable def outHeads (sH sI N : ℕ) (out : OutS) :=
  headsOut (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) 0 (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl) sH sI N
    (opsGS Lq R cfg (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (cInS cfg) (gOS cfg) (twS 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
      (hW64_S (cInS cfg) (gOS cfg)) (Or.inl rfl) N out)

/-- The run listing before the replay cap. -/
noncomputable def runHeads (out : OutS) :=
  runHd (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq cfg.key (Or.inl rfl)
    (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
      (c + offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) cfg.key)) (ropsS out)

theorem inHeads_prefix (out : OutS) : inHeads Lq cfg out <+: runHeads Lq cfg out := by
  have h0 := SWSdP.h64cS cfg
  have hc : cInS cfg + 1091 < 2 ^ 64 := by omega
  unfold inHeads runHeads
  rw [offS_key (cInS cfg) (gOS cfg) cfg.P₀.blockKey cfg.key (SWDry.hkeyF R cfg cfg.refusedStmt)]
  exact ChsJ.inHd_gOps (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq cfg.key (Or.inl rfl)
    (cInS cfg) (tlWS (gOS cfg) 7 69 551 (rsLat laterV2)) hc
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (hW_S (cInS cfg) (gOS cfg))
    (hW64_S (cInS cfg) (gOS cfg)) (MS cfg) (fun out : OutS => (ropsS out).take (MS cfg))
    out (ropsS out) (List.take_prefix _ _)

theorem outHeads_prefix (sH sI N : ℕ) (out : OutS) : outHeads Lq cfg sH sI N out <+: runHeads Lq cfg out := by
  unfold outHeads runHeads
  rw [offS_key (cInS cfg) (gOS cfg) cfg.P₀.blockKey cfg.key (SWDry.hkeyF R cfg cfg.refusedStmt)]
  exact guarded_out_prefix (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) 0 (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl) sH sI N _ _
    (SWFitO.opsGS_pfx Lq R cfg (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (cInS cfg) (gOS cfg) (twS 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
      (hW64_S (cInS cfg) (gOS cfg)) (Or.inl rfl) N out)

theorem inHeads_count (out : OutS) :
    ((inHeads Lq cfg out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ MS cfg :=
  CBGrd.gOps_cnt (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
    (MS cfg) (opsIS (MS cfg) (cInS cfg)) out

theorem outHeads_count (sH sI N : ℕ) (out : OutS) :
    ((outHeads Lq cfg sH sI N out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ N :=
  CBOut.headsOut_hh (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) 0 (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl) sH sI N _

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CBChs.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CBChs.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosWinJ
