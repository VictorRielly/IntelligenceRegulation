/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 15: **IN-C's reading and doom on J's run at ANY block
stage and block tower** (the trace-generic twins of `SWRd`).

`SWRd.jcsr_inc_rdT` / `jcsr_inc_doom_runT` read a trace of v1's run type (`JRunBridge.JTrace`, block tower
`jBlockTower`); S's run has the rule-`lrV2` tower (`SBTrace.JTraceG`). IN-C reads only the prefix before block `0`
(`SWTr.pre0T`), so the statements hold for a trace of `ZK60.J.RunTrace` at any block stage `Bk` and tower `BT`:

* **`jcsr_inc_rdT`**, **`jcsr_inc_doom_runT`**: `SWRd`'s two theorems with `T : RunTrace (E G) (R G) Bk (I G) BT (JT G)
  l (segs G)`, `Jpre0T Rt T` replaced by `SWTr.pre0T Rt T` and `JbindPreT Rt T` by `SWTr.bindPreT Rt T` (equal at
  v1: `SWTr.pre0T_v1`, `bindPreT_v1`; at the generic tower `pre0T_G`). Proofs unchanged except for the three trace
  facts (`SWTr.jInHead_opsT`, `jcsr_hXT`).

Premises: `SWRd`'s, none added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's run schedule (`SWTr.fxRtS`):
`hIv` holds at S's stage family and IN-C's reading exists on every trace (`fx_rdS`); control: a refusing step is no
accepted step.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRdT

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV
open ZK60.J
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc StgRd StgDoomAtV RtPart RtInc rtPartStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit jcsr_hX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T jInHead_opsT jcsr_hXT jcsp_fit0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatB
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. IN-C's reading at a generic stage family -/

section InRd

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- **IN-C'S READING ON J'S RUN AT ANY STAGE FAMILY WHOSE ACCEPTED IN-C STEP IS `jIncVerify`** (`RunRd.jcsr_inc_rd`
with the stage family `I` a parameter and `hIv`: an accepted IN-C step of `I G` is an accepted `jIncVerify` at `Vi` and
some endpoint root; v1: `jStageStepsS`, `JRunInst.jStageStepsS_inC`; S: `iI V`, `SWInC.sIS_inC`). On every trace of J's run, for every
tail `rest` within `L` bytes, the transcript of J's operations up to IN-C's end followed by `rest` is a reading of IN-C:
header the bind prefix and J's two-absorb frame (`Rt.hdr.length + 4` operations), the decoded core (canonical by `hcan`,
the decoder's guarantee), IN-C's slot phase accepted under the head's schedule, and the head and slots' operations in
place. -/
theorem jcsr_inc_rdT (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    {Bk : BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    (hIv : ∀ G seg t t' recs pend br, (I G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) Vi e seg.1 t = .ok ((recs, pend), t'))
    (Rt : JRt key domain L E R I)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L) :
    ∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) (incHeadDraws Vi.pub) (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest))
      (bindPreT Rt T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs := by
  obtain ⟨epRoot, hv⟩ := hIv G _ _ _ _ _ _ T.hinC
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -⟩ := jIncVerify_ok (liftH G) Vi epRoot T.inSeg.1 _ _ _ _ hv
  have hs : Vi.slots (liftH G) T.inSeg.1.core
      (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0)) = .ok (recs, accW, t4) := hW
  have hfr : jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0)
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi) := by
    rw [jIncFrame_ops, jInHead_opsT Rt T, runOps_append]
  rw [hfr] at hs
  obtain ⟨acc', hst⟩ := ZK60.ProtocolClassify.stg_inc_stageSlots (liftH G) Vi T.inSeg.1.core _ recs accW t4 hs
  obtain ⟨-, -, hfitI⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  obtain ⟨M, hM⟩ : ∃ M, Rt.inOps T.inSeg = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) T.inSeg.1.core
      (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 T.inSeg.1.core.slots) ++ M :=
    ⟨_, by rw [hin, ZK60.ProtocolClassify.rtPartStps_ops]; rfl⟩
  refine ⟨(Vi.headCh (liftH G) T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
    (bindPreT Rt T ++ jIncFrameOps Vi))).1, recs, ?_, ?_, hcan, ⟨T.inSeg.2.1.1, T.inSeg.2.1.2.1⟩, ⟨acc', t4, hst⟩,
    M ++ rest, ?_, ?_⟩
  · simp [bindPreT, jBindOps, jIncFrameOps]
  · intro op hop
    simp only [bindPreT, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact Rt.hhdrFit op h
    · exact jcsr_bind_fit _ _ hL20 op h
    · exact jIncFrameOps_fit Vi L hL20 op h
  · intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact hfitI op (by rw [hM]; exact List.mem_append_right _ h)
    · exact hrest op h
  · rw [pre0T, hM, ZK60.ProtocolClassify.stg_incBp_root Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi))).1),
      ZK60.ProtocolClassify.stg_incBp_full Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi))).1)]
    simp only [List.append_assoc]

end InRd

/-! ## 2. IN-C's doom at a generic stage family and extractor -/

section InDoom

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.ProtocolClassify
open ZK60.Exec.StageCheck
open ZK60.RunShape.Shield (shieldS0)
open ZK60.TokenRun (ctlPos)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **IN-C'S DOOM ON J'S RUN** (S3b's `jcsi_doom_of_not_relG` placed on J's run, S4 step 1). On every trace of J's run
and for every tail `rest` within `L` bytes, at the transcript `τ` of J's operations up to IN-C's end followed by `rest`:
a refused `jcsInRel` at J's census matrix at the decoded root (`jcXr`) gives a READING of IN-C at `τ` (header the bind
prefix and J's frame, `Rt.hdr.length + 4` operations) AND IN-C's doom at `τ`. The premises `hpos` (J's root before
IN-C's root operations) and `hX` (the view's matrix is J's) of S3b are DISCHARGED here (`JRt.rootPos`, `jcsr_hX`).
Still named: `hXI` (ruling (c)), `hepX` (ruling (b)), `hepL`, the decoder's canonical core `hcan` (`jcsr_canon_in`
under `jDecIn`), `hin` (`rfl` at `jRtInst`) and `hm` (`incHeadDraws Vi.pub = 15`). -/
theorem jcsr_inc_doom_runT (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH Rr : ℕ) (hrA : rA = 41) (hRr : 0 < Rr)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    {Bk : BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    (hIv : ∀ G seg t t' recs pend br, (I G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) Vi e seg.1 t = .ok ((recs, pend), t'))
    (Rt : JRt key domain L E R I)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (epX : StgVw L → Block.ZClaim → K) (hepL : VwLoc (Rt.hdr.length + 4 + (7 + 15)) epX)
    (XI : StgVw L → Fin Rr → Fin (2 ^ 8 + 256) → K) (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (eI : ℕ) (Lg : (QB L → Dig) → List (QB L × Dig)) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (tokX : (QB L → Dig) → shieldS0.Tok → GF)
    -- the token words are the endpoint matrix's entries at the view (W16R2: from `CloseIn`, ruling (c))
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < Rr) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)))
        ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokX G t))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 tokX
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg E R segs) G) :
    (∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest))
        (bindPreT Rt T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs)
      ∧ StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf (Exec.Block.absOfC (chainEncB key domain hs L hL)) F
        (sshΦICG U hbij xE P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
          (jCsIOI U jcsEv xJ Rt.rootPos epX))
        sshDgI eI (jcsi_ΛIG U xE Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)) := by
  refine ⟨?_, ?_⟩
  · rw [← hm]
    exact jcsr_inc_rdT hL20 Vi p cx0 hIv Rt hin T hcan rest hrest
  · have hpos : Rt.rootPos < Rt.hdr.length + 4 + 4 := by
      unfold JRt.rootPos
      omega
    have hX : jXv xJ Rt.rootPos (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)))
        = jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg E R segs G := by
      rw [pre0T, List.append_assoc]
      exact jcsr_hXT Rt T xJ _ Lg _
    exact jcsi_doom_of_not_relG key domain hs hL U hbij hU xE Rp hPV P0 Vi Epad hE n0 (Rt.hdr.length + 4) rA rH
      Rr hrA hRr xJ Rt.rootPos hpos epX hepL XI hepX hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos
      hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hostOf F eI G (Lg G) _ tokX
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg E R segs) hXI hX hnot

end InDoom

/-! ## 3. Non-vacuity at S's run schedule -/

section NonVac

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- `jcsr_inc_rdT`'s conclusion at a run schedule `Rt` on every trace with a canonical core and every tail within `L`. -/
def fxRdAt (Vi : IncV) (p : RtPart)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    (Rt : JRt key domain L E R I) : Prop :=
  ∀ (G : QB L → Dig) (Bk : BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List (List UInt8)) (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)),
    Block.CoreCanon T.inSeg.1.core → ∀ rest : List Op, (∀ op ∈ rest, op.len ≤ L) →
    ∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) (incHeadDraws Vi.pub) (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest))
      (bindPreT Rt T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs

end NonVac

section NonVacS

open ZK60.ProtocolClassify (ClsStmt rcCx0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fxRtS fx_hIvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)

/-- **Fixture at S's schedule**: IN-C's reading exists on every trace of S's run (`jcsr_inc_rdT` at `SWTr.fxRtS`, `hIv`
from `SWTr.fx_hIvS`, `hin` by `rfl` at `FarDepSJ.jRtIVL`). -/
theorem fx_rdS (s : ClsStmt Unit) : fxRdAt (viDS fxCfgS) (pDS fxCfgS) (fxRtS s) :=
  fun _ _ _ _ _ _ T hcan rest hrest =>
    jcsr_inc_rdT (le_refl (2 ^ 20)) (viDS fxCfgS) (pDS fxCfgS) rcCx0 (fx_hIvS s) (fxRtS s) (fun _ => rfl) T hcan
      rest hrest

/-- Premises: `hIv` at S's stage family (`iI (pubAt s)`, S's deployed IN-C verifier). Honest: IN-C's reading at S's run
schedule on every trace (`fx_rdS`); control: a refusing IN-C step (`none`) is no accepted step, so `hIv` reads a real
acceptance. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := ∀ (G : QB (2 ^ 20) → Dig) seg t t' recs pend br,
      (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (L := 2 ^ 20) (fxCfgS.pubAt s) G).inC seg t
        = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS fxCfgS) e seg.1 t = .ok ((recs, pend), t')
  honestAccepts s := fxRdAt (viDS fxCfgS) (pDS fxCfgS) (fxRtS s)
    ∧ ∀ a : Tr × List (Lane × TermClaim) × List ZK60.Exec.Block.ZClaim × Option Dig,
      (none : Option (Tr × List (Lane × TermClaim) × List ZK60.Exec.Block.ZClaim × Option Dig)) ≠ some a

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fx_hIvS _, fx_rdS _, fun _ h => by cases h⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRdT
