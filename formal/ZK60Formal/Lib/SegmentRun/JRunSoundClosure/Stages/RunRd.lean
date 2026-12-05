/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4a (profile J, `w16b6j-dev-v1`): **the stage readings on J's run,
and the stage doom events there with `hpos` and `hX` discharged.**

S2 (`jcso_doom_of_not_rel`) and S3b (`jcsi_doom_of_not_rel`) turn a refused stage relation into a stage doom event
`StgDoomAtV` at ANY transcript `τ`, under the named premises `hpos` (J's root comes before the stage's root operations)
and `hX` (the matrix the view reads at J's root position is J's matrix). The Fiat–Shamir bound (S4b) needs the doom at a
READING of the stage on J's run. Here (W16R2's `stg_inc_rd` / `stg_outc_rd` for J's fixed positions, `JRt`):

* `jcsr_preOps0`, `jcsr_bind_fit`: J's operations up to IN-C's end are the bind prefix and IN-C's operations; `bind_root`'s
  two absorbs fit.
* **`jcsr_inc_rd`**: on every trace of J's run, for every tail `rest` within `L` bytes, the transcript of J's operations
  up to IN-C's end followed by `rest` is a READING of IN-C (`StgRd`) with header the bind prefix and J's two-absorb frame
  (`Rt.hdr.length + 4` operations), under the head's schedule `Vi.bp (incCtx Vi.pub ch)`; `jcsr_canon_in`: the
  reading's canonical core is the decoder's guarantee (`rs_decodeStage_canon` on the plain bytes `decode_joint_in`
  decodes, `decodeJointIn_stage`).
* **`jcsr_hX`**: on every operation list starting with the bind prefix, the view's matrix at J's root position is the
  matrix extracted at J's root (`jXv_run`); with `jcXr_hXJ`, it is `jcXr`, J's census matrix at the decoded root.
* **`jcsr_inc_doom_run`**: on J's run, a refused `jcsInRel` at `jcXr` gives a reading of IN-C at that transcript AND
  IN-C's doom there, with `hpos` (`Rt.rootPos < Rt.hdr.length + 4 + 4`) and `hX` DISCHARGED.
* OUT-C: `jcsr_outFrame_ops`, **`jcsr_outc_rd`** (the transcript of J's operations through the 26 blocks, OUT-C's frame,
  head and slots, then any tail, is a reading of OUT-C, with header J's operations through the blocks and the frame),
  **`jcsr_outc_doom_run`** (a refused `jcsOutRel` at `jcXr` gives that reading and OUT-C's doom there, `hpos` and `hX`
  discharged).

Named premises added (strictly weaker, each a decoder or instance fact): `hcan` (IN-C's core canonical: discharged by
`jcsr_canon_in` under J's decoder `jDecIn`), `hcanO`, `hshO` (OUT-C's core canonical and of its slot shapes: the OUT-C
decoder's guarantee, abstract in J1), `hin` (`Rt.inOps` is IN-C's operation list: `rfl` at `jRtInst`), `hm`
(`incHeadDraws Vi.pub = 15`). Still named (unchanged from S2/S3b): `hXI`, `hepX`, `hepL`, `b ≤ 1`, `EpOkP`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on a concrete bind prefix (`ncrView`) the view's matrix at J's root
position is the extraction at the root it absorbs (`ncr_read`); the roots `zeroDig` and `ncrOne` give the matrices `0`
and `1` (`ncr_zero`, `ncr_one`), so `jcsr_hX`'s equation is a real reading and not a constant; `bind_root`'s operations
fit at `L = 2^20`. S4a creates no probability bound (S4b does), so no bound fixture is owed here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV
open ZK60.J
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc StgRd StgDoomAtV RtPart RtInc rtPartStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. IN-C's reading on J's run -/

section InRd

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof Bytes : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- **J's operations up to IN-C's end**: the bind prefix, then IN-C's operations. -/
theorem jcsr_preOps0 {InSeg OutSeg : Type}
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    Rt.preOps mS T 0 = Rt.bindPre T ++ Rt.inOps T.inSeg := by
  simp only [JRt.preOps, JRt.bindPre, List.range_zero, List.flatMap_nil, List.append_nil]

/-- `bind_root`'s two absorbs fit `L ≥ 2^20`. -/
theorem jcsr_bind_fit (sd root : Dig) (hL20 : 2 ^ 20 ≤ L) : ∀ op ∈ jBindOps sd root, op.len ≤ L := by
  intro op hop
  simp only [jBindOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · exact jop_fit hL20 (by simp [labJStmt]) (jdig_len sd)
  · exact jop_fit hL20 (by simp [labJRoot]) (jdig_len root)

end InRd

section InRd2

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- **IN-C'S READING ON J'S RUN** (W16R2's `stg_inc_rd` for J's fixed positions). On every trace of J's run, for every
tail `rest` within `L` bytes, the transcript of J's operations up to IN-C's end followed by `rest` is a reading of IN-C:
header the bind prefix and J's two-absorb frame (`Rt.hdr.length + 4` operations), the decoded core (canonical by `hcan`,
the decoder's guarantee), IN-C's slot phase accepted under the head's schedule, and the head and slots' operations in
place. -/
theorem jcsr_inc_rd (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L) :
    ∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) (incHeadDraws Vi.pub) (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest))
      (Rt.bindPre T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs := by
  obtain ⟨hv, -⟩ := jStageStepsS_inC T.hinC
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -⟩ := jIncVerify_ok (liftH G) Vi epRoot T.inSeg.1 _ _ _ _ hv
  have hs : Vi.slots (liftH G) T.inSeg.1.core
      (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0)) = .ok (recs, accW, t4) := hW
  have hfr : jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0)
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi) := by
    rw [jIncFrame_ops, jInHead_ops Rt T, runOps_append]
  rw [hfr] at hs
  obtain ⟨acc', hst⟩ := ZK60.ProtocolClassify.stg_inc_stageSlots (liftH G) Vi T.inSeg.1.core _ recs accW t4 hs
  obtain ⟨-, -, hfitI⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  obtain ⟨M, hM⟩ : ∃ M, Rt.inOps T.inSeg = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) T.inSeg.1.core
      (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 T.inSeg.1.core.slots) ++ M :=
    ⟨_, by rw [hin, ZK60.ProtocolClassify.rtPartStps_ops]; rfl⟩
  refine ⟨(Vi.headCh (liftH G) T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
    (Rt.bindPre T ++ jIncFrameOps Vi))).1, recs, ?_, ?_, hcan, ⟨T.inSeg.2.1.1, T.inSeg.2.1.2.1⟩, ⟨acc', t4, hst⟩,
    M ++ rest, ?_, ?_⟩
  · simp [JRt.bindPre, jBindOps, jIncFrameOps]
  · intro op hop
    simp only [JRt.bindPre, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact Rt.hhdrFit op h
    · exact jcsr_bind_fit _ _ hL20 op h
    · exact jIncFrameOps_fit Vi L hL20 op h
  · intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact hfitI op (by rw [hM]; exact List.mem_append_right _ h)
    · exact hrest op h
  · rw [jcsr_preOps0, hM, ZK60.ProtocolClassify.stg_incBp_root Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi))).1),
      ZK60.ProtocolClassify.stg_incBp_full Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi))).1)]
    simp only [List.append_assoc]

/-- **IN-C's core is canonical under J's decoder**: `decode_joint_in` (`jDecIn`) ends in the ordinary stage decoder on
the plain bytes (`decodeJointIn_stage`), whose output is canonical (`rs_decodeStage_canon`). -/
theorem jcsr_canon_in (Vi : IncV) (p : RtPart) (Gs : StageGeom) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)} {G : QB L → Dig}
    (hRi : (R G).decodeIn = jDecIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming)
    (T : JTrace E R I JT J tags cfg first l segs G) : Block.CoreCanon T.inSeg.1.core := by
  obtain ⟨-, hd⟩ := jTrace_decIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming hRi T
  obtain ⟨plain, hp⟩ := decodeJointIn_stage Gs geomOk pfx limit segTrailer opDec incoming _ _ _ _ _ _ hd
  have hgt' : Gs.g.slots.length = Gs.g.terms.length := by
    rw [Ic.hgeo ()]
    exact Ic.hgt ()
  exact (ZK60.ProtocolClassify.rs_decodeStage_canon hgt' hp).1

/-- **The view's matrix at J's root position is J's matrix at the decoded root**, on every operation list starting with
the bind prefix (`jXv_run`, `jcXr_hXJ`): `hX` of S2/S3b on J's run. -/
theorem jcsr_hX {K : Type} {InSeg OutSeg Bytes : Type}
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (Rt : JRt key domain L E R I) {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (rest : List Op) :
    jXv xJ Rt.rootPos (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Rt.bindPre T ++ rest))) = jcXr xJ absOf Lg E R segs G := by
  rw [jcXr_hXJ xJ absOf Lg E R I JT J tags cfg first l segs G T]
  unfold JRt.bindPre JRt.rootPos
  exact jXv_run xJ absOf (Lg G) (liftH G) _ Rt.hdr _ T.root rest

end InRd2

/-! ## 2. IN-C's doom on J's run, `hpos` and `hX` discharged -/

section InDoom

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_doom_of_not_rel jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.ProtocolClassify
open ZK60.Exec.StageCheck
open ZK60.RunShape.Shield (shieldS0)
open ZK60.TokenRun (ctlPos)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **IN-C'S DOOM ON J'S RUN** (S3b's `jcsi_doom_of_not_rel` placed on J's run, S4 step 1). On every trace of J's run
and for every tail `rest` within `L` bytes, at the transcript `τ` of J's operations up to IN-C's end followed by `rest`:
a refused `jcsInRel` at J's census matrix at the decoded root (`jcXr`) gives a READING of IN-C at `τ` (header the bind
prefix and J's frame, `Rt.hdr.length + 4` operations) AND IN-C's doom at `τ`. The premises `hpos` (J's root before
IN-C's root operations) and `hX` (the view's matrix is J's) of S3b are DISCHARGED here (`JRt.rootPos`, `jcsr_hX`).
Still named: `hXI` (ruling (c)), `hepX` (ruling (b)), `hepL`, the decoder's canonical core `hcan` (`jcsr_canon_in`
under `jDecIn`), `hin` (`rfl` at `jRtInst`) and `hm` (`incHeadDraws Vi.pub = 15`). -/
theorem jcsr_inc_doom_run (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH Rr : ℕ) (hrA : rA = 41) (hRr : 0 < Rr)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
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
    (eI : ℕ) (Lg : (QB L → Dig) → List (QB L × Dig)) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (tokX : (QB L → Dig) → shieldS0.Tok → GF)
    -- the token words are the endpoint matrix's entries at the view (W16R2: from `CloseIn`, ruling (c))
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < Rr) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest)))
        ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokX G t))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 tokX
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg E R segs) G) :
    (∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest))
        (Rt.bindPre T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs)
      ∧ StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf (Exec.Block.absOfC (chainEncB key domain hs L hL)) F
        (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
          (jCsIOI U jcsEv xJ Rt.rootPos epX))
        sshDgI eI (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest)) := by
  refine ⟨?_, ?_⟩
  · rw [← hm]
    exact jcsr_inc_rd hL20 Vi p cx0 epRoot Vo Rt hin mS T hcan rest hrest
  · have hpos : Rt.rootPos < Rt.hdr.length + 4 + 4 := by
      unfold JRt.rootPos
      omega
    have hX : jXv xJ Rt.rootPos (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest)))
        = jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg E R segs G := by
      rw [jcsr_preOps0, List.append_assoc]
      exact jcsr_hX Rt T xJ _ Lg _
    exact jcsi_doom_of_not_rel key domain hs hL U hbij hU tag h64 Rp hPV P0 Vi Epad hE n0 (Rt.hdr.length + 4) rA rH
      Rr hrA hRr xJ Rt.rootPos hpos epX hepL XI hepX hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos
      hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hostOf F eI G (Lg G) _ tokX
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg E R segs) hXI hX hnot

end InDoom

/-! ## 3. OUT-C's reading on J's run -/

section OutRd

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof Bytes : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- OUT-C's frame as operations (`stage_out_c.rs`: `pb-run-stage L + 1`, `pb-run-block w_digest`). -/
theorem jcsr_outFrame_ops (Vo : OutcV) (H : HIn → Dig) (t : Tr) :
    Vo.frame H t = runOps H t (ZK60.ProtocolClassify.rtOutcFrame Vo.stageIndex Vo.pub.wDigest) := by
  simp only [OutcV.frame, ZK60.ProtocolClassify.rtOutcFrame, runOps, Tr.absorbU64]

/-- An accepted OUT-C step of `jStageStepsS` is an accepted `jOutcVerify`. -/
theorem jcsr_outC_ok {H : HIn → Dig} {Vi : IncV} {p : RtPart} {epRoot : Dig} {Vo : OutcV}
    {seg : StageSeg} {t t' : Tr} {recs : List (Lane × TermClaim)} {ic : List Block.ZClaim}
    (h : (jStageStepsS (SrcC := SrcC) (Bytes := Bytes) (Blk := Blk) (WideClaims := WideClaims)
      (JointProof := JointProof) H Vi p epRoot Vo).outC seg t = some (t', recs, ic)) :
    jOutcVerify H Vo seg t = .ok ((recs, ic), t') := by
  simp only [jStageStepsS] at h
  split at h
  · rename_i ios oc t'' hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hv
  · cases h

/-- **OUT-C'S READING ON J'S RUN** (W16R2's `stg_outc_rd` for J's fixed positions). On every trace of J's run, for every
tail `rest` within `L` bytes: the transcript of J's operations through the 26 blocks, OUT-C's frame, OUT-C's head and
slots, then `rest`, is a reading of OUT-C with header J's operations through the blocks and the frame, under OUT-C's
one schedule, `m = 2`, `(0, γ, α)`. The core's canonicity and slot shapes (`hcanO`, `hshO`) are the OUT-C decoder's
guarantee (abstract in J1); `hfitB` is `jpre_fit`'s block fit. -/
theorem jcsr_outc_rd (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L) :
    ∃ ch rs, StgRd key domain L (fun _ => Vo.bp) 2 ((Rt.preOps mS T ZK60.J.blocks).length + 2) OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.preOps mS T ZK60.J.blocks ++ ZK60.ProtocolClassify.rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
      (Rt.preOps mS T ZK60.J.blocks ++ ZK60.ProtocolClassify.rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
      T.outSeg.core ch rs := by
  have hv := jcsr_outC_ok T.houtC
  obtain ⟨-, -, ch, recs, accJ, accW, t4, t5, t6, hst, -⟩ := jOutcVerify_ok (liftH G) Vo _ _ _ _ _ hv
  have e := (jOutHead_ops Rt mtag mS hPm hgeom hdecS T).1
  rw [jcsr_outFrame_ops, e, ← runOps_append] at hst
  refine ⟨ch, recs, by simp [ZK60.ProtocolClassify.rtOutcFrame], ?_, hcanO, hshO, ⟨accW, t4, hst⟩, rest, hrest, rfl⟩
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · exact jpre_fit Rt mS (by omega) T hfitB ZK60.J.blocks op (List.mem_append_left _ h)
  · exact ZK60.ProtocolClassify.rtOutcFrame_fit Vo.stageIndex Vo.pub.wDigest L hL20 op h

end OutRd

/-! ## 4. OUT-C's doom on J's run, `hpos` and `hX` discharged -/

section OutDoom

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcso_doom_of_not_rel)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel jcsEv jcsPix0)
open ZK60.ProtocolClassify
open ZK60.Exec.StageCheck
open ZK60.Exec.StageV (OutcPub outcLay)
open ZK60.RunShape.Shield (shieldS0)

variable {K : Type} [Field K] [Algebra GF K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S DOOM ON J'S RUN** (S2's `jcso_doom_of_not_rel` placed on J's run, S4 step 1). On every trace of J's run
and every tail `rest` within `L` bytes, at the transcript `τ` of J's operations through the blocks, OUT-C's frame, head,
slots and `rest`: a refused `jcsOutRel` at `jcXr` (with the verdict bound `b ≤ 1`, premise (d)) gives a READING of
OUT-C at `τ` AND OUT-C's doom there, at OUT-C's one verifier `Vo` (W16R2's family `F` taken constant, so its verdict
read-back `hW` is `rfl`). The premises `hpos` and `hX` of S2 are DISCHARGED (`JRt.preOps_bindPre`, `jcsr_hX`). -/
theorem jcsr_outc_doom_run (U : K) (tag : MTag) (h64 : 64 ≤ L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hL20 : 2 ^ 20 ≤ L) (absOf : QB L → Option (List UInt8)) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (b n0 rA rH e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlc : 0 < Vo.bp.logCols)
    (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    -- premise (d): the statement's verdict bound
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (Lg : (QB L → Dig) → List (QB L × Dig)) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b (jcXr xJ absOf Lg E R segs) G) :
    (∃ ch rs, StgRd key domain L (fun _ => Vo.bp) 2 ((Rt.preOps mS T ZK60.J.blocks).length + 2) OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
      (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) T.outSeg.core ch rs)
    ∧ StgDoomAtV U key domain P0 (fun _ => Vo.bp) 2 ((Rt.preOps mS T ZK60.J.blocks).length + 2) OutcV.bga hostOf
      absOf Fst
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 ((Rt.preOps mS T ZK60.J.blocks).length + 2) ogStage.lc ogStage.h
        ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO e (shd_ΛO U tag h64 O ((Rt.preOps mS T ZK60.J.blocks).length + 2)) G (Lg G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)) := by
  obtain ⟨more, hmore⟩ := JRt.preOps_bindPre Rt mS T ZK60.J.blocks
  refine ⟨jcsr_outc_rd hL20 Vi p epRoot Vo Rt mtag mS hPm hgeom hdecS T hfitB hcanO hshO rest hrest, ?_⟩
  have hlen : Rt.hdr.length + 2 ≤ (Rt.preOps mS T ZK60.J.blocks).length := by
    rw [hmore]
    simp [JRt.bindPre, jBindOps]
  have hpos : Rt.rootPos < (Rt.preOps mS T ZK60.J.blocks).length + 2 + (7 + 2) := by
    unfold JRt.rootPos
    omega
  have hX : jXv xJ Rt.rootPos (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)))
      = jcXr xJ absOf Lg E R segs G := by
    rw [hmore]
    simp only [List.append_assoc]
    exact jcsr_hX Rt T xJ absOf Lg _
  exact jcso_doom_of_not_rel U tag h64 hbij hU key domain absOf O P0 (fun _ => Vo) b n0
    ((Rt.preOps mS T ZK60.J.blocks).length + 2) rA rH e xJ Rt.rootPos hpos hostOf Fst hrA G (Lg G) _ hP hgt hgeomO
    hsl rfl hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn
    htn hceps (jcXr xJ absOf Lg E R segs) hX hnot

end OutDoom

/-! ## 5. Non-vacuity -/

section NonVac

/-- The fixture's oracle. -/
def ncrH : HIn → Dig := fun _ => zeroDig

/-- A second digest, distinct from `zeroDig`. -/
def ncrOne : Dig := List.Vector.replicate 32 1

/-- The fixture's matrix extractor: `0` everywhere at the zero digest's bytes, `1` at any other root. -/
def ncrX : List (QB 64 × Dig) → Option (List UInt8) → ℕ → GF :=
  fun _ b _ => if b = some zeroDig.toList then 0 else 1

/-- The view's matrix at J's root position (`1`, empty header) on the bind prefix with root `r`. -/
def ncrView (r : Dig) : ℕ → GF :=
  jXv ncrX ([] : List Op).length.succ (stgVw (fun _ => none) []
    (opTrace ncrH (Tr.newKeyed ncrH [] none) ([] ++ jBindOps zeroDig r ++ [])))

/-- The view reads the root the bind prefix absorbs (`jXv_run`, the step `jcsr_hX` rests on). -/
theorem ncr_read (r : Dig) : ncrView r = ncrX (Block.cutO (fun _ => none) (some r.toList) []) (some r.toList) :=
  jXv_run ncrX (fun _ => none) [] ncrH _ [] zeroDig r []

theorem ncr_zero : ncrView zeroDig = fun _ => 0 := by
  rw [ncr_read]
  funext i
  simp [ncrX]

theorem ncr_one_ne : ncrOne.toList ≠ zeroDig.toList := by
  intro h
  have := congrArg List.head? h
  simp [ncrOne, zeroDig] at this

theorem ncr_one : ncrView ncrOne = fun _ => 1 := by
  rw [ncr_read]
  funext i
  simp [ncrX, ncr_one_ne]

/-- The component's non-vacuity (gate convention): on a concrete bind prefix the view's matrix at J's root position
is the extraction at the absorbed root, and two different roots give different matrices (so `jcsr_hX`'s equation is
a real reading, not a constant); `bind_root`'s operations fit at `L = 2^20`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises r := r ≠ zeroDig ∧ ncrView r = fun _ => 1
  honestAccepts r := ncrView zeroDig = (fun _ => 0) ∧ ncrView r ≠ ncrView zeroDig
    ∧ ∀ op ∈ jBindOps zeroDig r, op.len ≤ 2 ^ 20

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨ncrOne, ⟨fun h => ncr_one_ne (congrArg List.Vector.toList h), ncr_one⟩, ncr_zero, ?_,
    jcsr_bind_fit (L := 2 ^ 20) zeroDig ncrOne le_rfl⟩
  rw [ncr_one, ncr_zero]
  intro h
  have := congrFun h 0
  simp at this

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd
