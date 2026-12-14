/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C at S, item (d): **OUT-C's datum on every accepted
run of S has the shape of a fixed, statement-free part `pOS cfg`**, so `OutAgTS.sOutRepTS_agree_trace`'s premise `hOut`
is discharged.

* `JsoPcsAR`, `JsoPcsHR` (the opening contracts `PcsOkLJ.RtPcsL lr` at OUT-C's `A`/`H` verifiers), `jsoPOR` (twin of
  `StageOpen.ProfO.jsoPO`), **`jso_outc_partOkR`** (twin of `ProfO.jso_outc_partOk`, generic in the leaf rule: `M`
  through `RtIncLJ.rt_mask_trR`, the openings through `RtPcsL.tr`);
* at S: `voS cfg v` (S's OUT-C verifier at verdict `v`: `LeafRuleExec.outcVAtR lrV2` at the pinned stage tag, statement,
  weights digest and output row, i.e. `(cfg.pubAt s).output` at `v = s.verdict`, `pubAt_outputS`), its contracts `pAS`,
  `pHS` (`PcsOkLJ.rcPcsAtR`), the statement-free part **`pOS cfg`** (`jsoPOR` at verdict `0`, `M` count `8`, claim
  counts `29`/`10`, groups `outcAGroups`/`outcHGroups`), **`pO_eq`** (the part at every verdict is `pOS cfg`);
  `stagePub_outCS` (an accepted OUT-C step of the installed stage record is an accepted `jOutcVerify`);
* **`hOutS`**: on every trace `T` of S, `RtPartOk Lq (jIncPart (pOS cfg)) (rtOutcData (cfg.pubAt s).output T.outSeg)`
  (the accepted OUT-C step `T.houtC`; the decoder's shape on `T.outSeg` through `T.hdecOut`,
  `OutWire.decodeJointOut_spec` and `Stages.RunPvO.jcspo_dec_shape`; the claim counts and slot bounds from the generic
  `rc_outcSlots_counts`, `rc_outcBounds`, `rc_outcGeom_gt`);
* **`sOutRepTS_agree_traceS`**: `OutAgTS.sOutRepTS_agree_trace` at `pO := pOS cfg` with `hOut` discharged: on every
  trace of S the twin and S's OUT-C stage prover have the same log and value; remaining premises `hhf` (public), `hL20`.

No premise carries a conclusion. No probability bound; the constant is untouched (`FixNXS.fixNX_le`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `pOS`'s `M` count is `8` and its closing opening has no group vector
(`0`); failure control: its `A` window count is not `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutAgTS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.RunCoverStage
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV IncV StageSeg)
open ZK60.J.Run (jIncPart)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO (jso_slots_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_slots_len jcspo_slots_fit jcspo_dec_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ (RtPcsL rcPcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 maskFieldR outcVAtR)
open ZK60.Circuit (gP GF)

/-! ## 1. The part's shape at any leaf rule -/

section Gen

variable (lr : LeafRule)

/-- The opening contract at OUT-C's `A` verifier, at the leaf rule `lr`. -/
abbrev JsoPcsAR (Vo : OutcV) : Type :=
  RtPcsL lr (fun (_ : Unit) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) =>
    Vo.pcsVerify H .a root cl o t)

/-- The opening contract at OUT-C's `H` verifier, at the leaf rule `lr`. -/
abbrev JsoPcsHR (Vo : OutcV) : Type :=
  RtPcsL lr (fun (_ : Unit) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) =>
    Vo.pcsVerify H .h root cl o t)

/-- **OUT-C's part** at the leaf rule `lr` (`ProfO.jsoPO`'s counts). -/
def jsoPOR (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsAR lr Vo) (pH : JsoPcsHR lr Vo) : RtPart :=
  ⟨14 + shapeLen Vo.bp 0 Vo.bp.geom.slots, 2 + shapeSq Vo.bp 0 Vo.bp.geom.slots, S, nA + pA.rows, gA, pA.m,
    nH + pH.rows, gH, pH.m, nA + pA.rows, 0, pA.m⟩

/-- **OUT-C'S DATA HAS THE PART'S SHAPE ON EVERY ACCEPTED OUT-C AT THE LEAF RULE `lr`** (twin of
`ProfO.jso_outc_partOk`). -/
theorem jso_outc_partOkR (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsAR lr Vo)
    (pH : JsoPcsHR lr Vo) (tagM : MTag) (hPm : Vo.maskVerify = maskFieldR lr tagM S)
    (hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
      (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H Vo.bp 2 OutcV.bga core t = .ok (ch, recs, acc, t4) →
        core.slots.length = Vo.bp.geom.slots.length →
          acc.claims.a.length = nA ∧ (acc.claims.h ++ [Vo.lay.logupSumClaim]).length = nH)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomLO : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ Lq
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ Lq)
    (H : HIn → Dig) (seg : StageSeg) (t : Tr) (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (ic : List Block.ZClaim)
    (t' : Tr) (hacc : ZK60.J.Run.jOutcVerify H Vo seg t = .ok ((ios, ic), t'))
    (hsh : StageFS.SlotsShape Vo.bp.geom seg.core) (hgA : seg.core.aOpen.groupVecs.length = gA)
    (hgH : seg.core.hOpen.groupVecs.length = gH) :
    RtPartOk Lq (jIncPart (jsoPOR lr Vo S nA nH gA gH pA pH)) (rtOutcData Vo seg) := by
  obtain ⟨hcl, -, ch, recs, accJ, accW, t4, t5, t6, hst, -, -, -, -, -, -, -, h5, -, -, h6, -, h7, -⟩ :=
    ZK60.J.Run.jOutcVerify_ok H Vo seg t ios ic t' hacc
  obtain ⟨hcA, hcH⟩ := hcnt H seg.core _ ch recs accW t4 hst hsh.1
  rw [hPm] at h5
  obtain ⟨-, hmq, hmp⟩ := RtIncLJ.rt_mask_trR lr tagM S H _ _ _ t4 t5 h5
  obtain ⟨-, hvA, hpA⟩ := pA.tr () H _ _ _ t5 t6 h6 nA hcA
  obtain ⟨-, hvH, hpH⟩ := pH.tr () H _ _ _ t6 t' h7 nH hcH
  have hx : seg.closes.headD IncV.ozk0 = IncV.ozk0 := by rw [hcl]; rfl
  refine ⟨?_, ?_, hgA, hgH, ?_, fun op hop => ?_⟩
  · show (rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ (StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots)).length
      = 14 + shapeLen Vo.bp 0 Vo.bp.geom.slots - 3
    rw [List.length_append, List.length_append, StageFS.stageRootOps_length, jcspo_slots_len Vo.bp seg.core hsh hgt]
    simp only [rtOutcFrame, List.length_cons, List.length_nil]
    omega
  · show sqN (rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ (StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots))
      = 2 + shapeSq Vo.bp 0 Vo.bp.geom.slots
    rw [sqN_append, sqN_append, rt_sqN_stageRoot, jso_slots_sq Vo.bp seg.core hsh hgt]
    simp only [rtOutcFrame, sqN]
    omega
  · show (seg.closes.headD IncV.ozk0).groupVecs.length = 0
    rw [hx]
    rfl
  · rw [rtPartStps_ops] at hop
    rcases List.mem_append.mp hop with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact rtOutcFrame_fit _ _ Lq hL20 op h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact StageFS.stageRootOps_len Vo.bp seg.core 2 Lq (by omega) op h2
        · exact jcspo_slots_fit Vo.bp seg.core Lq (by omega) hsh hgt hgeomLO op h2
    · rw [stpsOps_append, stpsOps_append, stpsOps_append] at h
      rcases List.mem_append.mp h with h1 | h1
      · exact mStps_fit S seg.core.maskOpen hmq hmp Lq hL20 op h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact pcsStps_fit _ _ seg.core.aOpen hvA hpA Lq hL20 op h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact pcsStps_fit _ _ seg.core.hOpen hvH hpH Lq hL20 op h3
          · have h3' : op ∈ stpsOps (pcsStps (nA + pA.rows) pA.m IncV.ozk0) := by
              rw [← hx]
              exact h3
            exact pcsStps_fit _ _ IncV.ozk0 (fun v hv => by simp [IncV.ozk0] at hv) (by simp [IncV.ozk0]) Lq hL20
              op h3'

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.StageV (OutcPub OutcGeo outcAGroups outcHGroups mGeom)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (stageStepsPub)
open private stageSteps from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (icsDS iRL_pos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (TrS hlS hqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepS sOutRepTS)

/-- **An accepted OUT-C step of the installed stage record is an accepted `jOutcVerify`** at `V.output`. -/
theorem stagePub_outCS {PB : Type} {H : HIn → Dig} {V : PublicInstance PB} {seg : StageSeg} {t t' : Tr}
    {recs : List (ZK60.J.Lane × ZK60.J.TermClaim)} {ic : List Block.ZClaim}
    (h : (stageStepsPub H V).outC seg t = some (t', recs, ic)) :
    ZK60.J.Run.jOutcVerify H V.output seg t = .ok ((recs, ic), t') := by
  simp only [stageStepsPub, stageSteps] at h
  cases hv : ZK60.J.Run.jOutcVerify H V.output seg t with
  | error e => rw [hv] at h; cases h
  | ok r =>
    rw [hv] at h
    obtain ⟨⟨ios, oc⟩, t''⟩ := r
    simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- **S's OUT-C verifier form at verdict `v`** (rule `lrV2`, at a public-data base `O`, geometry `geo`). -/
noncomputable abbrev voG (tag : MTag) (O : OutcPub) (geo : OutcGeo) (v : ℕ) : OutcV :=
  outcVAtR lrV2 tag (rcVerdict O v) geo shdP_stgDim Exec.Block.R13.blkDim 27 2 2 256 256

/-- The opening contract at `voG`'s `A` verifier. -/
noncomputable def pAG (tag : MTag) (O : OutcPub) (geo : OutcGeo) (h15 : 2 ^ O.lt + 256 ≤ 2 ^ 15) (v : ℕ) :
    JsoPcsAR lrV2 (voG tag O geo v) :=
  rcPcsAtR lrV2 _ tag O.lt 2 256 (voG tag O geo v).lay.aRows (fun _ _ _ _ _ _ => rfl) (by norm_num) h15

/-- The opening contract at `voG`'s `H` verifier. -/
noncomputable def pHG (tag : MTag) (O : OutcPub) (geo : OutcGeo) (h15 : 2 ^ O.lt + 256 ≤ 2 ^ 15) (v : ℕ) :
    JsoPcsHR lrV2 (voG tag O geo v) :=
  rcPcsAtR lrV2 _ tag O.lt 2 256 (voG tag O geo v).lay.hRows (fun _ _ _ _ _ _ => rfl) (by norm_num) h15

/-- **OUT-C's part, verdict-free** (at verdict `0`). -/
noncomputable def pOG (tag : MTag) (O : OutcPub) (geo : OutcGeo) (h15 : 2 ^ O.lt + 256 ≤ 2 ^ 15) : RtPart :=
  jsoPOR lrV2 (voG tag O geo 0) 8 29 10 outcAGroups outcHGroups (pAG tag O geo h15 0) (pHG tag O geo h15 0)

/-- **The part at every verdict is `pOG`.** -/
theorem pO_eqG (tag : MTag) (O : OutcPub) (geo : OutcGeo) (h15 : 2 ^ O.lt + 256 ≤ 2 ^ 15) (v : ℕ) :
    jsoPOR lrV2 (voG tag O geo v) 8 29 10 outcAGroups outcHGroups (pAG tag O geo h15 v) (pHG tag O geo h15 v)
      = pOG tag O geo h15 := by
  have hl : (voG tag O geo v).lay = (voG tag O geo 0).lay :=
    (rc_outcLay_verdict O geo.bLogN v).trans (rc_outcLay_verdict O geo.bLogN 0).symm
  have hg : (voG tag O geo v).bp.geom = (voG tag O geo 0).bp.geom := by
    show mGeom (voG tag O geo v).lay shdP_stgDim outcAGroups outcHGroups
      = mGeom (voG tag O geo 0).lay shdP_stgDim outcAGroups outcHGroups
    rw [hl]
  have hd : (voG tag O geo v).bp.draws = (voG tag O geo 0).bp.draws :=
    (rc_outcBp_draws (voG tag O geo v)).trans ((rc_outcDraws_verdict O v).trans ((rc_outcDraws_verdict O 0).symm.trans
      (rc_outcBp_draws (voG tag O geo 0)).symm))
  have hrA : (pAG tag O geo h15 v).rows = (pAG tag O geo h15 0).rows := by
    show (voG tag O geo v).lay.aRows = (voG tag O geo 0).lay.aRows
    rw [hl]
  have hrH : (pHG tag O geo h15 v).rows = (pHG tag O geo h15 0).rows := by
    show (voG tag O geo v).lay.hRows = (voG tag O geo 0).lay.hRows
    rw [hl]
  have hmA : (pAG tag O geo h15 v).m = (pAG tag O geo h15 0).m := rfl
  have hmH : (pHG tag O geo h15 v).m = (pHG tag O geo h15 0).m := rfl
  unfold pOG jsoPOR
  rw [hg, rc_shapeLen_congr _ _ hd, rc_shapeSq_congr _ _ hd, hrA, hrH, hmA, hmH]

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's OUT-C public data without the verdict. -/
noncomputable abbrev oPubS : OutcPub := shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest

/-- **S's OUT-C verifier at verdict `v`**. -/
noncomputable abbrev voS (v : ℕ) : OutcV := voG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) v

/-- `(cfg.pubAt s).output` is `voS` at the statement's verdict. -/
theorem pubAt_outputS (s : ClsStmt Hdr) : (cfg.pubAt s).output = voS cfg s.verdict := rfl

/-- The opening width fits at S (`lt = 12`). -/
theorem h15S : 2 ^ (oPubS cfg).lt + 256 ≤ 2 ^ 15 := by
  rw [show (oPubS cfg).lt = 12 from rfl]
  norm_num

/-- **S's OUT-C part, statement-free.** -/
noncomputable def pOS : RtPart := pOG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg)

/-- **OUT-C'S DATUM HAS `pOS`'S SHAPE ON EVERY TRACE OF S** (`OutAgTS`'s `hOut`). -/
theorem hOutS {sJ s : ClsStmt Hdr} {l : ℕ} {segs : (QB Lq → Dig) → List (List UInt8)} {G : QB Lq → Dig}
    (T : TrS Lq hL20 cfg sJ s l segs G) :
    RtPartOk Lq (jIncPart (pOS cfg)) (rtOutcData (cfg.pubAt s).output T.outSeg) := by
  have hacc := stagePub_outCS (H := liftH G) (V := cfg.pubAt s) T.houtC
  have hdo0 : ((ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.runStepsR lrV2 (liftH G) (cfg.pubAt s)).decodeOut T.rawO
      (Tr.state T.tr0) ((posOC (T.st ZK60.J.blocks).1).run G)).map (fun r => (r.1, r.2.1.bytes, r.2.2))
      = some (T.outSeg, T.proof, T.endO) := by
    rw [← iRL_pos (cfg.pubAt s) (icsDS hL20 cfg s) G]
    exact T.hdecOut
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp hdo0
  have ho1 : o.1 = T.outSeg := congrArg Prod.fst hoe
  have hj : (ZK60.Lib.SegmentRun.JHonest.OutWire.decodeJointOut (gOut (cfg.pubAt s)) ZK60.Lib.SegmentRun.JHonest.OutWire.shield3bOutJointGeo
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag
        (gOut (cfg.pubAt s)))
      (Tr.state T.tr0) ((posOC (T.st ZK60.J.blocks).1).run G) T.rawO).toOption = some o := ho
  have hcs : Block.CoreShape (gOut (cfg.pubAt s)).g o.1.core := by
    cases hx : ZK60.Lib.SegmentRun.JHonest.OutWire.decodeJointOut (gOut (cfg.pubAt s)) ZK60.Lib.SegmentRun.JHonest.OutWire.shield3bOutJointGeo
        (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag
          (gOut (cfg.pubAt s)))
        (Tr.state T.tr0) ((posOC (T.st ZK60.J.blocks).1).run G) T.rawO with
    | error e =>
      rw [hx] at hj
      simp [Except.toOption] at hj
    | ok r =>
      rw [hx] at hj
      simp only [Except.toOption, Option.some.injEq] at hj
      subst hj
      obtain ⟨plain, hplain, -, -⟩ := ZK60.Lib.SegmentRun.JHonest.OutWire.decodeJointOut_spec _ _ _ _ _ _ r.1 r.2.1 r.2.2 hx
      exact (jcspo_dec_shape (s := gOut (cfg.pubAt s)) rfl hplain).2
  rw [ho1] at hcs
  have hsh : StageFS.SlotsShape (voS cfg s.verdict).bp.geom T.outSeg.core := ⟨hcs.1, hcs.2.1⟩
  have hgA : T.outSeg.core.aOpen.groupVecs.length = outcAGroups := hcs.2.2.2.2.2.2.2.1
  have hgH : T.outSeg.core.hOpen.groupVecs.length = outcHGroups := hcs.2.2.2.2.2.2.2.2.1
  have h400 : 400 ≤ Lq := le_trans (by norm_num) hL20
  have hP := jso_outc_partOkR lrV2 Lq hL20 (voS cfg s.verdict) 8 29 10 outcAGroups outcHGroups
    (pAG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict)
    (pHG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict) cfg.P₀.stageTag rfl
    (fun H core t ch recs acc t4 h hsl => by
      obtain ⟨hA, hH, -, -⟩ := rc_outcSlots_counts H (voS cfg s.verdict) core t ch recs acc t4 h hsl
      exact ⟨hA, hH⟩)
    (rc_outcGeom_gt _)
    (fun k hk => by
      obtain ⟨-, h2, h3⟩ := rc_outcBounds (voS cfg s.verdict) k hk
      exact ⟨by omega, by omega⟩)
    (liftH G) T.outSeg (T.st ZK60.J.blocks).1 T.outRecs T.ic T.tr2 hacc hsh hgA hgH
  rw [pO_eqG] at hP
  exact hP

variable (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

include hhf in
/-- **CONDITION 1 AT S, OUT-C, WITH THE DATUM'S SHAPE DISCHARGED**: on every trace of S, OUT-C's padded twin at
`(hlS, hqS)` and part `pOS cfg` has the same log and value as S's OUT-C stage prover. -/
theorem sOutRepTS_agree_traceS {sJ s : ClsStmt Hdr} {l : ℕ} {segs : (QB Lq → Dig) → List (List UInt8)}
    {G : QB Lq → Dig} (d0 : ZK60.B6b.TowerExec.BlockSrc × List Fp2 × List Fp2) (T : TrS Lq hL20 cfg sJ s l segs G) :
    (sOutRepTS Lq cfg sJ s d0 (pOS cfg) (hlS cfg sJ) (hqS cfg sJ) (segs G)).runLog G
      = (sOutRepS Lq cfg sJ s d0 (pOS cfg) (segs G)).runLog G :=
  OutAgTS.sOutRepTS_agree_trace Lq hL20 cfg hhf d0 (pOS cfg) T (hOutS Lq hL20 cfg T)

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- A part of `jsoPOR`'s form (single phase `14`, `M` count `8`, no closing group vector). -/
def fxPO : RtPart := ⟨14, 2, 8, 105, 16, 64, 48, 5, 64, 105, 0, 64⟩

/-- The component's non-vacuity (gate convention): the IN-C/OUT-C profile part drops three single-phase operations
(`11`), `M`'s count is `8` and the closing opening has no group vector; failure control: `A`'s window is not empty. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := RtPart
  premises p := p = fxPO
  honestAccepts p := (jIncPart p).pre = 11 ∧ (jIncPart p).S = 8 ∧ (jIncPart p).gX = 0 ∧ (jIncPart p).wA ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxPO, rfl, rfl, rfl, rfl, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS
