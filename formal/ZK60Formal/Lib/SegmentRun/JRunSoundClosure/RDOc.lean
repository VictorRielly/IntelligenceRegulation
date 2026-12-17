/-
D108, the S bundle's window system (the J7 instance lane), the hposN choice: **`hO` at S's OUT-C decoder** (the named
premise of `RDLn.vOCS_opsELen`), so the replay cap `nE = NRS` never cuts the run record, at every input and oracle.

`RDLn.vOCS_opsELen` took `hO : |outcOpsS cfg v od| ≤ 860` on the OUT-C decode `od` the recording pass returns. Here:

* **`OutQ`** (every recorded OUT-C decode satisfies a predicate), **`vSingOCF_outQ`**, **`vOCJsTG_outQ`** (generic in
  the authenticator and the decoders): the pass's OUT-C decode is `none` or a value its OUT-C decoder returned, at
  every oracle;
* **`vOCS_outDec`**: AT S, the recorded decode is a run of `decOut b.1` at some bytes, binding and position;
* **`decOutS_len`**: every value S's OUT-C decoder `DecOutS.decOutS` returns, at every oracle, has exactly `860`
  OUT-C operations (`outcOpsS`): the stage decoder `decodeStage` at `gOut` fixes the core's slot shape and its `A` /
  `H` group counts (`rt_decodeStage_spec`), and `gOut` closes no commitment (`closes = []`), so the part's step
  counts are `pOS`'s (`rtPartStps_length`, `OutShS.pO_eqG`, `PfVS.pOS_len`);
* **`hO_S`**: `hO` at S's decoder, every input and oracle, no premise; **`vOCS_opsELenS`**: at S's decoder the
  extended operations `opsE` number at most `NRS`, with `hO` discharged.

Named premises: `2^20 ≤ Lq` and the tower-data default's lengths `hd0` (as in `RDLn`). None carries a conclusion. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a recorded decode `some ()` satisfies `OutQ` at the true predicate;
failure control: `OutQ` at the false predicate fails on `some ()` (the decoder hypothesis is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDLn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDOc

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (stpsOps shapeLen)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (inPre_pred)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)

/-! ## 1. The pass's OUT-C decode (generic) -/

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **Every recorded OUT-C decode satisfies `P`** (`none` records nothing). -/
def OutQ (P : Oo → Prop) (r : Option Oo) : Prop := ∀ y, r = some y → P y

theorem outQ_none (P : Oo → Prop) : OutQ P none := fun _ h => by cases h

/-- **THE PASS'S OUT-C DECODE IS ONE ITS DECODER RETURNED**, at every oracle: when every value the OUT-C decoder
returns satisfies `P`, so does the recorded decode. -/
theorem vSingOCF_outQ (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (P : Oo → Prop)
    (hP : ∀ raw b p y, (decOutC raw b p).run G = some y → P y) :
    OutQ P ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
      G).1.2 := by
  unfold vSingOCF
  refine inPre_pred (fun r : (List JOut × Option Oo) × List (List Op) × List Op => OutQ P r.1.2) G domain
    key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ (outQ_none P) ?_
  intro t0 x
  rw [OC.run_bind]
  generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs x nb).run G = y
  unfold outOCF outOC
  rw [OC.run_bind]
  rcases segs[nb + 1]? with _ | raw
  · exact outQ_none P
  · simp only [OC.run_bind]
    exact fun z h => hP raw _ _ z h

end Loop

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`vSingOCF_outQ` on J's recording pass** (generic in the authenticator and the decoders). -/
theorem vOCJsTG_outQ (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (P : StageSeg × OutWire.DecodedOutAttachment × Dig → Prop)
    (hP : ∀ raw b p' y, (decOut raw b p').run G = some y → P y) :
    OutQ P ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.1.2 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_outQ G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs P hP

end J

/-! ## 2. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandOutR)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.StageV (outcAGroups outcHGroups)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS pOS pOG pO_eqG pAG pHG oPubS h15S jsoPOR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_slots_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (pOS_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (outcOpsS opsE outcOpsS_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (nOS NRS vOCS_opsELen)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **AT S THE RECORDED OUT-C DECODE IS A RUN OF `decOut b.1`**, at every input and oracle. -/
theorem vOCS_outDec (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    OutQ (fun y => ∃ raw bnd p, (decOut b.1 raw bnd p).run G = some y)
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.2 :=
  vOCJsTG_outQ G _ cfg.domain cfg.key _ _ _ _ (cfg.pubAt b.1) _ _ (decOut b.1) _ _ d0 _ _ _ o0 b.2 _
    (fun raw bnd p _ h => ⟨raw, bnd, p, h⟩)

/-- **EVERY VALUE S'S OUT-C DECODER RETURNS HAS `860` OUT-C OPERATIONS**, at every statement and oracle. -/
theorem decOutS_len (G : QB Lq → Dig) (s : ClsStmt Hdr) (raw : List UInt8) (bnd p : Dig)
    (y : StageSeg × OutWire.DecodedOutAttachment × Dig) (h : (decOutS Lq cfg s raw bnd p).run G = some y) :
    (outcOpsS cfg s.verdict (some y)).length = nOS := by
  rw [decOutS_run] at h
  have hx : OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
      (expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s))) bnd p raw = .ok y := by
    cases hx : OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
        (expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s))) bnd p raw with
    | error e =>
      rw [hx] at h
      simp [Except.toOption] at h
    | ok r =>
      rw [hx] at h
      simp only [Except.toOption, Option.some.injEq] at h
      rw [h]
  obtain ⟨plain, hplain, -, -⟩ := OutWire.decodeJointOut_spec _ _ _ _ _ _ y.1 y.2.1 y.2.2 hx
  obtain ⟨-, hcs, hcl⟩ := rt_decodeStage_spec (s := gOut (cfg.pubAt s)) rfl hplain
  have hcl0 : y.1.closes = [] := by
    change List.Forall₂ _ [] y.1.closes at hcl
    exact List.forall₂_nil_left_iff.mp hcl
  have hgt : (voS cfg s.verdict).bp.geom.slots.length = (voS cfg s.verdict).bp.geom.terms.length := rfl
  have hsh : StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core := ⟨hcs.1, hcs.2.1⟩
  have h1 : (rtOutcData (voS cfg s.verdict) y.1).pre.length
      = (jIncPart (jsoPOR lrV2 (voS cfg s.verdict) 8 29 10 outcAGroups outcHGroups
          (pAG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict)
          (pHG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict))).pre := by
    show (rtOutcFrame (voS cfg s.verdict).stageIndex (voS cfg s.verdict).pub.wDigest
      ++ (StageFS.stageRootOps (voS cfg s.verdict).bp y.1.core 2
        ++ Block.fullOps (voS cfg s.verdict).bp 0 y.1.core.slots)).length
      = 14 + shapeLen (voS cfg s.verdict).bp 0 (voS cfg s.verdict).bp.geom.slots - 3
    rw [List.length_append, List.length_append, StageFS.stageRootOps_length,
      jcspo_slots_len (voS cfg s.verdict).bp y.1.core hsh hgt]
    simp only [rtOutcFrame, List.length_cons, List.length_nil]
    omega
  have hX : (rtOutcData (voS cfg s.verdict) y.1).xO.groupVecs.length = 0 := by
    show (y.1.closes.headD IncV.ozk0).groupVecs.length = 0
    rw [hcl0]
    rfl
  have e := rtPartStps_length _ (rtOutcData (voS cfg s.verdict) y.1) h1 hcs.2.2.2.2.2.2.2.1
    hcs.2.2.2.2.2.2.2.2.1 hX
  rw [pO_eqG] at e
  exact e.trans (pOS_len cfg)

/-- **`hO` AT S'S OUT-C DECODER**, at every input and oracle, no premise. -/
theorem hO_S (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    (outcOpsS cfg b.1.verdict ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G).1.1.2).length ≤ nOS := by
  have hq := vOCS_outDec Lq cfg sJ (decOutS Lq cfg) d0 o0 b G
  generalize ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G).1.1.2 = od at hq
  rcases od with _ | y
  · rw [outcOpsS_none]
    exact Nat.zero_le _
  · obtain ⟨raw, bnd, p, hy⟩ := hq y rfl
    exact le_of_eq (decOutS_len Lq cfg G b.1 raw bnd p y hy)

/-- **AT S'S OUT-C DECODER THE REPLAY CAP `nE = NRS` NEVER CUTS THE RUN RECORD**, at every input and oracle. -/
theorem vOCS_opsELenS (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    (opsE cfg b.1.verdict ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G)).length ≤ NRS :=
  vOCS_opsELen Lq cfg sJ (decOutS Lq cfg) d0 o0 hL20 hd0 b G (hO_S Lq cfg sJ d0 o0 b G)

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Honest: a recorded `some ()` satisfies `OutQ` at the true predicate. Failure control: `OutQ` at the false predicate
fails on `some ()`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option Unit
  premises od := od = some ()
  honestAccepts od := OutQ (fun _ : Unit => True) od ∧ ¬ OutQ (fun _ : Unit => False) (some ())

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨some (), rfl, fun _ _ => trivial, fun h => h () rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDOc
