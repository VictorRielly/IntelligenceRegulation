/-
D102 step 7, lane J7 closure, session 16, item 1: **this lane's own premises of `AsmJ.jrun_knowledge_J` discharged
at the installed instance**, as one corollary `jrun_knowledge_JR`.

Discharged (each by a lemma of this file, no premise added for it):
* `hcard`: `BlockAlgFinal.card_K_gt` (a field over Goldilocks has more than `78` elements);
* `Rm`, `Wd`, `hlin`: the mask rows are `jcRmJ` (`Link.mRowX` at `23` slots over the columns `colsC` that `M`'s
  table reads), `Wd := 512`; `hlin` is `jcRmJ_hlin` (`Link.msOfTab_mlin`, from the instance's `msX`);
* `hNs`: `jcNsJ_of` (J's installed slot list is W16R2's Shieldstral list, `jPk_slots`; `w16r2_shield_mask_facts`,
  `w16r2_shield_slot64` at `Wd = 512`);
* `d0`/`hd0`, `o0`/`ho0`: the replay's default values `jcD0J src0` (`111` and `45` zero words) and
  `jcO0J c0` (empty header);
* the run schedule `Rt` is J's installed one (`hRt : Rt = jRtInst …`, a definition, `rfl` at `Rt := jRtInst …`, with
  the stages on decoded segments `I := jStageStepsS …`, the statement digest `stmtD0`, the block digests `bdig0`), so
  `hsd`, `hbd` (`jcRtJ_hsd`, `jcRtJ_hbd`, definitional), `inSq := (jIncPart p).sq` with `hin` (`jcRtJ_hin`, by
  `InCnt.jcInst_hin`), and the header bounds `hRtL`, `hRtS` (`jcRtJ_hRtL`, `jcRtJ_hRtS`: the installed header has `8`
  operations and no squeeze, `jHdr_length`, `clsHdrOps_sqN`) are DISCHARGED; what remains of `hRtL`/`hRtS` is the
  IN-C part's own numerics `hpL : (jIncPart p).len + 40226 ≤ 2^20`, `hpS : (jIncPart p).sq + 28210 < 2^64`
  (equivalent to `hRtL`/`hRtS` at the installed header).

Still open from this lane's list, and why:
* `hE`, `hRb`, `hRs`, `hst`, `hpos`, `hdi`, `hRd`: component equations of the abstract verifier records `E G`, `R G`
  (J1's `Entry`/`RunSteps` model the Rust verifier's functions as fields); they say WHICH functions the fields are and
  hold by definition at a concrete record, but are not provable for an arbitrary record;
* `Ic : RtInc …` (IN-C's transcript contract; built at L29's verifier by `rcIncAt`) and `hpL`, `hpS` (the IN-C part's
  numerics, evaluable at the installed IN-C verifier `shdP_incV`): shared with the stage lanes;
* `rE`, `QE`, `XE4` (the endpoints' `.inp`/`.out` matrices): constrained only by `hIO` (ruling (i)); they are the IO
  lane's data, chosen together with `hIO`'s `ev`.
`hR : ShieldU1Run Rp` and `hAdv` are the statement's scope (an installed run, a query-bounded adversary).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the slot facts `jcNsJ` hold at slot `22` (the last slot) of every
block; failure fixture `jcNsJ_fix`: at `Wd = 2` (in place of `512`) the width conjunct fails at slot `0`, so the mask
width is load-bearing; and `jcRmJ_out`: the mask rows are `0` past the `23` slots.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InCnt
import ZK60Formal.BlockAlgFinal
import ZK60Formal.SlotPolyInstMask
import ZK60Formal.BlockInstW16Shield
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJR

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.Exec.Link (sqN)
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.ReplayDec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4 (JcIOAgree)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ExpandJ (jcFirstOCJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.B6b.TowerExec (FirstBlock Role FirstGeo BlockSrc FirstRungP)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1 ShieldU1Run)
open ZK60.ProtocolClassify (shdP_w16Pub RtPart RtInc ClsHdrW ClsStmt clsStart)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The mask rows, their linearity, the slot shapes -/

section Mask

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The installed mask rows**: `M`'s decoded mask polynomials at `23` slots over the columns `M`'s table reads
(`Link.mRowX`), at every block. -/
noncomputable def jcRmJ (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) : ℕ → Cuts3 L → RootsO → ℕ → ℕ → K :=
  fun _ cu rt => Link.mRowX U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1)

/-- **`hlin` at the installed instance**: an instance whose `M` semantics is `msOfTab` at `23` slots over `colsC`
reads every functional linearly on `jcRmJ`'s rows, width `512`. -/
theorem jcRmJ_hlin (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
    {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hms : ∀ k, (bi k).msX = fun cu rt ts =>
      Link.msOfTab U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1) ts) :
    ∀ k cu rt, MLin U ((bi k).msX cu rt) (jcRmJ U tag hL20 k cu rt) 512 := by
  intro k cu rt
  rw [hms k]
  exact Link.msOfTab_mlin U 23 _

/-- **The slot facts at J's installed block parameters** (W16R2's Shieldstral slot list), width `512`. -/
theorem jcNsJ (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (k j : ℕ) (hj : j < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length) :
    0 < (slotShape (jPk tag ioIn ioOut checkOpening Rp k) j).1 + (slotShape (jPk tag ioIn ioOut checkOpening Rp k) j).2.1
    ∧ (slotShape (jPk tag ioIn ioOut checkOpening Rp k) j).1
        + (slotShape (jPk tag ioIn ioOut checkOpening Rp k) j).2.1 < 64
    ∧ ((slotShape (jPk tag ioIn ioOut checkOpening Rp k) j).1
        + (slotShape (jPk tag ioIn ioOut checkOpening Rp k) j).2.1)
        * (slotShape (jPk tag ioIn ioOut checkOpening Rp k) j).2.2 + 2 ≤ 512 := by
  have hlen : W16R2.shieldSlots.length = 23 := by decide
  rw [jPk_slots, hlen] at hj
  have h1 := w16r2_shield_mask_facts j hj
  have h2 := w16r2_shield_slot64 j hj
  simp only [slotShape, jPk_slots]
  exact ⟨h1.2.1, h2, h1.2.2⟩

/-- **`hNs` at the installed instance** (`Wd := 512`) for every family of instances at J's block parameters. -/
theorem jcNsJ_of (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
    {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hjp : ∀ k, (bi k).jp.P = jPk tag ioIn ioOut checkOpening Rp k) :
    ∀ k j, j < (bi k).jp.P.geom.slots.length
      → 0 < (slotShape (bi k).jp.P j).1 + (slotShape (bi k).jp.P j).2.1
      ∧ (slotShape (bi k).jp.P j).1 + (slotShape (bi k).jp.P j).2.1 < 64
      ∧ ((slotShape (bi k).jp.P j).1 + (slotShape (bi k).jp.P j).2.1) * (slotShape (bi k).jp.P j).2.2 + 2 ≤ 512 := by
  intro k j hj
  rw [hjp k] at hj ⊢
  exact jcNsJ tag ioIn ioOut checkOpening Rp k j hj

end Mask

/-! ## 2. The replay's default values and J's installed run schedule -/

section Sched

/-- **The replay's default decoded block** (`111` and `45` zero words). -/
def jcD0J (src0 : BlockSrc) : BlockSrc × List Fp2 × List Fp2 :=
  (src0, List.replicate 111 Fp2.zero, List.replicate 45 Fp2.zero)

theorem jcD0J_len (src0 : BlockSrc) : (jcD0J src0).2.1.length = 111 ∧ (jcD0J src0).2.2.length = 45 :=
  ⟨List.length_replicate .., List.length_replicate ..⟩

/-- **The replay's default output** (empty header). -/
def jcO0J (c0 : Core) : JOut := (([], none), c0)

variable {L : ℕ} {Blk WideClaims JointProof : Type} {Hdr : Type}
variable (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
  (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
  (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (Gs : StageGeom) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
  (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig)
  (E : (QB L → Dig) → Entry (jSig BlockSrc (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
  (R : (QB L → Dig) → RunSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
  (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = clsStart domain key hw (liftH G) s)
  (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) stmtD0)
  (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
  (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
  (hRt : Rt = jRtInst key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb
    hRs)

include hRt in
/-- `hsd` at the installed schedule. -/
theorem jcRtJ_hsd : ∀ G, Rt.stmtD G = stmtD0 := by
  subst hRt
  intro G
  rfl

include hRt in
/-- `hbd` at the installed schedule. -/
theorem jcRtJ_hbd : ∀ G, Rt.bdig G = bdig0 := by
  subst hRt
  intro G
  rfl

include hRt in
/-- **`hin` at the installed schedule** (`InCnt.jcInst_hin`), `inSq := (jIncPart p).sq`, for every decoder. -/
theorem jcRtJ_hin (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) :
    ∀ (raw : List UInt8) (a p' : Dig) (d : JInSeg Vi p × Dig × Dig), decIn0 raw a p' = some d →
      (Rt.inOps d.1).length = Rt.inLen ∧ sqN (Rt.inOps d.1) = (jIncPart p).sq := by
  subst hRt
  exact InCnt.jcInst_hin key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE
    hRb hRs decIn0

include hRt in
/-- **`hRtL` at the installed schedule**: the header has `8` operations; the rest is IN-C's part length. -/
theorem jcRtJ_hRtL (hpL : (jIncPart p).len + 40226 ≤ 2 ^ 20) : Rt.hdr.length + Rt.inLen + 40218 ≤ 2 ^ 20 := by
  subst hRt
  show (ZK60.ProtocolClassify.clsHdrOf hw s).length + (jIncPart p).len + 40218 ≤ 2 ^ 20
  rw [jHdr_length]
  omega

include hRt in
/-- **`hRtS` at the installed schedule**: the header squeezes nothing; the rest is IN-C's part squeezes. -/
theorem jcRtJ_hRtS (hpS : (jIncPart p).sq + 28210 < 2 ^ 64) : sqN Rt.hdr + (jIncPart p).sq + 28210 < 2 ^ 64 := by
  subst hRt
  show sqN (ZK60.ProtocolClassify.clsHdrOf hw s) + (jIncPart p).sq + 28210 < 2 ^ 64
  rw [ZK60.ProtocolClassify.clsHdrOf, ZK60.ProtocolClassify.clsHdrOps_sqN]
  omega

end Sched

/-! ## 3. The corollary -/

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {Blk WideClaims JointProof : Type}

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE, this lane's premises discharged**: `AsmJ.jrun_knowledge_J` with
`hcard`, `Rm`, `Wd`, `hlin`, `hNs`, `d0`/`hd0`, `o0`/`ho0`, and (at J's installed run schedule `Rt = jRtInst …`)
`hsd`, `hbd`, `inSq`/`hin`, `hRtL`, `hRtS` discharged; the remaining named premises are listed in the module
header. -/
theorem jrun_knowledge_JR (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L)
    -- the installed run header and IN-C/OUT-C stages
    {Hdr : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (Vi : IncV) (p : RtPart) (Gs : StageGeom) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx)
    (epRoot : Dig) (Vo : OutcV)
    (hpL : (jIncPart p).len + 40226 ≤ 2 ^ 20) (hpS : (jIncPart p).sq + 28210 < 2 ^ 64)
    (E : (QB L → Dig) → Entry (jSig BlockSrc (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : BlockSrc → FirstBlock FirstRungP)
    (Gf : FirstGeo) (allowZero : Bool)
    -- the verifier records' component equations (run data)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) stmtD0)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    -- J's installed run schedule (a definition)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hRt : Rt = jRtInst key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE
      hRb hRs)
    -- the replay's default values
    (src0 : BlockSrc) (c0 : Core)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    -- tower lane: the code data of the per-role tie
    {ι : Type} [Fintype ι] (dA dH : ℕ) (posI : ι → ℕ) (kr rows : ℕ) (hkr : 7 ≤ kr)
    (encG : (Fin (2 ^ 20) → GF) →ₗ[GF] (ι → GF)) (e Q : ℕ)
    -- IO (ruling (i)): the endpoints' matrices
    (rE QE : ℕ → Cm → ℕ)
    (XE4 : (k : ℕ) → List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE k cm)
      → Fin (2 ^ rowLog (jPk tag ioIn ioOut checkOpening Rp k) cm + QE k cm) → K)
    -- the 26 instances ARE the construction (definition), with the installed mask rows
    (bi : (k : ℕ) → BlkInst4 K L BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hbi : ∀ k, bi k = jcBi4R U (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
      (jcJ_hlc tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
      (Rt.hdr.length + 2 + Rt.inLen
        + ZK60.J.Run.jBlksLen (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) k + 2)
      (Rt.hdr.length + 1)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
          (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) bdig0 (jcD0J src0)) (jcO0J c0) k))
      (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) (rE k) (QE k) (XE4 k)
      (jcRmJ U tag hL20 k)
      (jcLyJ k).cnA (jcLyJ k).cnM ioIn ioOut ev k (xc4J xJ)
      (fun cu rt ts => Link.msOfTab U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1) ts)
      (jcPbJ hR k) (shdP_w16Pub (jcLyJ k) (jcPbJ hR k)) (fun _ => True))
    -- IO (ruling (i))
    (hIO : ∀ k, k < blocks → ∀ cu c4 jr rt, JcIOAgree U (jPk tag ioIn ioOut checkOpening Rp k) ev k
      (xc4J xJ cu c4 jr rt)
      (jcDof4R (jPk tag ioIn ioOut checkOpening Rp k) (jcJ_hlc tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0 k) (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) (rE k) (QE k)
        (XE4 k) cu c4 jr rt))
    (n : ℕ → ℕ) (h21 : ∀ k, n k ≤ (bi k).jp.P.draws 21) (h22 : ∀ k, n k ≤ (bi k).jp.P.draws 22)
    (aIn aOut : (k : ℕ) → Cuts3 L → RootsO → (Fin (n k) → Bool) → K)
    (bIn4 bOut4 : (k : ℕ) → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin (n k) → Bool) → K)
    (pos : (k : ℕ) → CtU1 × CwU1 → (Fin (n k) → Bool)) (πr : K → GF) (ix : CtU1 × CwU1 → ℕ)
    (hA : ∀ k cu rt c, ((bi k).xtE cu rt).X c = πr (aIn k cu rt (pos k c))
      ∧ ((bi k).xtE cu rt).X2 c = πr (aOut k cu rt (pos k c)))
    (hB : ∀ k cu c4 jr rt c, bIn4 k cu c4 jr rt (pos k c) = xc4J xJ cu c4 jr rt (k * width + ix c)
      ∧ bOut4 k cu c4 jr rt (pos k c) = xc4J xJ cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ k G bga rs acc, AccTJ4 U key domain hs hL k
        (jcAt4H (bi k) (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G) G bga rs acc →
      SchedVan U (bi k).jp.P (ioDefSchedJ (bi k).jp.P (n k) (h21 k) (h22 k) (aIn k) (aOut k)
          (fun cu rt => bIn4 k cu (cut4 key domain hs hL (bi k).jpos (bi k).A G) (jr4 (bi k).jpos (bi k).A G) rt)
          (fun cu rt => bOut4 k cu (cut4 key domain hs hL (bi k).jpos (bi k).A G) (jr4 (bi k).jpos (bi k).A G) rt))
        (cutsOf key domain hs hL (bi k).A G) (rootsOf ((bi k).A.run G).2) bga rs)
    -- run, stage and tower lanes
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
        ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
        ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
        ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k
        ((jcAt4H (bi k) (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G).atG key domain hs hL G) G)
        ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k
      (jcAt4H (bi k) (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G).base G) ≤ εlater k) :
    let fJ : ∀ k, k < blocks → JcBlk4NH (Ct := CtU1) (Cw := CwU1) (Cg := CgU1) (Cj := CjU1) (Cd := CdU1)
        (Cf := CfU1) (Lay := jcLayJ k) U key domain hs hL famsLogUpW16U1 πr ix SgIxU1 PrIxU1 TbIxU1 xJ k (bi k)
        (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH :=
      fun k hk => jcBlk4NH_RJ U hU hK2 key domain hs hL hL20 πr ix xJ k
        (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0 (jcLyJ k) (jcLyJ_mem k) (jcPbJ hR k) (jcPbJ_hPk tag ioIn ioOut checkOpening hR k hk)
        dA dH posI kr rows hkr encG e Q Rt.hdr.length Rt.inLen
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) _ (rE k) (QE k) (XE4 k)
        (jcRmJ U tag hL20 k) ev
        (xc4J xJ) _ (fun _ => True) (bi k) (hbi k)
        (fun G hacc => jcDec_inst key domain Rt (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
          tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G)) k
          (jcAtH (SrcC := BlockSrc) (FP := FirstRungP) (S := shieldShape (jcLyJ k))
            (Lay := jcLayJ k) (bi k).base (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G) Adv Rt.hdr
          Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 lim mLim expand maxTower _ (jcO0J c0) (by rw [hbi k]; rfl)
          (by rw [hbi k]; rfl) (by rw [hbi k]; rfl) rfl G hacc)
        (card_K_gt K) 512
        (jcRmJ_hlin U tag hL20 bi (fun k => by rw [hbi k]; rfl) k)
        (jcNsJ_of tag ioIn ioOut checkOpening Rp bi (fun k => by rw [hbi k]; rfl) k) (hIO k hk)
        (by rw [hbi k]; show 22 < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length
            rw [jPk_slots]; decide)
        (n k) (h21 k) (h22 k) (aIn k) (aOut k) (bIn4 k) (bOut4 k) (pos k) (hA k) (hB k) (hvIO k)
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R
            (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
            (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
            (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
              ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
            (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD (K := K) (L := L) (Ct := CtU1) (Cw := CwU1) (Cg := CgU1) (Cj := CjU1) (Cd := CdU1)
            (Cf := CfU1) (SrcC := BlockSrc) (FP := FirstRungP) (S := fun k => shieldShape (jcLyJ k))
            (Lay := fun k => jcLayJ k) key domain hs hL πr ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k
          + jMEps (K := K) 34 23 (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j))))
          + (if h : k < blocks then (fJ k h).eSc (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0)
          + (if h : k < blocks then (fJ k h).eRel (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0)
          + (if h : k < blocks then (fJ k h).eLk (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0))
        + ∑ k ∈ Finset.range blocks, (if h : k < blocks then (fJ k h).eIO (qa + (1 + (Rt.hdr.length
            + ((2 + Rt.inLen) + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
              first0 (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0) := by
  intro fJ
  exact jrun_knowledge_J (K := K) (L := L) (InSeg := JInSeg Vi p) (OutSeg := StageSeg) (Blk := Blk)
    (WideClaims := WideClaims) (JointProof := JointProof) U hU hK2 key domain hs hL hL64 hL20 E R
    (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT l tag ioIn ioOut checkOpening Rp hR srcEval tags kOpen nttLog
    first0 Gf allowZero Rt stmtD0
    (jcRtJ_hsd key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs Rt hRt) bdig0
    (jcRtJ_hbd key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs Rt hRt) st0 pos0 hst
    hpos decIn0 hdi (jIncPart p).sq
    (jcRtJ_hin key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs Rt hRt decIn0)
    lim mLim expand maxTower hRd hRs (jcD0J src0) (jcD0J_len src0) (jcO0J c0) rfl
    (jcRtJ_hRtL key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs Rt hRt hpL)
    (jcRtJ_hRtS key domain hw s hhf hL20 Vi p Gs Ic cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs Rt hRt hpS)
    Adv qa hAdv ev xJ dA dH posI kr rows hkr encG e Q rE QE XE4 (jcRmJ U tag hL20) bi hbi (card_K_gt K)
    (fun _ => 512) (jcRmJ_hlin U tag hL20 bi (fun k => by rw [hbi k]; rfl))
    (jcNsJ_of tag ioIn ioOut checkOpening Rp bi (fun k => by rw [hbi k]; rfl)) hIO n h21 h22 aIn aOut bIn4 bOut4
    pos πr ix hA hB hvIO InSat OutSat εJ εIn εOut εfirst εlater hJ hIn hOut hFirst hLater

end End

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: at width `2` in place of `512` the width conjunct fails at slot `0` of W16R2's list (so the
mask width is load-bearing in `hNs`). -/
theorem jcNsJ_fix :
    ¬ (((W16R2.shieldSlots.getD 0 (0, 0, 0)).1 + (W16R2.shieldSlots.getD 0 (0, 0, 0)).2.1)
        * (W16R2.shieldSlots.getD 0 (0, 0, 0)).2.2 + 2 ≤ 2) := by
  decide

/-- The mask rows are `0` past the `23` slots. -/
theorem jcRmJ_out {K : Type} [Field K] [Algebra GF K] {L : ℕ} (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) (k : ℕ)
    (cu : Cuts3 L) (rt : RootsO) (j : ℕ) : jcRmJ U tag hL20 k cu rt 23 j = 0 := by
  unfold jcRmJ Link.mRowX
  exact dite_eq_right (fun h => absurd h.1 (lt_irrefl 23))

/-- The component's non-vacuity (gate convention): the slot facts hold at the last slot `22` of every installed block;
the width fixture fails at `2`; the rows vanish past slot `23`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (tag : MTag) (ioIn ioOut : ℕ)
      (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ClassifyRunPublicP shieldS0) (k : ℕ),
        0 < (slotShape (jPk tag ioIn ioOut checkOpening Rp k) 22).1
          + (slotShape (jPk tag ioIn ioOut checkOpening Rp k) 22).2.1)
    ∧ ¬ (((W16R2.shieldSlots.getD 0 (0, 0, 0)).1 + (W16R2.shieldSlots.getD 0 (0, 0, 0)).2.1)
        * (W16R2.shieldSlots.getD 0 (0, 0, 0)).2.2 + 2 ≤ 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, ⟨fun tag ioIn ioOut checkOpening Rp k => (jcNsJ tag ioIn ioOut checkOpening Rp k 22
    (by rw [jPk_slots]; decide)).1, jcNsJ_fix⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJR
