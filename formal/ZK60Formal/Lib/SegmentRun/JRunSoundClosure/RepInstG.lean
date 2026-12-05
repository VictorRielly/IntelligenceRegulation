/-
D102 step 7, J7 closure, item 4, first piece: **the block computation's premises at J's installed instance with the
frame decoder read at the trace's own oracle** (the twin of `RepInstH.jcInst_blkRepH` the installed record needs).

`RepInstH`'s lemmas take `hRd : ∀ G, (R G).decodeFrame = jDecFrame … expand …` with ONE oracle-free expansion. At the
installed record this is false: the installed decoder (`RunPub.runStepsPub_decodeFrame`) refuses when the layout guard
fails or `k ≥ blocks`, and its expansion `RetainedFrontier.expand (liftH G) V.maskTag (maskColumns g_k)` reads the
oracle and block `k`'s geometry. Every use of `hRd` only reads an ACCEPTED decode at the trace's own oracle, so:

* `JDecRef R g lim mLim ex maxTower` (premise, on the decoder only): every frame `(R G).decodeFrame` accepts at block
  `j` is accepted, with the same result, by `jDecFrame` at the expansion `ex G j`; `jDecRef_of_eq` (implied by
  `RepInstH`'s equation, so strictly weaker);
* `jcInst_hdG`, `jcInst_hnBG`, `jcInst_hdHG`, `jcInst_hnBHG`, `jcInst_srcRepHG`, **`jcInst_blkRepHG`**: `RepInstH`'s
  lemmas under `JDecRef` (proofs: `hRd` read at the trace's accepted decode);
* **`decodeFrame_pub_ref`** / **`jDecRef_pub`**: the INSTALLED decoder meets `JDecRef` at block `k`'s geometry, its
  extent limits, `blockTowerCap`, and the oracle's expansion `RetainedFrontier.expand (liftH G) V.maskTag (maskColumns
  g_k)` (no premise).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the decoder refusing every frame meets `JDecRef` at every oracle and
parameters (`fxRef_none`), while it is NOT `jDecFrame` at an accepting input (`fxRef_ne`: the refusing decoder differs
from any decoder that accepts somewhere), so the refinement premise admits decoders the equation `hRd` excludes.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepInstH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunPub

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstG

open ZK60
open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap maskColumns retainedMaskExtent decodeInstalledJBlock)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub runStepsPub_decodeFrame)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)

/-! ## 1. The refinement premise -/

section Ref

variable {L : ℕ} {SrcC InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The run's frame decoder refines `jDecFrame`**: every frame it accepts at block `j` (oracle `G`) is accepted, with
the same result, by `jDecFrame` at the expansion `ex G j`. A premise on the decoder only. -/
def JDecRef (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (g : ℕ → Geom) (lim mLim : ℕ → Except String ℕ)
    (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ) : Prop :=
  ∀ G j raw b p r, (R G).decodeFrame j raw b p = some r → jDecFrame g lim mLim (ex G j) maxTower j raw b p = some r

/-- **`RepInstH`'s equation implies the refinement** (at the constant expansion). -/
theorem jDecRef_of_eq (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (g : ℕ → Geom) (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame = jDecFrame g lim mLim expand maxTower) :
    JDecRef R g lim mLim (fun _ _ => expand) maxTower := by
  intro G j raw b p r h
  rw [hRd G] at h
  exact h

end Ref

/-! ## 2. The block computation's premises under the refinement -/

section Inst

variable {L : ℕ} {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)

/-- `RepInstH.jcInst_hd2` under the refinement premise. -/
theorem jcInst_hdG (first : SrcC → FirstBlock FP) (lim mLim : ℕ → Except String ℕ)
    (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : JDecRef R (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim ex maxTower)
    (G : QB L → Dig) (s : List (List UInt8)) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) s b j tr c tr' c') :
    ∀ i, i < Bk.fr.1.slots.length →
      1 ≤ (slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).P i).2.2 := by
  intro i hi
  have h := hRd G _ _ _ _ _ Bk.hdec
  obtain ⟨hsl, -⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim (ex G j) maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact jPk_hgeom tag ioIn ioOut checkOpening Rp j i (hsl ▸ hi)

/-- `RepInstH.jcInst_hnB2` under the refinement premise. -/
theorem jcInst_hnBG (first : SrcC → FirstBlock FP) (lim mLim : ℕ → Except String ℕ)
    (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : JDecRef R (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim ex maxTower) :
    JcLenRep R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog) first
      (fun _ => 23) (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) := by
  intro G s b j _ tr c tr' c' Bk
  have h := hRd G _ _ _ _ _ Bk.hdec
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim (ex G j) maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact le_of_eq (blockRun_ops_length (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    tags (jCfgV2 kOpen nttLog) first (fun _ => 23) jCntA jCntH
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (R G) s b j tr c tr' c' Bk hsl hrd)

/-- **`hd` of `jcBlkRep_ofH` at J's installed instance** under the refinement premise, at any `FirstOC`. -/
theorem jcInst_hdHG (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : JDecRef R (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim ex maxTower) :
    ∀ (G : QB L → Dig) (s : List (List UInt8)) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
        first0)) (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length →
        1 ≤ (slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).P i).2.2 :=
  fun G s b j tr c tr' c' Bk => jcInst_hdG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
    (F.fH (liftH G)) lim mLim ex maxTower R hRd G s b j tr c tr' c' Bk

/-- **`JcLenRepH` at J's installed instance** under the refinement premise, at any `FirstOC`. -/
theorem jcInst_hnBHG (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : JDecRef R (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim ex maxTower) :
    JcLenRepH R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog) F
      (fun _ => 23) (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) :=
  fun G s b j hj tr c tr' c' Bk => jcInst_hnBG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
    (F.fH (liftH G)) lim mLim ex maxTower R hRd G s b j hj tr c tr' c' Bk

/-- **`JcSrcRepH` at J's installed instance** under the refinement premise, at any `FirstOC`. -/
theorem jcInst_srcRepHG (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : JDecRef R (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim ex maxTower)
    (d0 : SrcC × List Fp2 × List Fp2) :
    JcSrcRepH R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog) F
      (jcSrcOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0) :=
  fun G s b j hj tr c tr' c' Bk => jcSrcRep R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    tags (jCfgV2 kOpen nttLog) (F.fH (liftH G)) (fun _ => 23)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    (jcInst_hnBG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 (F.fH (liftH G)) lim mLim ex
      maxTower R hRd) d0 G s b j hj tr c tr' c' Bk

/-- **`JcBlkRepH` at J's installed instance under the refinement premise** (the endpoint's `hblk` with the decoder read
at the trace's own oracle). -/
theorem jcInst_blkRepHG (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : JDecRef R (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim ex maxTower)
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0) (d0 : SrcC × List Fp2 × List Fp2) :
    JcBlkRepH R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog)
      F.fH (fun _ => 23) bdig0
      (jcBlkOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) bdig0
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
        (jcSrcOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0)
        (jcTermOCH tags (jCfgV2 kOpen nttLog) F (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))) :=
  jcBlkRep_ofH_term R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags
    (jCfgV2 kOpen nttLog) F (fun _ => tag) (fun _ => 23) (fun k => jPk_hPm tag ioIn ioOut checkOpening Rp k) bdig0 hRs
    (jcInst_hdHG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim ex maxTower R hRd)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    (jcInst_hnBHG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim ex maxTower R hRd)
    _ (jcInst_srcRepHG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim ex maxTower R hRd d0)

end Inst

/-! ## 3. The installed frame decoder meets the refinement -/

section Pub

variable {PublicBlock : Type}

/-- `jDecFrame` at block `k < blocks`, at the installed decoder's parameters, is the installed block decoder's result
mapped to the core and the tower's bytes (the same terms unfolded). -/
theorem jDecFrame_pub (H : HIn → Dig) (V : PublicInstance PublicBlock) (k : ℕ) (hk : k < blocks) (bytes : List UInt8)
    (b p : Dig) :
    jDecFrame (fun k => (V.blocksAt k).P.geom)
        (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
        (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
        (RetainedFrontier.expand H V.maskTag (maskColumns (V.blocksAt k).P.geom)) blockTowerCap k bytes b p
      = match decodeInstalledJBlock H V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩ b p bytes with
        | .ok (f, e) => some ((jCoreOf f, some f.tower), e)
        | .error _ => none := rfl

/-- **THE INSTALLED FRAME DECODER REFINES `jDecFrame`** at block `k`'s geometry and extent limits, `blockTowerCap`
and the oracle's expansion at block `k`'s mask columns. -/
theorem decodeFrame_pub_ref (H : HIn → Dig) (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8) (b p : Dig)
    (r : (Core × Option (List UInt8)) × Dig) (h : (runStepsPub H V).decodeFrame k bytes b p = some r) :
    jDecFrame (fun k => (V.blocksAt k).P.geom)
        (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
        (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
        (RetainedFrontier.expand H V.maskTag (maskColumns (V.blocksAt k).P.geom)) blockTowerCap k bytes b p
      = some r := by
  rw [runStepsPub_decodeFrame] at h
  by_cases hl : V.layoutOk k = true
  · by_cases hk : k < blocks
    · simp only [hl, guard, ↓reduceIte, hk, ↓reduceDIte] at h
      rw [jDecFrame_pub H V k hk bytes b p]
      revert h
      rcases decodeInstalledJBlock H V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩ b p bytes
        with e | ⟨f, e⟩
      · intro h
        cases h
      · intro h
        exact h
    · simp only [hl, guard, ↓reduceIte, hk, ↓reduceDIte] at h
      cases h
  · simp only [hl, guard, Bool.false_eq_true, ↓reduceIte] at h
    cases h

/-- **`JDecRef` at the installed record** (the run steps at the oracle `G`), at block `k`'s geometry, its extent
limits, `blockTowerCap` and the expansion `RetainedFrontier.expand (liftH G) V.maskTag (maskColumns g_k)`. -/
theorem jDecRef_pub {L : ℕ} (V : PublicInstance PublicBlock) :
    JDecRef (L := L) (fun G => runStepsPub (liftH G) V) (fun k => (V.blocksAt k).P.geom)
      (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
      (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
      (fun G k => RetainedFrontier.expand (liftH G) V.maskTag (maskColumns (V.blocksAt k).P.geom)) blockTowerCap :=
  fun G j raw b p r h => decodeFrame_pub_ref (liftH G) V j raw b p r h

end Pub

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's decoder: refuses every frame. -/
def fxDecNone : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig) := fun _ _ _ _ => none

/-- **The refusing decoder meets the refinement** at every parameters (stated on the decoder function, as `JDecRef`
reads it). -/
theorem fxRef_none (g : ℕ → Geom) (lim mLim : ℕ → Except String ℕ)
    (ex : ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ) :
    ∀ j raw b p r, fxDecNone j raw b p = some r → jDecFrame g lim mLim (ex j) maxTower j raw b p = some r := by
  intro j raw b p r h
  cases h

/-- **Failure fixture**: the refusing decoder is not equal to any decoder accepting somewhere, so `RepInstH`'s
equation `hRd` excludes it whenever `jDecFrame` accepts some input. -/
theorem fxRef_ne (d : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig)) (j : ℕ)
    (raw : List UInt8) (b p : Dig) (r : (Core × Option (List UInt8)) × Dig) (h : d j raw b p = some r) :
    fxDecNone ≠ d := by
  intro he
  rw [← he] at h
  cases h

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (Core × Option (List UInt8)) × Dig
  premises _ := True
  honestAccepts r := (∀ (g : ℕ → Geom) (lim mLim : ℕ → Except String ℕ)
      (ex : ℕ → Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ),
      ∀ j raw b p r', fxDecNone j raw b p = some r' → jDecFrame g lim mLim (ex j) maxTower j raw b p = some r')
    ∧ fxDecNone ≠ fun _ _ _ _ => some r

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((ncCore, none), zeroDig), trivial, fxRef_none,
    fxRef_ne (fun _ _ _ _ => some ((ncCore, none), zeroDig)) 0 [] zeroDig zeroDig _ rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstG
