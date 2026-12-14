/-
Profile J v2 (D109; D108), the J7 bundle at S, item 2: **the recording pass's components at a leaf rule**: the
authenticator of a leaf computation, the recording first rung, the later chain's run and the block-frame decoder by
queries, each with its run EQUAL to the rule-`lr` executable at `liftH G` on every input.

At any `QLTree.LeafOC lr L` `lo` (at S: `lrV2OC`, rule `lrV2`):

* `auLeaf_authOC`: `TwRung.auLeaf lo.oc` IS the privacy lane's `QLAuth.authOC lo` (`rfl`);
* the column loops at it are the privacy lane's (`oldColsA_eq`, `laterColsA_eq`, `baseColsA_eq`), so the recording
  twins project to the privacy lane's computations: **`prj_replayA`**, **`prj_verifyBaseA`**, **`prj_laterChainA`**,
  **`prj_firstReplayA`**;
* **`laterChainA_run`**: `(prj (jcLaterChainOCT (auLeaf lo.oc) …)).run G = laterChainR lr (liftH G) …` (the `hLC`
  premise of `SBRep.jcBlkRepG_T` at `LC := laterChainR lr`);
* **`firstOCTA lo V`**: the recording first rung at the public instance `V` (`fH H = SBBr.firstS lr H V`, decode
  `QLFirstW.firstDecodeOC`, replay `QLFirst.firstBlockReplayOC`, recording replay `jcFirstReplayOCT (auLeaf lo.oc)`),
  every field a fact of these computations;
* **`decFrameOCA lo V`**, **`decFrameOCA_run`** (`= (runStepsR lr (liftH G) V).decodeFrame`), **`decFrameOCA_bounded`**
  (`(bd + maskPath)·maskChecks` at block `k`'s geometry).

No premise. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `QLAuth`'s (at the zero shapes a transition whose fold round count differs
is refused with no query; the v2 authentication budget).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwTerm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOC
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLAuth
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirst
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirstW
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFront
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr (firstS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC laterColsOC baseColsOC replayOC verifyBaseOC laterChainOC
  laterChainOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (oldColsOC firstBlockReplayOC firstBlockReplayOC_run
  firstBlockReplayOC_bounded firstRepB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstDecodeOC firstDecodeOC_run firstDecodeOC_bounded firstWB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR expandOCR_run expandOCR_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR decodeInstalledJBlockR)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap maskColumns retainedMaskExtent)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (jDecodeOC jDecodeOC_run jDecodeOC_bounded bind_ret_bounded)
open ZK60.J.Blk (JFrame jCoreOf jDecode jLimit)

/-! ## 1. The authenticator and the column loops -/

section Cols

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The authenticator of the leaf computation is the privacy lane's `authOC`** (`rfl`). -/
theorem auLeaf_authOC : auLeaf lo.oc = authOC lo := by
  funext tags s root pos c
  rfl

theorem oldColsA_eq (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × OldCol), jcOldColsOCA (authOC lo) tags G aRoot hRoot point xs
      = oldColsOC lo tags G aRoot hRoot point xs
  | [] => rfl
  | x :: xs => by
    rw [jcOldColsOCA, oldColsOC]
    refine congrArg _ (funext fun okA => congrArg _ (funext fun okH => ?_))
    rcases jcOldStep G point x okA okH with _ | y
    · rfl
    · dsimp only
      rw [oldColsA_eq tags G aRoot hRoot point xs]

theorem laterColsA_eq (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened), jcLaterColsOCA (authOC lo) tags T root point xs = laterColsOC lo tags T root point xs
  | [] => rfl
  | x :: xs => by
    rw [jcLaterColsOCA, laterColsOC]
    refine congrArg _ (funext fun ok => ?_)
    rcases jcColStep T point x ok with _ | y
    · rfl
    · dsimp only
      rw [laterColsA_eq tags T root point xs]

theorem baseColsA_eq (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ∀ xs : List (ℕ × BaseCol),
    jcBaseColsOCA (authOC lo) tags s root lam maskRoot msg pads xs = baseColsOC lo tags s root lam maskRoot msg pads xs
  | [] => rfl
  | x :: xs => by
    rw [jcBaseColsOCA, baseColsOC]
    refine congrArg _ (funext fun ok1 => congrArg _ (funext fun ok2 => ?_))
    rcases jcBaseStep s lam msg pads x ok1 ok2 with _ | y
    · rfl
    · dsimp only
      rw [baseColsA_eq tags s root lam maskRoot msg pads xs]

end Cols

/-! ## 2. The recording rungs project to the privacy lane's computations -/

section Rungs

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem prj_replayA (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    prj (jcReplayOCT (auLeaf lo.oc) tags nttLog T root b p) = replayOC lo tags nttLog T root b p := by
  rw [auLeaf_authOC]
  simp only [jcReplayOCT, replayOC, jcLaterT0OC, jcLaterT3OC, prj_wOGuard, prj_wBind, prj_wOBind, prj_wOps,
    prj_wLift, prj_wRet, prj_jcDrawFieldOCT, prj_jcFoldRoundsOCT, prj_jcAbOCT, prj_jcChIdxOCT, prj_jcDrawsOCT,
    laterColsA_eq]

theorem prj_verifyBaseA (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    prj (jcVerifyBaseOCT (auLeaf lo.oc) tags s root b p) = verifyBaseOC lo tags s root b p := by
  rw [auLeaf_authOC]
  simp only [jcVerifyBaseOCT, verifyBaseOC, prj_wOGuard, prj_wBind, prj_wOBind, prj_wOps, prj_wLift, prj_wRet,
    prj_jcDrawFieldOCT, prj_jcChIdxOCT, baseColsA_eq]

theorem prj_laterChainA (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) :
    prj (jcLaterChainOCT (auLeaf lo.oc) tags nttLog Gm w2Root b2 p) = laterChainOC lo tags nttLog Gm w2Root b2 p := by
  simp only [jcLaterChainOCT, laterChainOC, prj_wOBind, prj_replayA, prj_verifyBaseA]

/-- **The recording later chain at the leaf computation runs as `laterChainR lr`** (`SBRep`'s `hLC`). -/
theorem laterChainA_run (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig)
    (b2 : Batch) (p : LaterTail) :
    (prj (jcLaterChainOCT (auLeaf lo.oc) tags nttLog Gm w2Root b2 p)).run G
      = laterChainR lr (liftH G) tags nttLog Gm w2Root b2 p := by
  rw [prj_laterChainA, laterChainOC_run]

theorem prj_firstReplayA (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    prj (jcFirstReplayOCT (auLeaf lo.oc) tags G kOpen nttLog allowZero src parent ws aRoot hRoot p)
      = firstBlockReplayOC lo tags G kOpen nttLog allowZero src parent ws aRoot hRoot p := by
  rw [auLeaf_authOC]
  unfold jcFirstReplayOCT firstBlockReplayOC
  rw [prj_wOGuard]
  congr 1
  generalize claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = cb
  rcases cb with _ | ⟨tgt, ts⟩
  · rfl
  · simp only [prj_wOGuard, prj_wBind, prj_wOBind, prj_wOps, prj_wLift, prj_wRet, prj_jcFirstT0OCT,
      prj_jcChFp2OCT, prj_jcFoldRoundsOCT, prj_jcAbOCT, prj_jcChIdxOCT, prj_jcDrawsOCT, oldColsA_eq]

end Rungs

/-! ## 3. The recording first rung at a public instance -/

section First

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {PB : Type}

/-- **The recording first rung at the public instance `V`**: `fH H = firstS lr H V` (S's block tower's first rung),
the decode and replay by queries (the privacy lane's), the recording replay `jcFirstReplayOCT` at `auLeaf lo.oc`. -/
noncomputable def firstOCTA (V : PublicInstance PB) : FirstOCT L BlockSrc FirstRungP where
  fH H := firstS lr H V
  dec _ a h b := firstDecodeOC lo V.tags (blockFirstGeometry V.blockKey V.nttLog) a h b
  rep src cx ws a h fp :=
    firstBlockReplayOC lo V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true src cx ws a h fp
  w2 _ fp := FirstRungP.w2Root fp
  qd := firstWB lo.bd (blockFirstGeometry V.blockKey V.nttLog)
  qr := firstRepB lo.bd (blockFirstGeometry V.blockKey V.nttLog)
  dec_run G _ a h b := firstDecodeOC_run lo G V.tags (blockFirstGeometry V.blockKey V.nttLog) a h b
  rep_run G src cx ws a h fp :=
    firstBlockReplayOC_run lo G V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true src cx ws a h fp
  w2_eq _ _ _ := rfl
  dec_bd _ a h b := firstDecodeOC_bounded lo V.tags (blockFirstGeometry V.blockKey V.nttLog) a h b
  rep_bd src cx ws a h fp :=
    firstBlockReplayOC_bounded lo V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true src cx ws a h fp
  repT src cx ws a h fp :=
    jcFirstReplayOCT (auLeaf lo.oc) V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true src cx ws
      a h fp
  repT_prj src cx ws a h fp :=
    prj_firstReplayA lo V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true src cx ws a h fp

theorem firstOCTA_fH (V : PublicInstance PB) : (firstOCTA lo V).fH = fun H => firstS lr H V := rfl

end First

/-! ## 4. The block-frame decoder by queries -/

section Dec

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {PublicBlock : Type}

/-- **`decodeInstalledJBlockR lr` by queries**: `jDecodeOC` with the rule's frontier expansion asked. -/
def decodeJBlockOCA (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) : OC (QB L) Dig (Except String (JFrame × Dig)) :=
  jDecodeOC g (jLimit g blocks (k.val + 1) rev2 blockTowerCap) segments (k.val + 1) binding start
    (retainedMaskExtent g) (fun m w => expandOCR lo tag (maskColumns g) m w) blockTowerCap bytes

theorem decodeJBlockOCA_run (G : QB L → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks)
    (binding start : Dig) (bytes : List UInt8) :
    (decodeJBlockOCA lo tag g rev2 k binding start bytes).run G
      = decodeInstalledJBlockR lr (liftH G) tag g rev2 k binding start bytes := by
  unfold decodeJBlockOCA decodeInstalledJBlockR
  rw [jDecodeOC_run]
  simp only [expandOCR_run]

/-- **The rule-`lr` record's frame decoder by queries**: the layout guard, block `k`'s decoder (its expansion asked),
the core and the tower's bytes. -/
def decFrameOCA (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)) :=
  if V.layoutOk k = true then
    if hk : k < blocks then
      (decodeJBlockOCA lo V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩ binding start
        bytes).bind fun r => .ret (
          match r with
          | .ok (dec, ending) => some ((jCoreOf dec, some dec.tower), ending)
          | .error _ => none)
    else .ret none
  else .ret none

/-- **The run equation**: the rule-`lr` record's frame decoder, exactly. -/
theorem decFrameOCA_run (G : QB L → Dig) (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8)
    (binding start : Dig) :
    (decFrameOCA lo V k bytes binding start).run G = (runStepsR lr (liftH G) V).decodeFrame k bytes binding start := by
  show _ = (do
    guard (V.layoutOk k)
    if hk : k < blocks then
      let p := V.blocksAt k
      let (dec, ending) ←
        (decodeInstalledJBlockR lr (liftH G) V.maskTag p.P.geom p.revision2 ⟨k, hk⟩ binding start bytes).toOption
      some ((jCoreOf dec, some dec.tower), ending)
    else none)
  unfold decFrameOCA
  by_cases hl : V.layoutOk k = true
  · by_cases hk : k < blocks
    · rw [if_pos hl, dif_pos hk, OC.run_bind, decodeJBlockOCA_run]
      simp only [hl, guard, ↓reduceIte, hk, ↓reduceDIte]
      rcases decodeInstalledJBlockR lr (liftH G) V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩
        binding start bytes with e | ⟨dec, ending⟩
      · rfl
      · rfl
    · rw [if_pos hl, dif_neg hk]
      simp only [hl, guard, ↓reduceIte, hk, ↓reduceDIte]
      rfl
  · rw [if_neg hl]
    simp only [hl, guard, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **The budget**: at most `(bd + maskPath) · maskChecks` at block `k`'s geometry. -/
theorem decFrameOCA_bounded (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8) (binding start : Dig) :
    (decFrameOCA lo V k bytes binding start).Bounded
      ((lo.bd + (maskColumns (V.blocksAt k).P.geom).depth) * (maskColumns (V.blocksAt k).P.geom).count) := by
  unfold decFrameOCA
  split_ifs with hl hk
  · exact bind_ret_bounded (jDecodeOC_bounded _ _ _ _ _ _ _ _ _ _
      (fun m w => expandOCR_bounded lo V.maskTag (maskColumns (V.blocksAt k).P.geom) m w) bytes) _
  · trivial
  · trivial

end Dec

/-! ## 5. Non-vacuity -/

/-- The component's non-vacuity: `QLAuth`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JPrivacy.QLAuth.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JPrivacy.QLAuth.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS
