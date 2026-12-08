/-
Order b1 (c) of the J8 lane record (FINDING 12 ruling (a)), blocks, part 4: **an emitted corrected block is an accepted
block of the leaf-rule verifier's run.**

The twins of `BlockRunPub.decodeFrame_of_ok` and `BlockRunPub.blockRun_pub` at the leaf-rule verifier's run record
(`LeafRuleRun.runStepsR lr`, `jBlockSteps` at the instance's block parameters, `wireBlockTowerR lr`), the leaf-rule block
emitter and the corrected block prover. The proofs are the originals' with the readback (`BlockFramePropsRJ`) and the
`BlockRun` bridge (`EmittedBlockStepRJ`) replaced by their twins. The instance's first-rung reader is the leaf-rule one
(`firstBlockR lr` with `firstDecodeR lr`), as `shieldPublicR lr` builds it.

Premises: the public statement checks of block `k`, the frame's place in the published list, public instance
equalities, public geometry facts, and the laws of the producer's inputs (`DataCanon`, the `M` opener's canonical
words). No premise on the producer's output.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a block whose public layout check fails is not read by `runStepsR lr`
(failure control), while `BlockFrameProps`' small geometry has no legacy opening (the fixture `blockRunR_pub`'s `hnl`
reads).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockFramePropsRJ
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedBlockStepRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlockRunPub

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.BlockRunPubRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (firstDecodeR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (emitBlockR decodeInstalledJBlockR runStepsR wireBlockTowerR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC)
open ZK60.Lib.SegmentRun.JHonest.ReadbackBlockRJ (jBlockVerifyR)
open ZK60.Lib.SegmentRun.JHonest.BlockFramePropsRJ (emitBlockR_readback)
open ZK60.Lib.SegmentRun.JHonest.EmittedBlockStepRJ (blockRun_of_decodedReadR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- The leaf-rule decoded-block reader returns the produced frame (`runStepsR lr`'s `decodeFrame` at block `k`). -/
theorem decodeFrameR_of_ok {PB : Type} (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB) (k : Fin blocks)
    (hLayout : V.layoutOk k.val = true) (bytes : List UInt8) (binding start : Dig) (f : JFrame) (fin : Dig)
    (h : decodeInstalledJBlockR lr H V.maskTag (V.blocksAt k.val).P.geom (V.blocksAt k.val).revision2 k
      binding start bytes = .ok (f, fin)) :
    (runStepsR lr H V).decodeFrame k.val bytes binding start = some ((jCoreOf f, some f.tower), fin) := by
  unfold runStepsR
  dsimp only
  rw [hLayout, dif_pos k.isLt]
  have h' : decodeInstalledJBlockR lr H V.maskTag (V.blocksAt k.val).P.geom (V.blocksAt k.val).revision2
      ⟨k.val, k.isLt⟩ binding start bytes = .ok (f, fin) := h
  rw [h']
  rfl

/-- **An emitted owned block is an accepted block of the installed public run.** -/
theorem blockRunR_pub {PB Source : Type} (lr : LeafRule) (H : HIn → Dig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (V : PublicInstance PB)
    (J : Fin blocks → JParams BlockSrc FirstRungP) (roots : Fin blocks → OwnedBlock.Roots)
    (openers : Fin blocks → OwnedBlock.Openers BlockSrc)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before after : WireRun.RunState Source) (frames : List JRunInterface.Frame)
    (frame : JRunInterface.Frame) (pub : PB)
    (hJ : V.blocksAt k.val = J k)
    (hTower : (V.blocksAt k.val).tags = V.tags ∧ (V.blocksAt k.val).cfg = jCfgV2 V.blockKey V.nttLog ∧
      (V.blocksAt k.val).first = fun src => firstBlockR lr H V.tags (TowerBackend.blockFirstGeometry V.blockKey V.nttLog)
        V.blockKey V.nttLog true src
        (firstDecodeR lr H V.tags (TowerBackend.blockFirstGeometry V.blockKey V.nttLog)))
    (hnl : NoLegacy (J k).P.geom) (hdom : (J k).P.geom.maskDom ≤ 2 ^ 64)
    (hD : ∀ s x, SlotCanonLaw.DataCanon (data k s x))
    (hM : ∀ root fs t m, (openers k).mask root fs t = .ok m → MaskCanon m)
    (hLoad : V.load k.val = some pub) (hPublic : V.passed k.val = false → V.stageOk k.val pub = true)
    (hLayout : V.layoutOk k.val = true) (hRaw : EmittedBlockStep.takeWrittenBlock frames k.val = some frame)
    (h : emitBlockR lr H V.maskTag V.blockDigest (fun k => (J k).P.geom) (fun k => (J k).revision2)
      (ownedBlockProveRC lr H bad J roots openers data) k before = .ok (after, frame)) :
    Nonempty (BlockRun (runStepsR lr H V) (jBlockSteps H V.blocksAt) (wireBlockTowerR lr H V) frames before.binding
      k.val before.transcript before.joint.census after.transcript after.joint.census) := by
  obtain ⟨f, rows, hDec, hVer, hPush⟩ := emitBlockR_readback lr H bad V.maskTag V.blockDigest
    (fun k => (J k).P.geom) (fun k => (J k).revision2) J roots openers data k before after frame hnl hdom hD hM h
  have hDec' : decodeInstalledJBlockR lr H V.maskTag (V.blocksAt k.val).P.geom (V.blocksAt k.val).revision2 k
      before.binding (posTag H before.transcript) frame = .ok (f, posTag H after.transcript) := by
    rw [hJ]
    exact hDec
  have hVer' : jBlockVerifyR lr H (V.blocksAt k.val) k.val (jCoreOf f) (some f.tower)
      ((runStepsR lr H V).absorbStage k.val before.transcript) = some (rows, after.transcript) := by
    rw [hJ]
    exact hVer
  exact blockRun_of_decodedReadR lr H V.blocksAt V.tags _ _ (runStepsR lr H V) frames before.binding
    k.val before.transcript after.transcript before.joint.census after.joint.census pub frame f
    (posTag H after.transcript) rows hTower hLoad hPublic hLayout hRaw
    (decodeFrameR_of_ok lr H V k hLayout frame before.binding _ f _ hDec') hVer' hPush rfl

/-! ## Non-vacuity -/

/-- Negative control: a block whose public layout check fails is not read by the leaf-rule run record. -/
theorem decodeFrameR_layoutRefused {PB : Type} (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB) (k : ℕ)
    (bytes : List UInt8) (binding start : Dig) (h : V.layoutOk k = false) :
    (runStepsR lr H V).decodeFrame k bytes binding start = none := by
  unfold runStepsR
  dsimp only
  rw [h]
  rfl

/-- Non-vacuity. Fixture: a block geometry; premise: it is `BlockFrameProps`' small geometry; conclusion: it has no
legacy opening, and (failure control) the leaf-rule run record refuses to read a block whose layout check fails. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Geom
  premises g := g = BlockFrameProps.smallGeom
  honestAccepts g := NoLegacy g ∧ ∀ (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance Unit),
    V.layoutOk 0 = false → (runStepsR lr H V).decodeFrame 0 [] zeroDig zeroDig = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨BlockFrameProps.smallGeom, rfl, BlockFrameProps.smallGeom_noLegacy,
    fun lr H V h => decodeFrameR_layoutRefused lr H V 0 [] _ _ h⟩

end ZK60.Lib.SegmentRun.JHonest.BlockRunPubRJ
