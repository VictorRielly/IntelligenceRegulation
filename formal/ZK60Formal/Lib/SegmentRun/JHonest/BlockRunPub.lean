/-
EmittedRunAccept piece 2 at the installed record: an emitted owned block frame is one accepted block of the installed
public run (`JRunSoundClosure.RunPub.runStepsPub`, `jBlockSteps` at the instance's block parameters,
`wireBlockTowerPub`), i.e. a `BlockRun` of J's trace, between the run state the block was emitted from and the state it
returned.

Premises: the public statement checks of block `k` (`load`, `passed`/`stageOk`, `layoutOk`), the frame's place in the
published list, public instance equalities (the producer's block parameters are the instance's, with the instance's
tower tags, configuration and first-rung reader), public geometry facts (`NoLegacy`, `maskDom`), and the laws of the
producer's inputs (`SlotCanonLaw.DataCanon` of the slot data, the `M` opener's canonical words). No premise on the
producer's output.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledPremises

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.BlockRunPub

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP firstBlock)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub wireBlockTowerPub runStepsPub_decodeFrame)

/-- The installed decoded-block reader returns the produced frame (`runStepsPub`'s `decodeFrame` at block `k`). -/
theorem decodeFrame_of_ok {PB : Type} (H : HIn → Dig) (V : PublicInstance PB) (k : Fin blocks)
    (hLayout : V.layoutOk k.val = true) (bytes : List UInt8) (binding start : Dig) (f : JFrame) (fin : Dig)
    (h : BlockWire.decodeInstalledJBlock H V.maskTag (V.blocksAt k.val).P.geom (V.blocksAt k.val).revision2 k
      binding start bytes = .ok (f, fin)) :
    (runStepsPub H V).decodeFrame k.val bytes binding start = some ((jCoreOf f, some f.tower), fin) := by
  rw [runStepsPub_decodeFrame]
  dsimp only
  rw [hLayout, dif_pos k.isLt]
  have h' : BlockWire.decodeInstalledJBlock H V.maskTag (V.blocksAt k.val).P.geom (V.blocksAt k.val).revision2
      ⟨k.val, k.isLt⟩ binding start bytes = .ok (f, fin) := h
  rw [h']
  rfl

/-- **An emitted owned block is an accepted block of the installed public run.** -/
theorem blockRun_pub {PB Source : Type} (H : HIn → Dig) (V : PublicInstance PB)
    (J : Fin blocks → JParams BlockSrc FirstRungP) (roots : Fin blocks → OwnedBlock.Roots)
    (openers : Fin blocks → OwnedBlock.Openers BlockSrc)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before after : WireRun.RunState Source) (frames : List JRunInterface.Frame)
    (frame : JRunInterface.Frame) (pub : PB)
    (hJ : V.blocksAt k.val = J k)
    (hTower : (V.blocksAt k.val).tags = V.tags ∧ (V.blocksAt k.val).cfg = jCfgV2 V.blockKey V.nttLog ∧
      (V.blocksAt k.val).first = fun src => firstBlock H V.tags (TowerBackend.blockFirstGeometry V.blockKey V.nttLog)
        V.blockKey V.nttLog true src
        (BlockFirstWire.decode H V.tags (TowerBackend.blockFirstGeometry V.blockKey V.nttLog)))
    (hnl : NoLegacy (J k).P.geom) (hdom : (J k).P.geom.maskDom ≤ 2 ^ 64)
    (hD : ∀ s x, SlotCanonLaw.DataCanon (data k s x))
    (hM : ∀ root fs t m, (openers k).mask root fs t = .ok m → MaskCanon m)
    (hLoad : V.load k.val = some pub) (hPublic : V.passed k.val = false → V.stageOk k.val pub = true)
    (hLayout : V.layoutOk k.val = true) (hRaw : EmittedBlockStep.takeWrittenBlock frames k.val = some frame)
    (h : WireRun.emitBlock H V.maskTag V.blockDigest (fun k => (J k).P.geom) (fun k => (J k).revision2)
      (OwnedBlock.prove H J roots openers data) k before = .ok (after, frame)) :
    Nonempty (BlockRun (runStepsPub H V) (jBlockSteps H V.blocksAt) (wireBlockTowerPub H V) frames before.binding
      k.val before.transcript before.joint.census after.transcript after.joint.census) := by
  obtain ⟨f, rows, hDec, hVer, hPush⟩ := BlockFrameProps.emitBlock_readback H V.maskTag V.blockDigest
    (fun k => (J k).P.geom) (fun k => (J k).revision2) J roots openers data k before after frame hnl hdom hD hM h
  have hDec' : BlockWire.decodeInstalledJBlock H V.maskTag (V.blocksAt k.val).P.geom (V.blocksAt k.val).revision2 k
      before.binding (posTag H before.transcript) frame = .ok (f, posTag H after.transcript) := by
    rw [hJ]
    exact hDec
  have hVer' : jBlockVerify H (V.blocksAt k.val) k.val (jCoreOf f) (some f.tower)
      ((runStepsPub H V).absorbStage k.val before.transcript) = some (rows, after.transcript) := by
    rw [hJ]
    exact hVer
  exact EmittedBlockStep.blockRun_of_decodedRead H V.blocksAt V.tags _ _ (runStepsPub H V) frames before.binding
    k.val before.transcript after.transcript before.joint.census after.joint.census pub frame f
    (posTag H after.transcript) rows hTower hLoad hPublic hLayout hRaw
    (decodeFrame_of_ok H V k hLayout frame before.binding _ f _ hDec') hVer' hPush rfl

/-! ## Witness and negative control -/

/-- Negative control: a block whose public layout check fails is not read at all. -/
theorem decodeFrame_layoutRefused {PB : Type} (H : HIn → Dig) (V : PublicInstance PB) (k : ℕ)
    (bytes : List UInt8) (binding start : Dig) (h : V.layoutOk k = false) :
    (runStepsPub H V).decodeFrame k bytes binding start = none := by
  rw [runStepsPub_decodeFrame]
  dsimp only
  rw [h]
  rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := NoLegacy BlockFrameProps.smallGeom ∧
    ∀ (H : HIn → Dig) (V : PublicInstance Unit), V.layoutOk 0 = false → (runStepsPub H V).decodeFrame 0 [] zeroDig zeroDig = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, BlockFrameProps.smallGeom_noLegacy, fun H V h => decodeFrame_layoutRefused H V 0 [] _ _ h⟩

end ZK60.Lib.SegmentRun.JHonest.BlockRunPub
