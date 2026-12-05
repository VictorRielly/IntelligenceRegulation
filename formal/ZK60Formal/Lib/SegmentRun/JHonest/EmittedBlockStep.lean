/-
The public run reads the accepted decoded block without changing the
block's independently returned routed records or terminal cut. This
bridges the exact `writtenBlock_replay` result to the run's fold.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackBlock

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.EmittedBlockStep

open ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b (BlockTowerIface)
open ZK60.B6b.TowerExec (Role BlockCfg FirstBlock)

/-- A successful retained mask pack always fits the native reader's
geometric cap, so it is not a separate hypothesis of sender readback. -/
theorem packedMaskFits (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame) :
    BlockWire.PackedMaskFits H tag g f := by
  intro lim compact hLim hPack
  exact RetainedFrontier.pack_within_native_extent H tag (BlockWire.maskColumns g)
    f.maskRoot (f.maskOpen.columns.flatMap encColumn) compact lim hLim hPack

private theorem opt_ok {ε A : Type} {x : Except ε A} {a : A} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => exact congrArg Except.ok (Option.some.inj h)

/-- The middle block index is distinct from both endpoint indices. -/
def takeWrittenBlock {A : Type} (frames : List A) (k : ℕ) : Option A := frames[k + 1]?

/-- Recover the run's exact local read certificate. Its assumptions are
only public framing/statement data and the original decoded-block
verifier and census outputs, not an assumed accepting receipt. -/
theorem blockRun_of_decodedRead {SrcC FP Bytes InSeg OutSeg Pub Wide Proof : Type}
    (H : HIn → Dig) (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Pub Wide Proof))
    (frames : List Bytes) (binding : Dig) (k : ℕ) (tr tr' : Tr) (c c' : Census)
    (pub : Pub) (raw : Bytes) (f : JFrame) (fin : Dig) (rows : List (Lane × TermClaim))
    (hTower : (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first)
    (hLoad : R.load k = some pub) (hPublic : R.passed k = false → R.stageOk k pub = true)
    (hLayout : R.layoutOk k = true) (hRaw : takeWrittenBlock frames k = some raw)
    (hDecode : R.decodeFrame k raw binding (R.pos tr) = some ((jCoreOf f, some f.tower), fin))
    (hLocal : jBlockVerify H (J k) k (jCoreOf f) (some f.tower) (R.absorbStage k tr) = some (rows, tr'))
    (hCensus : pushAll c (.block k) rows = some c') (hEnd : R.pos tr' = fin) :
    Nonempty (BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) frames binding k tr c tr' c') := by
  let core := jCoreOf f
  let cut := R.absorbStage k tr
  let tA := absorbSource H cut labA core.aRoot (J k).srcA
  let BGA := jBga H (J k) core cut
  let tH := jHdr H (J k) core cut
  change jBlockVerify H (J k) k core (some f.tower) cut = some (rows, tr') at hLocal
  simp only [jBlockVerify, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    jGuard_some, Prod.exists, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hLocal
  obtain ⟨_, hRev, _, hPre, _, hLeg, _, hPath, _, hOk, b, g, a, recs, acc, ios, tS, hRead,
    _, hCount, tM, hm, tFinal, ht, _, hLeft, hEndRead⟩ := hLocal
  obtain ⟨hRows, hFinal⟩ := hEndRead
  subst ios
  subst tFinal
  have hRead' := opt_ok hRead
  have hSlot : jSlotsLoop H (J k).P k BGA.1.1 BGA.1.2.1 BGA.1.2.2 [] 0 core.slots {} [] tH =
      .ok (recs, acc, rows, tS) := by
    unfold jBlockSlots at hRead'
    dsimp only at hRead'
    split at hRead'
    · rename_i rawout hRun
      obtain ⟨rs, ac, io, trOut⟩ := rawout
      simp only [Except.ok.injEq, Prod.mk.injEq] at hRead'
      obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hRead'
      exact hRun
    · cases hRead'
  unfold towerStep at ht
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, jGuard_some, Prod.exists] at ht
  obtain ⟨hs, bal, hSplit, _, hBal, sc, hSrc, hT⟩ := ht
  obtain ⟨hTag, hCfg, hFirst⟩ := hTower
  have hSource : jSourceClaims (J k) acc.claims.a (acc.claims.h ++ [(J k).P.logupSumClaim]) =
      some (sc, acc.claims.a.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero]) := by
    simp [jSourceClaims, hSplit, hBal, hSrc]
  have hVerify := jBlockTower_verify H tags cfg first core.aRoot core.hRoot sc (acc.claims.a.map Block.ZClaim.value)
    (hs.map Block.ZClaim.value ++ [Fp2.zero]) f.tower tM
  rw [hTag, hCfg, hFirst] at hT
  have hh := hVerify.trans hT
  refine ⟨{
    blk := pub
    raw := raw
    fr := (core, some f.tower)
    fin := fin
    tA := tA
    tC := BGA.2
    ch := BGA.1
    tH := tH
    tS := tS
    recs := rows
    acc := acc
    tM := tM
    proof := f.tower
    sc := (sc, acc.claims.a.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero])
    hload := hLoad
    hstage := hPublic
    hlay := hLayout
    hraw := hRaw
    hdec := hDecode
    hrev := hRev
    hpre := ?_
    hA := rfl
    hch := rfl
    hH := rfl
    hslots := ?_
    hpush := hCensus
    hmask := ?_
    htd := rfl
    hsc := hSource
    htower := hh
    hleft := ?_
    htrail := hEnd
  }⟩
  · simp [jBlockSteps, hPre, hLeg.1, hLeg.2, hPath, hOk]
  · simp only [jBlockSteps, hSlot]
  · change (if (acc.fs ++ acc.hostFs).length = (J k).P.nFunctionals then
      ((J k).P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen tS).toOption
      else none) = some tM
    simpa only [hCount, ↓reduceIte] using hm
  · simpa [jBlockSteps, Bool.and_eq_true, List.isEmpty_iff] using hLeft

private def exampleFrames : List UInt8 := (List.range segments).map UInt8.ofNat

theorem middleOffset_fixture : takeWrittenBlock exampleFrames 0 = some 1 ∧ takeWrittenBlock exampleFrames 25 = some 26 :=
  ⟨rfl, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Nat
  premises k := k = 25
  honestAccepts k := takeWrittenBlock exampleFrames k = some 26

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(25 : Nat), rfl, middleOffset_fixture.2⟩

end ZK60.Lib.SegmentRun.JHonest.EmittedBlockStep
