/-
Order b1 (c) of the J8 lane record (FINDING 12 ruling (a)), blocks, part 2: **a decoded leaf-rule block read is a
`BlockRun` of the leaf-rule verifier's trace.**

The twin of `EmittedBlockStep.blockRun_of_decodedRead` with the decoded-block verifier `ReadbackBlockRJ.jBlockVerifyR
lr` and the block tower interface `LeafRuleExec.jBlockTowerR lr` (the one `LeafRuleRun.wireBlockTowerR lr` builds); the
tower link is the privacy lane's `QLVComp.jBlockTowerR_verify`. The proof is the original's with those three names
replaced; the leaf-free private helper `opt_ok` of `EmittedBlockStep` is used as it is.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the written-block offset reads block `25` at position `26` of a
`28`-segment list (the fixture `blockRun_of_decodedReadR`'s `hRaw` reads); failure control: no block at index `26`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackBlockRJ
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedBlockStep
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVComp

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JHonest.EmittedBlockStepRJ

open ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b (BlockTowerIface)
open ZK60.B6b.TowerExec (Role BlockCfg FirstBlock)
open ZK60.Lib.SegmentRun.JHonest.EmittedBlockStep (takeWrittenBlock)
open ZK60.Lib.SegmentRun.JHonest.ReadbackBlockRJ (jBlockVerifyR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule towerStepR jBlockTowerR)
open ZK60.Lib.SegmentRun.JPrivacy.QLVComp (jBlockTowerR_verify)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private opt_ok from ZK60Formal.Lib.SegmentRun.JHonest.EmittedBlockStep

/-- Recover the run's exact local read certificate. Its assumptions are
only public framing/statement data and the original decoded-block
verifier and census outputs, not an assumed accepting receipt. -/
theorem blockRun_of_decodedReadR {SrcC FP Bytes InSeg OutSeg Pub Wide Proof : Type}
    (lr : LeafRule) (H : HIn → Dig) (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Pub Wide Proof))
    (frames : List Bytes) (binding : Dig) (k : ℕ) (tr tr' : Tr) (c c' : Census)
    (pub : Pub) (raw : Bytes) (f : JFrame) (fin : Dig) (rows : List (Lane × TermClaim))
    (hTower : (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first)
    (hLoad : R.load k = some pub) (hPublic : R.passed k = false → R.stageOk k pub = true)
    (hLayout : R.layoutOk k = true) (hRaw : takeWrittenBlock frames k = some raw)
    (hDecode : R.decodeFrame k raw binding (R.pos tr) = some ((jCoreOf f, some f.tower), fin))
    (hLocal : jBlockVerifyR lr H (J k) k (jCoreOf f) (some f.tower) (R.absorbStage k tr) = some (rows, tr'))
    (hCensus : pushAll c (.block k) rows = some c') (hEnd : R.pos tr' = fin) :
    Nonempty (BlockRun R (jBlockSteps H J) (jBlockTowerR lr H tags cfg first) frames binding k tr c tr' c') := by
  let core := jCoreOf f
  let cut := R.absorbStage k tr
  let tA := absorbSource H cut labA core.aRoot (J k).srcA
  let BGA := jBga H (J k) core cut
  let tH := jHdr H (J k) core cut
  change jBlockVerifyR lr H (J k) k core (some f.tower) cut = some (rows, tr') at hLocal
  simp only [jBlockVerifyR, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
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
  unfold towerStepR at ht
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, jGuard_some, Prod.exists] at ht
  obtain ⟨hs, bal, hSplit, _, hBal, sc, hSrc, hT⟩ := ht
  obtain ⟨hTag, hCfg, hFirst⟩ := hTower
  have hSource : jSourceClaims (J k) acc.claims.a (acc.claims.h ++ [(J k).P.logupSumClaim]) =
      some (sc, acc.claims.a.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero]) := by
    simp [jSourceClaims, hSplit, hBal, hSrc]
  have hVerify := jBlockTowerR_verify lr H tags cfg first core.aRoot core.hRoot sc (acc.claims.a.map Block.ZClaim.value)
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


/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a block index; premise: it is the last block, `25`; conclusion: in a `28`-segment list the
written block is read at position `26`, and (failure control) index `26` has no block frame. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = 25
  honestAccepts k := takeWrittenBlock (List.range segments) k = some 26
    ∧ takeWrittenBlock (List.range segments) (k + 1) = some 27
    ∧ takeWrittenBlock (List.range segments) (k + 2) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(25 : ℕ), rfl, by decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.EmittedBlockStepRJ
