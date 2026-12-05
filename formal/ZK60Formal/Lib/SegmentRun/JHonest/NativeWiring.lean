/-
Connect the concrete slot and opening algorithms to one run witness.
Input to this layer is data (tables, prepared boundary planes and the
independent coin slices), not accepted stages or serialized proofs.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledProducer
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBackend
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
import ZK60Formal.Lib.SegmentRun.JHonest.ConcreteSlots
import ZK60Formal.Lib.SegmentRun.JHonest.OpeningBackends
import ZK60Formal.HonestShieldU1BlockTables
import ZK60Formal.HonestShieldStageOutTables
import ZK60Formal.RunShieldBlkInst
import ZK60Formal.JRunInst

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.NativeWiring

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (Role BlockSrc FirstRungP)
open ZK60.Circuit (GF)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.HonestShield (IncRand OutcRand OutcWitness shdP_incTA shdP_incTH shdP_incM
  shdP_outcTA shdP_outcTH shdP_outcM)
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1TAData blkU1THData blkU1TM)

structure NativeBlockSample where
  a : BlockSources.SourceWords
  h : Fp2 × Fp2 × Fp2 → BlockSources.SourceWords
  aPads : List Fp
  hPads : List Fp
  aSalt : ℕ → Dig
  hSalt : ℕ → Dig
  firstU : List Fp2
  mask : ZK60.HonestOpen.MTable
  tower : ProverTower.TowerCoins

/-- /2 draws for the source commitments are distinct from legacy
W16R2 PCS mask *rows*. The selected layout uses one constant field
pair per site, and unused tape words after the pairs. -/
structure CompactBlockCoins where
  aPairs : Fin 111 → Fp2
  hPairs : Fin 44 → Fp2
  aUnused : Fin (BlockSources.shieldA.capacity - BlockSources.shieldA.used) → Fp
  hUnused : Fin (BlockSources.shieldH.capacity - BlockSources.shieldH.used) → Fp
  aPads : List Fp
  hPads : List Fp
  aSalt : ℕ → Dig
  hSalt : ℕ → Dig
  firstU : List Fp2
  tower : ProverTower.TowerCoins

/-- Reuse the installed W16R2 *message* cells and the original M
witness without materializing the discarded A/H PCS mask, proximity
or PCS pad rows. H's data depend on the actual block draw as before;
only its compact source mask pairs are supplied by this new coin lane. -/
noncomputable def blockOfWitness {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (rnd : BlkU1Rand) (c : CompactBlockCoins) : NativeBlockSample :=
  let aData : List (List Fp) := List.ofFn fun (r : Fin 2280) =>
    List.ofFn fun (i : Fin 16384) => blkU1TAData w rnd ⟨r.val, r.isLt.trans (by decide)⟩ i
  let hData : (Fp2 × Fp2 × Fp2) → List (List Fp) := fun draws =>
    List.ofFn fun (r : Fin 2516) =>
      List.ofFn fun (i : Fin 16384) => blkU1THData w rnd draws ⟨r.val, r.isLt.trans (by decide)⟩ i
  { a := ⟨aData.flatten, List.ofFn c.aPairs, List.ofFn c.aUnused⟩
    h := fun draws => ⟨(hData draws).flatten, List.ofFn c.hPairs, List.ofFn c.hUnused⟩
    aPads := c.aPads, hPads := c.hPads, aSalt := c.aSalt, hSalt := c.hSalt
    firstU := c.firstU, mask := blkU1TM rnd, tower := c.tower }

noncomputable def inOfWitness (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embeddingDigest : Dig)
    (tokens : shieldS0.Tok → ℕ) (rnd : IncRand) : OpeningBackends.StageTables :=
  ⟨shdP_incTA tokens rnd, shdP_incM rnd, shdP_incTH Rp embeddingDigest tokens rnd⟩

noncomputable def outOfWitness (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) {tokens : shieldS0.Tok → ℕ}
    (wit : OutcWitness Rp tokens) (rnd : OutcRand) : OpeningBackends.StageTables :=
  ⟨shdP_outcTA Rp wit rnd, shdP_outcM rnd,
    fun ch => shdP_outcTH Rp wit rnd (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero)⟩

structure NativeSample where
  prepared : PreparedPairSource
  unusedJoint : Fin pairFillerCount → Fp
  joint : TowerBackend.JointSample
  input : OpeningBackends.StageTables
  token : ZK60.HonestOpen.Table
  output : OpeningBackends.StageTables
  middle : Fin blocks → NativeBlockSample

structure NativeConfig where
  input : IncV
  output : OutcV
  middle : Fin blocks → BlockParams
  H : HIn → Dig
  stageTag : MTag
  towerTags : Role → MTag
  blockKey : Dig
  jointKey : Dig
  nttLog : ℕ
  tokenRoot : Dig
  statementDigest : Dig → Dig
  blockDigest : ℕ → Dig

/-- Public Shield3B data used by the original verifier parameter
constructors. The witness cannot supply replacement slot schedules. -/
structure ShieldInstance where
  statement : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0
  embeddingDigest : Dig
  embeddingFold : List Fp2 → List Fp2
  weightsDigest : Dig
  inRow : ℕ
  outRow : ℕ
  verdict : ℕ
  ioIn : ℕ
  ioOut : ℕ
  checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit
  H : HIn → Dig
  stageTag : MTag
  towerTags : Role → MTag
  blockKey : Dig
  jointKey : Dig
  tokenRoot : Dig
  statementDigest : Dig → Dig
  blockDigest : ℕ → Dig

/-- Deployed Shield3B schedule, including its original installed
endpoint parameters, the 26 no-legacy `jPk` blocks, and the 2^21 cap. -/
noncomputable def shieldConfig (P : ShieldInstance) : NativeConfig where
  input := ZK60.ProtocolClassify.shdP_incV P.stageTag P.statement P.embeddingDigest P.embeddingFold P.inRow
  output := ZK60.ProtocolClassify.shdP_outcV P.stageTag P.statement P.weightsDigest P.outRow P.verdict
  middle k := jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  H := P.H
  stageTag := P.stageTag
  towerTags := P.towerTags
  blockKey := P.blockKey
  jointKey := P.jointKey
  nttLog := 21
  tokenRoot := P.tokenRoot
  statementDigest := P.statementDigest
  blockDigest := P.blockDigest

private def commitA (C : NativeConfig) (s : NativeBlockSample) : Option ProverTower.Committed := do
  let data ← BlockSources.packSource BlockSources.shieldA s.a
  ProverBlockTower.commitA C.H C.towerTags (TowerBackend.blockFirstGeometry C.blockKey C.nttLog) data s.aPads s.aSalt

private def commitH (C : NativeConfig) (s : NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) : Option ProverTower.Committed := do
  let data ← BlockSources.packSource BlockSources.shieldH (s.h bga)
  ProverBlockTower.commitH C.H C.towerTags (TowerBackend.blockFirstGeometry C.blockKey C.nttLog) data s.hPads s.firstU s.hSalt

/-- The A/H table read uses the same packed cells and mask pairs as
`commitA` and `commitH`, but with the native legacy constant-row view. -/
def readBlockFp (a : BlockSources.SourceWords) (h : Fp2 × Fp2 × Fp2 → BlockSources.SourceWords)
    (bga : Fp2 × Fp2 × Fp2) (c : Block.Cm) (z : Block.ZClaim) : Option Fp2 :=
  match c with
  | .a => BlockSources.readLogical BlockSources.shieldA a z
  | .h => BlockSources.readLogical BlockSources.shieldH (h bga) z
  | _ => none

private def readBlock {K : Type} [Field K] [Algebra GF K] (U : K) (s : NativeBlockSample)
    (hist : Hist) (c : Block.Cm) (z : Block.ZClaim) : K :=
  ((readBlockFp s.a s.h (hist.beta, hist.gamma, hist.alpha) c z).getD Fp2.zero).toK U

private noncomputable def readTable {K : Type} [Field K] [Algebra GF K] (U : K)
    (logN : ℕ) (table : ZK60.HonestOpen.Table) (z : Block.ZClaim) : K :=
  ZK60.Exec.Link.claimSem U table.rows.length logN 0
    (ZK60.HonestShield.tabMat table.rows.length logN table.rows) z

/-- The sole local matrix algorithms for all 28 frames. The adapters
read the consumed J pair from the real owner. The slot polynomial has
that exact same data because its plane is projected from `s.prepared`. -/
noncomputable def algorithms (C : NativeConfig) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) :
    InstalledProducer.WitnessAlgorithms NativeSample ProverTower.Committed BlockSrc FirstRungP :=
  let vi := C.input
  let vo := C.output
  let h := C.H
  let tag := C.stageTag
  let incAlgs := fun s : NativeSample => OpeningBackends.endpointFrom h tag U hbij vi.lay.ns
    (OpeningBackends.CommitShape.ofStage vi.pub.lt vi.blk) s.input
  let outAlgs := fun s : NativeSample => OpeningBackends.endpointFrom h tag U hbij vo.lay.ns
    (OpeningBackends.CommitShape.ofStage vo.pub.lt vo.blk) s.output
  let middle := fun k => TowerBackend.blockVerifier h C.towerTags C.blockKey C.nttLog (C.middle k) BlockSources.mapShieldClaims
  { input := vi, output := vo, middle := middle
    inRoots := fun s => (incAlgs s).roots
    outRoots := fun s => (outAlgs s).roots
    blockRoots := fun s k =>
      let ms := s.middle k
      { a := (commitA C ms).map (fun r => r.oracle.root) |>.getD C.blockKey
        m := OpeningBackends.maskRootOf h tag 23 ms.mask
        h := fun bga => (commitH C ms bga).map (fun r => r.oracle.root) |>.getD C.blockKey }
    inSlot := fun s ch ix =>
      let p := atLog (vi.bp (incCtx vi.pub ch)) (incElog vi.pub vi.geo.bLogN ix)
      let assign := fun (_ : Hist) c z => match c with
        | .a => readTable U vi.pub.lt s.input.a z
        | .h => readTable U vi.pub.lt (s.input.h ch) z
        | .inp => readTable U vi.pub.epLogN s.token z
        | .out => 0
      ConcreteSlots.slotData U hbij p assign jIncSel (ConcreteSlots.scheduledPlane s.prepared .inC) s.input.m
    outSlot := fun s _ =>
      let p := atLog vo.bp vo.bp.endpointLogN
      -- `vo`'s H table is determined by the two installed γ/α draws.
      let assign := fun (hist : Hist) c z => match c with
        | .a => readTable U vo.pub.lt s.output.a z
        | .h => readTable U vo.pub.lt (s.output.h [hist.gamma, hist.alpha]) z
        | _ => 0
      ConcreteSlots.slotData U hbij p assign jOutcSel (ConcreteSlots.scheduledPlane s.prepared .outC) s.output.m
    blockSlot := fun s k _ =>
      let p := atLog (middle k).P (middle k).P.endpointLogN
      ConcreteSlots.slotData U hbij p (readBlock U (s.middle k)) (ZK60.J.Blk.selected k.val)
        (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask
    inOpen := fun s => (incAlgs s).openings
    outOpen := fun s => (outAlgs s).openings
    tokenOpen := fun s => OpeningBackends.tokenFrom h tag vi s.token
    blockOpen := fun s k =>
      let ms := s.middle k
      TowerBackend.blockOpeners h C.towerTags C.blockKey C.nttLog (fun bga => do
        let ca ← commitA C ms
        let ch ← commitH C ms bga
        some ⟨ca, ch⟩) (OpeningBackends.maskFrom h tag U hbij 23 ms.mask) ms.tower
    commit := fun s => TowerBackend.jointCommit h C.towerTags C.jointKey C.nttLog s.joint
    sourceRoot := fun s => s.oracle.root
    jointOpen := fun s => TowerBackend.jointOpen h C.towerTags C.jointKey C.nttLog s.joint }

noncomputable def plan (C : NativeConfig) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) :=
  InstalledProducer.makePlan (algorithms C U hbij) C.H C.stageTag C.towerTags C.statementDigest C.blockDigest
    C.tokenRoot C.jointKey C.nttLog

/-- The witness sample is a single argument. There is no second source
argument which could disagree with the source read by the circuit. -/
noncomputable def trace (C : NativeConfig) {K Θ : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (L : ∀ c, WireRun.LocalReady Θ (plan C U hbij) c) (s : NativeSample) (statementStart : Tr) :
    Option (Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) :=
  InstalledProducer.produceTrace (algorithms C U hbij) C.H C.stageTag C.towerTags C.statementDigest C.blockDigest
    C.tokenRoot C.jointKey C.nttLog L s statementStart.state statementStart s.prepared s.unusedJoint

/-- Install the actual quadratic field instance rather than an
independent field or an unchecked map from executable field words. -/
noncomputable def shieldPlan (P : ShieldInstance) :=
  plan (shieldConfig P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij

noncomputable def shieldTrace {Θ : Type} (P : ShieldInstance)
    (L : ∀ c, WireRun.LocalReady Θ (shieldPlan P) c) (s : NativeSample) (start : Tr) :=
  trace (shieldConfig P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij L s start

private def fixtureValue (i : UInt64) : Fp2 := Fp2.fromBase (Fp.new i)

/-- The deployed A and H logical readers use the designated source, and
changing the live beta draw only changes H. A claim's wire value does
not stand in for the table read. The one-element part is an order-zero
cube, so the fixture does not allocate the full deployed matrix. -/
private def wiringFixture (useSecondH : Bool) : Option (Fp2 × Fp2) := do
  let a : BlockSources.SourceWords := ⟨[Fp.new 11], [], []⟩
  let h : Fp2 × Fp2 × Fp2 → BlockSources.SourceWords := fun x => ⟨[x.1.c0], [], []⟩
  let bga := (fixtureValue (if useSecondH then 19 else 7), Fp2.zero, Fp2.zero)
  let z : Block.ZClaim := ⟨[⟨0, 0, Fp2.one, []⟩], fixtureValue 97⟩
  let av ← readBlockFp a h bga .a z
  let hv ← readBlockFp a h bga .h z
  some (av, hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem nativeBinding_fixture : wiringFixture false = some (fixtureValue 11, fixtureValue 7) ∧
    wiringFixture true = some (fixtureValue 11, fixtureValue 19) := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := wiringFixture b = some (fixtureValue 11, fixtureValue 19)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, nativeBinding_fixture.2⟩

end ZK60.Lib.SegmentRun.JHonest.NativeWiring
