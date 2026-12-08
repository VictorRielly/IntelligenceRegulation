/-
Order b3 of the J8 lane record: **the block sample clause at any leaf rule, and its truth at S** (twin of
`HonestDetOkGC.HonestSampleDetOkG3.hBlkDet`).

* `blkBgaAtR`, `blkCur0R`: block `k`'s `(β, γ, α)` and first slot cursor at rule `lr`, entered from a transcript (the
  corrected producer's: `(cfgAlgsRC lr P).middle k` and `blockRoots`);
* **`HonestBlkDetR lr P t0 s`**: at every block and ready entry off the `α` guard (`BlkAlphaSiteJ.blkAlphaBadJ`), the
  block clause body `BlkSwapRJ.BlkBodyQ` at the rule-`lr` record, challenges and cursor;
* `blkBodyV_fromAdmissible`: v1's block body at the sampler's sample, at ANY block parameters `J`, core and transcript
  the challenges are drawn from, and ANY start cursor with empty records and accumulator (v1's head-generic lemmas
  `BlkIoWireJ.blk_cursor_arith_fromAdmissible`, `RouteBlkJ.blk_route_cursor`, `BlkSelJ.blk_sel_J`, `FsLenJ.blk_fs_J`,
  `CursorAsmJ.blk_io_nil_J`, `BlkSiteStagesJ.blk_openingInput_J`, `SlotArithJ.blk_slotD_bounds`);
* `honestBlkDetR_fromAdmissible` (through `BlkSwapRJ.blkBodyQ_R_iff`), **`honestBlkDetR_S`**: the clause HOLDS at S's
  ACTUAL objects (`dInstS`, `dSampleS`, `lrV2`), any start transcript; only premise `JConfigPinsS`, satisfiable by
  `HAccSJ.jConfigPinsS_jDeployed`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance, sample, block, challenges and cursor the clause
body at the rule-`lr` record is v1's (an equivalence of two different records' bodies); failure control: slot `23` is
past the clause's range.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSwapRJ
import ZK60Formal.Lib.SegmentRun.JHonest.CursorAsmJ
import ZK60Formal.Lib.SegmentRun.JHonest.SampleSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkDetSJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.BlkSwapRJ
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaBadJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (smpA)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

/-- Block `k`'s `(β, γ, α)` at rule `lr`, at the block entered from `trIn`. -/
noncomputable def blkBgaAtR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (trIn : Tr) : Fp2 × Fp2 × Fp2 :=
  (jBga P.H ((cfgAlgsRC lr P).middle k)
    (InstalledCover28.blockCore ((cfgAlgsRC lr P).blockRoots s k).a ((cfgAlgsRC lr P).blockRoots s k).a
      ((cfgAlgsRC lr P).blockRoots s k).m) (jStageAbsC P.H P.blockDigest k.val trIn)).1

/-- Block `k`'s first slot cursor at rule `lr`. -/
noncomputable def blkCur0R (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (trIn : Tr) (pairs : LivePairs) (census : Census) : SlotCursor :=
  { recs := [], acc := {}, emitted := [],
    tr := jHdr P.H ((cfgAlgsRC lr P).middle k)
      (InstalledCover28.blockCore ((cfgAlgsRC lr P).blockRoots s k).a
        (((cfgAlgsRC lr P).blockRoots s k).h (blkBgaAtR lr P s k trIn)) ((cfgAlgsRC lr P).blockRoots s k).m)
      (jStageAbsC P.H P.blockDigest k.val trIn),
    pairs := pairs, census := census }

/-- **The block sample clause at rule `lr`** (twin of `HonestDetOkGC.HonestSampleDetOkG3.hBlkDet`). -/
def HonestBlkDetR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    (blkBgaAtR lr P s k trIn).2.2.toK shdP_U ∉
      blkAlphaBadJ P k (blkBgaAtR lr P s k trIn).1 (blkBgaAtR lr P s k trIn).2.1 →
    BlkBodyQ P.H s k (blkBgaAtR lr P s k trIn) (blkCur0R lr P s k trIn pairs census) ((cfgAlgsRC lr P).middle k).P

section J

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)

/-- **v1's block clause body at the sampler's sample, at ANY challenge source and start cursor** off the `α` guard. -/
theorem blkBodyV_fromAdmissible
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64) (k : Fin blocks)
    {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (tA : Tr)
    (hg : (jBga P.H J core tA).1.2.2.toK shdP_U ∉ blkAlphaBadJ P k (jBga P.H J core tA).1.1 (jBga P.H J core tA).1.2.1)
    (cur0 : SlotCursor) (h2 : cur0.pairs.agrees (smpA P hR hWeights hIn hOut tok hv d).prepared)
    (h3 : cur0.pairs.next = expectedPairs (.block k)) (h4 : cur0.pairs.next = cur0.census.length)
    (hrecs : cur0.recs = []) (hacc : cur0.acc = {}) :
    BlkBodyQ P.H (smpA P hR hWeights hIn hOut tok hv d) k (jBga P.H J core tA).1 cur0 ((cfgAlgs P).middle k).P := by
  have hPC := StageSampleJ.fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair
  obtain ⟨hβ, hα⟩ := RouteBlkJ.jBga_canon P.H J core tA
  obtain ⟨LA, MT⟩ := BlkIoWireJ.blk_cursor_arith_fromAdmissible P hR hWeights hIn hOut tok hv d k hPair _ hβ hα hg
    cur0 h2 h4 hrecs hacc
  unfold BlkBodyQ
  rw [← blkSlotV_eq]
  refine ⟨SlotArithJ.blk_slotD_bounds P hR k, LA, fun i _ cur hcur =>
    ⟨RouteBlkJ.blk_route_cursor P hR k J core tA _ _ _ cur0 hrecs i cur hcur,
      BlkSelJ.blk_sel_J P hR k _ hPC _ _ _ cur0 h2 h3 h4 i cur hcur⟩, fun slots cur1 hl => ?_⟩
  have hc0 : cur0.acc.claims = {} := by rw [hacc]
  obtain ⟨hI, hO⟩ := CursorAsmJ.blk_io_nil_J P hR k _ _ _ _ _ cur0 cur1 slots (by rw [hc0]) (by rw [hc0]) hl
  exact ⟨FsLenJ.blk_fs_J P hR k _ _ _ _ _ cur0 cur1 slots (by rw [hacc]) (by rw [hacc]) hl, MT slots cur1 hl,
    hI, hO, BlkSiteStagesJ.blk_openingInput_J P _ hR k _ _ _ cur0 cur1 slots hc0 hl⟩

/-- **The block sample clause at rule `lr` holds at the sampler's sample.** -/
theorem honestBlkDetR_fromAdmissible (t0 : Tr)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64) :
    HonestBlkDetR lr P t0 (smpA P hR hWeights hIn hOut tok hv d) := by
  intro k trIn pairs census _ h2 h3 h4 _ hg
  rw [blkBodyQ_R_iff]
  exact blkBodyV_fromAdmissible P hR hWeights hIn hOut tok hv d hPair k _ _ _ hg
    (blkCur0R lr P (smpA P hR hWeights hIn hOut tok hv d) k trIn pairs census) h2 h3 h4 rfl rfl

end J

/-! ## At S's objects -/

section S

open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SampleSJ

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

include hR hWeights hIn hOut in
/-- **The block sample clause at rule `lrV2` holds at S's honest sample** (`dInstS`, `dSampleS`), at every start
transcript. -/
theorem honestBlkDetR_S (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    HonestBlkDetR lrV2 (dInstS Lq hL20 R cfg tok v G cs) t0
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  unfold dSampleS
  exact honestBlkDetR_fromAdmissible lrV2 _ _ _ _ _ tok _ _ t0 (HonestSampleData.dDraws_coins dBase cs).1

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of the 23 block slots the clause quantifies over;
conclusion: at every rule, instance, sample, block, challenges and cursor the block clause body at the rule-`lr` record
is v1's, and (failure control) slot `23` is past the clause's range. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 23
  honestAccepts n := ¬ (23 < 23) ∧ n < 23 ∧
    ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
      (bga : Fp2 × Fp2 × Fp2) (cur0 : SlotCursor),
      BlkBodyQ P.H s k bga cur0 ((cfgAlgsRC lr P).middle k).P ↔ BlkBodyQ P.H s k bga cur0 ((cfgAlgs P).middle k).P

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), (show (0 : ℕ) < 23 by decide), by decide, (show (0 : ℕ) < 23 by decide),
    fun lr P s k bga cur0 => blkBodyQ_R_iff lr P s k bga cur0⟩

end ZK60.Lib.SegmentRun.JHonest.BlkDetSJ
