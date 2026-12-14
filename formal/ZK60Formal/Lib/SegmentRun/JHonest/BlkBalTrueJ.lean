/-
Item 3 of the J8 lane record (`TowerClaimsJ`, block part): **the balance sampler fact `hBal` is discharged**. The block
LogUp sum claim's point-free reading on J's honest `H` words is `0` at every sample built from an admissible input, so
`BlkTowerTrueJ.blk_hTrue_J` holds with no premise beyond the empty start, and the `blkClaims` field of
`SealedFactsS.TowerClaimsJ` holds at the deployed sample.

* `balPartB`, **`bal_parts`** (closed, `decide +kernel`): every part of `logupSumW16 c0` is point-free, at least a row
  wide, row-aligned, inside the `H` matrix's first `2604` rows, with a canonical coefficient; `bal_part_facts`;
* `eqP_zero`, **`legW_sum0`**: a point-free part's legacy weights collect `coef·Σ_d Y(offset + d)`;
* `balZ_wf`, **`bal_al`**: the claim's parts are well formed and aligned to rows of `2^14` words (every key is the
  empty point's);
* `bal_sum_gen`, `part_eq`, **`bal_zero_ghost`**: at any legacy witness, randomness, compact coins and draws, the
  point-free reading on the compact `H` source of `blockOfWitness` is `0`: `HonestShieldU1.blkU1_logupSumClaim_true` at
  the ghost randomness (`BlkGhostJ.ghostBlkRnd`), the legacy claim value on flat words (`BlkReadJ.claimSem_legW`), and
  the legacy view's words (`BlkGhostJ.wordsH`);
* **`hBal_fromAdmissible`**, **`blk_hTrue_adm`**: the sampler fact, and `blk_hTrue_J` with it discharged, at
  `ShieldSample.fromAdmissible`;
* `BlkClaimsJ` (the body of `TowerClaimsJ.blkClaims`, same text), `blkClaims_of_bal`; **`hBal_dSample`**,
  **`blkClaims_dSample`**: the `blkClaims` field at `dInst` / `dSample`, from the run shape only.

Premises: the run shape `ShieldU1Run` (public fact). No sampler fact is left in the block part. No probability bound.
The leaf rule is not read (the block part is leaf-independent).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the balance's first part passes the closed check `balPartB`; failure
control: the same part moved one word to the right fails it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTowerTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFactsS
import ZK60Formal.HonestShieldU1BlockTables

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkBalTrueJ

open ZK60 ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify (shdP_U shdP_hU shdP_K)
open ZK60.Circuit (GF gP)
open ZK60.HonestShield (tabMat claimTrue_iff_claimSem)
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1TH blkU1_logupSumClaim_true blkU1TH_rows_len)
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP)
open ZK60.Lib.SegmentRun.JTowerSound.LegW (legW PartAl)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimW (ClaimAl PartWF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources (shieldH)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (CompactBlockCoins blockOfWitness)
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (ghostBlkRnd yH wordsH)
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (balSum)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open Finset

/-! ## 1. The balance claim's parts (closed) -/

/-- A part of the balance as the reading needs it: point-free, at least a row wide, row-aligned, inside the first
`2604` rows of `2^14` words, canonical coefficient. -/
def balPartB (q : Block.ZPart) : Bool :=
  q.point.isEmpty && decide (14 ≤ q.logSize) && (q.offset % 2 ^ 14 == 0) &&
    decide (q.offset + 2 ^ q.logSize ≤ 2604 * 2 ^ 14) && decide (q.coef.c0.v.toNat < gP) &&
    decide (q.coef.c1.v.toNat < gP)

set_option maxRecDepth 16000 in
theorem bal_parts : (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts.all balPartB = true := by
  decide +kernel

theorem bal_part_facts (q : Block.ZPart) (hq : q ∈ (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts) :
    q.point = [] ∧ 14 ≤ q.logSize ∧ q.offset % 2 ^ 14 = 0 ∧ q.offset + 2 ^ q.logSize ≤ 2604 * 2 ^ 14 ∧
      q.coef.Canon := by
  have h := List.all_eq_true.mp bal_parts q hq
  unfold balPartB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## 2. Point-free weights -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K)

omit [Algebra GF K] in
theorem eqP_zero (ρ : ℕ → K) (r : ℕ) : eqP ρ 0 r = 1 := by
  unfold eqP
  rw [Finset.prod_range_zero]

/-- **A point-free part's weights collect** `coef·Σ_d Y(offset + d)` over any range holding its cube. -/
theorem legW_sum0 (q : ZPart) (M : ℕ) (Yf : ℕ → K) (hM : q.offset + 2 ^ q.logSize ≤ M) (h0 : q.point = []) :
    ∑ f ∈ range M, Yf f * legW U q f = q.coef.toK U * ∑ d ∈ range (2 ^ q.logSize), Yf (q.offset + d) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [sum_range_add, sum_range_add]
  rw [sum_eq_zero (s := range q.offset) fun f hf => by
      unfold legW
      rw [ite_eq_right (by have := mem_range.mp hf; omega), mul_zero],
    sum_eq_zero (s := range e) fun f _ => by
      unfold legW
      rw [ite_eq_right (by omega), mul_zero], zero_add, add_zero, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  unfold legW
  rw [ite_eq_left ⟨by omega, by have := mem_range.mp hd; omega⟩, h0, List.length_nil, eqP_zero]
  ring

end K

/-! ## 3. Well-formedness and alignment of the balance -/

theorem balZ_wf : ∀ q ∈ (toZClaim (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0)).parts, PartWF q := by
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h0, -, -, -, hc⟩ := bal_part_facts q0 hq0
  have h0' : (toZPart q0).point = [] := h0
  exact ⟨hc, ⟨(fun a ha => by rw [h0'] at ha; cases ha), Or.inl h0'⟩⟩

theorem bal_al : ClaimAl 2606 14 (toZClaim (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0)) := by
  obtain ⟨p0, ps0, hps⟩ : ∃ p ps, (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts = p :: ps := by
    cases h : (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts with
    | nil =>
      have hl := BlkBalJ.bal_len
      rw [h] at hl
      exact absurd hl (by decide)
    | cons p ps => exact ⟨p, ps, rfl⟩
  have hp0 : p0 ∈ (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts := by
    rw [hps]
    exact List.mem_cons_self
  obtain ⟨g0, g14, -, -, -⟩ := bal_part_facts p0 hp0
  refine ZK60.Lib.SegmentRun.JTowerSound.ClaimTab.claimAl_of 2606 14 _ (toZPart p0) (ps0.map toZPart)
    (by show (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts.map toZPart = _; rw [hps]; rfl) ?_
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h0, h14, hoff, -, -⟩ := bal_part_facts q0 hq0
  refine ⟨⟨fun _ => hoff, fun h => absurd h14 (by show ¬ 14 ≤ q0.logSize; exact Nat.not_le.mpr h)⟩, ?_⟩
  refine ZK60.Lib.SegmentRun.JTowerSound.ClaimTab.key_eq (toZPart q0) (toZPart p0) 2606 14
    (fun _ => ⟨h14, ?_⟩) (fun h => absurd g14 (Nat.not_le.mpr h))
  show q0.point.drop _ = p0.point.drop _
  rw [h0, g0, List.drop_nil, List.drop_nil]

/-! ## 4. The balance is zero on the honest `H` words -/

set_option maxRecDepth 20000 in
/-- The reading of a list of parts, part by part. -/
theorem bal_sum_gen (v : BlockSources.SourceWords) (ps : List Block.ZPart) (Yh : ℕ → ℕ → shdP_K)
    (h : ∀ p ∈ ps, p.coef.toK shdP_U * ∑ d ∈ range (2 ^ p.logSize),
        algebraMap GF shdP_K (BlkReadJ.wAt shieldH v (p.offset + d)).toGF =
      ∑ f ∈ range (2606 * 2 ^ 14), Yh (f / 2 ^ 14) (f % 2 ^ 14) * legW shdP_U (toZPart p) f) :
    balSum shdP_U shieldH v ps =
      ((ps.map toZPart).map fun q => ∑ f ∈ range (2606 * 2 ^ 14), Yh (f / 2 ^ 14) (f % 2 ^ 14) * legW shdP_U q f).sum := by
  unfold balSum
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [Function.comp_apply]
  exact h p hp

section Ghost

variable {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}

/-- One part of the balance: its point-free reading on the compact `H` source is its legacy weight sum on the ghost
matrix. -/
theorem part_eq (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
    (bga : Fp2 × Fp2 × Fp2) (p : Block.ZPart)
    (hp : p ∈ (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts) :
    p.coef.toK shdP_U * ∑ d ∈ range (2 ^ p.logSize),
        algebraMap GF shdP_K (BlkReadJ.wAt shieldH ((blockOfWitness w rnd c).h bga) (p.offset + d)).toGF =
      ∑ f ∈ range (2606 * 2 ^ 14), yH w rnd c bga (f / 2 ^ 14) (f % 2 ^ 14) * legW shdP_U (toZPart p) f := by
  obtain ⟨h0, -, -, hin, -⟩ := bal_part_facts p hp
  rw [legW_sum0 shdP_U (toZPart p) _ (fun f => yH w rnd c bga (f / 2 ^ 14) (f % 2 ^ 14))
    (by show p.offset + 2 ^ p.logSize ≤ 2606 * 2 ^ 14; omega) h0]
  refine congrArg (p.coef.toK shdP_U * ·) (sum_congr rfl fun d hd => ?_)
  obtain ⟨wd, hw, hYd⟩ := wordsH w rnd c bga (p.offset + d)
    (by have h := mem_range.mp hd; change d < 2 ^ p.logSize at h; omega)
  unfold BlkReadJ.wAt
  rw [hw, Option.getD_some]
  exact hYd

/-- **The balance's point-free reading on the compact `H` source of `blockOfWitness` is `0`**, at every legacy
witness, randomness, compact coins and draws. -/
theorem bal_zero_ghost (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
    (bga : Fp2 × Fp2 × Fp2) :
    balSum shdP_U shieldH ((blockOfWitness w rnd c).h bga)
      (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts = 0 := by
  have hT := blkU1_logupSumClaim_true w (ghostBlkRnd rnd c) bga
  rw [claimTrue_iff_claimSem shdP_U 2606 14 _ (blkU1TH_rows_len w _ bga),
    show (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).value = Fp2.zero from rfl,
    Fp2.toK_zero] at hT
  have hY : tabMat (K := shdP_K) 2606 14 (blkU1TH w (ghostBlkRnd rnd c) bga).rows =
      fun (i : Fin 2606) (t : Fin (2 ^ 14 + 0)) => yH w rnd c bga i t := rfl
  rw [hY, BlkReadJ.claimSem_legW shdP_U shdP_hU 2606 14 (by norm_num) (yH w rnd c bga) _ balZ_wf bal_al] at hT
  rw [show (toZClaim (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0)).parts =
    (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts.map toZPart from rfl] at hT
  rw [bal_sum_gen _ _ (yH w rnd c bga) (part_eq w rnd c bga)]
  exact hT.symm

end Ghost

/-! ## 5. At the admissible and the deployed sample -/

/-- **The balance sampler fact at a sample built from an admissible input.** -/
theorem hBal_fromAdmissible (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (k : Fin blocks) (b g a : Fp2) :
    balSum shdP_U shieldH (((ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).middle k).h (b, g, a))
      ((cfgAlgs P).middle k).P.logupSumClaim.parts = 0 := by
  rw [BlkBalJ.blk_sum_eq P hR k]
  exact bal_zero_ghost _ _ _ (b, g, a)

/-- **`blk_hTrue_J` with `hBal` discharged** at a sample built from an admissible input. -/
theorem blk_hTrue_adm (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (k : Fin blocks) (b g a : Fp2) (cur0 cur1 : OwnedSchedule.SlotCursor) (slots : List Exec.Block.SlotProof)
    (hc0 : cur0.acc.claims = {})
    (hl : OwnedSchedule.proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d) k)
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1))
    (src : B6b.TowerExec.BlockSrc) (va vh : List Fp2)
    (hop : OwnedBlock.openingInput ((cfgAlgs P).middle k).srcEval cur1.acc.claims.a
      (cur1.acc.claims.h ++ [((cfgAlgs P).middle k).P.logupSumClaim]) = .ok (src, va, vh))
    (ca ch : ProverTower.Committed)
    (hA : HonestTowerInputK.blockSourceA P (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d) k = some ca)
    (hH : HonestTowerInputK.blockSourceH P (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d) k (b, g, a) =
      some ch) :
    HonestTowerInputK.TowerClaimsTrue (ProverBlockTower.unionShape (HonestTowerInputK.blockGeoJ P))
        (ca.source.data ++ ch.source.data) 0 src.a ∧
      HonestTowerInputK.TowerClaimsTrue (ProverBlockTower.unionShape (HonestTowerInputK.blockGeoJ P))
        (ca.source.data ++ ch.source.data) (HonestTowerInputK.blockGeoJ P).a.rows src.h ∧
      HonestTowerInputK.BlockClaimsWellFormed (HonestTowerInputK.blockGeoJ P) src va vh :=
  BlkTowerTrueJ.blk_hTrue_J P _ k b g a cur0 cur1 slots hc0 hl src va vh hop ca ch hA hH
    (hBal_fromAdmissible P hR hWeights hIn hOut tok hv d k b g a)

/-! ## 6. The `blkClaims` field of `TowerClaimsJ` at the deployed sample -/

section Deployed

open ZK60.Exec.Block ZK60.Exec.StageV ZK60.J.Blk
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)

/-- The body of `TowerClaimsJ.blkClaims` (the same text, so a `TowerClaimsJ` is built from it by `⟨_, _⟩`). -/
def BlkClaimsJ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    let v := (cfgAlgs P).middle k
    let ro := (cfgAlgs P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (jBga P.H v skim trAbs).1
    let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : OwnedSchedule.SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs, pairs := pairs, census := census }
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      let csA := cur1.acc.claims.a
      let csH := cur1.acc.claims.h ++ [v.P.logupSumClaim]
      ∀ src va vh, OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh) →
      ∀ (ca ch : ProverTower.Committed), blockSourceA P s k = some ca → blockSourceH P s k bga = some ch →
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a ∧
        TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
          (blockGeoJ P).a.rows src.h ∧
        BlockClaimsWellFormed (blockGeoJ P) src va vh

/-- `BlkClaimsJ` at any sample where the balance sampler fact holds. -/
theorem blkClaims_of_bal (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (hBal : ∀ (k : Fin blocks) (b g a : Fp2),
      balSum shdP_U shieldH ((s.middle k).h (b, g, a)) ((cfgAlgs P).middle k).P.logupSumClaim.parts = 0) :
    BlkClaimsJ P t0 s := by
  intro k trIn pairs census _ _ _ _ _ v ro skim trAbs bga core cur0 slots cur1 hl csA csH src va vh hop ca ch hA hH
  exact BlkTowerTrueJ.blk_hTrue_J P s k bga.1 bga.2.1 bga.2.2 cur0 cur1 slots rfl hl src va vh hop ca ch hA hH
    (hBal k bga.1 bga.2.1 bga.2.2)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The balance sampler fact at the deployed sample.** -/
theorem hBal_dSample (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) (b g a : Fp2) :
    balSum shdP_U shieldH (((dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).h (b, g, a))
      ((cfgAlgs (dInst Lq hL20 cfg tok v G cs)).middle k).P.logupSumClaim.parts = 0 := by
  unfold dSample
  exact hBal_fromAdmissible _ _ _ _ _ _ _ _ k b g a

/-- **The `blkClaims` field of `TowerClaimsJ` at the deployed instance and sample**, from the run shape only. -/
theorem blkClaims_dSample (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    BlkClaimsJ (dInst Lq hL20 cfg tok v G cs) t0 (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) :=
  blkClaims_of_bal _ t0 _ (hBal_dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

end Deployed

/-! ## Non-vacuity -/

/-- The default part (offset `0`, log size `0`, coefficient `0`, no point). -/
def zPart0 : Block.ZPart := ⟨0, 0, Fp2.zero, []⟩

/-- Witness: the balance's first part passes the closed check `balPartB`; failure control: the same part moved one word
to the right fails it (it no longer starts a row). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 0
  honestAccepts i :=
    balPartB ((Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts.getD i zPart0) = true ∧
      balPartB { (Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts.getD i zPart0 with
        offset := ((Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0).parts.getD i zPart0).offset + 1 } = false

set_option maxRecDepth 16000 in
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(0 : ℕ), rfl, by decide +kernel, by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.BlkBalTrueJ
