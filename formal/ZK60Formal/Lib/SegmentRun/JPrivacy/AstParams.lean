/-
Challenge-index independent parameters for the deployed joint and block towers.
The layouts preserve the serialized order of carried cells and the row bits are
the executable's most-significant-bit-first indices. Coin types depend only on
the geometry, including the filler sizes forced by each layout bijection.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.Level1View
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.AstParams

open scoped BigOperators
open ZK60 ZK60.B6b ZK60.Circuit ZK60.Exec ZK60.HonestShield
open ZK60.ProtocolClassify (shdP_K shdP_U)
open ZK60.Lib
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (rowBits_ext_inj)

/-- The scalar and position draws of one folded rung. -/
structure RungDraws (a : Rung) where
  eps : shdP_K
  rho : ℕ → shdP_K
  s : Fin a.checks → Fin (2 ^ a.codeLog)
  sig : shdP_K
  al : Fin a.checks → shdP_K
  be : Fin a.checks → shdP_K

/-- Draws for the source, W2, W3 and BASE of the deployed joint tower. -/
structure JointTowerDraws where
  first : RungDraws ZK60.J.sourceRung
  w2 : RungDraws ZK60.J.w2
  w3 : RungDraws ZK60.J.w3
  w : Fin ZK60.J.sourceRung.rows → Fin ZK60.J.sourceRung.width → shdP_K
  batW : Fin ZK60.J.sites → shdP_K
  lam : shdP_K
  sBase : Fin ZK60.J.base.checks → Fin (2 ^ ZK60.J.base.codeLog)

/-- Draws for one deployed compact block tower. -/
structure BlkTowerDraws where
  first : RungDraws firstRungV2
  w2 : RungDraws w2V2
  w3 : RungDraws w3V2
  w : Fin firstRungV2.rows → Fin firstRungV2.width → shdP_K
  batW : Fin TowerView.blkTowerSites → shdP_K
  lam : shdP_K
  sBase : Fin baseV2.checks → Fin (2 ^ baseV2.codeLog)

/-- Host coefficients extracted from the fixed answer vector. -/
structure HostDraws where
  νBlk : Fin 26 → Fin 23 → ℕ → shdP_K
  νOut2 : shdP_K
  νOut4 : shdP_K

/-- The deployed coset shift, in the base field. -/
def cosetHb : GF := 7

theorem cosetHb_eq_code : cosetHb = TowerExec.cosetGen.toGF := by
  change (7 : GF) = seven.toGF
  exact seven_toGF.symm

theorem cosetHb_ne_zero : cosetHb ≠ 0 := seven_ne_zero_GF

noncomputable def cosetH : shdP_K := algebraMap GF shdP_K cosetHb

/-- The deployed code domain at a specified code logarithm. -/
noncomputable def towerDomain (k : ℕ) : Fin (2 ^ k) → shdP_K :=
  fun j => cosetH * (algebraMap GF shdP_K (rootFp k).toGF) ^ j.val

/-- The executable and specification use the same two-adic root. -/
theorem towerRoot_eq (k : ℕ) (hk : k ≤ 31) :
    (TowerExec.twoAdicRoot k).toGF = (rootFp k).toGF := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have hlt : 2 ^ (32 - k) < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le 32 k)) (by decide : 2 ^ 32 < 2 ^ 64)
  have h2 : (UInt64.ofNat (2 ^ (32 - k))).toNat = 2 ^ (32 - k) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  rw [TowerExec.twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2,
    rootFp_toGF (by omega), rootGF, gP_div_two_pow (by omega), pow_mul]
  rw [show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Every constructed domain point is the actual executable evaluation point. -/
theorem towerDomain_eq_code (k : ℕ) (hk : k ≤ 31) (j : Fin (2 ^ k)) :
    towerDomain k j = algebraMap GF shdP_K (TowerExec.evalPt k j.val).toGF := by
  have hj : j.val < 2 ^ 64 := lt_of_lt_of_le j.isLt
    (Nat.pow_le_pow_right (by decide) (by omega : k ≤ 64))
  rw [TowerExec.evalPt, Fp.toGF_mul, Fp.toGF_pow, towerRoot_eq k hk,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj,
    show TowerExec.cosetGen = seven from rfl, seven_toGF, map_mul, map_pow]
  rfl

private theorem domain_coset (k : ℕ) (hk : k ≤ 31) :
    cosetH ^ (2 ^ k) ≠ 1 ∧ ∃ ω : shdP_K, IsPrimitiveRoot ω (2 ^ k) ∧
      towerDomain k = fun j : Fin (2 ^ k) => cosetH * ω ^ j.val := by
  refine ⟨?_, algebraMap GF shdP_K (rootFp k).toGF,
    (rootFp_isPrimitiveRoot (by omega)).map_of_injective (algebraMap GF shdP_K).injective, rfl⟩
  intro h
  apply seven_pow_two_pow_ne_one hk
  apply (algebraMap GF shdP_K).injective
  simpa only [map_pow, map_one, cosetH, cosetHb] using h

/-- Carried cells flattened in data, pads, mask, mask-pads, filler order. -/
def serialCells (n Q k fl : ℕ) :
    Cells n Q k fl ≃ Fin (n + (Q + ((2 * k + 1) + (Q + fl)))) :=
  (Equiv.sumCongr (Equiv.refl _) (
    (Equiv.sumCongr (Equiv.refl _) (
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
    )).trans finSumFinEquiv
  )).trans finSumFinEquiv

/-- Row-major serialization followed by the carried-cell partition. -/
def matrixLayout {r w n Q k fl : ℕ}
    (h : r * w = n + (Q + ((2 * k + 1) + (Q + fl)))) :
    Fin r × Fin w ≃ Cells n Q k fl :=
  finProdFinEquiv.trans ((finCongr h).trans (serialCells n Q k fl).symm)

/-- The same partition for the single BASE row. -/
def baseLayout {w n Q k fl : ℕ}
    (h : w = n + (Q + ((2 * k + 1) + (Q + fl)))) :
    Fin w ≃ Cells n Q k fl :=
  (finCongr h).trans (serialCells n Q k fl).symm

noncomputable def rungPub (a : Rung) (d : RungDraws a)
    (w : Fin a.rows → Fin a.width → shdP_K) :
    LaterPub shdP_K a.rows a.width a.checks (2 ^ a.codeLog) where
  X := towerDomain a.codeLog
  s := d.s
  eps := d.eps
  rho := d.rho
  L := fun i => rowEqWeight a.foldRounds d.rho (rowBits a.foldRounds i.val)
  cf := tabFold a.foldRounds (embedRows (fun i => rowBits a.foldRounds i.val) w) d.rho
  w := w
  sig := d.sig
  al := d.al
  be := d.be

noncomputable def makeRung (a : Rung) {I : Type} (fl : ℕ) (d : RungDraws a)
    (w : Fin a.rows → Fin a.width → shdP_K)
    (e : I ≃ Cells a.width a.pads a.foldRounds fl) : RungAt shdP_K a.foldShape I where
  fl := fl
  P := rungPub a d w
  G := fun D => tabRounds a.foldRounds (embedRows (fun i => rowBits a.foldRounds i.val) w)
    (embedRows (fun i => rowBits a.foldRounds i.val) D) d.rho
  e := e

private theorem makeRung_fold (a : Rung) {I : Type} (fl : ℕ) (d : RungDraws a)
    (w : Fin a.rows → Fin a.width → shdP_K)
    (e : I ≃ Cells a.width a.pads a.foldRounds fl)
    (hk : 1 ≤ a.foldRounds) (hr : a.rows ≤ 2 ^ a.foldRounds) :
    let r := makeRung a fl d w e
    ∀ D, FoldChain a.foldRounds r.P.rho (r.G D) (rowClaim r.P.w D)
      (∑ j, r.P.cf j * rowFold r.P.L D j) := by
  dsimp only
  intro D
  apply tabRounds_foldChain hk (w := w) (ρ := d.rho) (D := D)
  intro i j hij
  exact Fin.ext (rowBits_ext_inj (lt_of_lt_of_le i.isLt hr) (lt_of_lt_of_le j.isLt hr) hij)

/-- Source to W2, with the actual 15,823 filler words. -/
noncomputable def astJointRung (d : JointTowerDraws) : JJointFirstRung :=
  makeRung ZK60.J.sourceRung 15823 d.first d.w (matrixLayout (by decide))

noncomputable def jointW2 (d : JointTowerDraws) :
    RungAt shdP_K ZK60.J.w2.foldShape (Fin ZK60.J.w3.rows × Fin ZK60.J.w3.width) :=
  makeRung ZK60.J.w2 771 d.w2
    (fun i j => batWeight (astJointRung d).P ((astJointRung d).e (i, j))) (matrixLayout (by decide))

noncomputable def jointW3 (d : JointTowerDraws) :
    RungAt shdP_K ZK60.J.w3.foldShape (Fin ZK60.J.base.width) :=
  makeRung ZK60.J.w3 773 d.w3
    (fun i j => batWeight (jointW2 d).P ((jointW2 d).e (i, j))) (baseLayout (by decide))

noncomputable def astJointTail (d : JointTowerDraws) : JJointTailChain :=
  .cons (jointW2 d) (.cons (jointW3 d) (.base
    ⟨towerDomain ZK60.J.base.codeLog, d.sBase,
      fun j => batWeight (jointW3 d).P ((jointW3 d).e j), d.lam⟩))

theorem astJoint_coset (d : JointTowerDraws) :
    (ChainAt.cons (astJointRung d) (astJointTail d)).Coset cosetH :=
  ⟨domain_coset _ (by decide), domain_coset _ (by decide),
    domain_coset _ (by decide), domain_coset _ (by decide)⟩

theorem astJoint_honest (d : JointTowerDraws) :
    (ChainAt.cons (astJointRung d) (astJointTail d)).Honest :=
  ⟨makeRung_fold _ _ _ _ _ (by decide) (by decide), rfl,
    makeRung_fold _ _ _ _ _ (by decide) (by decide), rfl,
    makeRung_fold _ _ _ _ _ (by decide) (by decide), rfl, trivial⟩

/-- First to W2, with the actual 32,203 filler words. -/
noncomputable def astBlkRung (d : BlkTowerDraws) : JBlkFirstRung :=
  makeRung firstRungV2 32203 d.first d.w (matrixLayout (by decide))

noncomputable def blkW2 (d : BlkTowerDraws) :
    RungAt shdP_K w2V2.foldShape (Fin w3V2.rows × Fin w3V2.width) :=
  makeRung w2V2 735 d.w2
    (fun i j => batWeight (astBlkRung d).P ((astBlkRung d).e (i, j))) (matrixLayout (by decide))

noncomputable def blkW3 (d : BlkTowerDraws) :
    RungAt shdP_K w3V2.foldShape (Fin baseV2.width) :=
  makeRung w3V2 771 d.w3
    (fun i j => batWeight (blkW2 d).P ((blkW2 d).e (i, j))) (baseLayout (by decide))

noncomputable def astBlkTail (d : BlkTowerDraws) : JBlkTailChain :=
  .cons (blkW2 d) (.cons (blkW3 d) (.base
    ⟨towerDomain baseV2.codeLog, d.sBase,
      fun j => batWeight (blkW3 d).P ((blkW3 d).e j), d.lam⟩))

theorem astBlk_coset (d : BlkTowerDraws) :
    (ChainAt.cons (astBlkRung d) (astBlkTail d)).Coset cosetH :=
  ⟨domain_coset _ (by decide), domain_coset _ (by decide),
    domain_coset _ (by decide), domain_coset _ (by decide)⟩

theorem astBlk_honest (d : BlkTowerDraws) :
    (ChainAt.cons (astBlkRung d) (astBlkTail d)).Honest :=
  ⟨makeRung_fold _ _ _ _ _ (by decide) (by decide), rfl,
    makeRung_fold _ _ _ _ _ (by decide) (by decide), rfl,
    makeRung_fold _ _ _ _ _ (by decide) (by decide), rfl, trivial⟩

/-- A layout bijection forces the same filler count for all parameters at one shape. -/
theorem rung_fill_eq {F I : Type} [Fintype I] {a : FoldShape} (r r' : RungAt F a I) :
    r.fl = r'.fl := by
  have h := switch_fill_card a r
  have h' := switch_fill_card a r'
  omega

/-- At any fixed geometry the entire coin TYPE is independent of the draws. -/
theorem chain_coins_eq {F : Type} {l : List FoldShape} {c : BaseShape}
    (p p' : ChainAt F l c) : p.Coins = p'.Coins := by
  induction p with
  | base b => cases p'; rfl
  | @cons a l c r rest ih =>
    cases p' with
    | cons r' rest' =>
      let : Fintype (NextIdx l c) := by cases l <;> dsimp [NextIdx] <;> infer_instance
      have hf := rung_fill_eq r r'
      simp only [ChainAt.Coins, hf, ih rest']

theorem astJoint_coins_eq (rJ rJ' : JJointFirstRung) (tJ tJ' : JJointTailChain) :
    (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins :=
  chain_coins_eq _ _

theorem astBlk_coins_eq (rB rB' : JBlkFirstRung) (tB tB' : JBlkTailChain) :
    (ChainAt.cons rB tB).Coins = (ChainAt.cons rB' tB').Coins :=
  chain_coins_eq _ _

/-- Per-table endpoint opening allowances. -/
def astKs : JEndpointPcsOpenK := ⟨256, 256, 256, 256, 256⟩

/-- Per-segment mask opening allowances. -/
def astQs : Fin 28 → ℕ := fun _ => 256

def astHostCoeffs (d : HostDraws) : ShdHostCoeffs shdP_K :=
  ⟨d.νBlk, d.νOut2, d.νOut4⟩

theorem astHostCoeffs_fields (d : HostDraws) :
    (astHostCoeffs d).νBlk = d.νBlk ∧ (astHostCoeffs d).νOut₂ = d.νOut2 ∧
      (astHostCoeffs d).νOut₄ = d.νOut4 := ⟨rfl, rfl, rfl⟩

/-- Exact host schedule consumed by the two-level view. -/
theorem astHostCoeffs_hosts (d : HostDraws) (s : Fin 28) :
    shdSegHosts (astHostCoeffs d) s = shdSegHosts ⟨d.νBlk, d.νOut2, d.νOut4⟩ s := rfl

private noncomputable def zeroRungDraws (a : Rung) : RungDraws a :=
  ⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩

private noncomputable def jointFixture : JointTowerDraws :=
  ⟨zeroRungDraws _, zeroRungDraws _, zeroRungDraws _, fun _ _ => 1,
    fun _ => 1, 1, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩

private noncomputable def blkFixture : BlkTowerDraws :=
  ⟨zeroRungDraws _, zeroRungDraws _, zeroRungDraws _, fun _ _ => 1,
    fun _ => 1, 1, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩

/-- Negative control: a zero source domain cannot meet the deployed coset condition. -/
theorem zero_domain_rejected (d : JointTowerDraws) :
    ¬ (ChainAt.cons { astJointRung d with P := { (astJointRung d).P with X := fun _ => 0 } }
      (astJointTail d)).Coset cosetH := by
  intro h
  obtain ⟨_, ω, _, hX⟩ := h.1
  have h0 := congrFun hX ⟨0, Nat.two_pow_pos _⟩
  have hn : cosetH ≠ 0 := (map_ne_zero (algebraMap GF shdP_K)).mpr cosetHb_ne_zero
  exact hn (by simpa using h0.symm)

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ :=
    (ChainAt.cons (astJointRung jointFixture) (astJointTail jointFixture)).Coset cosetH ∧
    (ChainAt.cons (astBlkRung blkFixture) (astBlkTail blkFixture)).Coset cosetH
  honestAccepts _ :=
    (ChainAt.cons (astJointRung jointFixture) (astJointTail jointFixture)).Honest ∧
    (ChainAt.cons (astBlkRung blkFixture) (astBlkTail blkFixture)).Honest ∧
    ¬ (ChainAt.cons { astJointRung jointFixture with
      P := { (astJointRung jointFixture).P with X := fun _ => 0 } }
      (astJointTail jointFixture)).Coset cosetH

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨astJoint_coset _, astBlk_coset _⟩,
    astJoint_honest _, astBlk_honest _, zero_domain_rejected _⟩

end ZK60.Lib.SegmentRun.JPrivacy.AstParams
