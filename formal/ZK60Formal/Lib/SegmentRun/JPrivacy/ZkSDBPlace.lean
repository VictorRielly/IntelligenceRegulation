/-
Route (b1), piece [D]: each block tower's place in the whole run's schedule (the block twin of `ZkSDPlace`).

* `blkLen_k`: block `k`'s commit, `H` draw, body and tower lengths add up to the uniform `jBlkLen` (definitional);
* `blk_tower`: on its tower range a block's own schedule `jBlkSchedJ k b tip` is `blockTowerSchedJ k b₃ (b₃ - 1)`,
  `b₃` the end of its body;
* `chain_at`: on block `k`'s range the chain schedule `jBlkChainSchedJ start m` is block `k`'s schedule at its base
  `base + jBlkLen * (k - start)` (some tip);
* `run_chain`: on `[jBlkBase, jOutBase)` the whole-run schedule is the block chain's;
* **`run_blk`**: on `[blkBase k, blkBase k + blkTowerLen k)` the whole-run schedule `B1RunProg.jRunSchedJ` is
  `blockTowerSchedJ k (blkBase k) (blkBase k - 1)`, so every block reader position of `ZkSDRead.blkDrawsAt k _
  (blkBase k) _ _` is placed by `ZkSDSched`; `run_blk_eps`, `run_blk_bat` (whole-run squeezes).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): block `0`'s `eps` position is a `.blkOpen` squeeze of the whole run;
failure control: the position before it is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDPlace

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBPlace

open ZK60 ZK60.Exec ZK60.HonestShield
open ZK60.J (blocks sites)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (RawPtSpecJ spliceSchedJ JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blkTowerClaims blockTowerSchedJ blkTowerLen blkTowerSuffixOff
  blkTowerFirstTrLen blockTowerSchedGen blockTowerPrepSchedJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkChainSchedJ jBlkSchedJ jBlkSchedGen jBlkEndSchedJ jBlkLen
  jBlkLenGen jBlkLen_eq jBlkCommitAMLen jBlkDrawHLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (jRunSchedJ jOutBase jBlkBase jInBase jSrcBase jHdrBase jTeBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jBlkBodyBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSched

/-- Block `k`'s body end, relative to its base. -/
def blkOff (k : Fin blocks) : ℕ :=
  jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) +
    jBlkDrawHLen (.inr (.blkH k)) + 1373

/-- **Block `k`'s lengths add up to the uniform block length.** -/
theorem blkLen_k (k : Fin blocks) : blkOff k + (blkTowerLen k + 2) = jBlkLen := jBlkLen_eq k

theorem blkBase_eq (k : Fin blocks) : blkBase k = jBlkBase + jBlkLen * k.val + blkOff k := by
  unfold blkBase jBlkBodyBase blkOff
  dsimp only
  omega

/-- On its tower range, a block's own schedule is its tower's schedule. -/
theorem blk_tower (k : Fin blocks) (b tip p : ℕ) (hlo : b + blkOff k ≤ p) (hhi : p < b + blkOff k + blkTowerLen k) :
    jBlkSchedJ k b tip p = blockTowerSchedJ k (b + blkOff k) (b + blkOff k - 1) p := by
  have e : b + blkOff k = b + jBlkCommitAMLen (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) +
      jBlkDrawHLen (.inr (.blkH k)) + 1373 := by
    unfold blkOff
    omega
  rw [e] at hlo hhi ⊢
  unfold jBlkSchedJ jBlkSchedGen jBlkEndSchedJ
  simp only [spliceSchedJ]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- **On block `k`'s range, the chain schedule is block `k`'s schedule** at its base (some tip). -/
theorem chain_at : ∀ (m start : ℕ) (hb : start + m ≤ blocks) (base tip : ℕ) (k : Fin blocks) (p : ℕ),
    start ≤ k.val → k.val < start + m → base + jBlkLen * (k.val - start) ≤ p →
    p < base + jBlkLen * (k.val - start) + jBlkLen →
    ∃ tip', jBlkChainSchedJ start m hb base tip p = jBlkSchedJ k (base + jBlkLen * (k.val - start)) tip' p
  | 0, _, _, _, _, _, _, hlo, hhi, _, _ => absurd hhi (by omega)
  | m + 1, start, hb, base, tip, k, p, hlo, hhi, hp1, hp2 => by
    rw [jBlkChainSchedJ]
    simp only [spliceSchedJ]
    by_cases hk : k.val = start
    · have e : base + jBlkLen * (k.val - start) = base := by
        rw [show k.val - start = 0 by omega, Nat.mul_zero, Nat.add_zero]
      rw [e] at hp2
      rw [ite_eq_left hp2, e]
      refine ⟨tip, ?_⟩
      have hk' : (⟨start, by omega⟩ : Fin blocks) = k := Fin.ext hk.symm
      rw [hk']
    · have hm : jBlkLen * (k.val - start) = jBlkLen + jBlkLen * (k.val - (start + 1)) := by
        rw [show k.val - start = (k.val - (start + 1)) + 1 by omega, Nat.mul_succ]
        omega
      rw [hm, ← Nat.add_assoc] at hp1 hp2 ⊢
      rw [ite_eq_right (by omega)]
      exact chain_at m (start + 1) (by omega) (base + jBlkLen) (base + jBlkLen - 3) k p (by omega) (by omega) hp1 hp2

private theorem hdr_le_blk : jHdrBase ≤ jBlkBase := by decide
private theorem src_le_blk : jSrcBase ≤ jBlkBase := by decide
private theorem in_le_blk : jInBase ≤ jBlkBase := by decide

/-- On `[jBlkBase, jOutBase)` the whole-run schedule is the block chain's. -/
theorem run_chain (p : ℕ) (hlo : jBlkBase ≤ p) (hhi : p < jOutBase) :
    jRunSchedJ p = jBlkChainSchedJ 0 blocks (by decide) jBlkBase (jBlkBase - 3) p := by
  have h1 := hdr_le_blk
  have h2 := src_le_blk
  have h3 := in_le_blk
  unfold jRunSchedJ
  simp only [spliceSchedJ]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hhi]

/-- **The whole-run schedule on block `k`'s tower range is block `k`'s tower schedule.** -/
theorem run_blk (k : Fin blocks) (p : ℕ) (hlo : blkBase k ≤ p) (hhi : p < blkBase k + blkTowerLen k) :
    jRunSchedJ p = blockTowerSchedJ k (blkBase k) (blkBase k - 1) p := by
  have hL := blkLen_k k
  rw [blkBase_eq] at hlo hhi ⊢
  have hk1 : jBlkLen * (k.val + 1) ≤ jBlkLen * blocks := Nat.mul_le_mul_left _ k.isLt
  rw [Nat.mul_succ] at hk1
  have hout : p < jOutBase := by unfold jOutBase; omega
  rw [run_chain p (by omega) hout]
  obtain ⟨tip', h⟩ := chain_at blocks 0 (by decide) jBlkBase (jBlkBase - 3) k p (Nat.zero_le _) (by omega)
    (by rw [Nat.sub_zero]; omega) (by rw [Nat.sub_zero]; omega)
  rw [h, Nat.sub_zero]
  exact blk_tower k _ tip' p hlo hhi

private theorem blkFirstEps_lt (k : Fin blocks) (b : ℕ) : blkFirstEps b < b + blkTowerLen k := by
  unfold blkFirstEps blkTowerLen blkTowerSuffixOff blkTowerFirstTrLen
  omega

/-- Block `k`'s `eps` position is a `.blkOpen` squeeze of the whole run. -/
theorem run_blk_eps (k : Fin blocks) : IsSq jRunSchedJ .blkOpen (blkFirstEps (blkBase k)) := by
  obtain ⟨m, hm⟩ := blk_eps (k := k) (blkBase k) (blkBase k - 1)
  refine ⟨m, ?_⟩
  rw [run_blk k _ (by unfold blkFirstEps; omega) (blkFirstEps_lt k _), hm]

/-- Every block `k` claim draw is a `.stage` squeeze of the whole run. -/
theorem run_blk_bat (k : Fin blocks) (i : ℕ) (hi : i < blkTowerClaims) :
    IsSq jRunSchedJ .stage (blkBatPos (blkBase k) i) := by
  obtain ⟨m, hm⟩ := blk_bat (k := k) (blkBase k) (blkBase k - 1) i hi
  refine ⟨m, ?_⟩
  have hlt := blkFirstEps_lt k (blkBase k)
  unfold blkFirstEps at hlt
  rw [run_blk k _ (by unfold blkBatPos; omega) (by unfold blkBatPos; omega), hm]

/-- The position before a block tower's `eps` is an absorb, not a squeeze. -/
theorem blk_before_eps_absorb (k : Fin blocks) (b tip : ℕ) :
    ¬ IsSq (blockTowerSchedJ k b tip) .blkOpen (blkFirstEps b - 1) := by
  rintro ⟨m, hm⟩
  unfold blockTowerSchedJ blockTowerSchedGen blockTowerPrepSchedJ blkFirstEps at hm
  simp only [spliceSchedJ, spliceSched, Function.comp_apply] at hm
  split_ifs at hm <;> omega

/-- Failure control: the position before block `k`'s `eps` is not a `.blkOpen` squeeze of the whole run. -/
theorem run_blk_before_eps (k : Fin blocks) : ¬ IsSq jRunSchedJ .blkOpen (blkFirstEps (blkBase k) - 1) := by
  rintro ⟨m, hm⟩
  have hlt := blkFirstEps_lt k (blkBase k)
  unfold blkFirstEps at hlt
  rw [run_blk k _ (by unfold blkFirstEps; omega) (by unfold blkFirstEps; omega)] at hm
  exact blk_before_eps_absorb k (blkBase k) (blkBase k - 1) ⟨m, hm⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := blkBase ⟨0, by decide⟩ ≤ blkFirstEps (blkBase ⟨0, by decide⟩)
  honestAccepts _ := IsSq jRunSchedJ .blkOpen (blkFirstEps (blkBase ⟨0, by decide⟩)) ∧
    ¬ IsSq jRunSchedJ .blkOpen (blkFirstEps (blkBase ⟨0, by decide⟩) - 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), by show blkBase ⟨0, by decide⟩ ≤ blkFirstEps (blkBase ⟨0, by decide⟩); unfold blkFirstEps; omega,
    run_blk_eps _, run_blk_before_eps _⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBPlace
