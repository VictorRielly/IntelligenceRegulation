/-
J8 completeness, the squeeze-freshness premise, part 16 (item 1 of the session-44 brief): **the block stage premise
`hblk` DISCHARGED**: the block stage model (`QLBlock.blockStageOC` at the D109 leaf rule) is disciplined from its start
transcript to its ending transcript, at EVERY sample, and so at S's honest sample.

Pieces of the stage, in order (session-43 plan, pieces 1-6):
1. the pre-checks (pure), the A commitment and the mask tree (tower tags, stage tag: free);
2. the root absorbs and the three draws (exact), the H commitment (free), the H root absorbs (exact);
3. the prover's slot loop, a fork re-run by the verifier's block slot loop from the SAME transcript over the SAME number
   of slots (`QLBlockB.proveLoopOC_len`, `FreshBlkSlotJ.discX_blockSlotsOC`);
4. the mask: the prover's opening (a fork) and the verifier's mask check from the SAME transcript at `23` slots;
5. the tower: the prover's tower (`FreshTowerJ.discU_towerOpenOC`, below `|va| + |vh|`) and the verifier's tower step
   from the SAME transcript (`FreshTowerJ.discX_towerStepOC`, exactly `|csA| + |csH|`), equal by
   `FreshTowerJ.openingInput_lenJ`;
6. the final pure result.

* **`disc_blockStageOC`** (generic: every configuration whose stage tag's leaf and node keys, the tower tags' keys and
  `some K_open` differ from `k`; every sample);
* **`disc_blockStageS`** (S's configuration and honest sample);
* **`disc_stateAtS_full`**: the tag-free state at S's objects is disciplined from counter `0`, with BOTH stage premises
  discharged; it remains to supply the configuration pins (the domain pin and the key separations), item 2.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the block's mask draws `1 + (2·23 + 2) + idxSq mQ mQ` squeezes, at least
`49`; failure control: an IN-C-sized mask (`4` slots) draws fewer (the slot count is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshTowerJ
import ZK60Formal.Lib.SegmentRun.JHonest.FreshIncSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshBlkJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.Circuit ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1 ZK60.ProtocolClassify
open ZK60.HonestOpen (Table MTable mTab ofMO)
open ZK60.B6b.TowerExec (Role)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Cursor)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_post discX_proveLoopOC allRet_run)
open ZK60.Lib.SegmentRun.JHonest.FreshBlkSlotJ (discX_blockSlotsOC)
open ZK60.Lib.SegmentRun.JHonest.FreshOpenJ (DiscU disc_forkU disc_ebind_forkU discU_ok disc_err)
open ZK60.Lib.SegmentRun.JHonest.FreshIncJ (discX_maskFieldOC discU_maskProveOC)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.FreshKeyJ (KO)
open ZK60.Lib.SegmentRun.JHonest.FreshKeyPJ (ko_commitSourceOC)
open ZK60.Lib.SegmentRun.JHonest.FreshTowerJ (discU_towerOpenOC discX_towerStepOC openingInput_lenJ)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshIncSJ (disc_stateAtS_in)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample NativeBlockSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (readSlots)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (RoleK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (idxSq)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (commitAOC commitHOC commitRowsWithOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (blockStageOC nwCommitAOC nwCommitHOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (proveLoopOC_len)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (stateAtS)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Small pieces -/

section Pieces

variable {L : ℕ} {α β ε : Type} {k : Option Dig} {G : QB L → Dig}

/-- A pure accepted step keeps the discipline. -/
theorem disc_ebind_ret0 {n e : ℕ} {cB : β → ℕ} (x : Except ε α) {f : α → OC (QB L) Dig (Except ε β)}
    (hf : ∀ a, x = .ok a → Disc k G n e (eC cB) (f a)) : Disc k G n e (eC cB) (ebind (OC.ret x) f) := by
  cases x with
  | error y => exact disc_err _ rfl
  | ok a => exact hf a rfl

/-- Sequential composition with the continuation at every value. -/
theorem disc_bindV {n e1 e2 : ℕ} {c : α → ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : Disc k G n e1 (fun a => some (c a)) A) (hf : ∀ a, Disc k G (c a) e2 cB (f a)) :
    Disc k G n (e1 + e2) cB (A.bind f) :=
  disc_bindT hA (hf _)

/-- A free prefix with the continuation at every value. -/
theorem disc_bind_freeV {n e : ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : ∀ m, LogBelow k m G A) (hf : ∀ a, Disc k G n e cB (f a)) : Disc k G n e cB (A.bind f) :=
  disc_bind_free hA (hf _)

theorem liftLocalB_ok (w : String) (x : Except Unit α) (a : α) (h : liftLocal w x = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b =>
    injection h with h'
    rw [h']

theorem eC_liftLocalB {c : α → ℕ} (w : String) (x : Except Unit α) (m : ℕ) (h : eC c (liftLocal w x) = some m) :
    eC c x = some m := by
  cases x with
  | error e => cases h
  | ok a => exact h

variable (tags : Role → MTag) (hR : ∀ k', RoleK tags k' → k' ≠ k)
include hR

theorem logBelow_commitHOC (Gf : ZK60.B6b.TowerExec.FirstGeo) (data pads : List Fp) (u : List Fp2) (salts : ℕ → Dig)
    (m : ℕ) : LogBelow k m G (commitHOC (lrV2OC (L := L)) tags Gf data pads u salts) := by
  unfold commitHOC
  exact logBelow_bind (FreshStartJ.logBelow_commitRowsWithOC G tags _ (hR _ ⟨Gf.h.role, Or.inr (Or.inl rfl)⟩)
    (hR _ ⟨Gf.h.role, Or.inr (Or.inr rfl)⟩) _ _ _) (logBelow_ret _)

theorem logBelow_nwCommitAOC (C : NativeConfig) (hC : C.towerTags = tags) (ms : NativeBlockSample) (m : ℕ) :
    LogBelow k m G (nwCommitAOC (lrV2OC (L := L)) C ms) := by
  unfold nwCommitAOC
  split
  · exact logBelow_ret _
  · unfold commitAOC
    rw [hC]
    exact (ko_commitSourceOC tags hR _ _ _).1 m

theorem logBelow_nwCommitHOC (C : NativeConfig) (hC : C.towerTags = tags) (ms : NativeBlockSample)
    (bga : Fp2 × Fp2 × Fp2) (m : ℕ) : LogBelow k m G (nwCommitHOC (lrV2OC (L := L)) C ms bga) := by
  unfold nwCommitHOC
  split
  · exact logBelow_ret _
  · rw [hC]
    exact logBelow_commitHOC tags hR _ _ _ _ _ m

end Pieces

/-! ## 2. The block stage -/

section Stage

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
include h47

/-- **The block stage model is disciplined** from its start transcript to its ending transcript, at every sample, when
the stage tag's leaf and node keys, the tower tags' keys and `some K_open` differ from `k`. -/
theorem disc_blockStageOC (C : NativeConfig) (hl : C.stageTag.leaf ≠ k) (hn : C.stageTag.node ≠ k)
    (hR : ∀ k', RoleK C.towerTags k' → k' ≠ k) (hk : some C.blockKey ≠ k)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (j : Fin blocks)
    (before : WireRun.RunState Committed) :
    Disc k G before.transcript.counter.toNat 0
      (eC fun r : ZK60.J.Blk.JFrame × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (blockStageOC (lrV2OC (L := L)) U hbij C bad s j before) := by
  have hlo : ∀ s b m, LogBelow k m G ((lrV2OC (L := L)).oc C.stageTag s b) := fun s b m =>
    logBelow_liftHashOC_key G k m _ hl
  unfold blockStageOC
  dsimp only
  refine disc_ebind_ret0 _ fun _ _ => ?_
  refine disc_bind_freeV (fun m => logBelow_nwCommitAOC C.towerTags hR C rfl _ m) fun _ => ?_
  refine disc_bind_freeV (fun m => logBelow_tableTreeOC G C.stageTag hl hn _ _) fun _ => ?_
  refine disc_mono_e (Nat.zero_le _) (disc_bindV (e2 := 0) (discX_jOpsOC G k h47 _ _).disc fun _ => ?_)
  refine disc_mono_e (Nat.zero_le _) (disc_bindV (e2 := 0) (discX_jcSqOC G k h47 _).disc fun _ => ?_)
  refine disc_mono_e (Nat.zero_le _) (disc_bindV (e2 := 0) (discX_jcSqOC G k h47 _).disc fun _ => ?_)
  refine disc_mono_e (Nat.zero_le _) (disc_bindV (e2 := 0) (discX_jcSqOC G k h47 _).disc fun _ => ?_)
  split
  · exact disc_err _ rfl
  refine disc_bind_freeV (fun m => logBelow_nwCommitHOC C.towerTags hR C rfl _ _ m) fun _ => ?_
  refine disc_mono_e (Nat.zero_le _) (disc_bindV (e2 := 0) (discX_jOpsOC G k h47 _ _).disc fun _ => ?_)
  refine disc_mono_e (Nat.zero_le _) (disc_ebind_fork (cA := fun r : List SlotProof × SlotCursor => r.2.tr.counter.toNat)
    (discX_post (cA := eC fun r : List SlotProof × SlotCursor => r.2.tr.counter.toNat) _
      (discX_proveLoopOC G k h47 _ _ _ _ _ _ _ _ _ (C.middle j).geom.slots.length 0 _)
        fun m hm => eC_liftLocalB _ _ m hm)
    (fun sr hsr => ?_) (le_refl _))
  have hlen : sr.1.length = (C.middle j).geom.slots.length := by
    rw [OC.run_bind] at hsr
    exact allRet_run G (proveLoopOC_len _ _ _ _ _ _ _ _ _ (C.middle j).geom.slots.length 0 _) sr
      (liftLocalB_ok _ _ _ hsr)
  refine disc_mono_e (by rw [hlen]; omega) (disc_ebind (e2 := 0)
    (discX_blockSlotsOC G k h47 _ _ _ sr.1 _).disc fun native _ => ?_)
  refine disc_ebind (e1 := 0) (e2 := 0) (cA := fun r : SlotCursor => r.tr.counter.toNat)
    (disc_ret _ fun m hm => ?_) fun state _ => ?_
  · revert hm
    unfold readSlots
    split
    · intro hm; exact (Option.some.inj hm).symm
    · intro hm; cases hm
  split
  · exact disc_err _ rfl
  refine disc_mono_e (Nat.zero_le _) (disc_forkU (e := 1 + (2 * 23 + 2 + idxSq mQ mQ) + 0)
    (discU_maskProveOC G k h47 U hbij _ _ _ _ 23 _ state.tr) ?_ (by omega))
  refine disc_ebind_ret0 _ fun maskProof _ => ?_
  refine disc_ebind_ret0 _ fun _ _ => ?_
  refine disc_ebind (e2 := 0) (discX_maskFieldOC (lrV2OC (L := L)) G k h47 C.stageTag hlo hn 23 _ _ _ state.tr).disc
    fun afterMask _ => ?_
  refine disc_ebind_ret0 _ fun sv hsv => ?_
  have hd := openingInput_lenJ _ _ _ sv hsv
  refine disc_mono_e (Nat.zero_le _) (disc_ebind_forkU
    (discU_ok (discU_towerOpenOC G h47 C hR hk _ _ _ _ _ _ _ _ afterMask) fun _ => trivial) (fun tb _ => ?_)
    (le_of_eq (hd.trans (Nat.add_zero _).symm)))
  refine disc_ebind (e2 := 0) (cA := fun t : Tr => t.counter.toNat) (discX_post (cA := oC fun t : Tr => t.counter.toNat)
    _ (discX_towerStepOC G h47 C hR hk _ _ _ _ _ afterMask) fun m hm => ?_).disc fun ending _ => ?_
  · split at hm
    · next t heq => rw [heq]; exact hm
    · cases hm
  · exact disc_ret _ fun m hm => by
      revert hm
      split
      · intro hm; cases hm
      · intro hm; exact (Option.some.inj hm).symm

end Stage

/-! ## 3. At S -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **The block stage at S's configuration and S's honest sample is disciplined** from every state. -/
theorem disc_blockStageS (G : QB Lq → Dig) (k : Option Dig) (h47 : 47 ≤ Lq) (x : Dig) (d : ShieldSample.Draws)
    (hl : (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.leaf ≠ k)
    (hn : (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.node ≠ k)
    (hw : ∀ k', RoleK (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).towerTags k' → k' ≠ k)
    (hk : some (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).blockKey ≠ k)
    (j : Fin blocks) (st : WireRun.RunState Committed) :
    Disc k G (tcS st) 0 (eC fun r : ZK60.J.Blk.JFrame × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (blockStageOC (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (shieldBad (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv d) j st) :=
  disc_blockStageOC G k h47 shdP_U shdP_hbij _ hl hn hw hk _ _ j st

/-- **The tag-free state of the v2 run at S's objects is disciplined from counter `0`**, at every oracle, coins and
cursor, with BOTH stage premises discharged: what remains are the configuration pins (the domain pin, the plane, stage
and tower tags' keys and `some K_open` separated from `k`). -/
theorem disc_stateAtS_full (G : QB Lq → Dig) (k : Option Dig) (hd : (startMsg cfg.domain).length ≠ 47)
    (hpl : (shdP_cin Hdr cfg.P₀.stageTag).tag.leaf ≠ k) (hpn : (shdP_cin Hdr cfg.P₀.stageTag).tag.node ≠ k)
    (htl : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.leaf ≠ k)
    (htn : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.node ≠ k)
    (hw : ∀ (x : Dig) k', RoleK (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).towerTags k' → k' ≠ k)
    (hk : ∀ x : Dig, some (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).blockKey ≠ k)
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    Disc k G 0 0 (oC (tcS (σ := Owner Committed)))
      (stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c) := by
  have h47 : 47 ≤ Lq := le_trans (by norm_num) hL20
  exact disc_stateAtS_in Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G k hd hpl hpn htl htn
    (fun x r => hw x _ ⟨r, Or.inr (Or.inl rfl)⟩) (fun x r => hw x _ ⟨r, Or.inr (Or.inr rfl)⟩) cs
    (fun x j st => disc_blockStageS Lq R hR hWeights hIn hOut cfg tok v hv G k h47 x _ (htl x) (htn x) (hw x) (hk x)
      j st) c

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the block mask's slot count; premise: `23`; conclusion: the mask's squeezes
`1 + (2·23 + 2) + idxSq mQ mQ` are at least `49`; failure control: at the IN-C mask's `4` slots they are fewer than at
`23` (the slot count is load-bearing). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises S := S = 23
  honestAccepts S := 49 ≤ 1 + (2 * S + 2 + idxSq mQ mQ) ∧
    1 + (2 * 4 + 2 + idxSq mQ mQ) < 1 + (2 * S + 2 + idxSq mQ mQ)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(23 : ℕ), rfl, by omega, by omega⟩

end ZK60.Lib.SegmentRun.JHonest.FreshBlkJ
