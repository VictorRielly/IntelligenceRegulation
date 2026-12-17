/-
Route (b1), D110, piece [D], `D2`, block segments `k + 1`: **`T` and `hterm`** at the tower side
`ZkSDTowAt.towSideAt`, on `jAccepts`, at any endpoint family (the block segments read no endpoint view).

* `blkCsV tc`: the block claim reader on the view's compact terminals `tc` (`ZkSDBClm.blkCsA` on `A`, `blkCsH` on
  `H`, `0` on the endpoint commitments, which the block reader reads as `0` too);
* **`jBlk_io_tabs`** (at J's own block parameters, one-sided `jMid_withV` bridge, generic over the instance): the
  selected slots `21`, `22` have shape `(19, 1, 2)` and a definition ending in its one lane table (one slice, log
  `19`, extension round `0`, canonical claim point of `19` words at canonical challenges); every other private table
  is an `A` table;
* **`blkTv vd u tc jtIn jtOut k t`**: `slotPolyFromViewJ` at J's own block parameters, the answer-read definition and
  challenges, on the view reader `csSel (Blk.selected k t) jt (blkCsV tc)` (`jt` the joint terminal of the slot's
  lane: `jtIn` at slot `21`, `jtOut` otherwise);
* **`blk_hterm`**: on `jAccepts .. (vJ B W v)`, at every verdict, admissible input `d`, Level-1 coin `ω`, block `k`
  and slot `t`, block segment `k + 1`'s slot polynomial `blkFL1` at `ρ t = vecK .. (segRhos ..)` is `blkTv` at the
  view's block `k` compact terminals and its joint terminals at sites `2k + 1`, `2(k + 1)`. The `A` / `H` reads are
  `ZkSDBClm.blkClaimReadsA` / `blkClaimReadsH`; the selected lanes are `ZkSDSelT.selTermAt_blkIn` / `_blkOut`; no
  law is taken as a premise.

Premise: `jAccepts .. (vJ B W v)` (the branch condition `D2` selects on).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `blkCsV` reads `0` on the input commitment of a concrete terminal
vector; failure control (`nonVacuity_discriminates`): on `A` it reads the terminal at the claim's ordinal site.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2TIn
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBClm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TBk

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate terminalFor)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ)
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (priv_tabCanon claimPoint_canon)
open ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ (blk_sel21 blk_sel22)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain
  JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail astKs)
open ZK60.Lib.SegmentRun.JPrivacy.TowerView (blkTowerSites)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segRhos segRhos_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg dInst_stmt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkF (jMid_withV jMid_endpointLogN)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg segOf_ns blkB0 blkHistU blkDfU blkPolyL1 blkN_eq pairAt blkW
  blkPlaneL1 drL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1 selected_none blk_premises_of_jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkS (pairAt_canon blkPlane_in blkPlane_out)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDf_spec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Trm (slotPolyFromViewJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TGn (csSel hterm_unsel hterm_sel)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (segRhos_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBClm (blkCsA blkCsH blkClaimReadsA blkClaimReadsH)

/-! ## 1. The block claim reader on the view -/

/-- **The block claim reader on the view's compact terminals**: `blkCsA` on `A`, `blkCsH` on `H`, `0` on the
endpoint commitments. -/
noncomputable def blkCsV (tc : Fin blkTowerSites → shdP_K) : Cm → List Block.ZPart → shdP_K
  | .a, ps => blkCsA tc ps
  | .h, ps => blkCsH tc ps
  | .inp, _ => 0
  | .out, _ => 0

/-! ## 2. The selected block slots' tables at J's own block parameters -/

/-- **Slots `21`, `22` at J's own block parameters**: shape `(19, 1, 2)`; the definition ends in its one lane table
(one slice, log `19`, extension round `0`, canonical claim point of `19` words at canonical challenges); every other
private table is an `A` table. -/
theorem jBlk_io_tabs (P : ShieldInstance) {R : ClassifyRunPublicP shieldS0} (hS : P.statement = R)
    (hR : ShieldU1Run R) (k : Fin blocks) (s : ℕ) (hs : s = 21 ∨ s = 22) (hist : Hist) (dr : List Fp2)
    (df : SlotDef)
    (hdf : (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN).define s hist dr =
      .ok df) :
    slotShape (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN) s =
        (19, 1, 2) ∧
      ∃ (l : List Tab) (p : Priv), df.tabs = l ++ [.priv p] ∧ p.cm = BlkIoJ.ioCm s ∧ p.slices = [(0, Fp2.one)] ∧
        p.log = 19 ∧ p.extRound = 0 ∧ (∀ rho : List Fp2, (claimPoint p rho).length = 19) ∧
        (∀ rho : List Fp2, (∀ a ∈ rho, a.Canon) → ∀ a ∈ claimPoint p rho, a.Canon) ∧
        (∀ q, Tab.priv q ∈ l → q.cm = .a) := by
  rw [jMid_endpointLogN P k, jMid_withV P hS hR k] at hdf ⊢
  refine ⟨?_, ?_⟩
  · rcases hs with rfl | rfl
    · show Exec.Block.W16R2.shieldSlots.getD 21 (0, 0, 0) = _
      decide
    · show Exec.Block.W16R2.shieldSlots.getD 22 (0, 0, 0) = _
      decide
  · obtain ⟨l, p, ht, hpc, hsl, hlog, hext, hco, hla, -, -⟩ :=
      BlkIoJ.io_tabs P.stageTag P.ioIn P.ioOut P.checkOpening s hs hist dr df hdf
    have hpm : Tab.priv p ∈ df.tabs := by rw [ht]; exact List.mem_append_right _ List.mem_cons_self
    refine ⟨l, p, ht, hpc, hsl, hlog, hext, fun rho => ?_, fun rho hr => claimPoint_canon p rho hr
      (priv_tabCanon hdf p hpm), hla⟩
    unfold claimPoint
    rw [List.length_map, hco]

/-! ## 3. Block segment `k + 1`'s `T` -/

section T

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **Block segment `k + 1`'s slot terminal from the view**: `slotPolyFromViewJ` at J's own block parameters, the
answer-read definition and challenges, on the view reader that returns the lane's joint terminal on the selected lane
and `blkCsV tc` elsewhere. -/
noncomputable def blkTv (vd : ℕ) (u : ℕ → Dig) (tc : Fin blkTowerSites → shdP_K) (jtIn jtOut : shdP_K)
    (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) : shdP_K :=
  slotPolyFromViewJ (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN)
    (csSel (Blk.selected k.val t.val) (if t.val = 21 then jtIn else jtOut) (blkCsV tc)) none none t.val
    (blkDfU cfg vd u k t.val) (segRhos u (blkSeg k) t)

end T

/-! ## 4. `hterm` at the final instance -/

section Law

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (ep : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec astKs)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
  (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)

include hacc in
/-- **`hterm` of block segment `k + 1`** at every input, Level-1 coin and slot. -/
theorem blk_hterm (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    blkFL1 hR hWeights hIn cfg dBase l2₀ verdict (extend (vJ B W v)) d ω k t
        (vecK shdP_U ((shdP_L2Spec (blkSeg k)).n t + 1) (segRhos (extend (vJ B W v)) (blkSeg k) t)) =
      blkTv cfg verdict (extend (vJ B W v))
        (((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.2 k).2.1)
        ((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1
          ⟨2 * k.val + 1, by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩)
        ((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1
          ⟨2 * (k.val + 1), by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩)
        k t := by
  have ht23 : t.val < 23 := lt_of_lt_of_eq t.isLt (segOf_ns k)
  have hlen : (segRhos (extend (vJ B W v)) (blkSeg k) t).length =
      slotN (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t.val :=
    (segRhos_length _ _ t).trans (blkN_eq (dInstStatic cfg verdict) k _ t).symm
  have hcan := segRhos_canon (extend (vJ B W v)) (blkSeg k) t
  have hrd : ∀ q, Tab.priv q ∈ (blkDfU cfg verdict (extend (vJ B W v)) k t.val).tabs →
      blkRdJ (blkW hR hWeights hIn verdict d k) ((drL1 dBase l2₀ ω).block k) ((drL1 dBase l2₀ ω).compact k)
          (blkHistU cfg verdict (extend (vJ B W v)) k t.val) q.cm
        (buildClaim (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) q
          (claimPoint q ((segRhos (extend (vJ B W v)) (blkSeg k) t).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1) q.extRound) Fp2.zero) =
      blkCsV (((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.2 k).2.1) q.cm
        (buildClaim (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) q
          (claimPoint q ((segRhos (extend (vJ B W v)) (blkSeg k) t).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1) q.extRound) Fp2.zero).parts := by
    intro q hq
    cases hcm : q.cm with
    | a => exact blkClaimReadsA B hdom hsh hx0 ep W v verdict d ω hacc l2₀ k t.val ht23 q hq hcm
    | h => exact blkClaimReadsH B hdom hsh hx0 ep W v verdict d ω hacc l2₀ k t.val ht23 q hq hcm
    | inp => exact Fp2.toK_zero shdP_U
    | out => exact Fp2.toK_zero shdP_U
  show blkPolyL1 hR hWeights hIn cfg dBase l2₀ verdict d ω (extend (vJ B W v)) k t.val
      (vecK shdP_U (slotN (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t.val)
        (segRhos (extend (vJ B W v)) (blkSeg k) t)) = _
  unfold blkPolyL1 blkTv
  by_cases h21 : t.val = 21
  · have ht : t = ⟨21, by rw [segOf_ns]; decide⟩ := Fin.ext h21
    subst ht
    simp only [Fin.val_mk]
    rw [blk_sel21 k]
    obtain ⟨-, hdef⟩ := blk_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB
      (vJ B W v) hacc verdict d k
    have hd := loopDf_spec (hdef 21 (by decide))
    rw [Nat.zero_add] at hd
    obtain ⟨hshape, l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hla⟩ :=
      jBlk_io_tabs (dInstStatic cfg verdict) (dInst_stmt cfg verdict) hR k 21 (Or.inl rfl) _ _ _ hd
    have hext : p.extRound < ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨21, by rw [segOf_ns]; decide⟩).drop
        (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) 21).1).length := by
      rw [hext0, List.length_drop, hlen, hshape]
      unfold slotN
      rw [hshape]
      decide
    have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .input := by
      intro q hq h
      rw [hla q hq] at h
      cases h
    refine hterm_sel _ _ _ _ .input _ _ 21 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
      ((hplen _).trans hlog.symm)
      (by rw [hlog]; exact (blkPlane_in hR hWeights hIn verdict d ω k).2)
      (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (pairAt_canon ω _ _)
      (fun q hq _ => hrd q hq) ?_
    intro idx Tm hs hT
    exact (if_pos trivial).trans (ZkSDSelT.selTermAt_blkIn B hdom hsh hx0 ep W v verdict d ω hacc k idx p hs Tm hT)
  · by_cases h22 : t.val = 22
    · have ht : t = ⟨22, by rw [segOf_ns]; decide⟩ := Fin.ext h22
      subst ht
      simp only [Fin.val_mk]
      rw [blk_sel22 k]
      obtain ⟨-, hdef⟩ := blk_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB
        (vJ B W v) hacc verdict d k
      have hd := loopDf_spec (hdef 22 (by decide))
      rw [Nat.zero_add] at hd
      obtain ⟨hshape, l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hla⟩ :=
        jBlk_io_tabs (dInstStatic cfg verdict) (dInst_stmt cfg verdict) hR k 22 (Or.inr rfl) _ _ _ hd
      have hext : p.extRound < ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨22, by rw [segOf_ns]; decide⟩).drop
          (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
            22).1).length := by
        rw [hext0, List.length_drop, hlen, hshape]
        unfold slotN
        rw [hshape]
        decide
      have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .output := by
        intro q hq h
        rw [hla q hq] at h
        cases h
      refine hterm_sel _ _ _ _ .output _ _ 22 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
        ((hplen _).trans hlog.symm)
        (by rw [hlog]; exact (blkPlane_out hR hWeights hIn verdict d ω k).2)
        (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (pairAt_canon ω _ _)
        (fun q hq _ => hrd q hq) ?_
      intro idx Tm hs hT
      exact (if_neg (by decide)).trans
        (ZkSDSelT.selTermAt_blkOut B hdom hsh hx0 ep W v verdict d ω hacc k idx p hs Tm hT)
    · rw [selected_none k.val t.val h21 h22]
      exact hterm_unsel _ _ _ _ _ _ _ _ _ hlen hcan hrd

end Law

/-! ## Non-vacuity -/

/-- Premise: the terminal vector is constant `1`. Honest: `blkCsV` reads `0` on the input commitment. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin blkTowerSites → shdP_K
  premises tc := tc = fun _ => 1
  honestAccepts tc := blkCsV tc .inp [] = 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 1, rfl, rfl⟩

/-- **Failure control**: on `A`, at parts naming ordinal `1`, `blkCsV` of the constant-`1` vector reads `1`, not the
endpoint value `0`. -/
theorem nonVacuity_discriminates : blkCsV (fun _ => (1 : shdP_K)) .a (ZkSDBClm.nvPartsA 2) ≠ 0 := by
  show blkCsA (fun _ => (1 : shdP_K)) (ZkSDBClm.nvPartsA 2) ≠ 0
  unfold blkCsA
  rw [dif_pos (by rw [ZkSDBClm.nv_ord]; decide)]
  exact one_ne_zero

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TBk
