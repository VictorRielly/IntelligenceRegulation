/-
Initial original deployed tower data/pad facts from the existing salted sampler.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerPack

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords packSource packedWords shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk sourceRowsOkWith)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dSampleStatic_eq_dSampleS verdictOf hvOf)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp jBlockSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords idealSwitchCoins headLaterCoins jJointW2Shp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU towerCoins_sample_joint towerCoins_sample_block)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (foldRoundsFixedProg)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (switchPack OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open private fill_joint fill_block from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open private all_canon_iff from ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal

/-- Original sourceRowsOk supplies exactly the native array facts used by fixed-answer packing. -/
theorem towerArray_row_facts (s : Shp) (rows : SourceRows) (uw : ℕ)
    (h : sourceRowsOkWith s uw rows = true) :
    (rows.data.length = s.rows * s.width ∧ ∀ x ∈ rows.data, x.Canon) ∧
    (rows.pads.length = s.rows * s.pads ∧ ∀ x ∈ rows.pads, x.Canon) := by
  simp only [sourceRowsOkWith,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc : (rows.data ++ rows.pads ++ rows.u).all canon = true := by tauto
  have hcs := (all_canon_iff _).1 hc
  refine ⟨⟨by tauto,?_⟩,⟨by tauto,?_⟩⟩
  · intro x hx
    exact hcs x (by simp only [List.mem_append]; tauto)
  · intro x hx
    exact hcs x (by simp only [List.mem_append]; tauto)

/-- Native base-word embedding preserves the original canonical limbs. -/
theorem towerArray_base_canon (w : List Fp) (hc : ∀ x ∈ w, x.v < P64) :
    ∀ x ∈ w.map Fp2.fromBase, x.Canon :=
  (all_canon_iff _).1 (CommitTotal.all_fromBase_canon w hc)

/-- Original packSource success supplies the full packed word vector's size and canonical words. -/
theorem towerArray_packed_facts (g : SourceLayout) (w : SourceWords)
    (h : packSource g w = some (packedWords w)) :
    (packedWords w).length = g.rows * g.width ∧ ∀ x ∈ packedWords w, x.v < P64 := by
  unfold packSource at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨_,_,_,hok,_⟩ := h
  refine ⟨hok.1,?_⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp hok.2 x hx)

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The EXISTING unconditional S sampler facts apply to the SAME original static sample. -/
theorem towerArray_joint_coins (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    JointCoinsOk (dSampleStatic R hR hW hIn hOut cfg dBase x cs) := by
  rw [dSampleStatic_eq_dSampleS (2 ^ 20) le_rfl R hR hW hIn hOut cfg dBase x (fun _ => zeroDig) cs]
  exact SampleSJ.dSampleS_jointCoins (2 ^ 20) le_rfl R hR hW hIn hOut cfg dBase
    x.1 (verdictOf x) (hvOf x) (fun _ => zeroDig) cs

/-- The ORIGINAL deployed joint source record is valid before any fixed-answer fold. -/
theorem towerArray_joint_valid (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    sourceRowsOk jJointSrcShp
      ⟨((dSampleStatic R hR hW hIn hOut cfg dBase x cs).prepared.filled
          (dSampleStatic R hR hW hIn hOut cfg dBase x cs).unusedJoint).map Fp2.fromBase,
        (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourcePads.map Fp2.fromBase,
        (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourceU⟩ = true :=
  CommitTotal.jointSourceRowsOk _ (towerArray_joint_coins hR hW hIn hOut cfg dBase x cs)

/-- BOTH original joint data/pad array premises are discharged from the sampler, with no caller invariant. -/
theorem towerArray_joint (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    (((sample.prepared.filled sample.unusedJoint).map Fp2.fromBase).length = jJointSrcShp.rows * jJointSrcShp.width ∧
      ∀ w ∈ (sample.prepared.filled sample.unusedJoint).map Fp2.fromBase, w.Canon) ∧
    ((sample.joint.sourcePads.map Fp2.fromBase).length = jJointSrcShp.rows * jJointSrcShp.pads ∧
      ∀ w ∈ sample.joint.sourcePads.map Fp2.fromBase, w.Canon) := by
  intro sample
  have hs := towerArray_joint_valid hR hW hIn hOut cfg dBase x cs
  unfold sourceRowsOk at hs
  have hf := towerArray_row_facts jJointSrcShp _ jJointSrcShp.maskWords hs
  with_reducible exact hf

/-- BOTH ORIGINAL compact source packs succeed at every block and every H draw. -/
theorem towerArray_block_packs (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) :
    let sample := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k
    packSource shieldA sample.a = some (packedWords sample.a) ∧
      packSource shieldH (sample.h bga) = some (packedWords (sample.h bga)) := by
  intro sample
  unfold sample dSampleStatic
  dsimp only
  rw [ZkSDBRaw.fromAdm_middle]
  apply IdealL1DrawsBridge.jPack_canonical_block
  · intro i
    rw [ZkSDWords.instS_aPairs]
    exact TerminalBridge.pairToFp2_canon _
  · intro i
    rw [ZkSDWords.instS_hPairs]
    exact TerminalBridge.pairToFp2_canon _
  · intro i
    rw [ZkSDWords.instS_aUnused]
    exact Fp.ofGF_canon _
  · intro i
    rw [ZkSDWords.instS_hUnused]
    exact Fp.ofGF_canon _

/-- Native packed A/H words in their ORIGINAL concatenation order have the exact logical-union size and limbs. -/
theorem towerArray_block_data (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) :
    let sample := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k
    let data := (packedWords sample.a ++ packedWords (sample.h bga)).map Fp2.fromBase
    data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ w ∈ data, w.Canon := by
  intro sample data
  obtain ⟨hA,hH⟩ := towerArray_block_packs hR hW hIn hOut cfg dBase x cs k bga
  obtain ⟨hlA,hcA⟩ := towerArray_packed_facts shieldA sample.a hA
  obtain ⟨hlH,hcH⟩ := towerArray_packed_facts shieldH (sample.h bga) hH
  refine ⟨?_,towerArray_base_canon _ ?_⟩
  · change ((packedWords sample.a ++ packedWords (sample.h bga)).map Fp2.fromBase).length = _
    rw [List.length_map,List.length_append,hlA,hlH]
    decide +kernel
  · intro w hw
    rcases List.mem_append.mp hw with ha | hh
    · exact hcA w ha
    · exact hcH w hh

/-- Original A/H source pad concatenation has the exact union size and canonical limbs. -/
theorem towerArray_block_pads (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    let sample := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k
    let pads := (sample.aPads ++ sample.hPads).map Fp2.fromBase
    pads.length = jBlockSrcShp.rows * jBlockSrcShp.pads ∧ ∀ w ∈ pads, w.Canon := by
  intro sample pads
  have he := SolB1DTowerSource.towerSource_block_pads_native
    (R:=R) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) x cs k
  change sample.aPads ++ sample.hPads = _ at he
  change ((sample.aPads ++ sample.hPads).map Fp2.fromBase).length = _ ∧ _
  refine ⟨?_,towerArray_base_canon _ ?_⟩
  · rw [he,List.length_map,SampleSJ.idealBaseWords_length]
    decide +kernel
  · intro w hw
    rw [he] at hw
    exact SampleSJ.idealBaseWords_canon _ w hw

/-- ALL26 logical union data/pad premises are derived together at ONE original sample and coin tuple. -/
theorem towerArray_block (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) :
    let sample := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k
    (((packedWords sample.a ++ packedWords (sample.h bga)).map Fp2.fromBase).length = jBlockSrcShp.rows * jBlockSrcShp.width ∧
      ∀ w ∈ (packedWords sample.a ++ packedWords (sample.h bga)).map Fp2.fromBase, w.Canon) ∧
    (((sample.aPads ++ sample.hPads).map Fp2.fromBase).length = jBlockSrcShp.rows * jBlockSrcShp.pads ∧
      ∀ w ∈ (sample.aPads ++ sample.hPads).map Fp2.fromBase, w.Canon) :=
  ⟨towerArray_block_data hR hW hIn hOut cfg dBase x cs k bga,towerArray_block_pads hR hW hIn hOut cfg dBase x cs k⟩

/-- Only the original fixed-answer fold result, with the original native padding and U prefix. -/
@[irreducible] noncomputable def towerArrayFold {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (s : Shp) (coeff : List Fp2) (rows : SourceRows) (eps sum : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) : RoundState :=
  ((foldRoundsFixedProg L hL tk s.rowVars (rows.u.take s.maskWords) eps s.rowVars
    ⟨[],sum,tr,padded s coeff,padded s rows.data,
      rows.pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩).res H v base).2

/-- Only the original switchPack and its original default source, after that SAME fixed-answer fold. -/
@[irreducible] noncomputable def towerArrayNext {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (coeff : List Fp2) (rows : SourceRows) (coins : ProverCommit.SwitchCoins)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) : SourceRows :=
  (switchPack old next (towerArrayFold hL tk old coeff rows eps sum tr H v base) rows.u coins).getD ⟨[],[],[]⟩

/-- Original next-source validity and exact fresh U, with no default-branch or coefficient premise. -/
theorem towerArray_masked {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked)
    (coeff data pads : List Fp2)
    (hd : data.length = old.rows * old.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = old.rows * old.pads ∧ ∀ x ∈ pads, x.Canon)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (fill : Fin fl → shdP_K) (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let rows := towerArrayNext hL tk old next coeff ⟨data,pads,idealExtWords U ++ idealExtWords UP⟩
      (idealSwitchCoins fill fresh salts) eps sum tr H v base
    sourceRowsOk next rows = true ∧ rows.u = towerCoinsU fresh := by
  intro rows
  have hm := (towerPack_masked_geometry old next fl hs).2.2.2.2
  have hu : (idealExtWords U ++ idealExtWords UP).take old.maskWords = idealExtWords U := by
    rw [hm]
    exact SolB1DTowerCoins.towerCoins_u_prefix U UP
  have hk := towerPack_masked_res hL tk old next fl hs coeff data pads hd hp U UP fill fresh salts eps sum tr H v base
  unfold rows towerArrayNext towerArrayFold
  dsimp only
  rw [hu,hk]
  dsimp only [Option.getD_some]
  exact ⟨(towerPack_result_fields old next _ _ _ _ hk).2.2.2,rfl⟩


/-- Native joint rows, without an oracle, tree, frame, or caller-provided array invariant. -/
noncomputable def towerArrayJoint (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) : SourceRows :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase,s.joint.sourcePads.map Fp2.fromBase,s.joint.sourceU⟩

/-- Native block union rows at the ORIGINAL H draw, in A-then-H order. -/
noncomputable def towerArrayBlock (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) : SourceRows :=
  let s := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k
  ⟨(packedWords s.a ++ packedWords (s.h bga)).map Fp2.fromBase,
    (s.aPads ++ s.hPads).map Fp2.fromBase,s.firstU⟩

private theorem towerArray_joint_core {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (r : JJointFirstRung) (t : JJointTailChain) (z : t.Coins) (c : LaterCoins shdP_K
      ZK60.J.sourceRung.foldShape.r ZK60.J.sourceRung.foldShape.Q ZK60.J.sourceRung.foldShape.k)
    (fill : Fin r.fl → shdP_K) (orig : ProverTower.TowerCoins)
    (data pads u : List Fp2) (coins : ProverTower.TowerCoins)
    (hc : (u,coins) = (towerCoinsU c,IdealFullTowerDrawsBridge.idealTowerCoins orig fill t z))
    (hd : data.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = jJointSrcShp.rows * jJointSrcShp.pads ∧ ∀ x ∈ pads, x.Canon)
    (coeff : List Fp2) (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let rows := towerArrayNext hL .jointOpen jJointSrcShp jJointW2Shp coeff ⟨data,pads,u⟩ coins.firstSwitch eps sum tr H v base
    sourceRowsOk jJointW2Shp rows = true ∧ rows.u = towerCoinsU (headLaterCoins t z) := by
  intro rows
  have hs : (jJointSrcShp,jJointW2Shp,r.fl) ∈ towerPackMasked := by
    rw [fill_joint r]
    simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inl trivial
  have hu := congrArg Prod.fst hc
  have ht := congrArg Prod.snd hc
  dsimp only at hu ht
  unfold rows
  rw [hu,ht]
  dsimp only [towerCoinsU,IdealFullTowerDrawsBridge.idealTowerCoins]
  have hm := towerArray_masked hL .jointOpen jJointSrcShp jJointW2Shp r.fl hs coeff data pads hd hp
    c.2.1 c.2.2 fill (headLaterCoins t z) orig.firstSwitch.salts eps sum tr H v base
  dsimp only [towerCoinsU] at hm
  exact hm

private theorem towerArray_block_core {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (r : JBlkFirstRung) (t : JBlkTailChain) (z : t.Coins) (c : LaterCoins shdP_K
      firstRungV2.foldShape.r firstRungV2.foldShape.Q firstRungV2.foldShape.k)
    (fill : Fin r.fl → shdP_K) (orig : ProverTower.TowerCoins)
    (data pads u : List Fp2) (coins : ProverTower.TowerCoins)
    (hc : (u,coins) = (towerCoinsU c,IdealFullTowerDrawsBridge.idealTowerCoins orig fill t z))
    (hd : data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = jBlockSrcShp.rows * jBlockSrcShp.pads ∧ ∀ x ∈ pads, x.Canon)
    (coeff : List Fp2) (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let rows := towerArrayNext hL .blkOpen jBlockSrcShp jBlockW2Shp coeff ⟨data,pads,u⟩ coins.firstSwitch eps sum tr H v base
    sourceRowsOk jBlockW2Shp rows = true ∧ rows.u = towerCoinsU (headLaterCoins t z) := by
  intro rows
  have hs : (jBlockSrcShp,jBlockW2Shp,r.fl) ∈ towerPackMasked := by
    rw [fill_block r]
    simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inr (Or.inr (Or.inl trivial))
  have hu := congrArg Prod.fst hc
  have ht := congrArg Prod.snd hc
  dsimp only at hu ht
  unfold rows
  rw [hu,ht]
  dsimp only [towerCoinsU,IdealFullTowerDrawsBridge.idealTowerCoins]
  have hm := towerArray_masked hL .blkOpen jBlockSrcShp jBlockW2Shp r.fl hs coeff data pads hd hp
    c.2.1 c.2.2 fill (headLaterCoins t z) orig.firstSwitch.salts eps sum tr H v base
  dsimp only [towerCoinsU] at hm
  exact hm

/-- The joint FIRST switch's original fixed-answer source is valid for EVERY native sample and answer vector. -/
theorem towerArray_joint_next {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R)
    (cs : JFullSaltedCoins rJ tJ rB tB) (coeff : List Fp2) (eps sum : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let rows := towerArrayNext hL .jointOpen jJointSrcShp jJointW2Shp coeff
      (towerArrayJoint hR hW hIn hOut cfg dBase x cs)
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch.firstSwitch eps sum tr H v base
    sourceRowsOk jJointW2Shp rows = true ∧ rows.u = towerCoinsU (headLaterCoins tJ cs.1.1.2.1.2.2.2) := by
  intro rows
  have hf := towerArray_joint hR hW hIn hOut cfg dBase x cs
  exact towerArray_joint_core hL rJ tJ cs.1.1.2.1.2.2.2 cs.1.1.2.1.2.2.1.1 cs.1.1.2.1.2.2.1.2
    (FullSaltedCoinsCountBridge.jInstallTowerSalts dBase cs.2).joint.switch
    _ _ _ _ (towerCoins_sample_joint (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) x cs)
    hf.1 hf.2 coeff eps sum tr H v base

/-- ALL26 FIRST switches satisfy their original native source check, with ANY original block H draw. -/
theorem towerArray_block_next {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R)
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2)
    (coeff : List Fp2) (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let rows := towerArrayNext hL .blkOpen jBlockSrcShp jBlockW2Shp coeff
      (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga)
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower.firstSwitch eps sum tr H v base
    sourceRowsOk jBlockW2Shp rows = true ∧ rows.u = towerCoinsU (headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2) := by
  intro rows
  have hf := towerArray_block hR hW hIn hOut cfg dBase x cs k bga
  exact towerArray_block_core hL (rB k) (tB k) (cs.1.1.2.2 k).2.2.2 (cs.1.1.2.2 k).2.2.1.1 (cs.1.1.2.2 k).2.2.1.2
    ((FullSaltedCoinsCountBridge.jInstallTowerSalts dBase cs.2).compact k).tower
    _ _ _ _ (towerCoins_sample_block (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) x cs k)
    hf.1 hf.2 coeff eps sum tr H v base

/-- The unchanged joint stage returns EXACTLY the original fold/switch source wrapper. -/
theorem towerArray_joint_projection {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : FullSaltedCoinsCountBridge.JTreeId) (source : Committed) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (coins : ProverTower.TowerCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H v base).2.1 =
    towerArrayNext hL .jointOpen jJointSrcShp jJointW2Shp coeff source.source coins.firstSwitch
      eps (sum.add (eps.mul target)) tr H v base := by
  unfold towerArrayNext towerArrayFold
  exact towerPack_joint_source hL cs tid OutWire.shield3bOutJointGeo source coeff
    (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins H v base

/-- All unchanged block first stages return the SAME native fold/switch source wrapper. -/
theorem towerArray_block_projection {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : FullSaltedCoinsCountBridge.JTreeId) (source : SourceRows) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (coins : ProverTower.TowerCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H v base).2.1 =
    towerArrayNext hL .blkOpen jBlockSrcShp jBlockW2Shp coeff source coins.firstSwitch
      eps (sum.add (eps.mul target)) tr H v base := by
  have hk := towerPack_block_source hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
    target sum eps tr coins H v base
  have hu : ZkSDRead.gB.uWords = jBlockSrcShp.maskWords := by decide +kernel
  rw [hu] at hk
  unfold towerArrayNext towerArrayFold
  exact hk

/-- The actual ORIGINAL joint FoldW2 program's returned source is valid at the SAME deployed sample.
Arbitrary source-oracle metadata cannot affect this source projection. -/
theorem towerArray_joint_stage {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tid : FullSaltedCoinsCountBridge.JTreeId)
    (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs,od⟩
    let rows := ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch).res H v base).2.1
    sourceRowsOk jJointW2Shp rows = true ∧ rows.u = towerCoinsU (headLaterCoins tJ cs.1.1.2.1.2.2.2) := by
  intro source rows
  have he := towerArray_joint_projection hL cs tid source coeff target sum eps tr
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch H v base
  have hf := towerArray_joint_next hR hW hIn hOut cfg dBase hL x cs coeff eps (sum.add (eps.mul target)) tr H v base
  have hout := (congrArg (fun r : SourceRows => sourceRowsOk jJointW2Shp r = true ∧
    r.u = towerCoinsU (headLaterCoins tJ cs.1.1.2.1.2.2.2)) he).mpr hf
  with_reducible exact hout

/-- ALL26 original block FoldW2 programs return valid sources with their exact fresh U, for ANY H draw. -/
theorem towerArray_block_stage {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R)
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2)
    (tid : FullSaltedCoinsCountBridge.JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let source := towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga
    let rows := ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower).res H v base).2.1
    sourceRowsOk jBlockW2Shp rows = true ∧ rows.u = towerCoinsU (headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2) := by
  intro source rows
  have he := towerArray_block_projection hL cs tid source coeff target sum eps tr
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower H v base
  have hf := towerArray_block_next hR hW hIn hOut cfg dBase hL x cs k bga coeff eps (sum.add (eps.mul target)) tr H v base
  have hout := (congrArg (fun r : SourceRows => sourceRowsOk jBlockW2Shp r = true ∧
    r.u = towerCoinsU (headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2)) he).mpr hf
  with_reducible exact hout

/-- Component fixture reuses the actual original joint source-to-W2 pack, not final honest-run acceptance.
Its failure control removes only the pad vector from the SAME packed source. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool × SourceRows
  premises f := f.1 = false ∧ switchPack jJointSrcShp jJointW2Shp towerPackFixtureState towerPackFixtureU
    (towerPackFixtureCoins false) = some f.2
  honestAccepts f :=
    let rows := if f.1 then {f.2 with pads := []} else f.2
    (rows.data.length = jJointW2Shp.rows * jJointW2Shp.width ∧ ∀ x ∈ rows.data, x.Canon) ∧
    (rows.pads.length = jJointW2Shp.rows * jJointW2Shp.pads ∧ ∀ x ∈ rows.pads, x.Canon) ∧
    sourceRowsOk jJointW2Shp rows = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  have hn := SolB1DTowerPack.nonVacuity
  obtain ⟨changed,hchanged,rows,hk,_,hok⟩ := hn
  change changed = false at hchanged
  subst changed
  have hf := towerArray_row_facts jJointW2Shp rows jJointW2Shp.maskWords hok
  exact ⟨(false,rows),⟨rfl,hk⟩,hf.1,hf.2,hok⟩

/-- Removing ONLY the native pad vector fails the SAME original next-source validity predicate. -/
theorem towerArray_missing_pads (rows : SourceRows) :
    sourceRowsOk jJointW2Shp {rows with pads := []} = false := by
  cases he : sourceRowsOk jJointW2Shp {rows with pads := []}
  · rfl
  · have hf := (towerArray_row_facts jJointW2Shp {rows with pads := []} jJointW2Shp.maskWords he).2.1
    change 0 = jJointW2Shp.rows * jJointW2Shp.pads at hf
    have hn : 0 < jJointW2Shp.rows * jJointW2Shp.pads := by decide +kernel
    omega

/-- The altered native fixture cannot satisfy the positive array/validity contract. -/
theorem nonVacuity_discriminates (rows : SourceRows) : ¬ nonVacuitySpec.honestAccepts (true,rows) := by
  rintro ⟨_,_,hok⟩
  change sourceRowsOk jJointW2Shp {rows with pads := []} = true at hok
  rw [towerArray_missing_pads] at hok
  contradiction

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays
