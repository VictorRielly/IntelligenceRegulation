/-
Outgoing later-rung coefficient words at the SIX installed transitions (joint source / W2 / W3,
block source / W2 / W3), each at its ORIGINAL rung parameters `AstParams.rungPub a d W` for
arbitrary typed draws `d` and incoming weights `W`, with every numeric guard derived here; then
the same raw words at AstParams' own retained parameters (`.P` of each rung), equal to the next
rung's retained weight matrix (or the BASE weight row). Coefficient algebra only.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXW1
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerPack

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW2

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.Circuit
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hbij)
open ZK60.HonestClassify (ofK)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
  (idealExtWords jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack (towerPackMasked towerPackBase towerPack_capacity)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (RungDraws JointTowerDraws BlkTowerDraws rungPub astJointRung jointW2 jointW3 astBlkRung blkW2 blkW3
    matrixLayout baseLayout)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW1 (zkdxw_generic)

/-! ## Installed transition memberships -/

theorem zkdxw_mem_jsrc : (jJointSrcShp, jJointW2Shp, 15823) ∈ towerPackMasked := List.mem_cons_self
theorem zkdxw_mem_jw2 : (jJointW2Shp, jJointW3Shp, 771) ∈ towerPackMasked :=
  List.mem_cons_of_mem _ List.mem_cons_self
theorem zkdxw_mem_bsrc : (jBlockSrcShp, jBlockW2Shp, 32203) ∈ towerPackMasked :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
theorem zkdxw_mem_bw2 : (jBlockW2Shp, jBlockW3Shp, 735) ∈ towerPackMasked :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
theorem zkdxw_mem_jw3 : (jJointW3Shp, jJointW4Shp, 773) ∈ towerPackBase := List.mem_cons_self
theorem zkdxw_mem_bw3 : (jBlockW3Shp, jBlockW4Shp, 771) ∈ towerPackBase :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-! ## The six transitions at arbitrary typed draws -/

/-- Joint source -> W2: the ORIGINAL generator / outgoing words at `rungPub ZK60.J.sourceRung d W`. -/
theorem zkdxw_joint_src (d : RungDraws ZK60.J.sourceRung)
    (W : Fin ZK60.J.sourceRung.rows → Fin ZK60.J.sourceRung.width → shdP_K) :
    let P := rungPub ZK60.J.sourceRung d W
    let pairs := List.ofFn (fun t : Fin ZK60.J.sourceRung.checks =>
      ((d.s t).val, ofK shdP_U shdP_hbij (d.al t), ofK shdP_U shdP_hbij (d.be t)))
    let gen := (generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp pairs).getD []
    let out := laterWeights jJointSrcShp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.sourceRung.foldRounds => d.rho i))
      (ofK shdP_U shdP_hbij d.sig) (ofK shdP_U shdP_hbij d.eps)
    generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp pairs = some gen ∧
      gen.length = jJointW2Shp.rows * jJointW2Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointSrcShp jJointW2Shp 15823 (Or.inl zkdxw_mem_jsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointSrcShp jJointW2Shp 15823 (Or.inl zkdxw_mem_jsrc)) (finProdFinEquiv.symm j))) := by
  intro P pairs gen out
  exact zkdxw_generic jJointSrcShp jJointW2Shp 15823 ZK60.J.sourceRung.foldRounds P rfl (by decide) (by decide)
    (by decide) _ pairs rfl gen rfl out rfl

/-- Joint W2 -> W3 (masked): the ORIGINAL generator / outgoing words at `rungPub ZK60.J.w2 d W`. -/
theorem zkdxw_joint_w2 (d : RungDraws ZK60.J.w2)
    (W : Fin ZK60.J.w2.rows → Fin ZK60.J.w2.width → shdP_K) :
    let P := rungPub ZK60.J.w2 d W
    let pairs := List.ofFn (fun t : Fin ZK60.J.w2.checks =>
      ((d.s t).val, ofK shdP_U shdP_hbij (d.al t), ofK shdP_U shdP_hbij (d.be t)))
    let gen := (generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW3Shp pairs).getD []
    let out := laterWeights jJointW2Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.w2.foldRounds => d.rho i))
      (ofK shdP_U shdP_hbij d.sig) (ofK shdP_U shdP_hbij d.eps)
    generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW3Shp pairs = some gen ∧
      gen.length = jJointW3Shp.rows * jJointW3Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointW2Shp jJointW3Shp 771 (Or.inl zkdxw_mem_jw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointW2Shp jJointW3Shp 771 (Or.inl zkdxw_mem_jw2)) (finProdFinEquiv.symm j))) := by
  intro P pairs gen out
  exact zkdxw_generic jJointW2Shp jJointW3Shp 771 ZK60.J.w2.foldRounds P rfl (by decide) (by decide)
    (by decide) _ pairs rfl gen rfl out rfl

/-- Joint W3 -> W4 (BASE row): the ORIGINAL generator / outgoing words at `rungPub ZK60.J.w3 d W`. -/
theorem zkdxw_joint_w3 (d : RungDraws ZK60.J.w3)
    (W : Fin ZK60.J.w3.rows → Fin ZK60.J.w3.width → shdP_K) :
    let P := rungPub ZK60.J.w3 d W
    let pairs := List.ofFn (fun t : Fin ZK60.J.w3.checks =>
      ((d.s t).val, ofK shdP_U shdP_hbij (d.al t), ofK shdP_U shdP_hbij (d.be t)))
    let gen := (generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp pairs).getD []
    let out := laterWeights jJointW3Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.w3.foldRounds => d.rho i))
      (ofK shdP_U shdP_hbij d.sig) (ofK shdP_U shdP_hbij d.eps)
    generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp pairs = some gen ∧
      gen.length = jJointW4Shp.rows * jJointW4Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointW3Shp jJointW4Shp 773 (Or.inr zkdxw_mem_jw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointW3Shp jJointW4Shp 773 (Or.inr zkdxw_mem_jw3)) (finProdFinEquiv.symm j))) := by
  intro P pairs gen out
  exact zkdxw_generic jJointW3Shp jJointW4Shp 773 ZK60.J.w3.foldRounds P rfl (by decide) (by decide)
    (by decide) _ pairs rfl gen rfl out rfl

/-- Block source (A and H union) -> W2: the ORIGINAL generator / outgoing words at `rungPub firstRungV2 d W`. -/
theorem zkdxw_block_src (d : RungDraws firstRungV2)
    (W : Fin firstRungV2.rows → Fin firstRungV2.width → shdP_K) :
    let P := rungPub firstRungV2 d W
    let pairs := List.ofFn (fun t : Fin firstRungV2.checks =>
      ((d.s t).val, ofK shdP_U shdP_hbij (d.al t), ofK shdP_U shdP_hbij (d.be t)))
    let gen := (generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp pairs).getD []
    let out := laterWeights jBlockSrcShp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin firstRungV2.foldRounds => d.rho i))
      (ofK shdP_U shdP_hbij d.sig) (ofK shdP_U shdP_hbij d.eps)
    generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp pairs = some gen ∧
      gen.length = jBlockW2Shp.rows * jBlockW2Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockSrcShp jBlockW2Shp 32203 (Or.inl zkdxw_mem_bsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockSrcShp jBlockW2Shp 32203 (Or.inl zkdxw_mem_bsrc)) (finProdFinEquiv.symm j))) := by
  intro P pairs gen out
  exact zkdxw_generic jBlockSrcShp jBlockW2Shp 32203 firstRungV2.foldRounds P rfl (by decide) (by decide)
    (by decide) _ pairs rfl gen rfl out rfl

/-- Block W2 -> W3 (masked): the ORIGINAL generator / outgoing words at `rungPub w2V2 d W`. -/
theorem zkdxw_block_w2 (d : RungDraws w2V2)
    (W : Fin w2V2.rows → Fin w2V2.width → shdP_K) :
    let P := rungPub w2V2 d W
    let pairs := List.ofFn (fun t : Fin w2V2.checks =>
      ((d.s t).val, ofK shdP_U shdP_hbij (d.al t), ofK shdP_U shdP_hbij (d.be t)))
    let gen := (generatorWeights 21 jBlockW2Shp jBlockW2Shp.maskWords jBlockW3Shp pairs).getD []
    let out := laterWeights jBlockW2Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin w2V2.foldRounds => d.rho i))
      (ofK shdP_U shdP_hbij d.sig) (ofK shdP_U shdP_hbij d.eps)
    generatorWeights 21 jBlockW2Shp jBlockW2Shp.maskWords jBlockW3Shp pairs = some gen ∧
      gen.length = jBlockW3Shp.rows * jBlockW3Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockW2Shp jBlockW3Shp 735 (Or.inl zkdxw_mem_bw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockW2Shp jBlockW3Shp 735 (Or.inl zkdxw_mem_bw2)) (finProdFinEquiv.symm j))) := by
  intro P pairs gen out
  exact zkdxw_generic jBlockW2Shp jBlockW3Shp 735 w2V2.foldRounds P rfl (by decide) (by decide)
    (by decide) _ pairs rfl gen rfl out rfl

/-- Block W3 -> W4 (BASE row): the ORIGINAL generator / outgoing words at `rungPub w3V2 d W`. -/
theorem zkdxw_block_w3 (d : RungDraws w3V2)
    (W : Fin w3V2.rows → Fin w3V2.width → shdP_K) :
    let P := rungPub w3V2 d W
    let pairs := List.ofFn (fun t : Fin w3V2.checks =>
      ((d.s t).val, ofK shdP_U shdP_hbij (d.al t), ofK shdP_U shdP_hbij (d.be t)))
    let gen := (generatorWeights 21 jBlockW3Shp jBlockW3Shp.maskWords jBlockW4Shp pairs).getD []
    let out := laterWeights jBlockW3Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin w3V2.foldRounds => d.rho i))
      (ofK shdP_U shdP_hbij d.sig) (ofK shdP_U shdP_hbij d.eps)
    generatorWeights 21 jBlockW3Shp jBlockW3Shp.maskWords jBlockW4Shp pairs = some gen ∧
      gen.length = jBlockW4Shp.rows * jBlockW4Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockW3Shp jBlockW4Shp 771 (Or.inr zkdxw_mem_bw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockW3Shp jBlockW4Shp 771 (Or.inr zkdxw_mem_bw3)) (finProdFinEquiv.symm j))) := by
  intro P pairs gen out
  exact zkdxw_generic jBlockW3Shp jBlockW4Shp 771 w3V2.foldRounds P rfl (by decide) (by decide)
    (by decide) _ pairs rfl gen rfl out rfl

/-! ## AstParams' own retained parameters -/

/-- A single-row matrix layout is the BASE layout (row-major index read as the row position). -/
theorem zkdxw_matrix_base {r w n Q k fl : ℕ} (h : r * w = n + (Q + ((2 * k + 1) + (Q + fl))))
    (h' : w = n + (Q + ((2 * k + 1) + (Q + fl)))) (j : Fin (r * w)) :
    matrixLayout h (finProdFinEquiv.symm j) = baseLayout h' (Fin.cast (h.trans h'.symm) j) := by
  simp only [matrixLayout, baseLayout, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- AstParams' own `(astJointRung jd).P`: the raw words, and the next rung's retained incoming weight matrix `.P.w`, row-major. -/
theorem zkdxw_ast_joint_src (jd : JointTowerDraws) :
    let P := (astJointRung jd).P
    let pairs := List.ofFn (fun t : Fin ZK60.J.sourceRung.checks =>
      ((jd.first.s t).val, ofK shdP_U shdP_hbij (jd.first.al t), ofK shdP_U shdP_hbij (jd.first.be t)))
    let gen := (generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp pairs).getD []
    let out := laterWeights jJointSrcShp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.sourceRung.foldRounds => jd.first.rho i))
      (ofK shdP_U shdP_hbij jd.first.sig) (ofK shdP_U shdP_hbij jd.first.eps)
    generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp pairs = some gen ∧
      gen.length = jJointW2Shp.rows * jJointW2Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointSrcShp jJointW2Shp 15823 (Or.inl zkdxw_mem_jsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointSrcShp jJointW2Shp 15823 (Or.inl zkdxw_mem_jsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        (jointW2 jd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  intro P pairs gen out
  obtain ⟨h1, h2, h3, h4, h5⟩ := zkdxw_joint_src jd.first jd.w
  exact ⟨h1, h2, h3, h4, h5, h5.trans (congrArg idealExtWords (funext fun j => rfl))⟩

/-- AstParams' own `(jointW2 jd).P`: the raw words, and the next rung's retained incoming weight matrix `.P.w`, row-major. -/
theorem zkdxw_ast_joint_w2 (jd : JointTowerDraws) :
    let P := (jointW2 jd).P
    let pairs := List.ofFn (fun t : Fin ZK60.J.w2.checks =>
      ((jd.w2.s t).val, ofK shdP_U shdP_hbij (jd.w2.al t), ofK shdP_U shdP_hbij (jd.w2.be t)))
    let gen := (generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW3Shp pairs).getD []
    let out := laterWeights jJointW2Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.w2.foldRounds => jd.w2.rho i))
      (ofK shdP_U shdP_hbij jd.w2.sig) (ofK shdP_U shdP_hbij jd.w2.eps)
    generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW3Shp pairs = some gen ∧
      gen.length = jJointW3Shp.rows * jJointW3Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointW2Shp jJointW3Shp 771 (Or.inl zkdxw_mem_jw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointW2Shp jJointW3Shp 771 (Or.inl zkdxw_mem_jw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        (jointW3 jd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  intro P pairs gen out
  obtain ⟨h1, h2, h3, h4, h5⟩ := zkdxw_joint_w2 jd.w2 (jointW2 jd).P.w
  exact ⟨h1, h2, h3, h4, h5, h5.trans (congrArg idealExtWords (funext fun j => rfl))⟩

/-- AstParams' own `(jointW3 jd).P`: the raw words, and the BASE row's retained weights, through the rung's own BASE layout. -/
theorem zkdxw_ast_joint_w3 (jd : JointTowerDraws) :
    let P := (jointW3 jd).P
    let pairs := List.ofFn (fun t : Fin ZK60.J.w3.checks =>
      ((jd.w3.s t).val, ofK shdP_U shdP_hbij (jd.w3.al t), ofK shdP_U shdP_hbij (jd.w3.be t)))
    let gen := (generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp pairs).getD []
    let out := laterWeights jJointW3Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.w3.foldRounds => jd.w3.rho i))
      (ofK shdP_U shdP_hbij jd.w3.sig) (ofK shdP_U shdP_hbij jd.w3.eps)
    generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp pairs = some gen ∧
      gen.length = jJointW4Shp.rows * jJointW4Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointW3Shp jJointW4Shp 773 (Or.inr zkdxw_mem_jw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointW3Shp jJointW4Shp 773 (Or.inr zkdxw_mem_jw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight (jointW3 jd).P ((jointW3 jd).e (Fin.cast 
          (by decide : jJointW4Shp.rows * jJointW4Shp.width = ZK60.J.base.width) j))) := by
  intro P pairs gen out
  obtain ⟨h1, h2, h3, h4, h5⟩ := zkdxw_joint_w3 jd.w3 (jointW3 jd).P.w
  have hb : jJointW4Shp.width =
      jJointW3Shp.width + (jJointW3Shp.pads + ((2 * jJointW3Shp.rowVars + 1) + (jJointW3Shp.pads + 773))) := by decide
  refine ⟨h1, h2, h3, h4, h5, h5.trans (congrArg idealExtWords (funext fun j => ?_))⟩
  rw [zkdxw_matrix_base
    (towerPack_capacity jJointW3Shp jJointW4Shp 773 (Or.inr zkdxw_mem_jw3)) hb j]
  rfl

/-- AstParams' own `(astBlkRung bd).P`: the raw words, and the next rung's retained incoming weight matrix `.P.w`, row-major. -/
theorem zkdxw_ast_block_src (bd : BlkTowerDraws) :
    let P := (astBlkRung bd).P
    let pairs := List.ofFn (fun t : Fin firstRungV2.checks =>
      ((bd.first.s t).val, ofK shdP_U shdP_hbij (bd.first.al t), ofK shdP_U shdP_hbij (bd.first.be t)))
    let gen := (generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp pairs).getD []
    let out := laterWeights jBlockSrcShp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin firstRungV2.foldRounds => bd.first.rho i))
      (ofK shdP_U shdP_hbij bd.first.sig) (ofK shdP_U shdP_hbij bd.first.eps)
    generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp pairs = some gen ∧
      gen.length = jBlockW2Shp.rows * jBlockW2Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockSrcShp jBlockW2Shp 32203 (Or.inl zkdxw_mem_bsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockSrcShp jBlockW2Shp 32203 (Or.inl zkdxw_mem_bsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        (blkW2 bd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  intro P pairs gen out
  obtain ⟨h1, h2, h3, h4, h5⟩ := zkdxw_block_src bd.first bd.w
  exact ⟨h1, h2, h3, h4, h5, h5.trans (congrArg idealExtWords (funext fun j => rfl))⟩

/-- AstParams' own `(blkW2 bd).P`: the raw words, and the next rung's retained incoming weight matrix `.P.w`, row-major. -/
theorem zkdxw_ast_block_w2 (bd : BlkTowerDraws) :
    let P := (blkW2 bd).P
    let pairs := List.ofFn (fun t : Fin w2V2.checks =>
      ((bd.w2.s t).val, ofK shdP_U shdP_hbij (bd.w2.al t), ofK shdP_U shdP_hbij (bd.w2.be t)))
    let gen := (generatorWeights 21 jBlockW2Shp jBlockW2Shp.maskWords jBlockW3Shp pairs).getD []
    let out := laterWeights jBlockW2Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin w2V2.foldRounds => bd.w2.rho i))
      (ofK shdP_U shdP_hbij bd.w2.sig) (ofK shdP_U shdP_hbij bd.w2.eps)
    generatorWeights 21 jBlockW2Shp jBlockW2Shp.maskWords jBlockW3Shp pairs = some gen ∧
      gen.length = jBlockW3Shp.rows * jBlockW3Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockW2Shp jBlockW3Shp 735 (Or.inl zkdxw_mem_bw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockW2Shp jBlockW3Shp 735 (Or.inl zkdxw_mem_bw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        (blkW3 bd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  intro P pairs gen out
  obtain ⟨h1, h2, h3, h4, h5⟩ := zkdxw_block_w2 bd.w2 (blkW2 bd).P.w
  exact ⟨h1, h2, h3, h4, h5, h5.trans (congrArg idealExtWords (funext fun j => rfl))⟩

/-- AstParams' own `(blkW3 bd).P`: the raw words, and the BASE row's retained weights, through the rung's own BASE layout. -/
theorem zkdxw_ast_block_w3 (bd : BlkTowerDraws) :
    let P := (blkW3 bd).P
    let pairs := List.ofFn (fun t : Fin w3V2.checks =>
      ((bd.w3.s t).val, ofK shdP_U shdP_hbij (bd.w3.al t), ofK shdP_U shdP_hbij (bd.w3.be t)))
    let gen := (generatorWeights 21 jBlockW3Shp jBlockW3Shp.maskWords jBlockW4Shp pairs).getD []
    let out := laterWeights jBlockW3Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin w3V2.foldRounds => bd.w3.rho i))
      (ofK shdP_U shdP_hbij bd.w3.sig) (ofK shdP_U shdP_hbij bd.w3.eps)
    generatorWeights 21 jBlockW3Shp jBlockW3Shp.maskWords jBlockW4Shp pairs = some gen ∧
      gen.length = jBlockW4Shp.rows * jBlockW4Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockW3Shp jBlockW4Shp 771 (Or.inr zkdxw_mem_bw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockW3Shp jBlockW4Shp 771 (Or.inr zkdxw_mem_bw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight (blkW3 bd).P ((blkW3 bd).e (Fin.cast 
          (by decide : jBlockW4Shp.rows * jBlockW4Shp.width = baseV2.width) j))) := by
  intro P pairs gen out
  obtain ⟨h1, h2, h3, h4, h5⟩ := zkdxw_block_w3 bd.w3 (blkW3 bd).P.w
  have hb : jBlockW4Shp.width =
      jBlockW3Shp.width + (jBlockW3Shp.pads + ((2 * jBlockW3Shp.rowVars + 1) + (jBlockW3Shp.pads + 771))) := by decide
  refine ⟨h1, h2, h3, h4, h5, h5.trans (congrArg idealExtWords (funext fun j => ?_))⟩
  rw [zkdxw_matrix_base
    (towerPack_capacity jBlockW3Shp jBlockW4Shp 771 (Or.inr zkdxw_mem_bw3)) hb j]
  rfl

/-! ## Non-vacuity -/

/-- Zero typed draws at the joint W2 rung (zero eps / sig / al / be allowed). -/
noncomputable def zkdxwNvDraws : RungDraws ZK60.J.w2 :=
  ⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩

/-- The typed reader pairs of the zero draws. -/
noncomputable def zkdxwNvPairs : List (ℕ × Fp2 × Fp2) :=
  List.ofFn (fun t : Fin ZK60.J.w2.checks =>
    ((zkdxwNvDraws.s t).val, ofK shdP_U shdP_hbij (zkdxwNvDraws.al t), ofK shdP_U shdP_hbij (zkdxwNvDraws.be t)))

/-- Fixture: the ORIGINAL generator on the zero-draw pairs at the installed joint W2 -> W3
transition succeeds (from `zkdxw_joint_w2`); failure control: the SAME pairs against the
too-small W4 rung are refused by the capacity guard. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false
  honestAccepts b :=
    (generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords (if b then jJointW4Shp else jJointW3Shp)
      zkdxwNvPairs).isSome = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨false, rfl, ?_⟩
  obtain ⟨h1, -⟩ := zkdxw_joint_w2 zkdxwNvDraws (fun _ _ => 0)
  show (generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW3Shp zkdxwNvPairs).isSome = true
  rw [zkdxwNvPairs, h1]
  rfl

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts true := by
  show ¬ (generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW4Shp zkdxwNvPairs).isSome = true
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW2
