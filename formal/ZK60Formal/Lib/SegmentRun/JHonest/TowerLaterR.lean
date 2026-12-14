/-
Tower completeness at any Merkle leaf rule, part 5: a later rung (`TowerLater` with the leaf generic).

`TowerLater.proveLater_complete` at a generic `LeafRule`: on a TRUE incoming batch over a source committed by
`commitRowsWithR lr`, with the transition's public geometry and shaped switch coins, the leaf-generic later prover
`proveLaterR lr` returns, the next source is committed by `commitRowsWithR lr`, the leaf-generic verifier `replayR lr`
accepts with the handed-on batch, and that batch is TRUE for the next committed data. Each statement and proof is its
`TowerLater` original's with the spine replaced by the privacy lane's twins; the leaf-free pieces are reused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerLater
import ZK60Formal.Lib.SegmentRun.JHonest.TowerSpecR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerCommitR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerLaterR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerLater hiding nonVacuitySpec nonVacuity
open private kAdj laterStart take_getD tlH tlTags tlFp tlT tlSrc tlSalts tlCoins tlBatch tlGeo tlCoinsOk tlBatchOk
  from ZK60Formal.Lib.SegmentRun.JHonest.TowerLater

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.B6b (uPre)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.ProverFold (maskCubeSum RoundState)
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLaterK
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext (uPre_congr)
open private openAt afterSwitch from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. Facts of an honest commitment, and the batching draws -/

/-- An honest commitment passed the row checks. -/
theorem commitRowsWith_okR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (h : commitRowsWithR lr H tags s uWords src salts = some o) :
    sourceRowsOkWith s uWords src = true := by
  by_contra hne
  unfold commitRowsWithR at h
  simp [hne] at h

/-! ## 2. The honest opened columns -/

section Cols

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **One honest column of a later rung**: it opens, authenticates, and `genTarget` reads the row-weighted codewords
and U's codeword at the position. -/
theorem later_colR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .w2 ∨ s.role = .w3)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData)
    (hc : commitRowsWithR lr H tags s s.maskWords src salts = some o)
    (F : SrcFacts s src) (hmw : s.maskWords ≤ s.width) (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (q : ℕ)
    (hq : q < s.domain) :
    ∃ col fs uv, opening o q = some col ∧ authenticateR lr H tags s o.root q col = true ∧
      genTarget ((List.range s.rows).map (eqW point)) s.rows col = some (fs, uv) ∧
      fs.toK U = ∑ r ∈ range s.rows, eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
        codeK U s q (rowOf src.data s.width r) (rowOf src.pads s.pads r) ∧
      uv.toK U = codeK U s q (uMsg s s.maskWords src.u) (src.u.drop s.maskWords) := by
  obtain ⟨col, ho, ha, hw⟩ := honest_openingR (lr := lr) H tags s s.maskWords src salts o q hc hq
  obtain ⟨fs, uv, hg, hfs, huv⟩ := extColumn_genTarget U hU s hrole s.maskWords src F.dl F.pl F.ul F.can hmw F.padsW
    (by have := F.dom; omega) F.cl q hq col hw (eqW point)
  refine ⟨col, fs, uv, ho, ha, hg, ?_, huv⟩
  rw [hfs]
  exact sum_congr rfl fun r _ => by rw [eqW_eqP U hU point hp r]

include hU in
/-- **The honest columns at the drawn positions**: `openAt` returns them, and `laterColsR` passes them with the
readings of `later_colR`. -/
theorem later_colsR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (T : Trans)
    (hrole : T.src.role = .w2 ∨ T.src.role = .w3)
    (data : Committed) (salts : ℕ → Dig)
    (hc : commitRowsWithR lr H tags T.src T.src.maskWords data.source salts = some data.oracle)
    (F : SrcFacts T.src data.source) (hmw : T.src.maskWords ≤ T.src.width) (point : List Fp2)
    (hp : ∀ x ∈ point, x.Canon) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < T.src.domain) →
      ∃ cols gens, openAt data pos = some cols ∧ cols.length = pos.length ∧
        laterColsR lr H tags T data.oracle.root point pos cols = some gens ∧ gens.map Prod.fst = pos ∧
        ∀ g ∈ gens, g.2.1.toK U = ∑ r ∈ range T.src.rows,
            eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
              codeK U T.src g.1 (rowOf data.source.data T.src.width r) (rowOf data.source.pads T.src.pads r) ∧
          g.2.2.toK U = codeK U T.src g.1 (uMsg T.src T.src.maskWords data.source.u)
            (data.source.u.drop T.src.maskWords)
  | [], _ => ⟨[], [], rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨col, fs, uv, ho, ha, hgt, hfs, huv⟩ :=
      later_colR (lr := lr) U hU H tags T.src hrole data.source salts data.oracle hc F hmw point hp q (hq q List.mem_cons_self)
    obtain ⟨cols, gens, hoa, hcl, hlc, hfst, hrd⟩ :=
      later_colsR (lr := lr) H tags T hrole data salts hc F hmw point hp pos (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨⟨q, col⟩ :: cols, (q, fs, uv) :: gens, ?_, by simp [hcl], ?_, by simp [hfst], ?_⟩
    · unfold openAt at hoa ⊢
      simp [List.mapM_cons, ho, hoa]
    · unfold laterColsR at hlc ⊢
      rw [List.zip_cons_cons]
      exact mapM_cons_some _ _ _ _ _ (by simp [ha, hgt]) hlc
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hfs, huv⟩
      · exact hrd g hg'

end Cols

/-! ## 4. A later rung -/

/-- **A later rung is complete.** On a true incoming batch over an honestly committed W2/W3 source, with the
transition's public geometry and well-shaped switch coins, `proveLaterR` returns; the next source is honestly
committed; `replayR` accepts the rung with the handed-on batch; that batch is true for the next committed data. -/
theorem proveLater_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans)
    (data : Committed)
    (salts : ℕ → Dig) (batch : Batch) (coins : SwitchCoins) (G : LaterGeoOk nttLog T) (C : SwitchCoinsOk T coins)
    (hc : commitRowsR lr H tags T.src data.source salts = some data.oracle)
    (B : TrueBatch T.src data.source.data batch) :
    ∃ proof next b, proveLaterR lr H tags nttLog T data batch coins = some (proof, next, b) ∧
      commitRowsR lr H tags T.nxt next.source coins.salts = some next.oracle ∧
      replayR lr H tags nttLog T data.oracle.root batch proof = some b ∧
      proof.nextRoot = next.oracle.root ∧ TrueBatch T.nxt next.source.data b := by
  obtain ⟨K, _, _, U, hU⟩ := kAdj
  have hsh : data.oracle.shape = T.src := (commitRowsWith_rowsR (lr := lr) H tags T.src _ _ _ _ hc).2
  have F := srcFacts_of T.src G.srcRole data.source (commitRowsWith_okR (lr := lr) H tags _ _ _ _ _ hc)
  have hDc : ∀ x ∈ data.source.data, x.Canon := fun x hx =>
    F.can x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hPc : ∀ x ∈ data.source.pads, x.Canon := fun x hx =>
    F.can x (List.mem_append_left _ (List.mem_append_right _ hx))
  have huc : ∀ x ∈ data.source.u, x.Canon := fun x hx => F.can x (List.mem_append_right _ hx)
  have hul' : (data.source.u.take T.src.maskWords).length = T.src.maskWords := by
    rw [List.length_take, F.ul]
    omega
  have hmwv : T.src.maskWords = 1 + 2 * T.src.rowVars := rfl
  -- the fold
  rcases hch : (laterT0 H T data.oracle.root batch ⟨data.oracle.root,
      ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), []⟩, []⟩).challengeFp2 H with ⟨eps, tr⟩
  have hStart : laterStart H T data.oracle.root batch (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords))
      = some (eps, (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)).add (eps.mul batch.target), tr) := by
    dsimp only [laterStart]
    rw [B.zero, (TowerTotal.drawField_true_total H _).1, hch]
    rfl
  have hTarget : (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)).add (eps.mul batch.target) =
      (eps.mul (dot batch.weights data.source.data)).add
        (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)) := by
    apply Fp2.toK_injective U hU (Fp2.canon_add _ _) (Fp2.canon_add _ _)
    rw [Fp2.toK_add U _ _ (FoldTotal.maskCubeSum_canon _ _) (Fp2.canon_mul _ _),
      Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (FoldTotal.maskCubeSum_canon _ _), B.holds]
    ring
  have hCan : (batch.weights ++ data.source.data ++ data.source.pads ++ data.source.u.take T.src.maskWords).all
      canon = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [canon_iff]
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact B.can x hx
    · exact hDc x hx
    · exact hPc x hx
    · exact huc x (List.mem_of_mem_take hx)
  obtain ⟨words, fold, hpf, hwl, hfr, hptl, hcoef, hdat, hpads, hdl, hpl, hfc, -, -, hsumK⟩ :=
    TowerFoldEnd.proveMaskedFold_end H T.src batch.weights data.source.data data.source.pads
      (data.source.u.take T.src.maskWords) (laterStart H T data.oracle.root batch) G.rows
      (by have := F.w2; omega) (by have := F.ck; have := F.ckP; omega) G.powGe G.powLt B.len F.dl F.pl hul' hCan
      eps _ tr hStart hTarget
  have hptc : ∀ x ∈ fold.point, x.Canon := by
    obtain ⟨xs, hxs, -, hxc, -⟩ := foldRounds_coeff H words [] _ tr _ _ _ _ _ hfr
    rw [hxs, List.nil_append]
    exact hxc
  -- the switch and the next commitment
  have hfdc : ∀ x ∈ fold.data ++ fold.pads, x.Canon := fun x hx => (canon_iff x).mp (List.all_eq_true.mp hfc x hx)
  have hcarryL : (fold.data ++ fold.pads ++ data.source.u).length =
      T.src.width + T.src.pads + (T.src.maskWords + T.src.pads) := by
    rw [List.length_append, List.length_append, hdl, hpl, F.ul]
  have hcarryC : ∀ x ∈ fold.data ++ fold.pads ++ data.source.u, x.Canon := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hfdc x h
    · exact huc x h
  have hrow := switch_rowsOk nttLog T G coins C _ hcarryL hcarryC
  have hpack := TowerTotal.switchPack_total T.src T.nxt fold data.source.u coins hdl hpl F.ul
    (by rw [hcarryL]; exact G.carryLe) (by rw [hcarryL]; exact G.carryGt) hrow
  obtain ⟨o, hco, -, -⟩ := commitRowsWith_totalR (lr := lr) H tags T.nxt T.nxt.maskWords
    ⟨fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ coins.salts hrow
    (fun _ => G.nxtMask)
  set next : Committed :=
    ⟨⟨fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩, o⟩ with hnext
  have hAS : afterSwitchR lr H tags data T.nxt fold coins = some next := by
    unfold afterSwitchR
    rw [hsh, hpack]
    simp only [Option.bind_eq_bind, Option.bind_some, commitSourceR, commitRowsR]
    rw [hco]
    rfl
  -- the positions and the opened columns
  obtain ⟨pos, t3, hidx, -, hposlt, -⟩ := TowerTotal.challengeIndices_pow2_total H
    (fold.tr.absorb H (ascii "b6b-later-bind-next-before-old-positions") o.root.toList) T.src.checks T.src.codeLog
  obtain ⟨cols, gens, hoa, hcl, hlc, hfst, hrd⟩ :=
    later_colsR (lr := lr) U hU H tags T G.srcRole data salts hc F G.maskW fold.point hptc pos hposlt
  -- the batching draws and the generator weights
  obtain ⟨sc, dtarget, pairs, t4, hdr, hscC, htgC, hpc⟩ :=
    draws_true H (laterT3 H t3 fold.sum gens) (ascii "b6b-later-bat-weights") fold.sum gens
  obtain ⟨hpfst, htgK⟩ := draws_target_toK H U hU _ _ _ gens true sc dtarget pairs t4 hdr
  have hposDom : ∀ p ∈ pairs, p.1 < T.src.domain := by
    intro p hp
    have hm : p.1 ∈ pairs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
    rw [hpfst, hfst] at hm
    exact hposlt _ hm
  obtain ⟨w, hw⟩ := ZK60.Lib.SegmentRun.JTowerSound.LaterHw.gw_some nttLog T.src T.src.maskWords T.nxt pairs G.ntt
    (by have := G.carryLe; omega) hposDom
  -- the verifier's replayR lr
  set proof : LaterP := ⟨o.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), words⟩, cols⟩
    with hproof
  set b : Batch :=
    ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w fold.coeff fold.point sc eps, dtarget, t4, batch.allowZero⟩
    with hb
  have hrep : replayR lr H tags nttLog T data.oracle.root batch proof = some b := by
    refine (replay_eq_some_iffR (lr := lr) H tags nttLog T data.oracle.root batch proof b).mpr
      ⟨hwl, ⟨B.width, B.rows⟩, (canon_iff _).mpr (FoldTotal.maskCubeSum_canon _ _), eps, tr, ?_, B.len,
        fold.point, fold.sum, fold.tr, fold.coeff, hfr, pos, t3, hidx, hcl.symm, gens, hlc, sc, dtarget, pairs, t4,
        ?_, w, hw, rfl⟩
    · rw [B.zero, (TowerTotal.drawField_true_total H _).1]
      exact congrArg some hch
    · rw [B.zero]
      exact hdr
  -- the handed-on batch is true
  obtain ⟨hwlen, hwc, -⟩ := dotK_generatorWeights U nttLog T.src T.src.maskWords T.nxt pairs w hw hpc
  have hcfl : fold.coeff.length = T.src.width := by
    rw [hcoef]
    exact (coeff_padded_toK U hU T.src batch.weights fold.point hptl B.len G.powGe B.can).1
  have hLWl : (laterWeights T.src w fold.coeff fold.point sc eps).length = T.nxt.rows * T.nxt.width := by
    rw [ZK60.Lib.SegmentRun.JTowerSound.LaterHw.laterWeights_length _ _ _ _ _ _ (by rw [hcfl, hwlen]; have := G.carryLe; omega)
      (by rw [hwlen, hptl]; have := G.carryLe; omega), hwlen]
  have hYl : (fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords).length = T.nxt.rows * T.nxt.width := by
    rw [List.length_append, hcarryL]
    exact C.unused
  have hholds : dot (laterWeights T.src w fold.coeff fold.point sc eps)
      (fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords) = dtarget := by
    obtain ⟨hdK, hdC⟩ := ZK60.B6b.TowerExec.toK_dot U hU (laterWeights T.src w fold.coeff fold.point sc eps)
      (fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords) (by rw [hLWl, hYl])
    apply Fp2.toK_injective U hU hdC htgC
    rw [hdK]
    have hS : fold.sum.toK U = eps.toK U * (dot fold.coeff fold.data).toK U +
        uPre (fun j => (data.source.u.getD j Fp2.zero).toK U) (fun j => (fold.point.getD j Fp2.zero).toK U)
          fold.point.length := by
      rw [hsumK K U hU]
      congr 1
      refine uPre_congr _ _ _ _ _ (fun j hj => ?_) (fun _ _ => rfl)
      have hj' : j < T.src.maskWords := by rw [hmwv, ← hptl]; exact hj
      rw [take_getD _ _ _ hj']
    have key := later_next_K U hU T.src T.nxt nttLog data.source.data data.source.pads data.source.u batch.weights
      fold.point coins.unusedWords w pairs gens sc eps fold.sum dtarget F.dl F.pl F.ul B.len hDc hPc B.can hptl
      G.powGe G.maskW G.widthLt (by rw [← hcoef, ← hdat]; exact hS) hw hpc hscC hpfst (fun g hg => hrd g hg) htgK
    rw [← hcoef, ← hdat, ← hpads] at key
    exact key
  refine ⟨proof, next, b, ?_, hco, hrep, rfl, ⟨rfl, rfl, hLWl, laterWeights_canon _ _ _ _ _ _ hwc, B.zero, hholds⟩⟩
  unfold proveLaterR
  simp only [guard, if_pos (show data.oracle.shape = T.src ∧ batch.rows = T.src.rows ∧ batch.width = T.src.width from
    ⟨hsh, B.rows, B.width⟩), Option.bind_eq_bind, Option.bind_some, pure]
  rw [hpf]
  simp only [Option.bind_some]
  rw [hAS]
  simp only [Option.bind_some]
  have hidx' : (fold.tr.absorb H (ascii "b6b-later-bind-next-before-old-positions") next.oracle.root.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3) := hidx
  rw [hidx']
  simp only [Option.bind_some]
  rw [hoa]
  simp only [Option.bind_some]
  have hrep' : replayR lr H tags nttLog T data.oracle.root batch
      ⟨next.oracle.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), words⟩, cols⟩ = some b := hrep
  rw [hrep']
  rfl

/-! ## 5. Non-vacuity: a concrete W2 → W3 rung on which every premise holds, and the honest prover returns -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Committed
  premises c := c.source = tlSrc ∧ commitRowsR lrV2 tlH tlTags tlT.src c.source tlSalts = some c.oracle ∧
    LaterGeoOk 5 tlT ∧ SwitchCoinsOk tlT tlCoins ∧ TrueBatch tlT.src c.source.data tlBatch
  honestAccepts c := (proveLaterR lrV2 tlH tlTags 5 tlT c tlBatch tlCoins).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨o, ho, -, -⟩ := commitRowsWith_totalR (lr := lrV2) tlH tlTags tlT.src tlT.src.maskWords tlSrc tlSalts (by decide)
    (fun _ => by decide)
  have hp : nonVacuitySpec.premises ⟨tlSrc, o⟩ := ⟨rfl, ho, tlGeo, tlCoinsOk, tlBatchOk⟩
  refine ⟨⟨tlSrc, o⟩, hp, ?_⟩
  obtain ⟨proof, next, b, hpl, -⟩ := proveLater_completeR (lr := lrV2) tlH tlTags 5 tlT ⟨tlSrc, o⟩ tlSalts tlBatch tlCoins tlGeo
    tlCoinsOk ho tlBatchOk
  show (proveLaterR lrV2 tlH tlTags 5 tlT ⟨tlSrc, o⟩ tlBatch tlCoins).isSome = true
  rw [hpl]
  rfl

end ZK60.Lib.SegmentRun.JHonest.TowerLaterR
