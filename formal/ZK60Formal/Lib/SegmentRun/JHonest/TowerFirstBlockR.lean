/-
Tower completeness at any Merkle leaf rule, part 12: `TowerFirstBlock` with the leaf generic.

On a keyed outer transcript, A and H committed by `commitRowsWithR lr`, well-formed TRUE block claims and
shaped first-switch coins, every step of the leaf-generic block prover up to `firstBlockReplayR lr` returns and the W2
batch is TRUE (`blockFirst_completeR`).

Each statement and proof here is its `TowerFirstBlock` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerFirstBlock` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstBlock
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockColR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJointR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerFirstBlockR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerFirstBlock hiding nonVacuitySpec nonVacuity
open private kAdjFB take_getD_b from ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstBlock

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
open ZK60.Lib.SegmentRun.JHonest.TowerLater (SwitchCoinsOk TrueBatch draws_true)
open ZK60.Lib.SegmentRun.JHonest.TowerLaterR (commitRowsWith_okR)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstK
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol (FirstSwitchOk first_switch_rowsOk firstBatchW_some)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJoint (batch_terms_ok)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockCol
open ZK60.Lib.SegmentRun.JHonest.TowerBlockColR
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (BlockClaimsWellFormed ClaimsWellFormed TermOk TowerClaimsTrue)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext (uPre_congr)
open ZK60.Lib.SegmentRun.JTower (firstW)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (firstW_length firstW_canon)

/-! ## 2. The block's first rung -/

/-- **The block's first rung is complete.** On a keyed outer transcript, honestly committed A and H sources, block
claims well formed and TRUE about the union, the block's first-rung geometry and well-shaped first-switch coins:
every step of the honest prover up to the first rung returns, W2 is honestly committed, `firstBlockReplayR` accepts the
rung with a W2 batch, and that batch is TRUE for W2's committed data. -/
theorem blockFirst_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (L : LaterGeo)
    (kOpen : Dig)
    (nttLog : ℕ) (GO : BlockFirstGeoOk G nttLog) (ca ch : Committed) (sa sh : ℕ → Dig)
    (hca : commitRowsWithR lr H tags G.a G.a.maskWords ca.source sa = some ca.oracle)
    (hch : commitRowsWithR lr H tags G.h G.uWords ch.source sh = some ch.oracle)
    (claims : BlockSrc) (W : BlockClaimsWellFormed G claims (claims.a.map Prod.snd) (claims.h.map Prod.snd))
    (TA : TowerClaimsTrue (unionShape G) (ca.source.data ++ ch.source.data) 0 claims.a)
    (TH : TowerClaimsTrue (unionShape G) (ca.source.data ++ ch.source.data) G.a.rows claims.h)
    (coins : SwitchCoins) (SC : SwitchCoinsOk ⟨unionShape G, G.w2⟩ coins)
    (outer : Tr) (hk : outer.key.isSome = true) :
    ∃ trial parent ws tgt ts coeff fp fold w2src w2 pos t3 cols b2,
      unionWitness G ca.source ch.source =
        some ⟨ca.source.data ++ ch.source.data, ca.source.pads ++ ch.source.pads, ch.source.u⟩ ∧
      bindBlock H kOpen outer ca.oracle.root ch.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) true =
        some (trial, parent, ws) ∧
      claimBatch G.k G.a.width true [(0, claims.a), (G.a.rows, claims.h)] ws = some (tgt, ts) ∧
      initialWeights (unionShape G) ts = some coeff ∧
      ProverFold.proveMaskedFold H (unionShape G) coeff (ca.source.data ++ ch.source.data)
        (ca.source.pads ++ ch.source.pads) (ch.source.u.take G.uWords)
        (blockStart H G kOpen (context H kOpen L parent) ca.oracle.root ch.oracle.root true tgt) = some (fp, fold) ∧
      switchPack (unionShape G) G.w2 fold ch.source.u coins = some w2src ∧
      commitSourceR lr H tags G.w2 w2src coins.salts = some w2 ∧
      (fold.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList).challengeIndices H
        G.a.checks G.a.domain = some (pos, t3) ∧
      pos.mapM (openAH ca ch) = some cols ∧
      firstBlockReplayR lr H tags G kOpen nttLog true claims (context H kOpen L parent) ws ca.oracle.root ch.oracle.root
        ⟨w2.oracle.root, fp, cols⟩ = some b2 ∧
      commitRowsR lr H tags G.w2 w2.source coins.salts = some w2.oracle ∧
      TrueBatch G.w2 w2.source.data b2 := by
  obtain ⟨K, _, _, U, hU⟩ := kAdjFB
  set s := unionShape G with hs
  set D := ca.source.data ++ ch.source.data with hD
  set Pd := ca.source.pads ++ ch.source.pads with hPd
  set u := ch.source.u with hu
  have AG := GO.ah
  have hokA := commitRowsWith_okR (lr := lr) H tags _ _ _ _ _ hca
  have hokH := commitRowsWith_okR (lr := lr) H tags _ _ _ _ _ hch
  obtain ⟨FA, huA⟩ := baseSrc_a G.a AG.ra _ _ hokA
  obtain ⟨FH, hul⟩ := baseSrc_h G.h AG.rh _ _ hokH
  have hmw : s.maskWords = G.uWords := union_maskWords G
  have hsw : s.width = G.a.width := rfl
  have hsp : s.pads = G.a.pads := rfl
  -- the union witness
  have hUW : unionWitness G ca.source ch.source = some ⟨D, Pd, u⟩ := by
    unfold unionWitness
    have hok' : sourceRowsOk G.a ca.source = true := hokA
    simp [AG.ra, AG.rh, AG.width, AG.pads, AG.checks, AG.codeLog, hok', hokH, hD, hPd, hu]
  -- shapes of the union
  have hdl : D.length = s.rows * s.width := by
    show (ca.source.data ++ ch.source.data).length = (G.a.rows + G.h.rows) * G.a.width
    rw [List.length_append, FA.dl, FH.dl, AG.width, Nat.add_mul]
  have hpl : Pd.length = s.rows * s.pads := by
    show (ca.source.pads ++ ch.source.pads).length = (G.a.rows + G.h.rows) * G.a.pads
    rw [List.length_append, FA.pl, FH.pl, AG.pads, Nat.add_mul]
  have hul2 : u.length = s.maskWords + s.pads := by
    rw [hmw]
    show ch.source.u.length = G.uWords + G.a.pads
    rw [hul, AG.pads]
  have hDc : ∀ x ∈ D, x.Canon := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact FA.can x (by simp [h])
    · exact FH.can x (by simp [h])
  have hPc : ∀ x ∈ Pd, x.Canon := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact FA.can x (by simp [h])
    · exact FH.can x (by simp [h])
  have huc : ∀ x ∈ u, x.Canon := fun x hx => FH.can x (List.mem_append_right _ hx)
  obtain ⟨Wa, Wh, Wau, -, -, Wca, Wch⟩ := W
  -- the bind
  obtain ⟨trial, parent, ws, hbind, hwsl, hwsc, -⟩ := TowerTotal.bindBlock_true_total H kOpen outer
    ca.oracle.root ch.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) hk
  set anchor := context H kOpen L parent with hanchor
  -- the claim batch and the dense weights
  have hgrW : ∀ gr ∈ [(0, claims.a), (G.a.rows, claims.h)], ClaimsWellFormed s gr.1 gr.2 := by
    intro gr hgr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgr
    rcases hgr with rfl | rfl
    · exact Wca
    · exact Wch
  obtain ⟨tgt, ts, hcb, -⟩ := TowerTotal.claimBatch_true_total G.k G.a.width
    [(0, claims.a), (G.a.rows, claims.h)] ws GO.maskW (by simp [hwsl])
    (fun gr hgr c hc' => (hgrW gr hgr c hc').1) hwsc
    (fun gr hgr c hc' m hm pt hpt => (((hgrW gr hgr c hc').2 m hm).2.2 pt hpt).1)
  obtain ⟨-, hts⟩ := claimBatch_eq _ _ _ _ _ _ _ hcb
  have hTO := batch_terms_ok s _ ws hgrW
  rw [← hts] at hTO
  obtain ⟨coeff, hiw, hcl, hcc⟩ := TowerTotal.initialWeights_total s ts (fun t ht => (hTO t ht).1)
  have hccK : ∀ x ∈ coeff, x.Canon := fun x hx => (canon_iff x).mp (hcc x hx)
  obtain ⟨hdot, -⟩ := claimBatch_true U hU s D hdl _ _ _ _ ws tgt ts hcb
    (fun gr hgr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgr
      rcases hgr with rfl | rfl
      · exact TA
      · exact TH) coeff hiw
  -- the fold
  have hul' : (u.take G.uWords).length = s.maskWords := by
    rw [List.length_take, hul2, hmw]
    omega
  set sum0 := maskCubeSum s.rowVars (u.take G.uWords) with hsum0
  rcases hch' : (firstStartT H G (firstT0 H kOpen G anchor) ca.oracle.root ch.oracle.root tgt sum0).challengeFp2 H
    with ⟨eps, tr⟩
  have hepsC : canon eps = true := by
    have h0 := TowerTotal.challengeFp2_canon H
      (firstStartT H G (firstT0 H kOpen G anchor) ca.oracle.root ch.oracle.root tgt sum0)
    rw [hch'] at h0
    exact h0
  have hStart : blockStart H G kOpen anchor ca.oracle.root ch.oracle.root true tgt sum0
      = some (eps, sum0.add (eps.mul tgt), tr) := by
    simp only [blockStart, Option.bind_eq_bind]
    rw [(TowerTotal.drawField_true_total H _).1, hch']
    simp [hepsC]
  have hTarget : sum0.add (eps.mul tgt) = (eps.mul (dot coeff D)).add sum0 := by
    rw [hdot]
    apply Fp2.toK_injective U hU (Fp2.canon_add _ _) (Fp2.canon_add _ _)
    rw [Fp2.toK_add U _ _ (FoldTotal.maskCubeSum_canon _ _) (Fp2.canon_mul _ _),
      Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (FoldTotal.maskCubeSum_canon _ _)]
    ring
  have hCan : (coeff ++ D ++ Pd ++ u.take G.uWords).all canon = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [canon_iff]
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hccK x hx
    · exact hDc x hx
    · exact hPc x hx
    · exact huc x (List.mem_of_mem_take hx)
  obtain ⟨words, fold, hpf, hwl, hfr, hptl, hcoef, hdat, hpads, hdl', hpl', hfc, -, -, hsumK⟩ :=
    TowerFoldEnd.proveMaskedFold_end H s coeff D Pd (u.take G.uWords)
      (blockStart H G kOpen anchor ca.oracle.root ch.oracle.root true tgt) GO.rows
      (by have := FA.w2; show G.a.width > 0; omega) (by have := FA.ck; have := FA.ckP; show G.a.pads > 0; omega)
      GO.powGe GO.powLt hcl hdl hpl hul' hCan eps _ tr hStart hTarget
  have hptc : ∀ x ∈ fold.point, x.Canon := by
    obtain ⟨xs, hxs, -, hxc, -⟩ := foldRounds_coeff H words [] _ tr _ _ _ _ _ hfr
    rw [hxs, List.nil_append]
    exact hxc
  -- the switch and W2's commitment
  have hfdc : ∀ x ∈ fold.data ++ fold.pads, x.Canon := fun x hx => (canon_iff x).mp (List.all_eq_true.mp hfc x hx)
  have hcarryL : (fold.data ++ fold.pads ++ u).length = s.width + s.pads + (s.maskWords + s.pads) := by
    rw [List.length_append, List.length_append, hdl', hpl', hul2]
  have hcarryC : ∀ x ∈ fold.data ++ fold.pads ++ u, x.Canon := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hfdc x h
    · exact huc x h
  have hrow := first_switch_rowsOk s G.w2 GO.sw coins SC _ hcarryL hcarryC
  have hpack := TowerTotal.switchPack_total s G.w2 fold u coins hdl' hpl' hul2
    (by rw [hcarryL]; exact GO.sw.carryLe) (by rw [hcarryL]; exact GO.sw.carryGt) hrow
  obtain ⟨o, hco, -, -⟩ := commitRowsWith_totalR (lr := lr) H tags G.w2 G.w2.maskWords
    ⟨fold.data ++ fold.pads ++ u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ coins.salts hrow
    (fun _ => GO.sw.nxtMask)
  set next : Committed := ⟨⟨fold.data ++ fold.pads ++ u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩, o⟩
    with hnext
  have hCS : commitSourceR lr H tags G.w2 next.source coins.salts = some next := by
    unfold commitSourceR commitRowsR
    rw [hco]
    rfl
  -- the positions and the opened columns
  obtain ⟨pos, t3, hidx, -, hposlt, -⟩ := TowerTotal.challengeIndices_pow2_total H
    (fold.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") o.root.toList) G.a.checks G.a.codeLog
  obtain ⟨cols, gens, hoa, hcl', hsc, hfst, hrd⟩ :=
    block_colsR (lr := lr) U hU H tags G AG ca ch sa sh hca hch FA FH hul GO.maskW fold.point hptc pos hposlt
  -- the batching draws and the generator weights
  obtain ⟨sc, dtarget, pairs, t4, hdr, hscC, htgC, hpc⟩ :=
    draws_true H (blockT3 H t3 fold.sum gens) (ascii "b6b-w2-bat-weights") fold.sum gens
  obtain ⟨hpfst, htgK⟩ := draws_target_toK H U hU _ _ _ gens true sc dtarget pairs t4 hdr
  have hposDom : ∀ p ∈ pairs, p.1 < G.a.domain := by
    intro p hp
    have hm : p.1 ∈ pairs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
    rw [hpfst, hfst] at hm
    exact hposlt _ hm
  obtain ⟨w, hw⟩ := ZK60.Lib.SegmentRun.JTowerSound.LaterHw.gw_some nttLog G.a G.uWords G.w2 pairs GO.ntt
    (by have := GO.sw.carryLe; rw [hmw, hsw, hsp] at this; show G.a.width + G.a.pads + G.uWords + G.a.pads ≤ _; omega)
    hposDom
  obtain ⟨hwlen, hwc, -⟩ := dotK_generatorWeights U nttLog G.a G.uWords G.w2 pairs w hw hpc
  -- the verifier's first rung
  set b2 : Batch := ⟨G.w2.rows, G.w2.width, firstW G.a w ts sc eps fold.point, dtarget, t4, true⟩ with hb2
  have hfj : firstBlockReplayR lr H tags G kOpen nttLog true claims anchor ws ca.oracle.root ch.oracle.root
      ⟨o.root, ⟨sum0, words⟩, cols⟩ = some b2 := by
    obtain ⟨c2', hfr0⟩ := TowerFoldEnd.foldRounds_coeff_free H words [] _ tr _ [] _ _ _ _ hfr
    refine (firstBlockReplay_eq_some_iffR (lr := lr) H tags G kOpen nttLog true claims anchor ws _ _ _ _).mpr
      ⟨⟨Wa, Wh, Wau⟩, tgt, ts, hcb, hwl, ⟨FA.ck, FA.ckP, FA.padsW⟩,
        (canon_iff _).mpr (FoldTotal.maskCubeSum_canon _ _), eps, tr, hch', ⟨hepsC, Or.inl rfl⟩,
        fold.point, fold.sum, fold.tr, c2', hfr0, pos, t3, hidx, hcl'.symm, gens, hsc,
        firstBatchW_some H nttLog G.a G.uWords G.w2 _ _ eps fold.sum fold.point ts gens true sc dtarget pairs t4 w
          hdr hw⟩
  -- the W2 batch is true
  have hmW : s.width + s.pads + (1 + 2 * fold.point.length) ≤ w.length := by
    rw [hwlen, hptl]
    have := GO.sw.carryLe
    rw [hsw, hsp, union_maskWords] at this
    show G.a.width + G.a.pads + (1 + 2 * s.rowVars) ≤ _
    rw [show 1 + 2 * s.rowVars = G.uWords from rfl]
    omega
  have hFWl : (firstW G.a w ts sc eps fold.point).length = G.w2.rows * G.w2.width := by
    rw [← union_firstW, firstW_length _ _ _ _ _ _ hmW, hwlen]
  have hYl : (fold.data ++ fold.pads ++ u ++ coins.unusedWords).length = G.w2.rows * G.w2.width := by
    rw [List.length_append, hcarryL]
    exact SC.unused
  have hholds : dot (firstW G.a w ts sc eps fold.point) (fold.data ++ fold.pads ++ u ++ coins.unusedWords) = dtarget := by
    obtain ⟨hdK, hdC⟩ := ZK60.B6b.TowerExec.toK_dot U hU (firstW G.a w ts sc eps fold.point)
      (fold.data ++ fold.pads ++ u ++ coins.unusedWords) (by rw [hFWl, hYl])
    apply Fp2.toK_injective U hU hdC htgC
    rw [hdK]
    change dotK U (firstW G.a w ts sc eps fold.point)
      (fun i => ((fold.data ++ fold.pads ++ u ++ coins.unusedWords).getD i Fp2.zero).toK U) = _
    rw [← union_firstW, dotK_firstW_later U hU s ts coeff hiw (fun t ht => (hTO t ht).2.1) w
      fold.point sc eps hwc hptl hptc GO.powGe hmW (by omega) hscC]
    have hS : fold.sum.toK U = eps.toK U * (dot fold.coeff fold.data).toK U +
        uPre (fun j => (u.getD j Fp2.zero).toK U) (fun j => (fold.point.getD j Fp2.zero).toK U)
          fold.point.length := by
      rw [hsumK K U hU]
      congr 1
      refine uPre_congr _ _ _ _ _ (fun j hj => ?_) (fun _ _ => rfl)
      have hj' : j < G.uWords := by
        rw [← hmw]
        show j < 1 + 2 * s.rowVars
        rw [← hptl]
        exact hj
      rw [take_getD_b _ _ _ hj']
    have hw' : generatorWeights nttLog s s.maskWords G.w2 pairs = some w := by
      rw [union_gw]
      exact hw
    have key := later_next_K U hU s G.w2 nttLog D Pd u coeff fold.point coins.unusedWords w pairs gens sc eps
      fold.sum dtarget hdl hpl hul2 hcl hDc hPc hccK hptl GO.powGe (by rw [hmw]; exact GO.maskW) GO.widthLt
      (by rw [← hcoef, ← hdat]; exact hS) hw' hpc hscC hpfst (fun g hg => hrd g hg) htgK
    rw [← hdat, ← hpads] at key
    exact key
  refine ⟨trial, parent, ws, tgt, ts, coeff, _, fold, next.source, next, pos, t3, cols, b2, hUW, hbind, hcb, hiw,
    hpf, hpack, hCS, hidx, hoa, hfj, hco, ⟨rfl, rfl, hFWl, ?_, rfl, hholds⟩⟩
  have hcw := firstW_canon s w ts sc eps fold.point hwc
  rw [union_firstW] at hcw
  exact hcw

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerFirstBlock`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerFirstBlock.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerFirstBlock.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerFirstBlockR
