/-
Tower completeness at any Merkle leaf rule, part 8: `TowerFirstJoint` with the leaf generic.

On a keyed outer transcript, a J source committed by `commitRowsWithR lr`, well-formed TRUE sites and
shaped first-switch coins, every step of the leaf-generic joint prover up to `firstJointR lr` returns, W2 is committed by
`commitRowsWithR lr`, and the W2 batch is TRUE (`jointFirst_completeR`).

Each statement and proof here is its `TowerFirstJoint` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerFirstJoint` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJoint
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJColR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerFirstJointR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJoint hiding nonVacuitySpec nonVacuity
open private kAdjJ take_getD' from ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJoint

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
open ZK60.Lib.SegmentRun.JHonest.TowerLater (SrcFacts SwitchCoinsOk TrueBatch draws_true)
open ZK60.Lib.SegmentRun.JHonest.TowerLaterR (commitRowsWith_okR)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstK
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJColR
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (SitesWellFormed ClaimsWellFormed TermOk TowerClaimsTrue)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext (uPre_congr)
open ZK60.Lib.SegmentRun.JTower (firstW)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (firstW_length firstW_canon)
open private openAt afterSwitch from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 2. J's first rung -/

/-- **J's first rung is complete.** On a keyed outer transcript, an honestly committed J source, well-formed sites
TRUE about the source, J's first-rung geometry and well-shaped first-switch coins: every step of the honest prover up
to the first rung returns, the W2 source is honestly committed, `firstJointR` accepts the rung with a W2 batch, and
that batch is TRUE for W2's committed data. -/
theorem jointFirst_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (G : JointFirstGeoOk C)
    (source : Committed) (salts : ℕ → Dig)
    (hc : commitRowsR lr H tags C.geo.src source.source salts = some source.oracle)
    (sites : List SiteJ) (W : SitesWellFormed C sites)
    (T : TowerClaimsTrue C.geo.src source.source.data 0 (sites.map fun c => (c.terms, c.value)))
    (coins : SwitchCoins) (SC : SwitchCoinsOk ⟨C.geo.src, C.geo.later.w2⟩ coins)
    (outer : Tr) (hk : outer.key.isSome = true) :
    ∃ trial child ws tgt ts coeff fp fold w2 pos t3 cols b2,
      bindJoint H C.kJoint C.geo C.evalSites outer source.oracle.root sites = some (trial, child, ws) ∧
      claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws =
        some (tgt, ts) ∧
      initialWeights C.geo.src ts = some coeff ∧
      ProverFold.proveMaskedFold H C.geo.src coeff source.source.data source.source.pads
        (source.source.u.take C.geo.src.maskWords) (jointStart H child tgt) = some (fp, fold) ∧
      afterSwitchR lr H tags source C.geo.later.w2 fold coins = some w2 ∧
      (fold.tr.absorb H (ascii "joint-classifier-w2-root-before-source-columns") w2.oracle.root.toList).challengeIndices
        H C.geo.src.checks C.geo.src.domain = some (pos, t3) ∧
      openAt source pos = some cols ∧
      firstJointR lr H tags C sites child ws source.oracle.root ⟨w2.oracle.root, fp, cols⟩ = some b2 ∧
      commitRowsR lr H tags C.geo.later.w2 w2.source coins.salts = some w2.oracle ∧
      TrueBatch C.geo.later.w2 w2.source.data b2 := by
  obtain ⟨K, _, _, U, hU⟩ := kAdjJ
  have hsh : source.oracle.shape = C.geo.src := (commitRowsWith_rowsR (lr := lr) H tags C.geo.src _ _ _ _ hc).2
  obtain ⟨F, hb⟩ := jsrcFacts_of C.geo.src G.role source.source (commitRowsWith_okR (lr := lr) H tags _ _ _ _ _ hc)
  have hDc : ∀ x ∈ source.source.data, x.Canon := fun x hx =>
    F.can x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hPc : ∀ x ∈ source.source.pads, x.Canon := fun x hx =>
    F.can x (List.mem_append_left _ (List.mem_append_right _ hx))
  have huc : ∀ x ∈ source.source.u, x.Canon := fun x hx => F.can x (List.mem_append_right _ hx)
  obtain ⟨Wne, Wlen, Wsite, Wcl⟩ := W
  -- the bind
  have hsites : ∀ p ∈ sites.zipIdx, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true := by
    intro p hp
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
    obtain ⟨h1, h2⟩ := Wsite p.2 hlt
    rw [heq] at h1 h2
    have hmem : p.1 ∈ sites := heq ▸ List.getElem_mem hlt
    exact ⟨h1, h2, (Wcl (p.1.terms, p.1.value) (List.mem_map_of_mem (f := fun c : SiteJ => (c.terms, c.value)) hmem)).1⟩
  obtain ⟨trial, child, ws, hbind, hwsl, hwsc, -⟩ :=
    TowerTotal.bindJoint_total H C.kJoint C.geo C.evalSites outer source.oracle.root sites hk Wlen hsites
  -- the claim batch and the dense weights
  have hgrW : ∀ gr ∈ [(0, sites.map fun c => (c.terms, c.value))], ClaimsWellFormed C.geo.src gr.1 gr.2 := by
    intro gr hgr
    rw [List.mem_singleton] at hgr
    subst hgr
    exact Wcl
  obtain ⟨tgt, ts, hcb, -⟩ := TowerTotal.claimBatch_true_total C.geo.src.rowVars C.geo.src.width
    [(0, sites.map fun c => (c.terms, c.value))] ws G.maskW (by simp [hwsl, Wlen])
    (fun gr hgr c hc' => (hgrW gr hgr c hc').1) hwsc
    (fun gr hgr c hc' m hm pt hpt => (((hgrW gr hgr c hc').2 m hm).2.2 pt hpt).1)
  obtain ⟨-, hts⟩ := claimBatch_eq _ _ _ _ _ _ _ hcb
  have hTO := batch_terms_ok C.geo.src _ ws hgrW
  rw [← hts] at hTO
  obtain ⟨coeff, hiw, hcl, hcc⟩ := TowerTotal.initialWeights_total C.geo.src ts (fun t ht => (hTO t ht).1)
  have hccK : ∀ x ∈ coeff, x.Canon := fun x hx => (canon_iff x).mp (hcc x hx)
  obtain ⟨hdot, -⟩ := claimBatch_true U hU C.geo.src source.source.data F.dl _ _ _ _ ws tgt ts hcb
    (fun gr hgr => by rw [List.mem_singleton] at hgr; subst hgr; exact T) coeff hiw
  -- the fold
  have hul' : (source.source.u.take C.geo.src.maskWords).length = C.geo.src.maskWords := by
    rw [List.length_take, F.ul]
    omega
  have hmwv : C.geo.src.maskWords = 1 + 2 * C.geo.src.rowVars := rfl
  rcases hch : ((child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
      (ascii "joint-classifier-fold-mask-sum")
      [maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords)]).challengeFp2 H with ⟨eps, tr⟩
  have hStart : jointStart H child tgt (maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords))
      = some (eps, (maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords)).add (eps.mul tgt), tr) := by
    dsimp only [jointStart]
    rw [(TowerTotal.drawField_true_total H _).1, hch]
    rfl
  have hTarget : (maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords)).add (eps.mul tgt) =
      (eps.mul (dot coeff source.source.data)).add
        (maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords)) := by
    rw [hdot]
    apply Fp2.toK_injective U hU (Fp2.canon_add _ _) (Fp2.canon_add _ _)
    rw [Fp2.toK_add U _ _ (FoldTotal.maskCubeSum_canon _ _) (Fp2.canon_mul _ _),
      Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (FoldTotal.maskCubeSum_canon _ _)]
    ring
  have hCan : (coeff ++ source.source.data ++ source.source.pads ++ source.source.u.take C.geo.src.maskWords).all
      canon = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [canon_iff]
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hccK x hx
    · exact hDc x hx
    · exact hPc x hx
    · exact huc x (List.mem_of_mem_take hx)
  obtain ⟨words, fold, hpf, hwl, hfr, hptl, hcoef, hdat, hpads, hdl, hpl, hfc, -, -, hsumK⟩ :=
    TowerFoldEnd.proveMaskedFold_end H C.geo.src coeff source.source.data source.source.pads
      (source.source.u.take C.geo.src.maskWords) (jointStart H child tgt) G.rows
      (by have := F.w2; omega) (by have := F.ck; have := F.ckP; omega) G.powGe G.powLt hcl F.dl F.pl hul' hCan
      eps _ tr hStart hTarget
  have hptc : ∀ x ∈ fold.point, x.Canon := by
    obtain ⟨xs, hxs, -, hxc, -⟩ := foldRounds_coeff H words [] _ tr _ _ _ _ _ hfr
    rw [hxs, List.nil_append]
    exact hxc
  -- the switch and W2's commitment
  have hfdc : ∀ x ∈ fold.data ++ fold.pads, x.Canon := fun x hx => (canon_iff x).mp (List.all_eq_true.mp hfc x hx)
  have hcarryL : (fold.data ++ fold.pads ++ source.source.u).length =
      C.geo.src.width + C.geo.src.pads + (C.geo.src.maskWords + C.geo.src.pads) := by
    rw [List.length_append, List.length_append, hdl, hpl, F.ul]
  have hcarryC : ∀ x ∈ fold.data ++ fold.pads ++ source.source.u, x.Canon := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hfdc x h
    · exact huc x h
  have hrow := first_switch_rowsOk C.geo.src C.geo.later.w2 G.sw coins SC _ hcarryL hcarryC
  have hpack := TowerTotal.switchPack_total C.geo.src C.geo.later.w2 fold source.source.u coins hdl hpl F.ul
    (by rw [hcarryL]; exact G.sw.carryLe) (by rw [hcarryL]; exact G.sw.carryGt) hrow
  obtain ⟨o, hco, -, -⟩ := commitRowsWith_totalR (lr := lr) H tags C.geo.later.w2 C.geo.later.w2.maskWords
    ⟨fold.data ++ fold.pads ++ source.source.u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ coins.salts hrow
    (fun _ => G.sw.nxtMask)
  set next : Committed :=
    ⟨⟨fold.data ++ fold.pads ++ source.source.u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩, o⟩ with hnext
  have hAS : afterSwitchR lr H tags source C.geo.later.w2 fold coins = some next := by
    unfold afterSwitchR
    rw [hsh, hpack]
    simp only [Option.bind_eq_bind, Option.bind_some, commitSourceR, commitRowsR]
    rw [hco]
    rfl
  -- the positions and the opened columns
  obtain ⟨pos, t3, hidx, -, hposlt, -⟩ := TowerTotal.challengeIndices_pow2_total H
    (fold.tr.absorb H (ascii "joint-classifier-w2-root-before-source-columns") o.root.toList) C.geo.src.checks
    C.geo.src.codeLog
  obtain ⟨cols, gens, hoa, hcl', hsc, hfst, hrd⟩ :=
    joint_colsR (lr := lr) U hU H tags C.geo.src G.role source salts hc F hb G.maskW fold.point hptc pos hposlt
  -- the batching draws and the generator weights
  obtain ⟨sc, dtarget, pairs, t4, hdr, hscC, htgC, hpc⟩ :=
    draws_true H (jointT3 H t3 fold.sum gens) (ascii "joint-classifier-w2-bat-weights") fold.sum gens
  obtain ⟨hpfst, htgK⟩ := draws_target_toK H U hU _ _ _ gens true sc dtarget pairs t4 hdr
  have hposDom : ∀ p ∈ pairs, p.1 < C.geo.src.domain := by
    intro p hp
    have hm : p.1 ∈ pairs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
    rw [hpfst, hfst] at hm
    exact hposlt _ hm
  obtain ⟨w, hw⟩ := ZK60.Lib.SegmentRun.JTowerSound.LaterHw.gw_some C.nttLog C.geo.src C.geo.src.maskWords
    C.geo.later.w2 pairs G.ntt (by have := G.sw.carryLe; omega) hposDom
  obtain ⟨hwlen, hwc, -⟩ := dotK_generatorWeights U C.nttLog C.geo.src C.geo.src.maskWords C.geo.later.w2 pairs w hw hpc
  -- the verifier's first rung
  set b2 : Batch := ⟨C.geo.later.w2.rows, C.geo.later.w2.width, firstW C.geo.src w ts sc eps fold.point, dtarget, t4,
    true⟩ with hb2
  have hfj : firstJointR lr H tags C sites child ws source.oracle.root
      ⟨o.root, ⟨maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords), words⟩, cols⟩ = some b2 := by
    obtain ⟨c2', hfr0⟩ := TowerFoldEnd.foldRounds_coeff_free H words [] _ tr _ [] _ _ _ _ hfr
    refine (firstJoint_eq_some_iffR (lr := lr) H tags C sites child ws _ _ _).mpr ⟨Wne, tgt, ts, hcb, hwl,
      (canon_iff _).mpr (FoldTotal.maskCubeSum_canon _ _), eps, tr, ?_, fold.point, fold.sum, fold.tr, c2', hfr0,
      pos, t3, hidx, hcl'.symm, gens, hsc, firstBatchW_some H C.nttLog C.geo.src C.geo.src.maskWords C.geo.later.w2
        _ _ eps fold.sum fold.point ts gens true sc dtarget pairs t4 w hdr hw⟩
    rw [(TowerTotal.drawField_true_total H _).1]
    exact congrArg some hch
  -- the W2 batch is true
  have hmW : C.geo.src.width + C.geo.src.pads + (1 + 2 * fold.point.length) ≤ w.length := by
    rw [hwlen, hptl, ← hmwv]
    have := G.sw.carryLe
    omega
  have hFWl : (firstW C.geo.src w ts sc eps fold.point).length = C.geo.later.w2.rows * C.geo.later.w2.width := by
    rw [firstW_length _ _ _ _ _ _ hmW, hwlen]
  have hYl : (fold.data ++ fold.pads ++ source.source.u ++ coins.unusedWords).length =
      C.geo.later.w2.rows * C.geo.later.w2.width := by
    rw [List.length_append, hcarryL]
    exact SC.unused
  have hholds : dot (firstW C.geo.src w ts sc eps fold.point)
      (fold.data ++ fold.pads ++ source.source.u ++ coins.unusedWords) = dtarget := by
    obtain ⟨hdK, hdC⟩ := ZK60.B6b.TowerExec.toK_dot U hU (firstW C.geo.src w ts sc eps fold.point)
      (fold.data ++ fold.pads ++ source.source.u ++ coins.unusedWords) (by rw [hFWl, hYl])
    apply Fp2.toK_injective U hU hdC htgC
    rw [hdK]
    change dotK U (firstW C.geo.src w ts sc eps fold.point)
      (fun i => ((fold.data ++ fold.pads ++ source.source.u ++ coins.unusedWords).getD i Fp2.zero).toK U) = _
    rw [dotK_firstW_later U hU C.geo.src ts coeff hiw (fun t ht => (hTO t ht).2.1) w
      fold.point sc eps hwc hptl hptc G.powGe hmW (by omega) hscC]
    have hS : fold.sum.toK U = eps.toK U * (dot fold.coeff fold.data).toK U +
        uPre (fun j => (source.source.u.getD j Fp2.zero).toK U) (fun j => (fold.point.getD j Fp2.zero).toK U)
          fold.point.length := by
      rw [hsumK K U hU]
      congr 1
      refine uPre_congr _ _ _ _ _ (fun j hj => ?_) (fun _ _ => rfl)
      have hj' : j < C.geo.src.maskWords := by rw [hmwv, ← hptl]; exact hj
      rw [take_getD' _ _ _ hj']
    have key := later_next_K U hU C.geo.src C.geo.later.w2 C.nttLog source.source.data source.source.pads
      source.source.u coeff fold.point coins.unusedWords w pairs gens sc eps fold.sum dtarget F.dl F.pl F.ul hcl hDc
      hPc hccK hptl G.powGe G.maskW G.widthLt (by rw [← hcoef, ← hdat]; exact hS) hw hpc hscC hpfst
      (fun g hg => hrd g hg) htgK
    rw [← hdat, ← hpads] at key
    exact key
  exact ⟨trial, child, ws, tgt, ts, coeff, _, fold, next, pos, t3, cols, b2, hbind, hcb, hiw, hpf, hAS, hidx, hoa,
    hfj, hco, ⟨rfl, rfl, hFWl, firstW_canon _ _ _ _ _ _ hwc, rfl, hholds⟩⟩

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerFirstJoint`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerFirstJoint.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerFirstJoint.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerFirstJointR
