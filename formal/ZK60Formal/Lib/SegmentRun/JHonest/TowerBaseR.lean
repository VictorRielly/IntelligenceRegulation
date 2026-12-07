/-
Tower completeness at any Merkle leaf rule, part 6: `TowerBase` with the leaf generic.

On a TRUE batch over a one-row W4 source committed by `commitRowsWithR lr`, with shaped BASE coins, the
leaf-generic BASE prover `proveBaseLineR lr` returns and `verifyBaseR lr` accepts (`proveBaseLine_completeR`).

Each statement and proof here is its `TowerBase` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerBase` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBase
import ZK60Formal.Lib.SegmentRun.JHonest.TowerLaterR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBaseR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerBase hiding nonVacuitySpec nonVacuity
open private getD_zipWith kAdjB tbH tbTags tbFp tbS tbSrc tbSalts tbCoins tbBatch tbCoinsOk tbBatchOk from
  ZK60Formal.Lib.SegmentRun.JHonest.TowerBase

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLaterK
open ZK60.Lib.SegmentRun.JHonest.TowerLater
open ZK60.Lib.SegmentRun.JHonest.TowerLaterR
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 2. `generator_at` -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

end K

/-! ## 3. The claim check -/

section K2

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

end K2

/-! ## 5. BASE's honest columns -/

section K3

variable {K : Type} [Field K]

end K3

/-- The two lanes of a one-row honest column, read as one `Fp2` word: the row's codeword. -/
theorem w4_wordR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (hrole : s.role = .w4 ∨ s.role = .baseMask)
    (hrows : s.rows = 1) (src : SourceRows) (salts : ℕ → Dig) (o : OracleData)
    (hc : commitRowsWithR lr H tags s s.maskWords src salts = some o) (F : BaseFacts s src) (q : ℕ)
    (hq : q < s.domain) :
    ∃ col, opening o q = some col ∧ authenticateR lr H tags s o.root q col = true ∧
      ∀ (K : Type) [Field K] [Algebra GF K] (U : K), U ^ 2 = algebraMap GF K 7 →
        (⟨col.words.getD 0 Fp.zero, col.words.getD 1 Fp.zero⟩ : Fp2).toK U = codeK U s q src.data src.pads := by
  obtain ⟨col, ho, ha, hw⟩ := honest_openingR (lr := lr) H tags s s.maskWords src salts o q hc hq
  refine ⟨col, ho, ha, fun K _ _ U hU => ?_⟩
  have hdc : ∀ x ∈ src.data, x.Canon := fun x hx => F.can x (List.mem_append_left _ hx)
  have hpc : ∀ x ∈ src.pads, x.Canon := fun x hx => F.can x (List.mem_append_right _ hx)
  rw [physicalRows_w4 s hrole, hrows, List.range_one, List.flatMap_singleton, rowOf_zero _ _ F.dl,
    rowOf_zero _ _ F.pl] at hw
  rw [hw]
  exact lanePair_toK U s src.data src.pads hdc hpc F.dl F.pl F.padsW (by have := F.dom; omega) F.cl q hq

/-- An authenticated column's words are canonical. -/
theorem auth_canonR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (q : ℕ) (c : Col)
    (h : authenticateR lr H tags s root q c = true) (i : ℕ) : (c.words.getD i Fp.zero).Canon := by
  simp only [authenticateR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hw := h.1.2
  by_cases hi : i < c.words.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have := hw _ (List.getElem_mem hi)
    unfold Fp.Canon
    rw [P64_toNat] at this
    exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    decide

/-- **One honest BASE column pair** opens, and passes BASE's column checks for any proof with the honest mask root
and responses. -/
theorem base_colR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .w4)
    (hrows : s.rows = 1)
    (src : SourceRows) (salts : ℕ → Dig) (dO : OracleData)
    (hc : commitRowsWithR lr H tags s s.maskWords src salts = some dO)
    (F : BaseFacts s src) (coins : BaseCoins) (C : BaseCoinsOk s coins) (mO : OracleData)
    (hmo : commitRowsWithR lr H tags (s.withRole .baseMask) (s.withRole .baseMask).maskWords
      ⟨coins.message, coins.pads, []⟩ coins.salts = some mO)
    (FM : BaseFacts (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩) (lam : Fp2) (q : ℕ) (hq : q < s.domain) :
    ∃ c, baseOpen dO mO q = some c ∧ ∀ p : BaseP, p.maskRoot = mO.root → p.msg = resp lam src.data coins.message →
      p.pads = resp lam src.pads coins.pads → baseColOkR lr H tags s dO.root p lam q c := by
  obtain ⟨dc, hdo, hda, hdK⟩ := w4_wordR (lr := lr) H tags s (Or.inl hrole) hrows src salts dO hc F q hq
  obtain ⟨mc, hmo', hma, hmK⟩ := w4_wordR (lr := lr) H tags (s.withRole .baseMask) (Or.inr rfl) hrows _ coins.salts mO hmo FM q hq
  refine ⟨⟨q, dc, mc⟩, by simp only [baseOpen, hdo, hmo', Option.bind_some], fun p hpr hpm hpp => ?_⟩
  have hDc : ∀ x ∈ src.data, x.Canon := fun x hx => F.can x (List.mem_append_left _ hx)
  have hPc : ∀ x ∈ src.pads, x.Canon := fun x hx => F.can x (List.mem_append_right _ hx)
  have hMc : ∀ x ∈ coins.message, x.Canon := fun x hx => C.canon x (List.mem_append_left _ hx)
  have hMPc : ∀ x ∈ coins.pads, x.Canon := fun x hx => C.canon x (List.mem_append_right _ hx)
  have hml : p.msg.length = s.width := by rw [hpm]; exact resp_length _ _ _ _ F.dl C.msg
  have hpl : p.pads.length = s.pads := by rw [hpp]; exact resp_length _ _ _ _ F.pl C.pads
  have hcan : (p.msg ++ p.pads).all canon = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [canon_iff]
    rcases List.mem_append.mp hx with h | h
    · rw [hpm] at h
      exact resp_canon _ _ _ x h
    · rw [hpp] at h
      exact resp_canon _ _ _ x h
  obtain ⟨r, hr⟩ := generatorAt_some p.msg p.pads s.codeLog q (by rw [hml]; exact F.pow)
    (by intro h; rw [h] at hpl; have := F.ck; have := F.ckP; simp at hpl; omega)
    (by rw [hml, hpl]; exact F.dom) hq F.cl hcan
  refine ⟨⟨rfl, hda, by rw [hpr]; exact hma⟩, r, hr, ?_⟩
  obtain ⟨K, _, _, U, hU⟩ := kAdjB
  obtain ⟨hrK, hrC⟩ := generatorAt_encCo U p.msg p.pads s.codeLog q r hr
  have hmC : (BaseCol.m ⟨q, dc, mc⟩).Canon :=
    ⟨auth_canonR (lr := lr) H tags _ _ q mc hma 0, auth_canonR (lr := lr) H tags _ _ q mc hma 1⟩
  apply Fp2.toK_injective U hU (Fp2.canon_add _ _) hrC
  have hdK' : (BaseCol.d ⟨q, dc, mc⟩).toK U = codeK U s q src.data src.pads := hdK K U hU
  have hmK' : (BaseCol.m ⟨q, dc, mc⟩).toK U = codeK U (s.withRole .baseMask) q coins.message coins.pads :=
    hmK K U hU
  rw [hrK, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hmC, Fp2.toK_mul U hU, hdK', hmK', hml, hpl,
    encCo_congrL _ _ _ _ _
      (fun i => (coins.message.getD i Fp2.zero).toK U + (src.data.getD i Fp2.zero).toK U * lam.toK U) _
      (fun j => (coins.pads.getD j Fp2.zero).toK U + (src.pads.getD j Fp2.zero).toK U * lam.toK U)
      (fun i hi => by rw [hpm]; exact resp_getD U hU lam _ _ _ F.dl C.msg hDc hMc i hi)
      (fun j hj => by rw [hpp]; exact resp_getD U hU lam _ _ _ F.pl C.pads hPc hMPc j hj), encCo_lin]
  unfold codeK
  dsimp only [Shp.withRole]

theorem base_colsR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .w4)
    (hrows : s.rows = 1)
    (src : SourceRows) (salts : ℕ → Dig) (dO : OracleData)
    (hc : commitRowsWithR lr H tags s s.maskWords src salts = some dO)
    (F : BaseFacts s src) (coins : BaseCoins) (C : BaseCoinsOk s coins) (mO : OracleData)
    (hmo : commitRowsWithR lr H tags (s.withRole .baseMask) (s.withRole .baseMask).maskWords
      ⟨coins.message, coins.pads, []⟩ coins.salts = some mO)
    (FM : BaseFacts (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩) (lam : Fp2) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < s.domain) →
      ∃ cols, pos.mapM (baseOpen dO mO) = some cols ∧ cols.length = pos.length ∧
        ∀ p : BaseP, p.maskRoot = mO.root → p.msg = resp lam src.data coins.message →
          p.pads = resp lam src.pads coins.pads → ∀ x ∈ List.zip pos cols, baseColOkR lr H tags s dO.root p lam x.1 x.2
  | [], _ => ⟨[], rfl, rfl, fun _ _ _ _ _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨c, hc1, hc2⟩ := base_colR (lr := lr) H tags s hrole hrows src salts dO hc F coins C mO hmo FM lam q
      (hq q List.mem_cons_self)
    obtain ⟨cols, h1, h2, h3⟩ := base_colsR (lr := lr) H tags s hrole hrows src salts dO hc F coins C mO hmo FM lam pos
      (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨c :: cols, mapM_cons_some _ _ _ _ _ hc1 h1, by simp [h2], fun p hpr hpm hpp x hx => ?_⟩
    rw [List.zip_cons_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc2 p hpr hpm hpp
    · exact h3 p hpr hpm hpp x hx'

/-! ## 6. BASE is complete -/

/-- **BASE is complete.** On a true incoming batch over an honestly committed W4 source (one row), with well-shaped
BASE mask coins, `proveBaseLineR` returns, and `verifyBaseR` accepts its proof with the returned terminal transcript. -/
theorem proveBaseLine_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (data : Committed)
    (salts : ℕ → Dig)
    (batch : Batch) (coins : BaseCoins) (hrole : s.role = .w4) (hrows : s.rows = 1) (C : BaseCoinsOk s coins)
    (hc : commitRowsR lr H tags s data.source salts = some data.oracle) (B : TrueBatch s data.source.data batch) :
    ∃ proof endTr, proveBaseLineR lr H tags s data batch coins = some (proof, endTr) ∧
      verifyBaseR lr H tags s data.oracle.root batch proof = some endTr := by
  obtain ⟨K, _, _, U, hU⟩ := kAdjB
  have hsh : data.oracle.shape = s := (commitRowsWith_rowsR (lr := lr) H tags s _ _ _ _ hc).2
  have F := baseFacts_of s (Or.inl hrole) hrows _ data.source (commitRowsWith_okR (lr := lr) H tags _ _ _ _ _ hc)
  have hDc : ∀ x ∈ data.source.data, x.Canon := fun x hx => F.can x (List.mem_append_left _ hx)
  have hMc : ∀ x ∈ coins.message, x.Canon := fun x hx => C.canon x (List.mem_append_left _ hx)
  have hwl : batch.weights.length = s.width := by rw [B.len, hrows, Nat.one_mul]
  have hmrow := mask_rowsOk s data.source F hrows (s.withRole .baseMask).maskWords coins C
  obtain ⟨mo, hmo, -, -⟩ := commitRowsWith_totalR (lr := lr) H tags (s.withRole .baseMask) (s.withRole .baseMask).maskWords
    ⟨coins.message, coins.pads, []⟩ coins.salts hmrow (fun h => by simp [Shp.withRole] at h)
  have FM := baseFacts_of (s.withRole .baseMask) (Or.inr rfl) hrows _ _ hmrow
  rcases hch : ((((batch.tr.absorb H (ascii "b6b-base-geometry") s.bytes).absorb H (ascii "b6b-base-data-root")
      data.oracle.root.toList).absorb H (ascii "b6b-base-independent-mask-root") mo.root.toList).absorbFp2 H
      (ascii "b6b-base-targets") [batch.target, dot batch.weights coins.message]).challengeFp2 H with ⟨lam, t1⟩
  obtain ⟨pos, t3, hidx, -, hposlt, -⟩ := TowerTotal.challengeIndices_pow2_total H
    ((t1.absorbFp2 H (ascii "b6b-base-masked-message") (resp lam data.source.data coins.message)).absorbFp2 H
      (ascii "b6b-base-masked-pads") (resp lam data.source.pads coins.pads)) s.checks s.codeLog
  obtain ⟨cols, hcols, hcl, hcok⟩ := base_colsR (lr := lr) H tags s hrole hrows data.source salts data.oracle hc F coins C mo hmo
    FM lam pos hposlt
  set proof : BaseP := ⟨mo.root, dot batch.weights coins.message, resp lam data.source.data coins.message,
    resp lam data.source.pads coins.pads, cols⟩ with hproof
  have hver : verifyBaseR lr H tags s data.oracle.root batch proof = some t3 := by
    refine (verifyBase_eq_some_iffR (lr := lr) H tags s data.oracle.root batch proof t3).mpr
      ⟨⟨hrole, hrows, B.rows.trans hrows, B.width, hwl⟩,
        (canon_iff _).mpr (ZK60.B6b.TowerExec.toK_dot U hU batch.weights coins.message (by rw [hwl, C.msg])).2,
        lam, t1, pos, ?_, ⟨resp_length _ _ _ _ F.dl C.msg, resp_length _ _ _ _ F.pl C.pads⟩, ?_, hidx, hcl.symm, ?_,
        hcok proof rfl rfl rfl⟩
    · rw [B.zero, (TowerTotal.drawField_true_total H _).1]
      exact congrArg some hch
    · rw [List.all_eq_true]
      intro x hx
      rw [canon_iff]
      rcases List.mem_append.mp hx with h | h
      · exact resp_canon _ _ _ x h
      · exact resp_canon _ _ _ x h
    · apply Fp2.toK_injective U hU (Fp2.canon_add _ _)
        (ZK60.B6b.TowerExec.toK_dot U hU batch.weights _ (by rw [hwl, resp_length _ _ _ _ F.dl C.msg])).2
      show ((dot batch.weights coins.message).add (batch.target.mul lam)).toK U =
        (dot batch.weights (resp lam data.source.data coins.message)).toK U
      rw [Fp2.toK_add U _ _ (ZK60.B6b.TowerExec.toK_dot U hU batch.weights coins.message (by rw [hwl, C.msg])).2
          (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
        dot_response U hU lam batch.weights data.source.data coins.message s.width hwl F.dl C.msg hDc hMc, ← B.holds]
      ring
  refine ⟨proof, t3, ?_, hver⟩
  have hG1 : data.oracle.shape = s ∧ s.role = .w4 ∧ s.rows = 1 ∧ batch.rows = 1 ∧ batch.width = s.width ∧
      batch.weights.length = s.width ∧ data.source.data.length = s.width ∧ data.source.pads.length = s.pads :=
    ⟨hsh, hrole, hrows, B.rows.trans hrows, B.width, hwl, F.dl, F.pl⟩
  have hmaskC : commitSourceR lr H tags (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩ coins.salts =
      some ⟨⟨coins.message, coins.pads, []⟩, mo⟩ := by
    simp only [commitSourceR, commitRowsR]
    rw [hmo]
    rfl
  have hd : drawField H ((((batch.tr.absorb H (ascii "b6b-base-geometry") s.bytes).absorb H
      (ascii "b6b-base-data-root") data.oracle.root.toList).absorb H (ascii "b6b-base-independent-mask-root")
      mo.root.toList).absorbFp2 H (ascii "b6b-base-targets") [batch.target, dot batch.weights coins.message])
      batch.allowZero = some (lam, t1) := by
    rw [B.zero, (TowerTotal.drawField_true_total H _).1]
    exact congrArg some hch
  have hidx' : ((t1.absorbFp2 H (ascii "b6b-base-masked-message")
      (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message)).absorbFp2
      H (ascii "b6b-base-masked-pads") (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads)
      ).challengeIndices H s.checks s.domain = some (pos, t3) := hidx
  have hver' : verifyBaseR lr H tags s data.oracle.root batch ⟨mo.root, dot batch.weights coins.message,
      List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message,
      List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads, cols⟩ = some t3 := hver
  unfold proveBaseLineR
  simp only [guard, if_pos hG1, if_pos B.holds, Option.bind_eq_bind, Option.bind_some, pure]
  rw [hmaskC]
  simp only [Option.bind_some]
  rw [hd]
  simp only [Option.bind_some]
  rw [hidx']
  simp only [Option.bind_some]
  rw [hcols]
  simp only [Option.bind_some]
  rw [hver']
  rfl

/-! ## 7. Non-vacuity: a concrete BASE on which every premise holds, and the honest prover returns -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Committed
  premises c := c.source = tbSrc ∧ commitRowsR lrV2 tbH tbTags tbS c.source tbSalts = some c.oracle ∧ tbS.role = .w4 ∧
    tbS.rows = 1 ∧ BaseCoinsOk tbS tbCoins ∧ TrueBatch tbS c.source.data tbBatch
  honestAccepts c := (proveBaseLineR lrV2 tbH tbTags tbS c tbBatch tbCoins).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨o, ho, -, -⟩ := commitRowsWith_totalR (lr := lrV2) tbH tbTags tbS tbS.maskWords tbSrc tbSalts (by decide)
    (fun _ => by decide)
  have hp : nonVacuitySpec.premises ⟨tbSrc, o⟩ := ⟨rfl, ho, rfl, rfl, tbCoinsOk, tbBatchOk⟩
  refine ⟨⟨tbSrc, o⟩, hp, ?_⟩
  obtain ⟨proof, endTr, hpl, -⟩ := proveBaseLine_completeR (lr := lrV2) tbH tbTags tbS ⟨tbSrc, o⟩ tbSalts tbBatch tbCoins rfl rfl
    tbCoinsOk ho tbBatchOk
  show (proveBaseLineR lrV2 tbH tbTags tbS ⟨tbSrc, o⟩ tbBatch tbCoins).isSome = true
  rw [hpl]
  rfl

end ZK60.Lib.SegmentRun.JHonest.TowerBaseR
