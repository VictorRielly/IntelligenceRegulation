/-
D63 Item (7), Wave 4B-part1 (`HonestShieldU1ZKCountShape.lean`):
W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, depth `15`, `Q = 280`,
`A = 2504`, `H = 2606`, `shdU1_runDomain`) pure `v`-only refusal invariance and 112-tree unopened-leaf
salt invariance for `shdU1_runFixedProg`:
1. **Generalized `nQ`-parametric `openingAuditFixedProg` lemmas**:
   - `openingAuditFixedProg_res_spec_nQ` and `openingAuditFixedProg_res_eq_of_salts_nQ`
     (supporting both `Q = 256 / 64` and W16R2's `Q = 280 / 70` cleanly).
2. **Pure `v`-only refusal invariance (`shdU1RunRefused`)**:
   - `incSegFixedU1Prog_ptLen`, `blkSegFixedU1Prog_ptLen`, `blkChainFixedU1Prog_ptLen`,
     `outcSegFixedU1Prog_ptLen`.
   - `SegShapeRelU1`, `ChainShapeRelU1`, `OutcShapeRelU1` (at depth `15`).
   - `incSegFixedU1Prog_shape_indep`, `blkSegFixedU1Prog_shape_indep` (including W16R2's
     `blkU1AlphaBad` and `shdU1_blkOpenGeomA/H` + `shdP_bndOpenGeom`), `blkChainFixedU1Prog_shape_indep`,
     `outcSegFixedU1Prog_shape_indep` (verdict-independent `outcDefine` tab shapes via `shdU1Vo`).
   - `shdU1RunActiveOf`, `shdU1RunOutOf`, `shdU1RunActive`, `shdU1_runFixedProg_outOf_eq`,
     `shdU1_runFixedProg_active_indep`, `shdU1RunRefused`, `shdU1_runFixedProg_outOf_refused`,
     `not_shdU1RunRefused_active`.
3. **Unopened-leaf salt invariance across all 112 W16R2 Merkle trees**:
   - `shdU1_bndTableAt_setLeaf_rows_cols`, `shdU1_bndTableAt_salts_eq_leafSalt`,
     `incSegFixedU1Prog_res_setLeaf_eq`, `blkSegFixedU1Prog_res_setLeaf_eq`,
     `blkChainFixedU1Prog_res_setLeaf_eq`, `outcSegFixedU1Prog_res_setLeaf_eq`,
     and **`shdU1_runFixedProg_setLeaf_outOf`**.

Reuses ALL of Section 1 of `HonestShieldZKCountShape.lean` and all non-salt coin invariance /
leaf-salt matching lemmas of `HonestShieldU1ZKCoins.lean` verbatim!
Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldZKCountShape
import ZK60Formal.HonestShieldU1ZKFixedProg

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Finset ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun ZK60.ZKHonest
open ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Block (BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Hist Acc SlotDef SlotProof SlotRec Segment SegGeom
  HidingCanon labA labH labM labRows labLogCols labPbSlot labPbScalar labPbTerm)
open ZK60.Circuit (gP GF)

/-! ## 1. Generalized `nQ`-Parametric `openingAuditFixedProg` Lemmas (`Q = 256` & `Q = 280`) -/

section OpeningAuditNQ

/-- Generalized `openingAuditFixedProg` `.res` shape & canonicity specification for arbitrary `prm.nQ`
(covers both `Q = 256 / 64` and W16R2's `w16r2Prm` `Q = 280 / 70`). -/
theorem openingAuditFixedProg_res_spec_nQ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups nQ sqLen : ℕ)
    (hnn : prm.nn = 2 ^ depth) (hnQ : prm.nQ = nQ) (hsq : (nQ + 3) / 4 = sqLen)
    (h4 : nQ ≤ 4 * sqLen)
    (g : OpenGeom) (T : Table) (_hTrows : T.rows.length = rows)
    (hTlen : ∀ j, (T.cols j).length = rows) (hTcan : ∀ j, ∀ w ∈ T.cols j, w.Canon)
    (tree : MerkleLevels depth) (active hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) (o : Exec.Block.OpeningZk)
    (ho : ((openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree active hdrOk cl t).res H v base).1 = some o) :
    HidingCanon o
      ∧ o.groupVecs.length = nGroups
      ∧ (∀ gv ∈ o.groupVecs, gv.length = prm.n + prm.qPad)
      ∧ o.proxVec.length = prm.n + prm.qPad
      ∧ o.columns.length = nQ
      ∧ ∀ col ∈ o.columns, col.j < 2 ^ depth ∧ col.col.length = rows ∧ col.path.length = depth := by
  have hsq' : (prm.nQ + 3) / 4 = sqLen := by rw [hnQ, hsq]
  unfold openingAuditFixedProg at ho
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t),
    trChallengeFp2VecKeyed_res,
    PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows _),
    trChallengeFp2VecKeyed_res,
    PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ _),
    trAbsorbVecsFixed_res,
    PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _),
    trAbsorbFp2Keyed_res,
    PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1) (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _),
    trSqueezeVecKeyed_res] at ho
  simp only [PProg.res, hsq'] at ho
  split_ifs at ho with hp
  simp only [Option.some.injEq] at ho
  subst ho
  have hpre : (pGroups prm T (cl.map toZClaim)).length = nGroups := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  refine ⟨?_, by rw [List.length_map, groupRhosAux_length, hpre],
    fun vec hvec => by obtain ⟨rho, _, rfl⟩ := List.mem_map.mp hvec; exact (combVec_canon_len _ rho T.rows).1,
    (combVec_canon_len _ _ T.rows).1,
    by rw [List.length_map, hnQ, idxOf_length, List.length_map, List.length_range]; exact Nat.min_eq_left h4,
    fun col hcol => ?_⟩
  · refine ⟨fun vec hvec => ?_, (combVec_canon_len (prm.n + prm.qPad) _ T.rows).2, fun col hcol => ?_⟩
    · obtain ⟨rho, _, rfl⟩ := List.mem_map.mp hvec
      exact (combVec_canon_len (prm.n + prm.qPad) rho T.rows).2
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcol
      exact hTcan j
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hcol
    have hlt : j < 2 ^ depth := by
      rw [hnn, hnQ] at hj
      exact idxOf_lt (2 ^ depth) nQ (Nat.two_pow_pos depth) _ j hj
    exact ⟨hlt, hTlen j, merkleLevels_pathD_length tree j hlt⟩

/-- Generalized `openingAuditFixedProg` salt invariance for arbitrary `prm.nQ` (`256 / 64` or `280 / 70`):
`.res` is identical whenever `T₁, T₂` share `.rows`, `.cols`, and agree on `.salts` at every opened column! -/
theorem openingAuditFixedProg_res_eq_of_salts_nQ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups nQ sqLen : ℕ)
    (hnn : prm.nn = 2 ^ depth) (hnQ : prm.nQ = nQ) (hsq : (nQ + 3) / 4 = sqLen)
    (g : OpenGeom) (T₁ T₂ : Table) (hRows : T₁.rows = T₂.rows) (hCols : T₁.cols = T₂.cols)
    (tree : MerkleLevels depth) (active hdrOk : Bool) (cl : List Exec.Block.ZClaim)
    (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (hSalts : ∀ j ∈ idxOf (2 ^ depth) nQ ((List.range sqLen).map (fun k => v (base + nClaims + rows + nGroups + 1 + k))),
      T₁.salts j = T₂.salts j) :
    (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₁ tree active hdrOk cl t).res H v base
      = (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₂ tree active hdrOk cl t).res H v base := by
  unfold openingAuditFixedProg
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ t), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key _ _ _), trAbsorbVecsFixed_res,
      PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _), trAbsorbFp2Keyed_res,
      PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1) (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _), trSqueezeVecKeyed_res]
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ t), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key _ _ _), trAbsorbVecsFixed_res,
      PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _), trAbsorbFp2Keyed_res,
      PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1) (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _), trSqueezeVecKeyed_res]
  have hpG : pGroups prm T₁ (cl.map toZClaim) = pGroups prm T₂ (cl.map toZClaim) := by
    unfold pGroups; rw [hRows]
  simp only [PProg.res, hpG, hRows, hCols]
  refine Prod.ext ?_ rfl
  by_cases hcond : ((active && hdrOk && decide ((List.map (fun x => x.2.length) (pGroups prm T₂ (cl.map toZClaim))).sum = nClaims) && decide ((pGroups prm T₂ (cl.map toZClaim)).length = nGroups)) &&
      openingAuditOk ((List.range nClaims).map (fun i => challengeFp2Of (v (base + i))))
        ((List.range rows).map (fun i => challengeFp2Of (v (base + nClaims + i)))) g.rows g.prox) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' : j ∈ idxOf (2 ^ depth) nQ ((List.range sqLen).map (fun k => v (base + nClaims + rows + nGroups + 1 + k))) := by
      rwa [hnn, hnQ, hsq] at hj
    rw [hSalts j hj']
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

end OpeningAuditNQ

/-! ## 2. Pure `v`-Only Refusal Invariance (`shdU1RunRefused`, `shdU1_runFixedProg_active_indep`) -/

section PureRefusalU1

private theorem u1_openingHdrOk_of_parts (g : OpenGeom) (logCols : ℕ) {cl₁ cl₂ : List Exec.Block.ZClaim}
    (hp : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts) :
    openingHdrOk g logCols cl₁ = openingHdrOk g logCols cl₂ := by
  have haud : auditClaims cl₁ (2 ^ logCols) g.rows g.siteRows g.sumRows g.prox
      = auditClaims cl₂ (2 ^ logCols) g.rows g.siteRows g.sumRows g.prox := by
    have hloop : ∀ (nC ci : ℕ) (cs₁ cs₂ : List Exec.Block.ZClaim) (uses : List ℕ),
        cs₁.map Exec.Block.ZClaim.parts = cs₂.map Exec.Block.ZClaim.parts →
        auditLoop (2 ^ logCols) g.rows g.prox g.siteRows g.sumRows nC ci cs₁ uses
          = auditLoop (2 ^ logCols) g.rows g.prox g.siteRows g.sumRows nC ci cs₂ uses := by
      intro nC ci cs₁ cs₂ uses hcs
      induction cs₁ generalizing ci cs₂ uses with
      | nil => cases cs₂ with | nil => rfl | cons _ _ => simp at hcs
      | cons c₁ rest₁ ih =>
        cases cs₂ with
        | nil => simp at hcs
        | cons c₂ rest₂ =>
          simp only [List.map_cons, List.cons.injEq] at hcs
          have hone : auditOne (2 ^ logCols) g.rows g.prox g.siteRows g.sumRows nC ci c₁ uses
              = auditOne (2 ^ logCols) g.rows g.prox g.siteRows g.sumRows nC ci c₂ uses := by
            unfold auditOne claimTouched claimWeight; rw [hcs.1]
          unfold auditLoop; rw [hone]
          cases auditOne (2 ^ logCols) g.rows g.prox g.siteRows g.sumRows nC ci c₂ uses with
          | error _ => rfl
          | ok u => exact ih (ci + 1) rest₂ u hcs.2
    have hlen : cl₁.length = cl₂.length := by
      have := congrArg List.length hp; simpa using this
    unfold auditClaims; rw [hlen, hloop cl₂.length 0 cl₁ cl₂ _ hp]
  have hog : openingGroupsAt cl₁ logCols = openingGroupsAt cl₂ logCols := by
    have hfold : ∀ (cs₁ cs₂ : List Exec.Block.ZClaim) (gs : List ((List Fp2 × ℕ × ℕ) × ℕ)),
        cs₁.map Exec.Block.ZClaim.parts = cs₂.map Exec.Block.ZClaim.parts →
        cs₁.foldlM (m := Except String) (fun acc c =>
          let key := partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logCols
          if c.parts.any (fun p => partKeyAt p logCols ≠ key) then
            throw "private block: claim parts with different column weights"
          else pure (bumpKey key acc)) gs
        = cs₂.foldlM (m := Except String) (fun acc c =>
          let key := partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logCols
          if c.parts.any (fun p => partKeyAt p logCols ≠ key) then
            throw "private block: claim parts with different column weights"
          else pure (bumpKey key acc)) gs := by
      intro cs₁ cs₂ gs hcs
      induction cs₁ generalizing cs₂ gs with
      | nil => cases cs₂ with | nil => rfl | cons _ _ => simp at hcs
      | cons c₁ rest₁ ih =>
        cases cs₂ with
        | nil => simp at hcs
        | cons c₂ rest₂ =>
          simp only [List.map_cons, List.cons.injEq] at hcs
          simp only [List.foldlM_cons, hcs.1]
          split_ifs
          · rfl
          · exact ih rest₂ _ hcs.2
    exact hfold cl₁ cl₂ [] hp
  unfold openingHdrOk; rw [haud, hog]

private theorem u1_tokenEpHdrOk_of_parts (data n : ℕ) {cl₁ cl₂ : List Exec.Block.ZClaim}
    (hp : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts) :
    tokenEpHdrOk cl₁ data n = tokenEpHdrOk cl₂ data n := by
  cases cl₁ with
  | nil => cases cl₂ with | nil => rfl | cons _ _ => simp at hp
  | cons c₁ r₁ =>
    cases cl₂ with
    | nil => simp at hp
    | cons c₂ r₂ =>
      simp only [List.map_cons, List.cons.injEq] at hp
      cases r₁ with
      | cons _ _ => cases r₂ with | nil => simp at hp | cons _ _ => rfl
      | nil =>
        cases r₂ with
        | cons _ _ => simp at hp
        | nil => dsimp only [tokenEpHdrOk]; rw [hp.1]

private theorem u1_openingAuditFixedProg_res_shape_indep' (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g₁ g₂ : OpenGeom) (hg : g₁ = g₂)
    (T₁ T₂ : Table) (hTR : T₁.rows.length = T₂.rows.length)
    (tree₁ tree₂ : MerkleLevels depth) (active₁ active₂ : Bool) (hAct : active₁ = active₂)
    (hdrOk₁ hdrOk₂ : Bool) (hHdr : hdrOk₁ = hdrOk₂)
    (cl₁ cl₂ : List Exec.Block.ZClaim) (hParts : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts)
    (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g₁ T₁ tree₁ active₁ hdrOk₁ cl₁ t).res H v base
    let r₂ := (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g₂ T₂ tree₂ active₂ hdrOk₂ cl₂ t).res H v base
    r₁.2 = r₂.2 ∧ r₁.1.isSome = r₂.1.isSome := by
  subst hg; subst hAct; subst hHdr
  exact openingAuditFixedProg_res_shape_indep Lq hL20 key prm depth nClaims rows nGroups g₁ T₁ T₂ hTR tree₁ tree₂ active₁ hdrOk₁ cl₁ cl₂ hParts t H v base

theorem incSegFixedU1Prog_ptLen {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (x : shieldS0.Tok → ℕ) (c : ShdU1Coins)
    (treeTE : MerkleLevels 11) (bnd startTag : Dig) (t : Tr) :
    (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x c treeTE bnd startTag t).PtLen incSegFixedU1Len := by
  unfold incSegFixedU1Prog incSegFixedU1Len
  have h167 := shdP_inc_slotsFixedLen tag Rp embDigest (embFoldL Rp.inp) bInRow
  refine ((merkleTableProg_ptLen Lq _ tag 15 38 _ _ _).andThen fun _ =>
    (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
      (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
        (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
          (merkleTableProg_ptLen Lq _ tag 14 41 _ _ _).andThen fun _ =>
            (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
              (merkleTableProg_ptLen Lq _ tag 12 12 _ _ _).andThen fun _ =>
                (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
                  (trChallengeFp2VecKeyed_ptLen Lq _ key 15 _).andThen fun chR =>
                    (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _).andThen fun _ =>
                      (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
                        ((stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 _ [] 0 {} _).congr
                            (h167 (incCtx _ chR.1))).andThen fun slR =>
                          (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _).andThen fun _ =>
                            (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _).andThen fun aOR =>
                              (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _).andThen fun hOR =>
                                (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _).andThen fun eOR => by
                                  cases slR.1 <;> cases aOR.1 <;> cases hOR.1 <;> cases eOR.1 <;> (try split_ifs) <;> exact rfl).congr
    (by unfold zkBMaskFixedLen openingAuditFixedLen shdP_stgPrm shdP_epPrm; norm_num)

theorem blkSegFixedU1Prog_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins)
    (k : Fin 26) (active : Bool) (cr : Carry) (treeBPrev : MerkleLevels 15)
    (bnd startTag : Dig) (t : Tr) :
    (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx c k active cr treeBPrev bnd startTag t).PtLen blkSegFixedU1Len := by
  unfold blkSegFixedU1Prog blkSegFixedU1Len
  have h1258 := shdU1_blk_slotsFixedLen tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR k.val k.isLt
  refine ((merkleTableProg_ptLen Lq _ tag 15 38 _ _ _).andThen fun _ =>
    (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
      (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
        (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
          (merkleTableProg_ptLen Lq _ tag 15 2504 _ _ _).andThen fun _ =>
            (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
              (merkleTableProg_ptLen Lq _ tag 12 50 _ _ _).andThen fun _ =>
                (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
                  (trChallengeFp2Keyed_ptLen Lq _ key _).andThen fun _ =>
                    (trChallengeFp2Keyed_ptLen Lq _ key _).andThen fun _ =>
                      (trChallengeFp2Keyed_ptLen Lq _ key _).andThen fun _ =>
                        (merkleTableProg_ptLen Lq _ tag 15 2606 _ _ _).andThen fun _ =>
                          (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
                            ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _).congr h1258).andThen fun slR =>
                              (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _).andThen fun _ =>
                                (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _).andThen fun aOR =>
                                  (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _).andThen fun hOR =>
                                    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _).andThen fun bOR => by
                                      cases slR.1 <;> cases aOR.1 <;> cases hOR.1 <;> cases bOR.1 <;> (try split_ifs) <;> exact rfl).congr
    (by unfold zkBMaskFixedLen openingAuditFixedLen w16r2Prm; norm_num)

theorem blkChainFixedU1Prog_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
      (active : Bool) (cr : Carry) (treeB : MerkleLevels 15) (bnd startTag : Dig) (t : Tr),
      (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c startIdx count hEnd active cr treeB bnd startTag t).PtLen (blkStepFixedU1Len * count)
  | _, 0, _, _, _, _, _, _, _ => by simp [blkChainFixedU1Prog]; rfl
  | startIdx, count + 1, hEnd, active, cr, treeB, bnd, startTag, t => by
    unfold blkChainFixedU1Prog
    refine ((blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c ⟨startIdx, by omega⟩ active cr treeB bnd startTag t).andThen fun bR =>
      (posTagKeyed_ptLen Lq (by omega) key bR.2.2).andThen fun endTag =>
        (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x hx c (startIdx + 1) count (by omega) bR.1.isSome _ bR.2.1 bnd endTag bR.2.2).andThen fun rest => by
            cases bR.1 <;> cases rest.1 <;> exact rfl).congr
      (by unfold blkStepFixedU1Len; ring)

theorem outcSegFixedU1Prog_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins)
    (active : Bool) (cr : Carry) (treeB26 : MerkleLevels 15) (bnd startTag : Dig) (t : Tr) :
    (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x hx c active cr treeB26 bnd startTag t).PtLen outcSegFixedU1Len := by
  unfold outcSegFixedU1Prog outcSegFixedU1Len
  have h290 := shdP_outc_slotsFixedLen tag Rp wDigest bOutRow ((classifySpecP Rp x).getD 0)
  refine ((trAbsorbKeyed_ptLen Lq hL20 key t _ _ _).andThen fun _ =>
    (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
      (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _).andThen fun _ =>
        (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
          (merkleTableProg_ptLen Lq _ tag 12 20 _ _ _).andThen fun _ =>
            (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _).andThen fun _ =>
              (trChallengeFp2VecKeyed_ptLen Lq _ key 2 _).andThen fun _ =>
                (merkleTableProg_ptLen Lq _ tag 14 38 _ _ _).andThen fun _ =>
                  (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _).andThen fun _ =>
                    ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 8 _ [] 0 {} _).congr h290).andThen fun slR =>
                      (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _).andThen fun _ =>
                        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _).andThen fun aOR =>
                          (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _).andThen fun hOR =>
                            (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _).andThen fun bOR => by
                              cases slR.1 <;> cases aOR.1 <;> cases hOR.1 <;> cases bOR.1 <;> (try split_ifs) <;> exact rfl).congr
    (by unfold zkBMaskFixedLen openingAuditFixedLen shdP_stgPrm w16r2Prm; norm_num)

/-- W16R2 segment shape relation (depth `15` boundary tree). -/
def SegShapeRelU1 (r₁ r₂ : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr) : Prop :=
  r₁.2.1 = r₂.2.1 ∧ r₁.2.2 = r₂.2.2 ∧ CarryOptRel r₁.1 r₂.1

/-- W16R2 block-chain shape relation (depth `15` boundary tree). -/
def ChainShapeRelU1 (r₁ r₂ : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig) : Prop :=
  r₁.2 = r₂.2 ∧ CarryOptRel r₁.1 r₂.1

/-- W16R2 Stage OUT-C shape relation. -/
abbrev OutcShapeRelU1 := OutcShapeRel

private theorem u1_res_eq_rel {Q D α β₁ β₂ : Type}
    {p₁ p₂ : PProg Q D α} {f₁ : α → PProg Q D β₁} {f₂ : α → PProg Q D β₂}
    {n : ℕ} (hp₁ : p₁.PtLen n) (hp₂ : p₂.PtLen n)
    {H : Q → D} {v : ℕ → D} {base : ℕ}
    (ha : p₁.res H v base = p₂.res H v base)
    {B : β₁ → β₂ → Prop}
    (hf : ∀ a, B ((f₁ a).res H v (base + n)) ((f₂ a).res H v (base + n))) :
    B ((p₁.andThen f₁).res H v base) ((p₂.andThen f₂).res H v base) :=
  res_andThen_rel (A := Eq) hp₁ hp₂ ha fun _ _ h => h ▸ hf _

private def SlotsShapeRel (r₁ r₂ : Option (List SlotProof × List SlotRec × Acc) × Tr) : Prop :=
  r₁.2 = r₂.2 ∧ match r₁.1, r₂.1 with
    | none, none => True
    | some (_, _, a₁'), some (_, _, a₂') => AccShapeEq a₁' a₂'
    | _, _ => False

private theorem res_andThen_stSlots_shape {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq} {key : Option Dig}
    {P : BlockParams} {elog : ℕ → ℕ} {D₁ D₂ : SlotData P} {b g a : Fp2}
    {m : ℕ} {active : Bool} {recs₁ recs₂ : List SlotRec} {s : ℕ} {acc₁ acc₂ : Acc} {t : Tr}
    {n : ℕ} (hn : slotsFixedLen P s m = n)
    {β₁ β₂ : Type} {f₁ : Option (List SlotProof × List SlotRec × Acc) × Tr → PProg (QB Lq) Dig β₁}
    {f₂ : Option (List SlotProof × List SlotRec × Acc) × Tr → PProg (QB Lq) Dig β₂}
    {H : QB Lq → Dig} {v : ℕ → Dig} {base : ℕ} {B : β₁ → β₂ → Prop}
    (hRecs : recs₁.map SlotRec.draws = recs₂.map SlotRec.draws) (hAcc : AccShapeEq acc₁ acc₂)
    (hf : ∀ slR₁ slR₂, SlotsShapeRel slR₁ slR₂ → B ((f₁ slR₁).res H v (base + n)) ((f₂ slR₂).res H v (base + n))) :
    B (((stSlotsProveFixedProg Lq hL20 key P elog D₁ b g a m active recs₁ s acc₁ t).andThen f₁).res H v base)
      (((stSlotsProveFixedProg Lq hL20 key P elog D₂ b g a m active recs₂ s acc₂ t).andThen f₂).res H v base) := by
  rw [PProg.res_andThen H v _ f₁ n base ((stSlotsProveFixedProg_ptLen Lq hL20 key P elog D₁ b g a m active recs₁ s acc₁ t).congr hn),
      PProg.res_andThen H v _ f₂ n base ((stSlotsProveFixedProg_ptLen Lq hL20 key P elog D₂ b g a m active recs₂ s acc₂ t).congr hn)]
  have h := stSlotsProveFixedProg_shape_indep Lq hL20 key P elog D₁ D₂ b g a H v m active recs₁ recs₂ s acc₁ acc₂ t base hRecs hAcc
  apply hf
  generalize (stSlotsProveFixedProg Lq hL20 key P elog D₁ b g a m active recs₁ s acc₁ t).res H v base = r₁ at h ⊢
  generalize (stSlotsProveFixedProg Lq hL20 key P elog D₂ b g a m active recs₂ s acc₂ t).res H v base = r₂ at h ⊢
  rcases r₁ with ⟨o₁, _⟩; rcases r₂ with ⟨o₂, _⟩
  refine ⟨h.1, ?_⟩
  cases o₁ <;> cases o₂ <;> exact h.2

private theorem res_andThen_slots_shape {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq} {key : Option Dig}
    {P₁ P₂ : BlockParams} {D₁ : SlotData P₁} {D₂ : SlotData P₂}
    (hDr : ∀ s, P₁.draws s = P₂.draws s) (hG : P₁.geom = P₂.geom) (hK : P₁.kind = P₂.kind)
    (hLC : P₁.logCols = P₂.logCols) (hEL : P₁.endpointLogN = P₂.endpointLogN)
    (hDef : ∀ s hist dr, match P₁.define s hist dr, P₂.define s hist dr with
      | .error _, .error _ => True
      | .ok df₁, .ok df₂ => TabsShapeEq df₁.tabs df₂.tabs ∧ df₁.hosted = df₂.hosted
      | _, _ => False)
    {b g a : Fp2} {m : ℕ} {active : Bool} {recs₁ recs₂ : List SlotRec} {s : ℕ} {acc₁ acc₂ : Acc} {t : Tr}
    {n : ℕ} (hn₁ : slotsFixedLen P₁ s m = n) (hn₂ : slotsFixedLen P₂ s m = n)
    {β₁ β₂ : Type} {f₁ : Option (List SlotProof × List SlotRec × Acc) × Tr → PProg (QB Lq) Dig β₁}
    {f₂ : Option (List SlotProof × List SlotRec × Acc) × Tr → PProg (QB Lq) Dig β₂}
    {H : QB Lq → Dig} {v : ℕ → Dig} {base : ℕ} {B : β₁ → β₂ → Prop}
    (hRecs : recs₁.map SlotRec.draws = recs₂.map SlotRec.draws) (hAcc : AccShapeEq acc₁ acc₂)
    (hf : ∀ slR₁ slR₂, SlotsShapeRel slR₁ slR₂ → B ((f₁ slR₁).res H v (base + n)) ((f₂ slR₂).res H v (base + n))) :
    B (((slotsProveFixedProg Lq hL20 key P₁ D₁ b g a m active recs₁ s acc₁ t).andThen f₁).res H v base)
      (((slotsProveFixedProg Lq hL20 key P₂ D₂ b g a m active recs₂ s acc₂ t).andThen f₂).res H v base) := by
  rw [PProg.res_andThen H v _ f₁ n base ((slotsProveFixedProg_ptLen Lq hL20 key P₁ D₁ b g a m active recs₁ s acc₁ t).congr hn₁),
      PProg.res_andThen H v _ f₂ n base ((slotsProveFixedProg_ptLen Lq hL20 key P₂ D₂ b g a m active recs₂ s acc₂ t).congr hn₂)]
  have h := slotsProveFixedProg_shape_indep Lq hL20 key P₁ P₂ D₁ D₂ hDr hG hK hLC hEL hDef b g a H v m active recs₁ recs₂ s acc₁ acc₂ t base hRecs hAcc
  apply hf
  generalize (slotsProveFixedProg Lq hL20 key P₁ D₁ b g a m active recs₁ s acc₁ t).res H v base = r₁ at h ⊢
  generalize (slotsProveFixedProg Lq hL20 key P₂ D₂ b g a m active recs₂ s acc₂ t).res H v base = r₂ at h ⊢
  rcases r₁ with ⟨o₁, _⟩; rcases r₂ with ⟨o₂, _⟩
  refine ⟨h.1, ?_⟩
  cases o₁ <;> cases o₂ <;> exact h.2

theorem incSegFixedU1Prog_shape_indep {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (x₁ x₂ : shieldS0.Tok → ℕ) (c₁ c₂ : ShdU1Coins)
    (treeTE : MerkleLevels 11) (bnd startTag : Dig) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    SegShapeRelU1
      ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₁ c₁ treeTE bnd startTag t).res H v base)
      ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₂ c₂ treeTE bnd startTag t).res H v base) := by
  unfold incSegFixedU1Prog
  have h167 := shdP_inc_slotsFixedLen tag Rp embDigest (embFoldL Rp.inp) bInRow
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeB0 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf1 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf2 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tf5 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 14 41 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 14 41 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeA0 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tA => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 12 (2 * 4 + 4) _ _ _)
    (merkleTableProg_ptLen Lq _ tag 12 (2 * 4 + 4) _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeM0 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tM => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trChallengeFp2VecKeyed_ptLen Lq _ key 15 _) (trChallengeFp2VecKeyed_ptLen Lq _ key 15 _) rfl fun chR => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeH0 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun t3 => ?_
  refine res_andThen_stSlots_shape (B := SegShapeRelU1) (h167 _) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ fun slR₁ slR₂ ⟨hslTr, hslOpt⟩ => ?_
  rcases slR₁ with ⟨so₁, st₁⟩
  rcases slR₂ with ⟨so₂, st₂⟩
  dsimp only at hslTr hslOpt
  subst hslTr
  refine res_andThen_rel (B := SegShapeRelU1)
    (A := fun m₁ m₂ : Exec.Block.MaskOpening × Tr => m₁.2 = m₂.2)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _)
    ((zkBMaskFixedProg_res_tr Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _ H v _).trans
      (zkBMaskFixedProg_res_tr Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _ H v _).symm)
    fun mR₁ mR₂ hmTr => ?_
  rcases mR₁ with ⟨mo₁, mt₁⟩
  rcases mR₂ with ⟨mo₂, mt₂⟩
  dsimp only at hmTr
  subst hmTr
  cases so₁ with
  | none =>
    cases so₂ with
    | some _ => cases hslOpt
    | none =>
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun a₁ a₂ : Option Exec.Block.OpeningZk × Tr => a₁.2 = a₂.2 ∧ a₁.1.isSome = a₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ rfl _ _
          (by rw [shdP_incTA_rows_len, shdP_incTA_rows_len]) _ _ _ _ rfl _ _ rfl [] [] rfl _ H v _)
        fun aR₁ aR₂ ⟨haTr, haS⟩ => ?_
      rcases aR₁ with ⟨ao₁, at₁⟩; rcases aR₂ with ⟨ao₂, at₂⟩
      dsimp only at haTr haS; subst haTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun h₁ h₂ : Option Exec.Block.OpeningZk × Tr => h₁.2 = h₂.2 ∧ h₁.1.isSome = h₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ rfl _ _
          (by rw [shdP_incTH_rows_len, shdP_incTH_rows_len]) _ _ _ _ (by simp [haS]) _ _ rfl [] [] rfl _ H v _)
        fun hR₁ hR₂ ⟨hhTr, hhS⟩ => ?_
      rcases hR₁ with ⟨ho₁, ht₁⟩; rcases hR₂ with ⟨ho₂, ht₂⟩
      dsimp only at hhTr hhS; subst hhTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun e₁ e₂ : Option Exec.Block.OpeningZk × Tr => e₁.2 = e₂.2 ∧ e₁.1.isSome = e₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_epPrm 11 1 6 1 _ _ rfl _ _
          (by rw [shdP_epTable_rows_length, shdP_epTable_rows_length]) treeTE treeTE _ _ (by simp [haS, hhS]) _ _ rfl [] [] rfl _ H v _)
        fun eR₁ eR₂ ⟨heTr, _⟩ => ?_
      rcases eR₁ with ⟨eo₁, et₁⟩; rcases eR₂ with ⟨eo₂, et₂⟩
      dsimp only at heTr; subst heTr
      exact ⟨rfl, rfl, trivial⟩
  | some v1 =>
    cases so₂ with
    | none => cases hslOpt
    | some v2 =>
      rcases v1 with ⟨sps₁, recs₁, acc₁⟩
      rcases v2 with ⟨sps₂, recs₂, acc₂⟩
      dsimp only at hslOpt
      have hact2 : decide ((acc₁.fs ++ acc₁.hostFs).length = (shdVi tag Rp embDigest bInRow).lay.nFunctionals)
          = decide ((acc₂.fs ++ acc₂.hostFs).length = (shdVi tag Rp embDigest bInRow).lay.nFunctionals) := by
        simp [hslOpt.2.2.1, hslOpt.2.2.2.1]
      have hhA : openingHdrOk (shdP_incOpenGeomA (shdVi tag Rp embDigest bInRow)) 12 acc₁.claims.a
          = openingHdrOk (shdP_incOpenGeomA (shdVi tag Rp embDigest bInRow)) 12 acc₂.claims.a :=
        u1_openingHdrOk_of_parts _ 12 hslOpt.2.2.2.2.1
      have hPartsH : (acc₁.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]).map Exec.Block.ZClaim.parts
          = (acc₂.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]).map Exec.Block.ZClaim.parts := by
        simp [hslOpt.2.2.2.2.2.1]
      have hhH : openingHdrOk (shdP_incOpenGeomH (shdVi tag Rp embDigest bInRow)) 12 (acc₁.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim])
          = openingHdrOk (shdP_incOpenGeomH (shdVi tag Rp embDigest bInRow)) 12 (acc₂.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]) :=
        u1_openingHdrOk_of_parts _ 12 hPartsH
      have hhE : tokenEpHdrOk acc₁.claims.inp (shdVi tag Rp embDigest bInRow).geo.epDataRows (shdVi tag Rp embDigest bInRow).pub.epN
          = tokenEpHdrOk acc₂.claims.inp (shdVi tag Rp embDigest bInRow).geo.epDataRows (shdVi tag Rp embDigest bInRow).pub.epN :=
        u1_tokenEpHdrOk_of_parts _ _ hslOpt.2.2.2.2.2.2.1
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun a₁ a₂ : Option Exec.Block.OpeningZk × Tr => a₁.2 = a₂.2 ∧ a₁.1.isSome = a₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ rfl _ _
          (by rw [shdP_incTA_rows_len, shdP_incTA_rows_len]) _ _ _ _ hact2 _ _ hhA acc₁.claims.a acc₂.claims.a hslOpt.2.2.2.2.1 _ H v _)
        fun aR₁ aR₂ ⟨haTr, haS⟩ => ?_
      rcases aR₁ with ⟨ao₁, at₁⟩; rcases aR₂ with ⟨ao₂, at₂⟩
      dsimp only at haTr haS; subst haTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun h₁ h₂ : Option Exec.Block.OpeningZk × Tr => h₁.2 = h₂.2 ∧ h₁.1.isSome = h₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ rfl _ _
          (by rw [shdP_incTH_rows_len, shdP_incTH_rows_len]) _ _ _ _ (by simp only [hact2, haS]) _ _ hhH _ _ hPartsH _ H v _)
        fun hR₁ hR₂ ⟨hhTr, hhS⟩ => ?_
      rcases hR₁ with ⟨ho₁, ht₁⟩; rcases hR₂ with ⟨ho₂, ht₂⟩
      dsimp only at hhTr hhS; subst hhTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun e₁ e₂ : Option Exec.Block.OpeningZk × Tr => e₁.2 = e₂.2 ∧ e₁.1.isSome = e₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_epPrm 11 1 6 1 _ _ rfl _ _
          (by rw [shdP_epTable_rows_length, shdP_epTable_rows_length]) treeTE treeTE _ _ (by simp only [hact2, haS, hhS]) _ _ hhE acc₁.claims.inp acc₂.claims.inp hslOpt.2.2.2.2.2.2.1 _ H v _)
        fun eR₁ eR₂ ⟨heTr, heS⟩ => ?_
      rcases eR₁ with ⟨eo₁, et₁⟩; rcases eR₂ with ⟨eo₂, et₂⟩
      dsimp only at heTr heS; subst heTr
      cases ao₁ <;> cases ao₂ <;> try (simp at haS)
      · exact ⟨rfl, rfl, trivial⟩
      · cases ho₁ <;> cases ho₂ <;> try (simp at hhS)
        · exact ⟨rfl, rfl, trivial⟩
        · cases eo₁ <;> cases eo₂ <;> try (simp at heS)
          · exact ⟨rfl, rfl, trivial⟩
          · simp only [SegShapeRelU1, Option.isSome_some, Bool.and_true, hact2]
            by_cases hc : decide ((acc₂.fs ++ acc₂.hostFs).length = (shdVi tag Rp embDigest bInRow).lay.nFunctionals) = true
            · simp only [hc, ↓reduceIte]; exact ⟨rfl, rfl, hslOpt.2.2.2.2.2.2.2⟩
            · simp only [hc]; exact ⟨rfl, rfl, trivial⟩

theorem blkSegFixedU1Prog_shape_indep (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x₁ x₂ : shieldS0.Tok → ℕ) (hx₁ : (classifyModelP Rp).admissible x₁) (hx₂ : (classifyModelP Rp).admissible x₂)
    (c₁ c₂ : ShdU1Coins) (k : Fin 26) (active : Bool)
    (cr₁ cr₂ : Carry) (hCr : cr₁.pending.map Exec.Block.ZClaim.parts = cr₂.pending.map Exec.Block.ZClaim.parts)
    (treeBPrev : MerkleLevels 15) (bnd startTag : Dig) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    SegShapeRelU1
      ((blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x₁ hx₁ c₁ k active cr₁ treeBPrev bnd startTag t).res H v base)
      ((blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x₂ hx₂ c₂ k active cr₂ treeBPrev bnd startTag t).res H v base) := by
  unfold blkSegFixedU1Prog
  have h1258 := shdU1_blk_slotsFixedLen tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR k.val k.isLt
  have hTRB : (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).rows.length
      = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).rows.length := by
    rw [(shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ _).rows_len,
        (shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ _).rows_len]
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeBNext => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf1 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf2 => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tFrame => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 15 2504 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 15 2504 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeA => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tA => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 12 (2 * 23 + 4) _ _ _)
    (merkleTableProg_ptLen Lq _ tag 12 (2 * 23 + 4) _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeM => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tM => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trChallengeFp2Keyed_ptLen Lq _ key _) (trChallengeFp2Keyed_ptLen Lq _ key _) rfl fun bR => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trChallengeFp2Keyed_ptLen Lq _ key _) (trChallengeFp2Keyed_ptLen Lq _ key _) rfl fun gR => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (trChallengeFp2Keyed_ptLen Lq _ key _) (trChallengeFp2Keyed_ptLen Lq _ key _) rfl fun aR => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (merkleTableProg_ptLen Lq _ tag 15 2606 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 15 2606 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeH => ?_
  refine u1_res_eq_rel (B := SegShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun t3 => ?_
  -- Note: `active1 = active && !blkU1AlphaBad Ly Pb bga` depends ONLY on public `(Rp, hR, k)` and `v`, so it is identical on both sides!
  refine res_andThen_slots_shape (B := SegShapeRelU1) (fun _ => rfl) rfl rfl rfl rfl
    (fun s hist dr => by cases (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).define s hist dr <;> simp [TabsShapeEq.refl])
    h1258 h1258 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ fun slR₁ slR₂ ⟨hslTr, hslOpt⟩ => ?_
  rcases slR₁ with ⟨so₁, st₁⟩
  rcases slR₂ with ⟨so₂, st₂⟩
  dsimp only at hslTr hslOpt
  subst hslTr
  refine res_andThen_rel (B := SegShapeRelU1)
    (A := fun m₁ m₂ : Exec.Block.MaskOpening × Tr => m₁.2 = m₂.2)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _)
    ((zkBMaskFixedProg_res_tr Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _ H v _).trans
      (zkBMaskFixedProg_res_tr Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _ H v _).symm)
    fun mR₁ mR₂ hmTr => ?_
  rcases mR₁ with ⟨mo₁, mt₁⟩
  rcases mR₂ with ⟨mo₂, mt₂⟩
  dsimp only at hmTr
  subst hmTr
  cases so₁ with
  | none =>
    cases so₂ with
    | some _ => cases hslOpt
    | none =>
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun a₁ a₂ : Option Exec.Block.OpeningZk × Tr => a₁.2 = a₂.2 ∧ a₁.1.isSome = a₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 111 2504 36 _ _ rfl _ _
          (by rw [blkU1TA_rows_len, blkU1TA_rows_len]) _ _ _ _ rfl _ _ rfl [] [] rfl _ H v _)
        fun aR₁ aR₂ ⟨haTr, haS⟩ => ?_
      rcases aR₁ with ⟨ao₁, at₁⟩; rcases aR₂ with ⟨ao₂, at₂⟩
      dsimp only at haTr haS; subst haTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun h₁ h₂ : Option Exec.Block.OpeningZk × Tr => h₁.2 = h₂.2 ∧ h₁.1.isSome = h₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 45 2606 9 _ _ rfl _ _
          (by rw [blkU1TH_rows_len, blkU1TH_rows_len]) _ _ _ _ (by simp [haS]) _ _ rfl [] [] rfl _ H v _)
        fun hR₁ hR₂ ⟨hhTr, hhS⟩ => ?_
      rcases hR₁ with ⟨ho₁, ht₁⟩; rcases hR₂ with ⟨ho₂, ht₂⟩
      dsimp only at hhTr hhS; subst hhTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun b₁ b₂ : Option Exec.Block.OpeningZk × Tr => b₁.2 = b₂.2 ∧ b₁.1.isSome = b₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 2 38 2 _ _ rfl _ _
          hTRB treeBPrev treeBPrev _ _ (by simp [haS, hhS]) _ _ rfl [] [] rfl _ H v _)
        fun bR₁ bR₂ ⟨hbTr, _⟩ => ?_
      rcases bR₁ with ⟨bo₁, bt₁⟩; rcases bR₂ with ⟨bo₂, bt₂⟩
      dsimp only at hbTr; subst hbTr
      exact ⟨rfl, rfl, trivial⟩
  | some v1 =>
    cases so₂ with
    | none => cases hslOpt
    | some v2 =>
      rcases v1 with ⟨sps₁, recs₁, acc₁⟩
      rcases v2 with ⟨sps₂, recs₂, acc₂⟩
      dsimp only at hslOpt
      have hact2 : decide ((acc₁.fs ++ acc₁.hostFs).length = (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).nFunctionals)
          = decide ((acc₂.fs ++ acc₂.hostFs).length = (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).nFunctionals) := by
        simp [hslOpt.2.2.1, hslOpt.2.2.2.1]
      have hhA := u1_openingHdrOk_of_parts shdU1_blkOpenGeomA 14 hslOpt.2.2.2.2.1
      have hPartsH : (acc₁.claims.h ++ [(shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).logupSumClaim]).map Exec.Block.ZClaim.parts
          = (acc₂.claims.h ++ [(shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).logupSumClaim]).map Exec.Block.ZClaim.parts := by
        simp [hslOpt.2.2.2.2.2.1]
      have hhH := u1_openingHdrOk_of_parts shdU1_blkOpenGeomH 14 hPartsH
      have hPartsB : (cr₁.pending ++ acc₁.claims.inp).map Exec.Block.ZClaim.parts
          = (cr₂.pending ++ acc₂.claims.inp).map Exec.Block.ZClaim.parts := by
        simp [hCr, hslOpt.2.2.2.2.2.2.1]
      have hhB := u1_openingHdrOk_of_parts shdP_bndOpenGeom 14 hPartsB
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun a₁ a₂ : Option Exec.Block.OpeningZk × Tr => a₁.2 = a₂.2 ∧ a₁.1.isSome = a₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 111 2504 36 _ _ rfl _ _
          (by rw [blkU1TA_rows_len, blkU1TA_rows_len]) _ _ _ _ hact2 _ _ hhA acc₁.claims.a acc₂.claims.a hslOpt.2.2.2.2.1 _ H v _)
        fun aR₁ aR₂ ⟨haTr, haS⟩ => ?_
      rcases aR₁ with ⟨ao₁, at₁⟩; rcases aR₂ with ⟨ao₂, at₂⟩
      dsimp only at haTr haS; subst haTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun h₁ h₂ : Option Exec.Block.OpeningZk × Tr => h₁.2 = h₂.2 ∧ h₁.1.isSome = h₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 45 2606 9 _ _ rfl _ _
          (by rw [blkU1TH_rows_len, blkU1TH_rows_len]) _ _ _ _ (by simp only [hact2, haS]) _ _ hhH _ _ hPartsH _ H v _)
        fun hR₁ hR₂ ⟨hhTr, hhS⟩ => ?_
      rcases hR₁ with ⟨ho₁, ht₁⟩; rcases hR₂ with ⟨ho₂, ht₂⟩
      dsimp only at hhTr hhS; subst hhTr
      refine res_andThen_rel (B := SegShapeRelU1)
        (A := fun b₁ b₂ : Option Exec.Block.OpeningZk × Tr => b₁.2 = b₂.2 ∧ b₁.1.isSome = b₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 2 38 2 _ _ rfl _ _
          hTRB treeBPrev treeBPrev _ _ (by simp only [hact2, haS, hhS]) _ _ hhB _ _ hPartsB _ H v _)
        fun bR₁ bR₂ ⟨hbTr, hbS⟩ => ?_
      rcases bR₁ with ⟨bo₁, bt₁⟩; rcases bR₂ with ⟨bo₂, bt₂⟩
      dsimp only at hbTr hbS; subst hbTr
      cases ao₁ <;> cases ao₂ <;> try (simp at haS)
      · exact ⟨rfl, rfl, trivial⟩
      · cases ho₁ <;> cases ho₂ <;> try (simp at hhS)
        · exact ⟨rfl, rfl, trivial⟩
        · cases bo₁ <;> cases bo₂ <;> try (simp at hbS)
          · exact ⟨rfl, rfl, trivial⟩
          · simp only [SegShapeRelU1, Option.isSome_some, Bool.and_true, hact2]
            by_cases hc : decide ((acc₂.fs ++ acc₂.hostFs).length = (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).nFunctionals) = true
            · simp only [hc, ↓reduceIte]; exact ⟨rfl, rfl, hslOpt.2.2.2.2.2.2.2⟩
            · simp only [hc]; exact ⟨rfl, rfl, trivial⟩

theorem blkChainFixedU1Prog_shape_indep (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x₁ x₂ : shieldS0.Tok → ℕ) (hx₁ : (classifyModelP Rp).admissible x₁) (hx₂ : (classifyModelP Rp).admissible x₂)
    (c₁ c₂ : ShdU1Coins) (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26) (active : Bool)
      (cr₁ cr₂ : Carry) (treeB : MerkleLevels 15) (bnd startTag : Dig) (t : Tr) (base : ℕ),
      cr₁.pending.map Exec.Block.ZClaim.parts = cr₂.pending.map Exec.Block.ZClaim.parts →
      ChainShapeRelU1
        ((blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x₁ hx₁ c₁ startIdx count hEnd active cr₁ treeB bnd startTag t).res H v base)
        ((blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x₂ hx₂ c₂ startIdx count hEnd active cr₂ treeB bnd startTag t).res H v base)
  | _, 0, _, active, cr₁, cr₂, _, _, _, _, _, hCr => by
    cases active <;> exact ⟨by simp only [blkChainFixedU1Prog, PProg.res], by simp only [blkChainFixedU1Prog, PProg.res, CarryOptRel, ↓reduceIte, hCr]; try trivial⟩
  | startIdx, count + 1, hEnd, active, cr₁, cr₂, treeB, bnd, startTag, t, base, hCr => by
    unfold blkChainFixedU1Prog
    refine res_andThen_rel (B := ChainShapeRelU1) (A := SegShapeRelU1)
      (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ ⟨startIdx, by omega⟩ active cr₁ treeB bnd startTag t)
      (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ ⟨startIdx, by omega⟩ active cr₂ treeB bnd startTag t)
      (blkSegFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x₁ x₂ hx₁ hx₂ c₁ c₂ ⟨startIdx, by omega⟩ active cr₁ cr₂ hCr treeB bnd startTag t H v base)
      fun bR₁ bR₂ ⟨hbt, hbtr, hbopt⟩ => ?_
    rcases bR₁ with ⟨bo₁, btr₁, bt₁⟩
    rcases bR₂ with ⟨bo₂, btr₂, bt₂⟩
    dsimp only at hbt hbtr hbopt
    subst hbt; subst hbtr
    refine res_andThen_same (B := ChainShapeRelU1) (posTagKeyed_ptLen Lq (by omega) key bt₁) (posTagKeyed_ptLen Lq (by omega) key bt₁)
      (posTagKeyed_res ..) (posTagKeyed_res ..) ?_
    cases bo₁ with
    | none =>
      cases bo₂ with
      | some _ => cases hbopt
      | none =>
        refine res_andThen_rel (B := ChainShapeRelU1) (A := ChainShapeRelU1)
          (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ (startIdx + 1) count (by omega) false carry0 btr₁ bnd _ bt₁)
          (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ (startIdx + 1) count (by omega) false carry0 btr₁ bnd _ bt₁)
          (blkChainFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
            x₁ x₂ hx₁ hx₂ c₁ c₂ H v (startIdx + 1) count (by omega) false carry0 carry0 btr₁ bnd _ bt₁ _ rfl)
          fun rest₁ rest₂ ⟨hr2, _⟩ => ⟨hr2, trivial⟩
    | some v1 =>
      cases bo₂ with
      | none => cases hbopt
      | some v2 =>
        refine res_andThen_rel (B := ChainShapeRelU1) (A := ChainShapeRelU1)
          (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ (startIdx + 1) count (by omega) true v1.2 btr₁ bnd _ bt₁)
          (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ (startIdx + 1) count (by omega) true v2.2 btr₁ bnd _ bt₁)
          (blkChainFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
            x₁ x₂ hx₁ hx₂ c₁ c₂ H v (startIdx + 1) count (by omega) true v1.2 v2.2 btr₁ bnd _ bt₁ _ hbopt)
          fun rest₁ rest₂ ⟨hr2, hropt⟩ => ?_
        rcases rest₁ with ⟨ro₁, rrest₁⟩
        rcases rest₂ with ⟨ro₂, rrest₂⟩
        cases ro₁ <;> cases ro₂ <;> first | exact False.elim hropt | exact ⟨hr2, hropt⟩

private theorem shdU1Vo_fields (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v₁ v₂ : ℕ) :
    (shdU1Vo tag Rp wDigest bOutRow v₁).lay = (shdU1Vo tag Rp wDigest bOutRow v₂).lay
      ∧ (∀ s, (shdU1Vo tag Rp wDigest bOutRow v₁).bp.draws s = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.draws s)
      ∧ (shdU1Vo tag Rp wDigest bOutRow v₁).bp.geom = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.geom
      ∧ (shdU1Vo tag Rp wDigest bOutRow v₁).bp.kind = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.kind
      ∧ (shdU1Vo tag Rp wDigest bOutRow v₁).bp.logCols = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.logCols
      ∧ (shdU1Vo tag Rp wDigest bOutRow v₁).bp.endpointLogN = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.endpointLogN
      ∧ shdP_outcOpenGeomA (shdU1Vo tag Rp wDigest bOutRow v₁) = shdP_outcOpenGeomA (shdU1Vo tag Rp wDigest bOutRow v₂)
      ∧ shdP_outcOpenGeomH (shdU1Vo tag Rp wDigest bOutRow v₁) = shdP_outcOpenGeomH (shdU1Vo tag Rp wDigest bOutRow v₂)
      ∧ (∀ s hist dr,
          match (shdU1Vo tag Rp wDigest bOutRow v₁).bp.define s hist dr,
                (shdU1Vo tag Rp wDigest bOutRow v₂).bp.define s hist dr with
          | .error _, .error _ => True
          | .ok df₁, .ok df₂ => TabsShapeEq df₁.tabs df₂.tabs ∧ df₁.hosted = df₂.hosted
          | _, _ => False) := by
  have hLay : (shdU1Vo tag Rp wDigest bOutRow v₁).lay = (shdU1Vo tag Rp wDigest bOutRow v₂).lay := by
    change outcLay (rcVerdict (shdP_outcPub Rp wDigest) v₁) 14 = outcLay (rcVerdict (shdP_outcPub Rp wDigest) v₂) 14
    rw [rc_outcLay_verdict, rc_outcLay_verdict]
  have hBlk : (shdU1Vo tag Rp wDigest bOutRow v₁).blk = (shdU1Vo tag Rp wDigest bOutRow v₂).blk := rfl
  have hDr : ∀ s, (shdU1Vo tag Rp wDigest bOutRow v₁).bp.draws s = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.draws s := fun s => by
    change outcDraws (rcVerdict (shdP_outcPub Rp wDigest) v₁) s = outcDraws (rcVerdict (shdP_outcPub Rp wDigest) v₂) s
    rw [rc_outcDraws_verdict, rc_outcDraws_verdict]
  have hGeom : (shdU1Vo tag Rp wDigest bOutRow v₁).bp.geom = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.geom := by
    change mGeom (shdU1Vo tag Rp wDigest bOutRow v₁).lay (shdU1Vo tag Rp wDigest bOutRow v₁).blk outcAGroups outcHGroups
      = mGeom (shdU1Vo tag Rp wDigest bOutRow v₂).lay (shdU1Vo tag Rp wDigest bOutRow v₂).blk outcAGroups outcHGroups
    rw [hLay, hBlk]
  have hKind : (shdU1Vo tag Rp wDigest bOutRow v₁).bp.kind = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.kind := by
    change (fun s => ((shdU1Vo tag Rp wDigest bOutRow v₁).lay.sched.slots.getD s _).kind)
      = (fun s => ((shdU1Vo tag Rp wDigest bOutRow v₂).lay.sched.slots.getD s _).kind)
    rw [hLay]
  have hLC : (shdU1Vo tag Rp wDigest bOutRow v₁).bp.logCols = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.logCols := by
    change (shdU1Vo tag Rp wDigest bOutRow v₁).lay.logN = (shdU1Vo tag Rp wDigest bOutRow v₂).lay.logN; rw [hLay]
  have hEL : (shdU1Vo tag Rp wDigest bOutRow v₁).bp.endpointLogN = (shdU1Vo tag Rp wDigest bOutRow v₂).bp.endpointLogN := by
    unfold OutcV.bp stageBP shdU1Vo shdU1_outcV outcVAt; rfl
  have hOGa : shdP_outcOpenGeomA (shdU1Vo tag Rp wDigest bOutRow v₁) = shdP_outcOpenGeomA (shdU1Vo tag Rp wDigest bOutRow v₂) := by
    unfold shdP_outcOpenGeomA; rw [hLay]
  have hOGh : shdP_outcOpenGeomH (shdU1Vo tag Rp wDigest bOutRow v₁) = shdP_outcOpenGeomH (shdU1Vo tag Rp wDigest bOutRow v₂) := by
    unfold shdP_outcOpenGeomH; rw [hLay]
  have hDef : ∀ s hist dr,
      match (shdU1Vo tag Rp wDigest bOutRow v₁).bp.define s hist dr,
            (shdU1Vo tag Rp wDigest bOutRow v₂).bp.define s hist dr with
      | .error _, .error _ => True
      | .ok df₁, .ok df₂ => TabsShapeEq df₁.tabs df₂.tabs ∧ df₁.hosted = df₂.hosted
      | _, _ => False := fun s hist dr => by
    change match outcDefine (rcVerdict (shdP_outcPub Rp wDigest) v₁) (shdP_outcGeo bOutRow) s hist dr,
                 outcDefine (rcVerdict (shdP_outcPub Rp wDigest) v₂) (shdP_outcGeo bOutRow) s hist dr with
      | .error _, .error _ => True
      | .ok df₁, .ok df₂ => TabsShapeEq df₁.tabs df₂.tabs ∧ df₁.hosted = df₂.hosted
      | _, _ => False
    exact outcDefine_tabsShapeEq (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) v₁ v₂ s hist dr
  exact ⟨hLay, hDr, hGeom, hKind, hLC, hEL, hOGa, hOGh, hDef⟩

theorem outcSegFixedU1Prog_shape_indep (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ)
    (x₁ x₂ : shieldS0.Tok → ℕ) (hx₁ : (classifyModelP Rp).admissible x₁) (hx₂ : (classifyModelP Rp).admissible x₂)
    (c₁ c₂ : ShdU1Coins) (active : Bool)
    (cr₁ cr₂ : Carry) (hCr : cr₁.pending.map Exec.Block.ZClaim.parts = cr₂.pending.map Exec.Block.ZClaim.parts)
    (treeB26 : MerkleLevels 15) (bnd startTag : Dig) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    OutcShapeRelU1
      ((outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
        x₁ hx₁ c₁ active cr₁ treeB26 bnd startTag t).res H v base)
      ((outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
        x₂ hx₂ c₂ active cr₂ treeB26 bnd startTag t).res H v base) := by
  unfold outcSegFixedU1Prog
  set v₁ := (classifySpecP Rp x₁).getD 0
  set v₂ := (classifySpecP Rp x₂).getD 0
  obtain ⟨hLay, hDr, hGeom, hKind, hLC, hEL, hOGa, hOGh, hDef⟩ := shdU1Vo_fields tag Rp wDigest bOutRow v₁ v₂
  have h290₁ := shdP_outc_slotsFixedLen tag Rp wDigest bOutRow v₁
  have h290₂ := shdP_outc_slotsFixedLen tag Rp wDigest bOutRow v₂
  have hTRB : (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨26, by omega⟩).rows.length
      = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨26, by omega⟩).rows.length := by
    rw [(shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨26, by omega⟩).rows_len,
        (shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨26, by omega⟩).rows_len]
  refine u1_res_eq_rel (B := OutcShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf1 => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tFrame => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeA => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _)
    (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) ((absorbRootKeyed_res ..).trans (absorbRootKeyed_res ..).symm) fun tA => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (merkleTableProg_ptLen Lq _ tag 12 (2 * 8 + 4) _ _ _)
    (merkleTableProg_ptLen Lq _ tag 12 (2 * 8 + 4) _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeM => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tM => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (trChallengeFp2VecKeyed_ptLen Lq _ key 2 _) (trChallengeFp2VecKeyed_ptLen Lq _ key 2 _) rfl fun chR => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (merkleTableProg_ptLen Lq _ tag 14 38 _ _ _)
    (merkleTableProg_ptLen Lq _ tag 14 38 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeH => ?_
  refine u1_res_eq_rel (B := OutcShapeRelU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _)
    (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) ((absorbRootKeyed_res ..).trans (absorbRootKeyed_res ..).symm) fun t3 => ?_
  refine res_andThen_slots_shape (B := OutcShapeRelU1) hDr hGeom hKind hLC hEL hDef h290₁ h290₂ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ fun slR₁ slR₂ ⟨hslTr, hslOpt⟩ => ?_
  rcases slR₁ with ⟨so₁, st₁⟩
  rcases slR₂ with ⟨so₂, st₂⟩
  dsimp only at hslTr hslOpt
  subst hslTr
  refine res_andThen_rel (B := OutcShapeRelU1)
    (A := fun m₁ m₂ : Exec.Block.MaskOpening × Tr => m₁.2 = m₂.2)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _)
    ((zkBMaskFixedProg_res_tr Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _ H v _).trans
      (zkBMaskFixedProg_res_tr Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _ H v _).symm)
    fun mR₁ mR₂ hmTr => ?_
  rcases mR₁ with ⟨mo₁, mt₁⟩
  rcases mR₂ with ⟨mo₂, mt₂⟩
  dsimp only at hmTr
  subst hmTr
  cases so₁ with
  | none =>
    cases so₂ with
    | some _ => cases hslOpt
    | none =>
      refine res_andThen_rel (B := OutcShapeRelU1)
        (A := fun a₁ a₂ : Option Exec.Block.OpeningZk × Tr => a₁.2 = a₂.2 ∧ a₁.1.isSome = a₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ hOGa _ _
          (by rw [shdP_outcTA_rows_len, shdP_outcTA_rows_len]) _ _ _ _ rfl _ _ (by rw [hOGa]) [] [] rfl _ H v _)
        fun aR₁ aR₂ ⟨haTr, haS⟩ => ?_
      rcases aR₁ with ⟨ao₁, at₁⟩; rcases aR₂ with ⟨ao₂, at₂⟩
      dsimp only at haTr haS; subst haTr
      refine res_andThen_rel (B := OutcShapeRelU1)
        (A := fun h₁ h₂ : Option Exec.Block.OpeningZk × Tr => h₁.2 = h₂.2 ∧ h₁.1.isSome = h₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ hOGh _ _
          (by rw [shdP_outcTH_rows_len, shdP_outcTH_rows_len]) _ _ _ _ (by simp [haS]) _ _ (by rw [hOGh]) [] [] rfl _ H v _)
        fun hR₁ hR₂ ⟨hhTr, hhS⟩ => ?_
      rcases hR₁ with ⟨ho₁, ht₁⟩; rcases hR₂ with ⟨ho₂, ht₂⟩
      dsimp only at hhTr hhS; subst hhTr
      refine res_andThen_rel (B := OutcShapeRelU1)
        (A := fun b₁ b₂ : Option Exec.Block.OpeningZk × Tr => b₁.2 = b₂.2 ∧ b₁.1.isSome = b₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 2 38 2 _ _ rfl _ _
          hTRB treeB26 treeB26 _ _ (by simp [haS, hhS]) _ _ rfl [] [] rfl _ H v _)
        fun bR₁ bR₂ ⟨hbTr, _⟩ => ?_
      rcases bR₁ with ⟨bo₁, bt₁⟩; rcases bR₂ with ⟨bo₂, bt₂⟩
      dsimp only at hbTr; subst hbTr
      exact ⟨rfl, rfl⟩
  | some v1 =>
    cases so₂ with
    | none => cases hslOpt
    | some v2 =>
      rcases v1 with ⟨sps₁, recs₁, acc₁⟩
      rcases v2 with ⟨sps₂, recs₂, acc₂⟩
      dsimp only at hslOpt
      have houtNil : (acc₁.claims.out = []) ↔ (acc₂.claims.out = []) := by
        have hlen : acc₁.claims.out.length = acc₂.claims.out.length := by
          have := congrArg List.length hslOpt.2.2.2.2.2.2.2; simpa using this
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlen]
      have hact2 : decide ((acc₁.fs ++ acc₁.hostFs).length = (shdU1Vo tag Rp wDigest bOutRow v₁).lay.nFunctionals ∧ acc₁.claims.out = [])
          = decide ((acc₂.fs ++ acc₂.hostFs).length = (shdU1Vo tag Rp wDigest bOutRow v₂).lay.nFunctionals ∧ acc₂.claims.out = []) := by
        rw [hLay]; simp [hslOpt.2.2.1, hslOpt.2.2.2.1, houtNil]
      have hhA : openingHdrOk (shdP_outcOpenGeomA (shdU1Vo tag Rp wDigest bOutRow v₁)) 12 acc₁.claims.a
          = openingHdrOk (shdP_outcOpenGeomA (shdU1Vo tag Rp wDigest bOutRow v₂)) 12 acc₂.claims.a := by
        rw [hOGa]; exact u1_openingHdrOk_of_parts _ 12 hslOpt.2.2.2.2.1
      have hPartsH : (acc₁.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow v₁).lay.logupSumClaim]).map Exec.Block.ZClaim.parts
          = (acc₂.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow v₂).lay.logupSumClaim]).map Exec.Block.ZClaim.parts := by
        rw [hLay]; simp [hslOpt.2.2.2.2.2.1]
      have hhH : openingHdrOk (shdP_outcOpenGeomH (shdU1Vo tag Rp wDigest bOutRow v₁)) 12 (acc₁.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow v₁).lay.logupSumClaim])
          = openingHdrOk (shdP_outcOpenGeomH (shdU1Vo tag Rp wDigest bOutRow v₂)) 12 (acc₂.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow v₂).lay.logupSumClaim]) := by
        rw [hOGh]; exact u1_openingHdrOk_of_parts _ 12 hPartsH
      have hPartsB : (cr₁.pending ++ acc₁.claims.inp).map Exec.Block.ZClaim.parts
          = (cr₂.pending ++ acc₂.claims.inp).map Exec.Block.ZClaim.parts := by
        simp [hCr, hslOpt.2.2.2.2.2.2.1]
      have hhB := u1_openingHdrOk_of_parts shdP_bndOpenGeom 14 hPartsB
      refine res_andThen_rel (B := OutcShapeRelU1)
        (A := fun a₁ a₂ : Option Exec.Block.OpeningZk × Tr => a₁.2 = a₂.2 ∧ a₁.1.isSome = a₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ hOGa _ _
          (by rw [shdP_outcTA_rows_len, shdP_outcTA_rows_len]) _ _ _ _ hact2 _ _ hhA acc₁.claims.a acc₂.claims.a hslOpt.2.2.2.2.1 _ H v _)
        fun aR₁ aR₂ ⟨haTr, haS⟩ => ?_
      rcases aR₁ with ⟨ao₁, at₁⟩; rcases aR₂ with ⟨ao₂, at₂⟩
      dsimp only at haTr haS; subst haTr
      refine res_andThen_rel (B := OutcShapeRelU1)
        (A := fun h₁ h₂ : Option Exec.Block.OpeningZk × Tr => h₁.2 = h₂.2 ∧ h₁.1.isSome = h₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ hOGh _ _
          (by rw [shdP_outcTH_rows_len, shdP_outcTH_rows_len]) _ _ _ _ (by simp only [hact2, haS]) _ _ hhH _ _ hPartsH _ H v _)
        fun hR₁ hR₂ ⟨hhTr, hhS⟩ => ?_
      rcases hR₁ with ⟨ho₁, ht₁⟩; rcases hR₂ with ⟨ho₂, ht₂⟩
      dsimp only at hhTr hhS; subst hhTr
      refine res_andThen_rel (B := OutcShapeRelU1)
        (A := fun b₁ b₂ : Option Exec.Block.OpeningZk × Tr => b₁.2 = b₂.2 ∧ b₁.1.isSome = b₂.1.isSome)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _)
        (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _)
        (u1_openingAuditFixedProg_res_shape_indep' Lq hL20 key w16r2Prm 15 2 38 2 _ _ rfl _ _
          hTRB treeB26 treeB26 _ _ (by simp only [hact2, haS, hhS]) _ _ hhB _ _ hPartsB _ H v _)
        fun bR₁ bR₂ ⟨hbTr, hbS⟩ => ?_
      rcases bR₁ with ⟨bo₁, bt₁⟩; rcases bR₂ with ⟨bo₂, bt₂⟩
      dsimp only at hbTr hbS; subst hbTr
      cases ao₁ <;> cases ao₂ <;> try (simp at haS)
      · exact ⟨rfl, rfl⟩
      · cases ho₁ <;> cases ho₂ <;> try (simp at hhS)
        · exact ⟨rfl, rfl⟩
        · cases bo₁ <;> cases bo₂ <;> try (simp at hbS)
          · exact ⟨rfl, rfl⟩
          · simp only [OutcShapeRelU1, OutcShapeRel, Option.isSome_some, Bool.and_true, hact2]
            by_cases hc : decide ((acc₂.fs ++ acc₂.hostFs).length = (shdU1Vo tag Rp wDigest bOutRow v₂).lay.nFunctionals ∧ acc₂.claims.out = []) = true
            · simp only [hc, ↓reduceIte]; exact ⟨rfl, rfl⟩
            · simp only [hc]; exact ⟨rfl, rfl⟩

def shdU1RunActiveOf {α β γ : Type}
    (inc : Option (α × Carry) × MerkleLevels 15 × Tr)
    (blk : Bool → Carry → MerkleLevels 15 → Tr → Option (β × Carry) × MerkleLevels 15 × Tr × Dig)
    (out : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option γ × Tr) : Prop :=
  let b := blk inc.1.isSome (carryOf inc.1) inc.2.1 inc.2.2
  let o := out b.1.isSome (carryOf b.1) b.2.1 b.2.2.2 b.2.2.1
  inc.1.isSome = true ∧ b.1.isSome = true ∧ o.1.isSome = true

def shdU1RunOutOf {Hdr : Type}
    (hdr : Hdr) (refused : ClsStmt Hdr) (v : Fin shdU1_zkResPts → Dig) (verdict : ℕ)
    (inc : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr)
    (blk : Bool → Carry → MerkleLevels 15 → Tr → Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig)
    (out : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option (Dig → List UInt8) × Tr) :
    ClsStmt Hdr × List (List UInt8) :=
  let vf := shdU1ExtV v
  let b := blk inc.1.isSome (carryOf inc.1) inc.2.1 inc.2.2
  let o := out b.1.isSome (carryOf b.1) b.2.1 b.2.2.2 b.2.2.1
  match inc.1, b.1, o.1 with
  | some (incEnc, _), some (blkBytes, _), some outEnc =>
    (honestStmt hdr (levelsOfV vf 11 0).getRoot verdict,
      incEnc (posTagOfV vf (4104 + incSegFixedU1Len)) ::
        (blkBytes ++ [outEnc (posTagOfV vf (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 + outcSegFixedU1Len))]))
  | _, _, _ => (refused, [])

/-- Active-run predicate for `(x, c)` at oracle-output stream `v : ℕ → Dig`: all 28 W16R2 segments succeed. -/
def shdU1RunActive {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (v : ℕ → Dig) : Prop :=
  shdU1RunActiveOf
    ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c
      (levelsOfV v 11 0) (v 4101) (posTagOfV v 4102) ⟨v 4101, 0, key⟩).res (fun _ => default) v 4104)
    (fun act cr trB t => (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x.1 x.2 c 0 26 (by omega) act cr trB (v 4101) (posTagOfV v (4104 + incSegFixedU1Len)) t).res
      (fun _ => default) v (4104 + incSegFixedU1Len + 2))
    (fun act cr trB st t => (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x.1 x.2 c act cr trB (v 4101) st t).res
      (fun _ => default) v (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26))

private theorem eq_shdU1RunOutOf {Hdr : Type}
    (hdr : Hdr) (refused : ClsStmt Hdr) (v : Fin shdU1_zkResPts → Dig) (verdict : ℕ)
    (inc : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr)
    (blk : Bool → Carry → MerkleLevels 15 → Tr → Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig)
    (out : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option (Dig → List UInt8) × Tr)
    {incV : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr}
    {blkV : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig}
    {outV : Option (Dig → List UInt8) × Tr}
    {lhs : ClsStmt Hdr × List (List UInt8)}
    (hInc : incV = inc)
    (hBlk : blkV = blk incV.1.isSome (carryOf incV.1) incV.2.1 incV.2.2)
    (hOut : outV = out blkV.1.isSome (carryOf blkV.1) blkV.2.1 blkV.2.2.2 blkV.2.2.1)
    (hlhs : lhs =
      match incV.1, blkV.1, outV.1 with
      | some (incEnc, _), some (blkBytes, _), some outEnc =>
        (honestStmt hdr (levelsOfV (shdU1ExtV v) 11 0).getRoot verdict,
          incEnc (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) ::
            (blkBytes ++ [outEnc (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 + outcSegFixedU1Len))]))
      | _, _, _ => (refused, [])) :
    lhs = shdU1RunOutOf hdr refused v verdict inc blk out := by
  subst hInc; subst hBlk; subst hOut; exact hlhs

theorem shdU1RunOutOf_eq_some {Hdr : Type}
    (hdr : Hdr) (refused : ClsStmt Hdr) (v : Fin shdU1_zkResPts → Dig) (verdict : ℕ)
    {inc : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr}
    {blk : Bool → Carry → MerkleLevels 15 → Tr → Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig}
    {out : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option (Dig → List UInt8) × Tr}
    {incEnc : Dig → List UInt8} {cr0 : Carry} {trB0 : MerkleLevels 15} {tInc : Tr}
    {blkBs : List (List UInt8)} {cr26 : Carry} {trB26 : MerkleLevels 15} {tBlk : Tr} {eBlk : Dig}
    {outEnc : Dig → List UInt8}
    (hInc1 : inc.1 = some (incEnc, cr0)) (hIncTr : inc.2.1 = trB0) (hIncT : inc.2.2 = tInc)
    (hBlk1 : (blk true cr0 trB0 tInc).1 = some (blkBs, cr26))
    (hBlkTr : (blk true cr0 trB0 tInc).2.1 = trB26)
    (hBlkT : (blk true cr0 trB0 tInc).2.2.1 = tBlk)
    (hBlkE : (blk true cr0 trB0 tInc).2.2.2 = eBlk)
    (hOut1 : (out true cr26 trB26 eBlk tBlk).1 = some outEnc) :
    shdU1RunOutOf hdr refused v verdict inc blk out =
      (honestStmt hdr (levelsOfV (shdU1ExtV v) 11 0).getRoot verdict,
        incEnc (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) ::
          (blkBs ++ [outEnc (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 + outcSegFixedU1Len))])) := by
  unfold shdU1RunOutOf
  rcases inc with ⟨o1, tr1, t1⟩; dsimp only at hInc1 hIncTr hIncT; rw [hInc1, hIncTr, hIncT]
  dsimp only [Option.isSome_some, carryOf]
  rcases hB : blk true cr0 trB0 tInc with ⟨o2, tr2, t2, e2⟩
  rw [hB] at hBlk1 hBlkTr hBlkT hBlkE; dsimp only at hBlk1 hBlkTr hBlkT hBlkE; rw [hBlk1, hBlkTr, hBlkT, hBlkE]
  dsimp only [Option.isSome_some, carryOf]
  rcases hO : out true cr26 trB26 eBlk tBlk with ⟨o3, t3⟩
  rw [hO] at hOut1; dsimp only at hOut1; rw [hOut1]

private theorem shdU1RunOutOf_of_not_active {Hdr : Type}
    (hdr : Hdr) (refused : ClsStmt Hdr) (v : Fin shdU1_zkResPts → Dig) (verdict : ℕ)
    (inc : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr)
    (blk : Bool → Carry → MerkleLevels 15 → Tr → Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig)
    (out : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option (Dig → List UInt8) × Tr)
    (hna : ¬ shdU1RunActiveOf inc blk out) :
    shdU1RunOutOf hdr refused v verdict inc blk out = (refused, []) := by
  unfold shdU1RunActiveOf shdU1RunOutOf at *
  rcases inc with ⟨o1, tr1, t1⟩
  cases o1 with
  | none => rfl
  | some incV =>
    dsimp only [Option.isSome_some, carryOf] at hna ⊢
    rcases hB : blk true incV.2 tr1 t1 with ⟨o2, tr2, t2, e2⟩
    rw [hB] at hna; dsimp only at hna
    cases o2 with
    | none => rfl
    | some blkV =>
      dsimp only [Option.isSome_some, carryOf] at hna ⊢
      rcases hO : out true blkV.2 tr2 e2 t2 with ⟨o3, t3⟩
      rw [hO] at hna; dsimp only at hna
      cases o3 with
      | none => rfl
      | some outV => exact absurd ⟨rfl, rfl, rfl⟩ hna

private theorem shdU1RunOutOf_congr {Hdr : Type}
    (hdr : Hdr) (refused : ClsStmt Hdr) (v : Fin shdU1_zkResPts → Dig) (verdict : ℕ)
    {inc₁ inc₂ : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr}
    {blk₁ blk₂ : Bool → Carry → MerkleLevels 15 → Tr → Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig}
    {out₁ out₂ : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option (Dig → List UInt8) × Tr}
    (hInc : inc₁ = inc₂)
    (hBlk : ∀ act cr trB t, blk₁ act cr trB t = blk₂ act cr trB t)
    (hOut : ∀ act cr trB st t, out₁ act cr trB st t = out₂ act cr trB st t) :
    shdU1RunOutOf hdr refused v verdict inc₁ blk₁ out₁
      = shdU1RunOutOf hdr refused v verdict inc₂ blk₂ out₂ := by
  subst hInc
  have hb : blk₁ = blk₂ := funext fun a => funext fun b => funext fun c => funext fun d => hBlk a b c d
  have ho : out₁ = out₂ := funext fun a => funext fun b => funext fun c => funext fun d => funext fun e => hOut a b c d e
  subst hb ho; rfl

theorem shdU1RunOutOf_active_eq {Hdr : Type}
    (hdr : Hdr) (refused : ClsStmt Hdr) (v : Fin shdU1_zkResPts → Dig) (verdict₁ verdict₂ : ℕ)
    (inc₁ inc₂ : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr)
    (blk₁ blk₂ : Bool → Carry → MerkleLevels 15 → Tr → Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig)
    (out₁ out₂ : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option (Dig → List UInt8) × Tr)
    (ha₁ : shdU1RunActiveOf inc₁ blk₁ out₁) (ha₂ : shdU1RunActiveOf inc₂ blk₂ out₂)
    (heq : shdU1RunOutOf hdr refused v verdict₁ inc₁ blk₁ out₁ = shdU1RunOutOf hdr refused v verdict₂ inc₂ blk₂ out₂) :
    ∃ (incEnc₁ incEnc₂ : Dig → List UInt8) (cr0₁ cr0₂ : Carry) (trB0₁ trB0₂ : MerkleLevels 15) (tInc₁ tInc₂ : Tr)
      (blkBs₁ blkBs₂ : List (List UInt8)) (cr26₁ cr26₂ : Carry) (trB26₁ trB26₂ : MerkleLevels 15) (tBlk₁ tBlk₂ : Tr) (eBlk₁ eBlk₂ : Dig)
      (outEnc₁ outEnc₂ : Dig → List UInt8) (tOut₁ tOut₂ : Tr),
      inc₁ = (some (incEnc₁, cr0₁), trB0₁, tInc₁)
      ∧ inc₂ = (some (incEnc₂, cr0₂), trB0₂, tInc₂)
      ∧ blk₁ true cr0₁ trB0₁ tInc₁ = (some (blkBs₁, cr26₁), trB26₁, tBlk₁, eBlk₁)
      ∧ blk₂ true cr0₂ trB0₂ tInc₂ = (some (blkBs₂, cr26₂), trB26₂, tBlk₂, eBlk₂)
      ∧ out₁ true cr26₁ trB26₁ eBlk₁ tBlk₁ = (some outEnc₁, tOut₁)
      ∧ out₂ true cr26₂ trB26₂ eBlk₂ tBlk₂ = (some outEnc₂, tOut₂)
      ∧ verdict₁ = verdict₂
      ∧ incEnc₁ (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) = incEnc₂ (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len))
      ∧ blkBs₁ = blkBs₂
      ∧ outEnc₁ (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 + outcSegFixedU1Len))
        = outEnc₂ (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 + outcSegFixedU1Len)) := by
  unfold shdU1RunActiveOf at ha₁ ha₂
  unfold shdU1RunOutOf at heq
  rcases inc₁ with ⟨oInc1, trB0_1, tInc1⟩
  rcases inc₂ with ⟨oInc2, trB0_2, tInc2⟩
  dsimp only at ha₁ ha₂ heq
  cases oInc1 with | none => simp at ha₁ | some vInc1 =>
  cases oInc2 with | none => simp at ha₂ | some vInc2 =>
  rcases vInc1 with ⟨incEnc1, cr0_1⟩; rcases vInc2 with ⟨incEnc2, cr0_2⟩
  dsimp only [Option.isSome_some, carryOf] at ha₁ ha₂ heq
  rcases hB1 : blk₁ true cr0_1 trB0_1 tInc1 with ⟨oBlk1, trB26_1, tBlk1, eBlk1⟩
  rcases hB2 : blk₂ true cr0_2 trB0_2 tInc2 with ⟨oBlk2, trB26_2, tBlk2, eBlk2⟩
  rw [hB1] at ha₁ heq; rw [hB2] at ha₂ heq; dsimp only at ha₁ ha₂ heq
  cases oBlk1 with | none => simp at ha₁ | some vBlk1 =>
  cases oBlk2 with | none => simp at ha₂ | some vBlk2 =>
  rcases vBlk1 with ⟨blkBs1, cr26_1⟩; rcases vBlk2 with ⟨blkBs2, cr26_2⟩
  dsimp only [Option.isSome_some, carryOf] at ha₁ ha₂ heq
  rcases hO1 : out₁ true cr26_1 trB26_1 eBlk1 tBlk1 with ⟨oOut1, tOut1⟩
  rcases hO2 : out₂ true cr26_2 trB26_2 eBlk2 tBlk2 with ⟨oOut2, tOut2⟩
  rw [hO1] at ha₁ heq; rw [hO2] at ha₂ heq; dsimp only at ha₁ ha₂ heq
  cases oOut1 with | none => simp at ha₁ | some outEnc1 =>
  cases oOut2 with | none => simp at ha₂ | some outEnc2 =>
  simp only [Prod.mk.injEq, List.cons.injEq] at heq
  obtain ⟨hStmt, hIncB, hTail⟩ := heq
  have hRev := congrArg List.reverse hTail
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hRev
  exact ⟨incEnc1, incEnc2, cr0_1, cr0_2, trB0_1, trB0_2, tInc1, tInc2,
    blkBs1, blkBs2, cr26_1, cr26_2, trB26_1, trB26_2, tBlk1, tBlk2, eBlk1, eBlk2,
    outEnc1, outEnc2, tOut1, tOut2,
    rfl, rfl, hB1, hB2, hO1, hO2, congrArg ClsStmt.verdict hStmt, hIncB,
    List.reverse_injective hRev.2, hRev.1⟩

private theorem u1_res_andThen_eq_at {Q D α β : Type} {H : Q → D} {v : ℕ → D}
    {p : PProg Q D α} {k : α → PProg Q D β} {n base base' : ℕ} {a : α} {y : β}
    (hp : p.PtLen n) (hb : base + n = base') (ha : p.res H v base = a) (hk : (k a).res H v base' = y) :
    (p.andThen k).res H v base = y := by
  rw [PProg.res_andThen H v p k n base hp, hb, ha, hk]

private theorem u1_res_andThen_step {Q D α β : Type} {H : Q → D} {v : ℕ → D}
    {p : PProg Q D α} {k : α → PProg Q D β} {n base base' : ℕ} {y : β}
    (hp : p.PtLen n) (hb : base + n = base')
    (hk : ∀ a, a = p.res H v base → (k a).res H v base' = y) :
    (p.andThen k).res H v base = y := by
  rw [PProg.res_andThen H v p k n base hp, hb]
  exact hk _ rfl

/-- Exact `.outOf` expansion of `shdU1_runFixedProg` at any `(x, c, v)`. -/
theorem shdU1_runFixedProg_outOf_eq {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (v : Fin shdU1_zkResPts → Dig) :
    PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c) v =
      shdU1RunOutOf hdr refused v ((classifySpecP Rp x.1).getD 0)
        ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c
          (levelsOfV (shdU1ExtV v) 11 0) (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) 4102) ⟨shdU1ExtV v 4101, 0, key⟩).res
          (fun _ => default) (shdU1ExtV v) 4104)
        (fun act cr trB t => (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x.1 x.2 c 0 26 (by omega) act cr trB (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) t).res
          (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2))
        (fun act cr trB st t => (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
          x.1 x.2 c act cr trB (shdU1ExtV v 4101) st t).res
          (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26)) := by
  change (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
    ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c).res (fun _ => default) (shdU1ExtV v) 0 = _
  unfold shdU1_runFixedProg
  refine u1_res_andThen_eq_at (merkleTableProg_ptLen Lq _ tag 11 6 _ _ _) (by norm_num : 0 + (2 ^ 11 + (2 ^ 11 - 1)) = 4095)
    (merkleTableProg_res ..) ?_
  refine u1_res_andThen_eq_at (shdU1_hdrPProgF_ptLen Lq hL20 key (hw hdr) hfit _ _) (by norm_num : 4095 + 7 = 4102)
    (a := ⟨shdU1ExtV v 4101, 0, key⟩) (shdU1_hdrPProgF_res ..) ?_
  rw [show ({ state := shdU1ExtV v 4101, counter := 0, key := key } : Tr).state = shdU1ExtV v 4101 from rfl]
  refine u1_res_andThen_eq_at (posTagKeyed_ptLen Lq _ key _) (by norm_num : 4102 + 2 = 4104)
    (posTagKeyed_res ..) ?_
  refine u1_res_andThen_step (incSegFixedU1Prog_ptLen (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c _ _ _ _)
    rfl fun ⟨oInc, trB0, tInc⟩ hIncV => ?_
  refine u1_res_andThen_eq_at (posTagKeyed_ptLen Lq _ key _) rfl (posTagKeyed_res ..) ?_
  rcases oInc with _ | ⟨incEnc, cr0⟩ <;> (
    dsimp only [Option.isSome_none, Option.isSome_some]
    refine u1_res_andThen_step
      (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x.1 x.2 c 0 26 (by omega) _ _ _ _ _ _)
      rfl fun ⟨oBlk, trB26, tBlk, eBlk⟩ hBlkV => ?_
    rcases oBlk with _ | ⟨blkBs, cr26⟩ <;> (
      dsimp only [Option.isSome_none, Option.isSome_some]
      refine u1_res_andThen_step
        (outcSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
          x.1 x.2 c _ _ _ _ _ _)
        rfl fun ⟨oOut, tOut⟩ hOutV => ?_
      refine u1_res_andThen_eq_at (posTagKeyed_ptLen Lq _ key _) rfl (posTagKeyed_res ..) ?_
      apply eq_shdU1RunOutOf
      · exact hIncV
      · exact hBlkV
      · exact hOutV
      · cases oOut <;> rfl))

private theorem u1_option_carry_of_match {α : Type} {o₁ o₂ : Option (α × Carry)}
    (h : CarryOptRel o₁ o₂) :
    o₁.isSome = o₂.isSome
      ∧ (carryOf o₁).pending.map Exec.Block.ZClaim.parts
        = (carryOf o₂).pending.map Exec.Block.ZClaim.parts := by
  cases o₁ <;> cases o₂ <;> first | exact False.elim h | exact ⟨rfl, rfl⟩ | exact ⟨rfl, h⟩

private theorem shdU1RunActive_congr
    (inc1 inc2 : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr)
    (blk1 blk2 : Bool → Carry → MerkleLevels 15 → Tr → Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig)
    (out1 out2 : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option (Dig → List UInt8) × Tr)
    (hInc : SegShapeRelU1 inc1 inc2)
    (hBlk : ∀ (act : Bool) (c1 c2 : Carry) (trB : MerkleLevels 15) (t : Tr),
      c1.pending.map Exec.Block.ZClaim.parts = c2.pending.map Exec.Block.ZClaim.parts →
      ChainShapeRelU1 (blk1 act c1 trB t) (blk2 act c2 trB t))
    (hOut : ∀ (act : Bool) (c1 c2 : Carry) (trB : MerkleLevels 15) (st : Dig) (t : Tr),
      c1.pending.map Exec.Block.ZClaim.parts = c2.pending.map Exec.Block.ZClaim.parts →
      OutcShapeRelU1 (out1 act c1 trB st t) (out2 act c2 trB st t)) :
    shdU1RunActiveOf inc1 blk1 out1 ↔ shdU1RunActiveOf inc2 blk2 out2 := by
  unfold shdU1RunActiveOf
  unfold SegShapeRelU1 at hInc
  dsimp only
  obtain ⟨hIncSome, hCr0⟩ := u1_option_carry_of_match hInc.2.2
  rw [hInc.1, hInc.2.1, hIncSome]
  have hb := hBlk inc2.1.isSome (carryOf inc1.1) (carryOf inc2.1) inc2.2.1 inc2.2.2 hCr0
  unfold ChainShapeRelU1 at hb
  obtain ⟨hBlkSome, hCr26⟩ := u1_option_carry_of_match hb.2
  set b1 := blk1 inc2.1.isSome (carryOf inc1.1) inc2.2.1 inc2.2.2
  set b2 := blk2 inc2.1.isSome (carryOf inc2.1) inc2.2.1 inc2.2.2
  rw [hb.1, hBlkSome]
  have ho := hOut b2.1.isSome (carryOf b1.1) (carryOf b2.1) b2.2.1 b2.2.2.2 b2.2.2.1 hCr26
  unfold OutcShapeRelU1 OutcShapeRel at ho
  rw [ho.2]

/-- **`shdU1RunActive` is 100% independent of `(x, c)`** (depends ONLY on `v` and public run params,
including verdict-independent `outcDefine` tab shapes, W16R2 `blkU1AlphaBad`, `shdU1_blkOpenGeomA/H`,
and `shdP_bndOpenGeom`)! -/
theorem shdU1_runFixedProg_active_indep {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x₁ x₂ : {x // (classifyModelP Rp).admissible x}) (c₁ c₂ : ShdU1Coins) (v : ℕ → Dig) :
    shdU1RunActive (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₁ c₁ v
      ↔ shdU1RunActive (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₂ c₂ v := by
  unfold shdU1RunActive
  refine shdU1RunActive_congr _ _ _ _ _ _ ?_ ?_ ?_
  · exact incSegFixedU1Prog_shape_indep (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₁.1 x₂.1 c₁ c₂
      (levelsOfV v 11 0) (v 4101) (posTagOfV v 4102) ⟨v 4101, 0, key⟩ (fun _ => default) v 4104
  · intro act cr1 cr2 trB t hCr
    exact blkChainFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x₁.1 x₂.1 x₁.2 x₂.2 c₁ c₂ (fun _ => default) v 0 26 (by omega) act cr1 cr2 trB
      (v 4101) (posTagOfV v (4104 + incSegFixedU1Len)) t (4104 + incSegFixedU1Len + 2) hCr
  · intro act cr1 cr2 trB st t hCr
    exact outcSegFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x₁.1 x₂.1 x₁.2 x₂.2 c₁ c₂ act cr1 cr2 hCr trB (v 4101) st t (fun _ => default) v
      (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26)

/-- **Pure `v`-only refusal event `G v`** for `shdU1_runFixedProg` (independent of `(x, c)`). -/
def shdU1RunRefused {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (v : Fin shdU1_zkResPts → Dig) : Prop :=
  ∀ (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins),
    ¬ shdU1RunActive (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c (shdU1ExtV v)

/-- Whenever `shdU1RunRefused ... v` holds, `PProg.outOf (shdU1_runFixedProg ...) v = (refused, [])`! -/
theorem shdU1_runFixedProg_outOf_refused {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (v : Fin shdU1_zkResPts → Dig)
    (hg : shdU1RunRefused (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig v) :
    PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c) v = (refused, []) := by
  rw [shdU1_runFixedProg_outOf_eq]
  exact shdU1RunOutOf_of_not_active hdr refused v _ _ _ _ (hg x c)

theorem not_shdU1RunRefused_active {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (v : Fin shdU1_zkResPts → Dig)
    (hng : ¬ shdU1RunRefused (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig v) :
    shdU1RunActive (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c (shdU1ExtV v) := by
  unfold shdU1RunRefused at hng
  push Not at hng
  obtain ⟨x₀, c₀, ha₀⟩ := hng
  exact (shdU1_runFixedProg_active_indep (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
    ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x x₀ c c₀ (shdU1ExtV v)).mpr ha₀

end PureRefusalU1

/-! ## 3. Unopened-Leaf Salt Invariance Across All 112 W16R2 Trees (`shdU1_runFixedProg_setLeaf_outOf`) -/

section SaltInvarianceU1

theorem shdU1_bndTableAt_setLeaf_rows_cols (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (idx : Fin 27) :
    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)) (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d)) x hx idx).rows
        = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx).rows
      ∧ (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)) (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d)) x hx idx).cols
        = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx).cols := by
  rcases idx with ⟨i, hi⟩
  cases i with
  | zero =>
    have h := shdU1IncRndOf_setLeaf_poly c id d
    have hD : shdP_incTBData Rp x (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).toR13
        = shdP_incTBData Rp x (shdU1IncRndOf c).toR13 := by
      funext r col; unfold shdP_incTBData IncRandU1.toR13; dsimp only
      rw [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1]
    refine ⟨?_, ?_⟩ <;> simp only [shdU1_bndTableAt, shdU1_incTB, mkPcsTable, hD, h.2.2.2.2.2.2.2.2.2.1]
  | succ k =>
    have h := shdU1BlkRndOf_setLeaf_poly c id d ⟨k, by omega⟩
    have hD : shdP_outcBndData (shdU1_blkState Rp hR hweights hinPub x hx ⟨k + 1, hi⟩) (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) ⟨k, by omega⟩).bnd.toR13
        = shdP_outcBndData (shdU1_blkState Rp hR hweights hinPub x hx ⟨k + 1, hi⟩) (shdU1BlkRndOf c ⟨k, by omega⟩).bnd.toR13 := by
      funext r col; unfold shdP_outcBndData BndRandU1.toR13; dsimp only
      rw [h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    refine ⟨?_, ?_⟩ <;> simp only [shdU1_bndTableAt, blkU1TB, shdU1_bndTable, mkPcsTable, hD, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

theorem shdU1_bndTableAt_salts_eq_leafSalt (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (idx : Fin 27) (j : Fin (2 ^ 15)) :
    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx).salts j.val
      = shdU1LeafSalt c ⟨.bnd idx, j⟩ := by
  rcases idx with ⟨i, hi⟩
  cases i with
  | zero =>
    simp only [shdU1_bndTableAt, shdU1_incTB, mkPcsTable]
    exact shdU1IncRndOf_bSalts_eq_leafSalt c j
  | succ k =>
    simp only [shdU1_bndTableAt, blkU1TB, shdU1_bndTable, mkPcsTable]
    exact shdU1BndRndOf_bSalts_eq_leafSalt c ⟨k + 1, hi⟩ j

/-- Helper: whenever `id.2.val ∉ shdU1OpenedCols v id.1`, every opened column `j ∈ shdU1OpenedCols v tid`
has `id ≠ ⟨tid, ⟨j, hj⟩⟩`, so `shdU1LeafSalt (shdU1CoinsSetLeaf c id d)` equals `shdU1LeafSalt c` there! -/
private theorem shdU1LeafSalt_setLeaf_eq_of_not_opened (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig)
    (v : Fin shdU1_zkResPts → Dig) (hnot : id.2.val ∉ shdU1OpenedCols v id.1)
    (tid : ShdTreeId) (j : ℕ) (hj : j ∈ shdU1OpenedCols v tid) :
    shdU1LeafSalt (shdU1CoinsSetLeaf c id d) ⟨tid, ⟨j, shdU1OpenedCols_lt v tid j hj⟩⟩
      = shdU1LeafSalt c ⟨tid, ⟨j, shdU1OpenedCols_lt v tid j hj⟩⟩ := by
  apply shdU1LeafSalt_setLeaf_ne
  intro heq
  rcases id with ⟨tid', j'⟩
  have ht : tid = tid' := congrArg Sigma.fst heq
  subst ht
  have hv : j = j'.val := by
    have := eq_of_heq (Sigma.mk.inj heq).2
    exact congrArg Fin.val this
  exact hnot (hv ▸ hj)

/-- **`incSegFixedU1Prog.res` is invariant under `shdU1CoinsSetLeaf c id d`** for any unopened leaf `id`! -/
theorem incSegFixedU1Prog_res_setLeaf_eq {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (x : shieldS0.Tok → ℕ)
    (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig)
    (treeTE : MerkleLevels 11) (bnd startTag : Dig) (t : Tr) (H : QB Lq → Dig)
    (v : Fin shdU1_zkResPts → Dig) (hnot : id.2.val ∉ shdU1OpenedCols v id.1) :
    (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x (shdU1CoinsSetLeaf c id d) treeTE bnd startTag t).res
        H (shdU1ExtV v) 4104
      = (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x c treeTE bnd startTag t).res
        H (shdU1ExtV v) 4104 := by
  have hp := shdU1IncRndOf_setLeaf_poly c id d
  have hTE := shdU1EpTable_setLeaf_rows_cols (Hdr := Hdr) tag x c id d
  set c' := shdU1CoinsSetLeaf c id d
  have hTA_rc : (shdP_incTA x (shdU1IncRndOf c').toR13).rows = (shdP_incTA x (shdU1IncRndOf c).toR13).rows
      ∧ (shdP_incTA x (shdU1IncRndOf c').toR13).cols = (shdP_incTA x (shdU1IncRndOf c).toR13).cols := by
    have hD : shdP_incTAData x (shdU1IncRndOf c').toR13 = shdP_incTAData x (shdU1IncRndOf c).toR13 := by
      funext r col; unfold shdP_incTAData IncRandU1.toR13; dsimp only; rw [hp.1, hp.2.1]
    refine ⟨?_, ?_⟩ <;> (simp only [shdP_incTA, mkPcsTable, hD]; simp only [IncRandU1.toR13, hp.2.2.1])
  have hTB_rc : (shdU1_incTB Rp x (shdU1IncRndOf c')).rows = (shdU1_incTB Rp x (shdU1IncRndOf c)).rows
      ∧ (shdU1_incTB Rp x (shdU1IncRndOf c')).cols = (shdU1_incTB Rp x (shdU1IncRndOf c)).cols := by
    have hD : shdP_incTBData Rp x (shdU1IncRndOf c').toR13 = shdP_incTBData Rp x (shdU1IncRndOf c).toR13 := by
      funext r col; unfold shdP_incTBData IncRandU1.toR13; dsimp only; rw [hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1]
    refine ⟨?_, ?_⟩ <;> (simp only [shdU1_incTB, mkPcsTable, hD, hp.2.2.2.2.2.2.2.2.2.1])
  have hTH_rc : ∀ ch, (shdP_incTH Rp embDigest x (shdU1IncRndOf c').toR13 ch).rows = (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch).rows
      ∧ (shdP_incTH Rp embDigest x (shdU1IncRndOf c').toR13 ch).cols = (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch).cols := by
    intro ch
    have hHU : shdP_incHUVal (shdU1IncRndOf c').toR13 = shdP_incHUVal (shdU1IncRndOf c).toR13 := by
      funext col; unfold shdP_incHUVal IncRandU1.toR13; dsimp only; rw [hp.2.2.2.2.2.1]
    have hD : shdP_incTHData Rp embDigest x (shdU1IncRndOf c').toR13 ch = shdP_incTHData Rp embDigest x (shdU1IncRndOf c).toR13 ch := by
      funext r col; unfold shdP_incTHData; rw [hHU]; unfold IncRandU1.toR13; dsimp only; rw [hp.2.2.2.1, hp.2.2.2.2.1]
    refine ⟨?_, ?_⟩ <;> (simp only [shdP_incTH, mkPcsTable, hD]; simp only [IncRandU1.toR13, hp.2.2.2.2.2.2.1])
  have hSlD : ∀ ch,
      shdP_incSlotData tag Rp embDigest bInRow ch (shdP_incTA x (shdU1IncRndOf c').toR13)
        (shdP_incTH Rp embDigest x (shdU1IncRndOf c').toR13 ch) (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c'))
        (shdU1_incTB Rp x (shdU1IncRndOf c')) (shdU1IncRndOf c').toR13
      = shdP_incSlotData tag Rp embDigest bInRow ch (shdP_incTA x (shdU1IncRndOf c).toR13)
        (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch) (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c))
        (shdU1_incTB Rp x (shdU1IncRndOf c)) (shdU1IncRndOf c).toR13 := by
    intro ch
    have hcs : incCs (shdP_incTA x (shdU1IncRndOf c').toR13) (shdP_incTH Rp embDigest x (shdU1IncRndOf c').toR13 ch)
          (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c')) (shdU1_incTB Rp x (shdU1IncRndOf c'))
        = incCs (shdP_incTA x (shdU1IncRndOf c).toR13) (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch)
          (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c)) (shdU1_incTB Rp x (shdU1IncRndOf c)) := by
      funext cm z; cases cm <;> simp [incCs, hTA_rc.1, (hTH_rc ch).1, hTE.1, hTB_rc.1]
    unfold shdP_incSlotData; rw [hcs]; simp only [IncRandU1.toR13, hp.2.2.2.2.2.2.2.2.2.2.1]
  have h167 := shdP_inc_slotsFixedLen tag Rp embDigest (embFoldL Rp.inp) bInRow
  have hM : ∀ act trM fs tM' baseM,
      baseM = 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 →
      (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij act (shdP_incM (shdU1IncRndOf c').toR13) 4 trM fs tM').res H (shdU1ExtV v) baseM
      = (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij act (shdP_incM (shdU1IncRndOf c).toR13) 4 trM fs tM').res H (shdU1ExtV v) baseM := by
    intro act trM fs tM' baseM hbM
    refine zkBMaskFixedProg_res_eq_of_salts Lq hL20 key act _ _ 4
      (by
        funext i; unfold shdP_incM IncRandU1.toR13 mkMTable; dsimp only
        rw [hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
      trM fs tM' H (shdU1ExtV v) baseM fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.m ⟨0, by decide⟩) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase; dsimp only; simp only [↓reduceIte]
      rw [hbM] at hj
      have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + 2 * 4 + 5
          = 4104 + incSegFixedU1Len - 73 - 149 - 112 - 64 := by unfold incSegFixedU1Len; norm_num
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 12 := shdU1OpenedCols_lt v (.m ⟨0, by decide⟩) j hjO
    change (shdU1IncRndOf c').mSalts j = (shdU1IncRndOf c).mSalts j
    rw [shdU1IncRndOf_mSalts_eq_leafSalt c' ⟨j, hlt⟩, shdU1IncRndOf_mSalts_eq_leafSalt c ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.m ⟨0, by decide⟩) j hjO
  have hA : ∀ gA trA act hdr cl tA' baseA,
      baseA = 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 3 41 3 gA (shdP_incTA x (shdU1IncRndOf c').toR13) trA act hdr cl tA').res H (shdU1ExtV v) baseA
      = (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 3 41 3 gA (shdP_incTA x (shdU1IncRndOf c).toR13) trA act hdr cl tA').res H (shdU1ExtV v) baseA := by
    intro gA trA act hdr cl tA' baseA hbA
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key shdP_stgPrm 14 3 41 3 256 64
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl rfl gA _ _ hTA_rc.1 hTA_rc.2 trA act hdr cl tA' H (shdU1ExtV v) baseA fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.a ⟨0, by decide⟩) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase; dsimp only; simp only [true_or, ↓reduceIte]
      rw [hbA] at hj
      have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + 3 + 41 + 3 + 1
          = 4104 + incSegFixedU1Len - 73 - 149 - 64 := by unfold incSegFixedU1Len zkBMaskFixedLen; norm_num
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 14 := shdU1OpenedCols_lt v (.a ⟨0, by decide⟩) j hjO
    change (shdU1IncRndOf c').aSalts j = (shdU1IncRndOf c).aSalts j
    rw [(shdU1IncSalts_eq_leafSalt c').1 ⟨j, hlt⟩, (shdU1IncSalts_eq_leafSalt c).1 ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.a ⟨0, by decide⟩) j hjO
  have hH : ∀ ch gH trH act hdr cl tH' baseH,
      baseH = 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + openingAuditFixedLen 3 41 3 shdP_stgPrm.nQ →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 4 76 4 gH (shdP_incTH Rp embDigest x (shdU1IncRndOf c').toR13 ch) trH act hdr cl tH').res H (shdU1ExtV v) baseH
      = (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 4 76 4 gH (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch) trH act hdr cl tH').res H (shdU1ExtV v) baseH := by
    intro ch gH trH act hdr cl tH' baseH hbH
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key shdP_stgPrm 14 4 76 4 256 64
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl rfl gH _ _ (hTH_rc ch).1 (hTH_rc ch).2 trH act hdr cl tH' H (shdU1ExtV v) baseH fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.h ⟨0, by decide⟩) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase; dsimp only; simp only [true_or, ↓reduceIte]
      rw [hbH] at hj
      have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + openingAuditFixedLen 3 41 3 shdP_stgPrm.nQ + 4 + 76 + 4 + 1
          = 4104 + incSegFixedU1Len - 73 - 64 := by unfold incSegFixedU1Len zkBMaskFixedLen openingAuditFixedLen shdP_stgPrm; norm_num
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 14 := shdU1OpenedCols_lt v (.h ⟨0, by decide⟩) j hjO
    change (shdU1IncRndOf c').hSalts j = (shdU1IncRndOf c).hSalts j
    rw [(shdU1IncSalts_eq_leafSalt c').2 ⟨j, hlt⟩, (shdU1IncSalts_eq_leafSalt c).2 ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.h ⟨0, by decide⟩) j hjO
  have hE : ∀ gE act hdr cl tE' baseE,
      baseE = 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + openingAuditFixedLen 3 41 3 shdP_stgPrm.nQ + openingAuditFixedLen 4 76 4 shdP_stgPrm.nQ →
      (openingAuditFixedProg Lq hL20 key shdP_epPrm 11 1 6 1 gE (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c')) treeTE act hdr cl tE').res H (shdU1ExtV v) baseE
      = (openingAuditFixedProg Lq hL20 key shdP_epPrm 11 1 6 1 gE (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c)) treeTE act hdr cl tE').res H (shdU1ExtV v) baseE := by
    intro gE act hdr cl tE' baseE hbE
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key shdP_epPrm 11 1 6 1 256 64
      (by norm_num [shdP_epPrm, PcsPrm.nn]) rfl rfl gE _ _ hTE.1 hTE.2 treeTE act hdr cl tE' H (shdU1ExtV v) baseE fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v .te := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase; dsimp only
      rw [hbE] at hj
      have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + openingAuditFixedLen 3 41 3 shdP_stgPrm.nQ + openingAuditFixedLen 4 76 4 shdP_stgPrm.nQ + 1 + 6 + 1 + 1
          = 4104 + incSegFixedU1Len - 64 := by unfold incSegFixedU1Len zkBMaskFixedLen openingAuditFixedLen shdP_stgPrm; norm_num
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 11 := shdU1OpenedCols_lt v .te j hjO
    simp only [shdP_epTable, hlt, ↓reduceDIte]
    rw [shdU1EpBase_salts_eq_leafSalt c' ⟨j, hlt⟩, shdU1EpBase_salts_eq_leafSalt c ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot .te j hjO
  unfold incSegFixedU1Prog
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _) (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeB0 => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf1 => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf2 => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tf5 => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 14 41 _ _ _) (merkleTableProg_ptLen Lq _ tag 14 41 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeA0 => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tA => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 12 12 _ _ _) (merkleTableProg_ptLen Lq _ tag 12 12 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeM0 => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tM => ?_
  refine res_andThen_eq (trChallengeFp2VecKeyed_ptLen Lq _ key 15 _) (trChallengeFp2VecKeyed_ptLen Lq _ key 15 _) rfl fun chR => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _) (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeH0 => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun t3 => ?_
  refine res_andThen_eq ((stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 _ [] 0 {} _).congr (h167 _))
    ((stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 _ [] 0 {} _).congr (h167 _)) (by rw [hSlD]) fun slR => ?_
  refine res_andThen_eq (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _) (hM _ _ _ _ _ rfl) fun mR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _) (hA _ _ _ _ _ _ _ rfl) fun aR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _) (hH _ _ _ _ _ _ _ _ rfl) fun hR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _) (hE _ _ _ _ _ _ rfl) fun eR => ?_
  rfl

/-- **`blkSegFixedU1Prog.res` is invariant under `shdU1CoinsSetLeaf c id d`** for any unopened leaf `id`! -/
theorem blkSegFixedU1Prog_res_setLeaf_eq (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (k : Fin 26)
    (active : Bool) (cr : Carry) (treeBPrev : MerkleLevels 15) (bnd startTag : Dig) (t : Tr)
    (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig) (hnot : id.2.val ∉ shdU1OpenedCols v id.1) :
    let base := 143971 + blkStepFixedU1Len * k.val
    (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx (shdU1CoinsSetLeaf c id d) k active cr treeBPrev bnd startTag t).res H (shdU1ExtV v) base
      = (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c k active cr treeBPrev bnd startTag t).res H (shdU1ExtV v) base := by
  intro base
  let s : Fin 28 := ⟨k.val + 1, by omega⟩
  have hp := shdU1BlkRndOf_setLeaf_poly c id d k
  have hBP := shdU1_bndTableAt_setLeaf_rows_cols Rp hR hweights hinPub x hx c id d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have hBN := shdU1_bndTableAt_setLeaf_rows_cols Rp hR hweights hinPub x hx c id d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  set c' := shdU1CoinsSetLeaf c id d
  set w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x hx k.val k.isLt
  have hTA_rc : (blkU1TA w (shdU1BlkRndOf c' k)).rows = (blkU1TA w (shdU1BlkRndOf c k)).rows
      ∧ (blkU1TA w (shdU1BlkRndOf c' k)).cols = (blkU1TA w (shdU1BlkRndOf c k)).cols := by
    have hD : blkU1TAData w (shdU1BlkRndOf c' k) = blkU1TAData w (shdU1BlkRndOf c k) := by
      funext r col; unfold blkU1TAData; rw [hp.1, hp.2.1]
    refine ⟨?_, ?_⟩ <;> (simp only [blkU1TA, mkPcsTable, hD, hp.2.2.1]; try rfl)
  have hTH_rc : ∀ bga, (blkU1TH w (shdU1BlkRndOf c' k) bga).rows = (blkU1TH w (shdU1BlkRndOf c k) bga).rows
      ∧ (blkU1TH w (shdU1BlkRndOf c' k) bga).cols = (blkU1TH w (shdU1BlkRndOf c k) bga).cols := by
    intro bga
    have hHU : blkU1HUVal (shdU1BlkRndOf c' k) = blkU1HUVal (shdU1BlkRndOf c k) := by
      funext col; unfold blkU1HUVal; rw [hp.2.2.2.2.2.1]
    have hHV : blkU1HValK w (shdU1BlkRndOf c' k) bga = blkU1HValK w (shdU1BlkRndOf c k) bga := by
      funext hpl idx; unfold blkU1HValK; simp only [hHU]
    have hD : blkU1THData w (shdU1BlkRndOf c' k) bga = blkU1THData w (shdU1BlkRndOf c k) bga := by
      funext r col; unfold blkU1THData; rw [hHV, hp.2.2.2.1, hp.2.2.2.2.1]
    refine ⟨?_, ?_⟩ <;> (simp only [blkU1TH, mkPcsTable, hD, hp.2.2.2.2.2.2.1]; try rfl)
  have hSlD : blkU1SlotData (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val) w
        (blkU1TA w (shdU1BlkRndOf c' k))
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1BlkRndOf c' k)
      = blkU1SlotData (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val) w
        (blkU1TA w (shdU1BlkRndOf c k))
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1BlkRndOf c k) := by
    have hcs : ∀ bga, blkU1Cs (blkU1TA w (shdU1BlkRndOf c' k)) (blkU1TH w (shdU1BlkRndOf c' k) bga)
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        = blkU1Cs (blkU1TA w (shdU1BlkRndOf c k)) (blkU1TH w (shdU1BlkRndOf c k) bga)
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
      intro bga; funext cm z; cases cm <;> simp [blkU1Cs, hTA_rc.1, (hTH_rc bga).1, hBP.1, hBN.1]
    unfold blkU1SlotData; simp only [hcs, hp.2.2.2.2.2.2.2.1]
  have h1258 := shdU1_blk_slotsFixedLen tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR k.val k.isLt
  have hs0 : s.val ≠ 0 := by dsimp [s]; omega
  have hs27 : s.val ≠ 27 := by dsimp [s]; omega
  have hM : ∀ act trM fs tM' baseM,
      baseM = base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 →
      (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij act (blkU1TM (shdU1BlkRndOf c' k)) 23 trM fs tM').res H (shdU1ExtV v) baseM
      = (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij act (blkU1TM (shdU1BlkRndOf c k)) 23 trM fs tM').res H (shdU1ExtV v) baseM := by
    intro act trM fs tM' baseM hbM
    refine zkBMaskFixedProg_res_eq_of_salts Lq hL20 key act _ _ 23
      (by
        funext i; unfold blkU1TM mkMTable; dsimp only
        rw [hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1])
      trM fs tM' H (shdU1ExtV v) baseM fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.m s) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase; dsimp only
      rw [ite_eq_right hs0, ite_eq_right hs27]
      rw [hbM] at hj
      have hidx : base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + 2 * 23 + 5
          = 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 2731 - 2722 - 64 := by
        simp only [base, s, Nat.add_sub_cancel, blkSegFixedU1Len]; omega
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 12 := shdU1OpenedCols_lt v (.m s) j hjO
    change (shdU1BlkRndOf c' k).mSalts j = (shdU1BlkRndOf c k).mSalts j
    rw [shdU1BlkRndOf_mSalts_eq_leafSalt c' k ⟨j, hlt⟩, shdU1BlkRndOf_mSalts_eq_leafSalt c k ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.m s) j hjO
  have hA : ∀ gA trA act hdr cl tA' baseA,
      baseA = base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 111 2504 36 gA (blkU1TA w (shdU1BlkRndOf c' k)) trA act hdr cl tA').res H (shdU1ExtV v) baseA
      = (openingAuditFixedProg Lq hL20 key w16r2Prm 15 111 2504 36 gA (blkU1TA w (shdU1BlkRndOf c k)) trA act hdr cl tA').res H (shdU1ExtV v) baseA := by
    intro gA trA act hdr cl tA' baseA hbA
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key w16r2Prm 15 111 2504 36 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl gA _ _ hTA_rc.1 hTA_rc.2 trA act hdr cl tA' H (shdU1ExtV v) baseA fun j hj => ?_
    have hdA : shdU1TreeDepthOf (.a s) = 15 := by
      unfold shdU1TreeDepthOf shdU1AHDepth; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
    have hQA : shdU1TreeQOf (.a s) = 280 := by
      unfold shdU1TreeQOf; dsimp only; rw [ite_eq_right (by omega)]
    have hSqA : shdU1TreeSqLen (.a s) = 70 := by unfold shdU1TreeSqLen; rw [hQA]
    have hjO : j ∈ shdU1OpenedCols v (.a s) := by
      unfold shdU1OpenedCols shdU1TreeSqBase; dsimp only; rw [hdA, hQA, hSqA, ite_eq_right hs0, ite_eq_right hs27]; rw [hbA] at hj
      have hidx : base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + 111 + 2504 + 36 + 1
          = 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 2731 - 70 := by
        simp only [base, s, Nat.add_sub_cancel, blkSegFixedU1Len, zkBMaskFixedLen]; omega
      simpa only [hidx] using hj
    have hlt := shdU1OpenedCols_lt v (.a s) j hjO
    have hlt15 : j < 2 ^ 15 := by rwa [hdA] at hlt
    change (shdU1BlkRndOf c' k).aSalts j = (shdU1BlkRndOf c k).aSalts j
    rw [(shdU1BlkSalts_eq_leafSalt c' k).1 ⟨j, hlt15⟩, (shdU1BlkSalts_eq_leafSalt c k).1 ⟨j, hlt15⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.a s) j hjO
  have hH : ∀ bga gH trH act hdr cl tH' baseH,
      baseH = base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + openingAuditFixedLen 111 2504 36 w16r2Prm.nQ →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 45 2606 9 gH (blkU1TH w (shdU1BlkRndOf c' k) bga) trH act hdr cl tH').res H (shdU1ExtV v) baseH
      = (openingAuditFixedProg Lq hL20 key w16r2Prm 15 45 2606 9 gH (blkU1TH w (shdU1BlkRndOf c k) bga) trH act hdr cl tH').res H (shdU1ExtV v) baseH := by
    intro bga gH trH act hdr cl tH' baseH hbH
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key w16r2Prm 15 45 2606 9 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl gH _ _ (hTH_rc bga).1 (hTH_rc bga).2 trH act hdr cl tH' H (shdU1ExtV v) baseH fun j hj => ?_
    have hdH : shdU1TreeDepthOf (.h s) = 15 := by
      unfold shdU1TreeDepthOf shdU1AHDepth; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
    have hQH : shdU1TreeQOf (.h s) = 280 := by
      unfold shdU1TreeQOf; dsimp only; rw [ite_eq_right (by omega)]
    have hSqH : shdU1TreeSqLen (.h s) = 70 := by unfold shdU1TreeSqLen; rw [hQH]
    have hjO : j ∈ shdU1OpenedCols v (.h s) := by
      unfold shdU1OpenedCols shdU1TreeSqBase; dsimp only; rw [hdH, hQH, hSqH, ite_eq_right hs0, ite_eq_right hs27]; rw [hbH] at hj
      have hidx : base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + openingAuditFixedLen 111 2504 36 w16r2Prm.nQ + 45 + 2606 + 9 + 1
          = 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 70 := by
        simp only [base, s, Nat.add_sub_cancel, blkSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, w16r2Prm]; omega
      simpa only [hidx] using hj
    have hlt := shdU1OpenedCols_lt v (.h s) j hjO
    have hlt15 : j < 2 ^ 15 := by rwa [hdH] at hlt
    change (shdU1BlkRndOf c' k).hSalts j = (shdU1BlkRndOf c k).hSalts j
    rw [(shdU1BlkSalts_eq_leafSalt c' k).2 ⟨j, hlt15⟩, (shdU1BlkSalts_eq_leafSalt c k).2 ⟨j, hlt15⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.h s) j hjO
  have hB : ∀ gB act hdr cl tB' baseB,
      baseB = base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + openingAuditFixedLen 111 2504 36 w16r2Prm.nQ + openingAuditFixedLen 45 2606 9 w16r2Prm.nQ →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 2 38 2 gB
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        treeBPrev act hdr cl tB').res H (shdU1ExtV v) baseB
      = (openingAuditFixedProg Lq hL20 key w16r2Prm 15 2 38 2 gB
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        treeBPrev act hdr cl tB').res H (shdU1ExtV v) baseB := by
    intro gB act hdr cl tB' baseB hbB
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key w16r2Prm 15 2 38 2 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl gB _ _ hBP.1 hBP.2 treeBPrev act hdr cl tB' H (shdU1ExtV v) baseB fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase; dsimp only; rw [ite_eq_left k.isLt]; rw [hbB] at hj
      have hidx : base + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + openingAuditFixedLen 111 2504 36 w16r2Prm.nQ + openingAuditFixedLen 45 2606 9 w16r2Prm.nQ + 2 + 38 + 2 + 1
          = 143971 + blkStepFixedU1Len * k.val + blkSegFixedU1Len - 70 := by
        simp only [base, blkSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, w16r2Prm]; omega
      simpa only [hidx] using hj
    have hlt := shdU1OpenedCols_lt v (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) j hjO
    rw [shdU1_bndTableAt_salts_eq_leafSalt Rp hR hweights hinPub x hx c' _ ⟨j, hlt⟩,
        shdU1_bndTableAt_salts_eq_leafSalt Rp hR hweights hinPub x hx c _ ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) j hjO
  unfold blkSegFixedU1Prog
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _) (merkleTableProg_ptLen Lq _ tag 15 38 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeBNext => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf1 => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf2 => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tFrame => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 15 2504 _ _ _) (merkleTableProg_ptLen Lq _ tag 15 2504 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeA => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tA => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 12 50 _ _ _) (merkleTableProg_ptLen Lq _ tag 12 50 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeM => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tM => ?_
  refine res_andThen_eq (trChallengeFp2Keyed_ptLen Lq _ key _) (trChallengeFp2Keyed_ptLen Lq _ key _) rfl fun bR => ?_
  refine res_andThen_eq (trChallengeFp2Keyed_ptLen Lq _ key _) (trChallengeFp2Keyed_ptLen Lq _ key _) rfl fun gR => ?_
  refine res_andThen_eq (trChallengeFp2Keyed_ptLen Lq _ key _) (trChallengeFp2Keyed_ptLen Lq _ key _) rfl fun aR => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 15 2606 _ _ _) (merkleTableProg_ptLen Lq _ tag 15 2606 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeH => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun t3 => ?_
  refine res_andThen_eq ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _).congr h1258)
    ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _).congr h1258) (by rw [hSlD]) fun slR => ?_
  refine res_andThen_eq (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _) (hM _ _ _ _ _ rfl) fun mR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _) (hA _ _ _ _ _ _ _ rfl) fun aR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _) (hH _ _ _ _ _ _ _ _ rfl) fun hR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _) (hB _ _ _ _ _ _ rfl) fun bR => ?_
  rfl

theorem blkChainFixedU1Prog_res_setLeaf_eq (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (H : QB Lq → Dig)
    (v : Fin shdU1_zkResPts → Dig) (hnot : id.2.val ∉ shdU1OpenedCols v id.1) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
      (active : Bool) (cr : Carry) (treeB : MerkleLevels 15) (bnd startTag : Dig) (t : Tr),
      (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx (shdU1CoinsSetLeaf c id d) startIdx count hEnd active cr treeB bnd startTag t).res
        H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx)
      = (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c startIdx count hEnd active cr treeB bnd startTag t).res
        H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx)
  | _, 0, _, _, _, _, _, _, _ => rfl
  | startIdx, count + 1, hEnd, active, cr, treeB, bnd, startTag, t => by
    unfold blkChainFixedU1Prog
    refine res_andThen_eq
      (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx _ _ active cr treeB bnd startTag t)
      (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx _ _ active cr treeB bnd startTag t)
      (blkSegFixedU1Prog_res_setLeaf_eq Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c id d ⟨startIdx, by omega⟩ active cr treeB bnd startTag t H v hnot)
      fun bR => ?_
    refine res_andThen_same (B := Eq) (posTagKeyed_ptLen Lq _ key _) (posTagKeyed_ptLen Lq _ key _)
      (posTagKeyed_res ..) (posTagKeyed_res ..) ?_
    have hidx : 143971 + blkStepFixedU1Len * startIdx + blkSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * (startIdx + 1) := by
      unfold blkStepFixedU1Len; ring
    refine res_andThen_eq
      (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx _ (startIdx + 1) count (by omega) _ _ _ bnd _ _)
      (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx _ (startIdx + 1) count (by omega) _ _ _ bnd _ _)
      (by
        rw [hidx]
        exact blkChainFixedU1Prog_res_setLeaf_eq Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x hx c id d H v hnot (startIdx + 1) count (by omega) _ _ _ bnd _ _)
      fun _ => rfl

/-- **`outcSegFixedU1Prog.res` is invariant under `shdU1CoinsSetLeaf c id d`** for any unopened leaf `id`! -/
theorem outcSegFixedU1Prog_res_setLeaf_eq (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig)
    (active : Bool) (cr : Carry) (treeB26 : MerkleLevels 15) (bnd startTag : Dig) (t : Tr)
    (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig) (hnot : id.2.val ∉ shdU1OpenedCols v id.1) :
    let base := shdU1OutcBase
    (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x hx (shdU1CoinsSetLeaf c id d) active cr treeB26 bnd startTag t).res H (shdU1ExtV v) base
      = (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
        x hx c active cr treeB26 bnd startTag t).res H (shdU1ExtV v) base := by
  intro base
  let s : Fin 28 := ⟨27, by decide⟩
  have hp := shdU1OutcRndOf_setLeaf_poly c id d
  have hB26 := shdU1_bndTableAt_setLeaf_rows_cols Rp hR hweights hinPub x hx c id d ⟨26, by omega⟩
  set c' := shdU1CoinsSetLeaf c id d
  set w := outcWitness_of_adm Rp houtPub x hx
  have hTA_rc : (shdP_outcTA Rp w (shdU1OutcRndOf c')).rows = (shdP_outcTA Rp w (shdU1OutcRndOf c)).rows
      ∧ (shdP_outcTA Rp w (shdU1OutcRndOf c')).cols = (shdP_outcTA Rp w (shdU1OutcRndOf c)).cols := by
    have hD : shdP_outcTAData Rp w (shdU1OutcRndOf c') = shdP_outcTAData Rp w (shdU1OutcRndOf c) := by
      funext r col; unfold shdP_outcTAData; rw [hp.1, hp.2.1]
    refine ⟨?_, ?_⟩ <;> (simp only [shdP_outcTA, mkPcsTable, hD, hp.2.2.1]; try rfl)
  have hTH_rc : ∀ g a, (shdP_outcTH Rp w (shdU1OutcRndOf c') g a).rows = (shdP_outcTH Rp w (shdU1OutcRndOf c) g a).rows
      ∧ (shdP_outcTH Rp w (shdU1OutcRndOf c') g a).cols = (shdP_outcTH Rp w (shdU1OutcRndOf c) g a).cols := by
    intro g a
    have hHU : shdP_outcHUVal (shdU1OutcRndOf c') = shdP_outcHUVal (shdU1OutcRndOf c) := by
      funext col; unfold shdP_outcHUVal; rw [hp.2.2.2.2.2.1]
    have hD : shdP_outcTHData Rp w (shdU1OutcRndOf c') g a = shdP_outcTHData Rp w (shdU1OutcRndOf c) g a := by
      funext r col; unfold shdP_outcTHData; rw [hHU, hp.2.2.2.1, hp.2.2.2.2.1]
    refine ⟨?_, ?_⟩ <;> (simp only [shdP_outcTH, mkPcsTable, hD, hp.2.2.2.2.2.2.1]; try rfl)
  have hSlD : shdP_outcSlotData tag Rp wDigest bOutRow ((classifySpecP Rp x).getD 0) w
        (shdP_outcTA Rp w (shdU1OutcRndOf c'))
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨26, by omega⟩)
        (shdU1OutcRndOf c')
      = shdP_outcSlotData tag Rp wDigest bOutRow ((classifySpecP Rp x).getD 0) w
        (shdP_outcTA Rp w (shdU1OutcRndOf c))
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨26, by omega⟩)
        (shdU1OutcRndOf c) := by
    have hcs : ∀ g a, outcCs (shdP_outcTA Rp w (shdU1OutcRndOf c')) (shdP_outcTH Rp w (shdU1OutcRndOf c') g a)
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨26, by omega⟩)
        = outcCs (shdP_outcTA Rp w (shdU1OutcRndOf c)) (shdP_outcTH Rp w (shdU1OutcRndOf c) g a)
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨26, by omega⟩) := by
      intro g a; funext cm z; cases cm <;> simp only [outcCs, hTA_rc.1, (hTH_rc g a).1, hB26.1]
    unfold shdP_outcSlotData; simp only [hcs, hp.2.2.2.2.2.2.2.1]
  have h290 := shdP_outc_slotsFixedLen tag Rp wDigest bOutRow ((classifySpecP Rp x).getD 0)
  have hM : ∀ act trM fs tM' baseM,
      baseM = base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 →
      (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij act (shdP_outcM (shdU1OutcRndOf c')) 8 trM fs tM').res H (shdU1ExtV v) baseM
      = (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij act (shdP_outcM (shdU1OutcRndOf c)) 8 trM fs tM').res H (shdU1ExtV v) baseM := by
    intro act trM fs tM' baseM hbM
    refine zkBMaskFixedProg_res_eq_of_salts Lq hL20 key act _ _ 8
      (by
        funext i; unfold shdP_outcM mkMTable; dsimp only
        rw [hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2])
      trM fs tM' H (shdU1ExtV v) baseM fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.m s) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase; dsimp only [s]
      simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [hbM] at hj
      have hidx : base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + 2 * 8 + 5
          = shdU1OutcBase + outcSegFixedU1Len - 113 - 118 - 186 - 64 := by
        simp only [base, outcSegFixedU1Len]; omega
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 12 := shdU1OpenedCols_lt v (.m s) j hjO
    change (shdU1OutcRndOf c').mSalts j = (shdU1OutcRndOf c).mSalts j
    rw [shdU1OutcRndOf_mSalts_eq_leafSalt c' ⟨j, hlt⟩, shdU1OutcRndOf_mSalts_eq_leafSalt c ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.m s) j hjO
  have hA : ∀ gA trA act hdr cl tA' baseA,
      baseA = base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 29 76 16 gA (shdP_outcTA Rp w (shdU1OutcRndOf c')) trA act hdr cl tA').res H (shdU1ExtV v) baseA
      = (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 29 76 16 gA (shdP_outcTA Rp w (shdU1OutcRndOf c)) trA act hdr cl tA').res H (shdU1ExtV v) baseA := by
    intro gA trA act hdr cl tA' baseA hbA
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key shdP_stgPrm 14 29 76 16 256 64
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl rfl gA _ _ hTA_rc.1 hTA_rc.2 trA act hdr cl tA' H (shdU1ExtV v) baseA fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.a s) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase; dsimp only [s]
      simp only [Nat.reduceEqDiff, or_true, ↓reduceIte]; rw [hbA] at hj
      have hidx : base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + 29 + 76 + 16 + 1
          = shdU1OutcBase + outcSegFixedU1Len - 113 - 118 - 64 := by
        simp only [base, outcSegFixedU1Len, zkBMaskFixedLen]; omega
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 14 := shdU1OpenedCols_lt v (.a s) j hjO
    change (shdU1OutcRndOf c').aSalts j = (shdU1OutcRndOf c).aSalts j
    rw [(shdU1OutcSalts_eq_leafSalt c').1 ⟨j, hlt⟩, (shdU1OutcSalts_eq_leafSalt c).1 ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.a s) j hjO
  have hH : ∀ g a gH trH act hdr cl tH' baseH,
      baseH = base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + openingAuditFixedLen 29 76 16 shdP_stgPrm.nQ →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 10 38 5 gH (shdP_outcTH Rp w (shdU1OutcRndOf c') g a) trH act hdr cl tH').res H (shdU1ExtV v) baseH
      = (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 10 38 5 gH (shdP_outcTH Rp w (shdU1OutcRndOf c) g a) trH act hdr cl tH').res H (shdU1ExtV v) baseH := by
    intro g a gH trH act hdr cl tH' baseH hbH
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key shdP_stgPrm 14 10 38 5 256 64
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl rfl gH _ _ (hTH_rc g a).1 (hTH_rc g a).2 trH act hdr cl tH' H (shdU1ExtV v) baseH fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.h s) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase; dsimp only [s]
      simp only [Nat.reduceEqDiff, or_true, ↓reduceIte]; rw [hbH] at hj
      have hidx : base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + openingAuditFixedLen 29 76 16 shdP_stgPrm.nQ + 10 + 38 + 5 + 1
          = shdU1OutcBase + outcSegFixedU1Len - 113 - 64 := by
        simp only [base, outcSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, shdP_stgPrm]; omega
      simpa only [hidx] using hj
    have hlt : j < 2 ^ 14 := shdU1OpenedCols_lt v (.h s) j hjO
    change (shdU1OutcRndOf c').hSalts j = (shdU1OutcRndOf c).hSalts j
    rw [(shdU1OutcSalts_eq_leafSalt c').2 ⟨j, hlt⟩, (shdU1OutcSalts_eq_leafSalt c).2 ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.h s) j hjO
  have hB : ∀ gB act hdr cl tB' baseB,
      baseB = base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + openingAuditFixedLen 29 76 16 shdP_stgPrm.nQ + openingAuditFixedLen 10 38 5 shdP_stgPrm.nQ →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 2 38 2 gB
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c') (shdU1BlkRndOf c') x hx ⟨26, by omega⟩)
        treeB26 act hdr cl tB').res H (shdU1ExtV v) baseB
      = (openingAuditFixedProg Lq hL20 key w16r2Prm 15 2 38 2 gB
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨26, by omega⟩)
        treeB26 act hdr cl tB').res H (shdU1ExtV v) baseB := by
    intro gB act hdr cl tB' baseB hbB
    refine openingAuditFixedProg_res_eq_of_salts_nQ Lq hL20 key w16r2Prm 15 2 38 2 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl gB _ _ hB26.1 hB26.2 treeB26 act hdr cl tB' H (shdU1ExtV v) baseB fun j hj => ?_
    have hjO : j ∈ shdU1OpenedCols v (.bnd ⟨26, by omega⟩) := by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase; dsimp only
      rw [ite_eq_right (by omega)]; rw [hbB] at hj
      have hidx : base + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + openingAuditFixedLen 29 76 16 shdP_stgPrm.nQ + openingAuditFixedLen 10 38 5 shdP_stgPrm.nQ + 2 + 38 + 2 + 1
          = shdU1OutcBase + outcSegFixedU1Len - 70 := by
        simp only [base, outcSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, shdP_stgPrm]; omega
      simpa only [hidx] using hj
    have hlt := shdU1OpenedCols_lt v (.bnd ⟨26, by omega⟩) j hjO
    rw [shdU1_bndTableAt_salts_eq_leafSalt Rp hR hweights hinPub x hx c' ⟨26, by omega⟩ ⟨j, hlt⟩,
        shdU1_bndTableAt_salts_eq_leafSalt Rp hR hweights hinPub x hx c ⟨26, by omega⟩ ⟨j, hlt⟩]
    exact shdU1LeafSalt_setLeaf_eq_of_not_opened c id d v hnot (.bnd ⟨26, by omega⟩) j hjO
  unfold outcSegFixedU1Prog
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tf1 => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tFrame => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _) (merkleTableProg_ptLen Lq _ tag 14 76 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeA => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun tA => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 12 20 _ _ _) (merkleTableProg_ptLen Lq _ tag 12 20 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeM => ?_
  refine res_andThen_eq (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) rfl fun tM => ?_
  refine res_andThen_eq (trChallengeFp2VecKeyed_ptLen Lq _ key 2 _) (trChallengeFp2VecKeyed_ptLen Lq _ key 2 _) rfl fun chR => ?_
  refine res_andThen_eq (merkleTableProg_ptLen Lq _ tag 14 38 _ _ _) (merkleTableProg_ptLen Lq _ tag 14 38 _ _ _) ((merkleTableProg_res ..).trans (merkleTableProg_res ..).symm) fun treeH => ?_
  refine res_andThen_eq (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) rfl fun t3 => ?_
  refine res_andThen_eq ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 8 _ [] 0 {} _).congr h290)
    ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 8 _ [] 0 {} _).congr h290) (by rw [hSlD]) fun slR => ?_
  refine res_andThen_eq (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _) (hM _ _ _ _ _ rfl) fun mR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _) (hA _ _ _ _ _ _ _ rfl) fun aR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _) (hH _ _ _ _ _ _ _ _ _ rfl) fun hR => ?_
  refine res_andThen_eq (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _) (hB _ _ _ _ _ _ rfl) fun bR => ?_
  rfl

/-- **Whole-run unopened-leaf salt invariance (`hhid_inv` for `shdU1ZKCountWitness_of_schedule`)**:
for EVERY `id : ShdU1LeafId` with `id.2.val ∉ shdU1OpenedCols v id.1` and every `d : Dig`,
`PProg.outOf (shdU1_runFixedProg ... (shdU1CoinsSetLeaf c id d)) v = PProg.outOf (shdU1_runFixedProg ... c) v`! -/
theorem shdU1_runFixedProg_setLeaf_outOf {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig)
    (v : Fin shdU1_zkResPts → Dig) (hnot : id.2.val ∉ shdU1OpenedCols v id.1) :
    PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x (shdU1CoinsSetLeaf c id d)) v
    = PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c) v := by
  rw [shdU1_runFixedProg_outOf_eq, shdU1_runFixedProg_outOf_eq]
  refine shdU1RunOutOf_congr hdr refused v ((classifySpecP Rp x.1).getD 0) ?_ ?_ ?_
  · exact incSegFixedU1Prog_res_setLeaf_eq (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c id d
      (levelsOfV (shdU1ExtV v) 11 0) (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) 4102) ⟨shdU1ExtV v 4101, 0, key⟩
      (fun _ => default) v hnot
  · intro act cr trB t
    have hPosB0 : 4104 + incSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * 0 := by unfold incSegFixedU1Len; norm_num
    rw [hPosB0]
    exact blkChainFixedU1Prog_res_setLeaf_eq Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x.1 x.2 c id d (fun _ => default) v hnot 0 26 (by omega) act cr trB
      (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) t
  · intro act cr trB st t
    have hB26 : 4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 = shdU1OutcBase := by
      unfold incSegFixedU1Len shdU1OutcBase; omega
    rw [hB26]
    exact outcSegFixedU1Prog_res_setLeaf_eq Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x.1 x.2 c id d act cr trB (shdU1ExtV v 4101) st t (fun _ => default) v hnot

end SaltInvarianceU1

end ZK60.HonestShieldU1
