/-
D63 Item (7), Wave 4B (`HonestShieldU1ZKCountInst.lean`):
active-run wire recovery (`incSegFixedU1`/`blkSegFixedU1`/`blkChainFixedU1`/
`outcSegFixedU1_decode_ptAt_eq`), visibility (`shdU1_runVisSpec`), and master
`ShdU1ZKCountWitness` (`shdU1_zkCountWitness`) for the W16R2 Shieldstral-1.0-3B T128
(`export_u1`) fixed-schedule honest prover `shdU1_runFixedProg` (`shdU1_honestRunP_zk`).

Imports `ZK60Formal.HonestShieldZKCountInst` (reusing `rdStageBody_enc_inj`, `rdSegBody_enc_inj`,
`slotProveFixedProg_canon_shape`, `stSlotsProveFixedProg_canon_shape`, `slotsProveFixedProg_canon_shape`,
`zkBMaskFixedProg_cols_eq`, `merkleTableProg_ptAt_eq`, `stSlotsProveFixedProg_ptAt_eq`,
`slotsProveFixedProg_ptAt_eq`, `zkBMaskFixedProg_ptAt_eq`, and `openingAuditFixedProg_ptAt_eq` verbatim!)
and `ZK60Formal.HonestShieldU1ZKCountShape` (exporting `shdU1RunRefused`,
`shdU1_runFixedProg_active_indep`, `shdU1_runFixedProg_outOf_refused`, and
`shdU1_runFixedProg_setLeaf_outOf`).

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldZKCountInst
import ZK60Formal.HonestShieldU1ZKCountShape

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
  CoreCanon CoreShape HidingCanon HidingShape MaskCanon SlotCanon
  labA labH labM labRows labLogCols labPbSlot labPbScalar labPbTerm)
open ZK60.Circuit (gP GF)

/-! ## 4. Active-Run Wire Recovery, Visibility (`shdU1_runVisSpec`), and `shdU1_zkCountWitness` -/

section VisibilityAndCountWitnessU1

private theorem u1_list_map_eq_mem {α β : Type} (f g : α → β) :
    ∀ {l : List α}, l.map f = l.map g → ∀ a ∈ l, f a = g a
  | [], _, _, ha => by cases ha
  | x :: xs, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact h.1
    · exact u1_list_map_eq_mem f g h.2 a hmem

/-- Parametric-`nQ` column-equality extraction for active `openingAuditFixedProg`
(handles both `Q = 256 / 64` for `shdP_stgPrm`/`shdP_epPrm` and `Q = 280 / 70` for `w16r2Prm`). -/
theorem openingAuditFixedProg_cols_eq_nQ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups nQ sqLen : ℕ)
    (hnn : prm.nn = 2 ^ depth) (hnQ : prm.nQ = nQ) (hsq : (nQ + 3) / 4 = sqLen)
    (g : OpenGeom) (T₁ T₂ : Table) (tree₁ tree₂ : MerkleLevels depth) (a₁ a₂ h₁ h₂ : Bool)
    (cl₁ cl₂ : List Exec.Block.ZClaim) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (o : Exec.Block.OpeningZk)
    (ho1 : ((openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₁ tree₁ a₁ h₁ cl₁ t).res H v base).1 = some o)
    (ho2 : ((openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₂ tree₂ a₂ h₂ cl₂ t).res H v base).1 = some o) :
    ∀ r ∈ idxOf (2 ^ depth) nQ ((List.range sqLen).map (fun k => v (base + nClaims + rows + nGroups + 1 + k))),
      T₁.cols r = T₂.cols r ∧ T₁.salts r = T₂.salts r := by
  unfold openingAuditFixedProg at ho1 ho2
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ t), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key _ _ _), trAbsorbVecsFixed_res,
      PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _), trAbsorbFp2Keyed_res,
      PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1) (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _), trSqueezeVecKeyed_res] at ho1 ho2
  simp only [PProg.res] at ho1 ho2
  split at ho1; swap; · cases ho1
  simp only [Option.some.injEq] at ho1
  split at ho2; swap; · cases ho2
  simp only [Option.some.injEq] at ho2
  have hcolEq := (congrArg Exec.Block.OpeningZk.columns ho1).trans (congrArg Exec.Block.OpeningZk.columns ho2).symm
  dsimp only at hcolEq
  rw [hnn, hnQ, hsq] at hcolEq
  intro r hr
  have hmem := u1_list_map_eq_mem _ _ hcolEq r hr
  exact ⟨congrArg Exec.Block.Column.col hmem, congrArg Exec.Block.Column.salt hmem⟩

private theorem u1_slotProveFixedProg_res_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((slotProveFixedProg Lq hL20 key P D s false hist acc t).res H v base).1 = none := by
  unfold slotProveFixedProg
  rw [PProg.res_andThen H v _ _ _ base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ t), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ 1 _ (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _), trAbsorbKeyed_res,
      PProg.res_andThen H v _ _ 1 _ (trChallengeFp2Keyed_ptLen Lq (by omega) key _), trChallengeFp2Keyed_res,
      PProg.res_andThen H v _ _ 1 _ (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _), trAbsorbFp2Keyed_res,
      PProg.res_andThen H v _ _ _ _ (scProveFixedProg_ptLen Lq hL20 key _ _ _ _),
      PProg.res_andThen H v _ _ 1 _ (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _), trAbsorbFp2Keyed_res]
  rfl

private theorem u1_stSlotsProveFixedProg_res_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (elog : ℕ → ℕ) (D : SlotData P) (b g a : Fp2) (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (m : ℕ) (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr) (base : ℕ),
      ((stSlotsProveFixedProg Lq hL20 key P elog D b g a m false recs s acc t).res H v base).1 = none
  | 0, _, _, _, _, _ => rfl
  | m + 1, recs, s, acc, t, base => by
    unfold stSlotsProveFixedProg
    have hSL : slotFixedLen (atLog P (elog s)) s = slotFixedLen P s := rfl
    rw [PProg.res_andThen H v _ _ (slotFixedLen P s) base ((slotProveFixedProg_ptLen Lq hL20 key (atLog P (elog s)) _ s false _ acc t).congr hSL)]
    have hs0 := u1_slotProveFixedProg_res_inactive Lq hL20 key (atLog P (elog s)) (sdAt D (elog s)) s (Exec.Block.histOf b g a recs) acc t H v base
    cases h0 : (slotProveFixedProg Lq hL20 key (atLog P (elog s)) (sdAt D (elog s)) s false (Exec.Block.histOf b g a recs) acc t).res H v base with
    | mk o0 t0 =>
      rw [h0] at hs0; dsimp only at hs0; subst hs0; dsimp only
      rw [PProg.res_andThen H v _ _ _ _ (stSlotsProveFixedProg_ptLen Lq hL20 key P elog D b g a m false recs (s + 1) acc t0)]
      rfl

private theorem u1_stSlotsProveFixedProg_active_true {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq} {key : Option Dig}
    {P : BlockParams} {elog : ℕ → ℕ} {D : SlotData P} {b g a : Fp2} {H : QB Lq → Dig} {v : ℕ → Dig}
    {m : ℕ} {act : Bool} {recs : List SlotRec} {s : ℕ} {acc : Acc} {t : Tr} {base : ℕ}
    {val : List SlotProof × List SlotRec × Acc} {t' : Tr}
    (h : (stSlotsProveFixedProg Lq hL20 key P elog D b g a m act recs s acc t).res H v base = (some val, t')) :
    act = true := by
  cases act with
  | true => rfl
  | false =>
    have := u1_stSlotsProveFixedProg_res_inactive Lq hL20 key P elog D b g a H v m recs s acc t base
    rw [h] at this; cases this

private theorem u1_slotsProveFixedProg_res_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (b g a : Fp2) (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (m : ℕ) (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr) (base : ℕ),
      ((slotsProveFixedProg Lq hL20 key P D b g a m false recs s acc t).res H v base).1 = none
  | 0, _, _, _, _, _ => rfl
  | m + 1, recs, s, acc, t, base => by
    unfold slotsProveFixedProg
    rw [PProg.res_andThen H v _ _ (slotFixedLen P s) base (slotProveFixedProg_ptLen Lq hL20 key P D s false _ acc t)]
    have hs0 := u1_slotProveFixedProg_res_inactive Lq hL20 key P D s (Exec.Block.histOf b g a recs) acc t H v base
    cases h0 : (slotProveFixedProg Lq hL20 key P D s false _ acc t).res H v base with
    | mk o0 t0 =>
      rw [h0] at hs0; dsimp only at hs0; subst hs0; dsimp only
      rw [PProg.res_andThen H v _ _ _ _ (slotsProveFixedProg_ptLen Lq hL20 key P D b g a m false recs (s + 1) acc t0)]
      rfl

private theorem u1_slotsProveFixedProg_active_true {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq} {key : Option Dig}
    {P : BlockParams} {D : SlotData P} {b g a : Fp2} {H : QB Lq → Dig} {v : ℕ → Dig}
    {m : ℕ} {act : Bool} {recs : List SlotRec} {s : ℕ} {acc : Acc} {t : Tr} {base : ℕ}
    {val : List SlotProof × List SlotRec × Acc} {t' : Tr}
    (h : (slotsProveFixedProg Lq hL20 key P D b g a m act recs s acc t).res H v base = (some val, t')) :
    act = true := by
  cases act with
  | true => rfl
  | false =>
    have := u1_slotsProveFixedProg_res_inactive Lq hL20 key P D b g a H v m recs s acc t base
    rw [h] at this; cases this

/-- **W16R2 Stage `IN-C` active wire recovery & `ptAt` equality**:
from equal encoded Stage `IN-C` bytes `enc₁ eIn = enc₂ eIn`, extracts equal `TE` opened cols/salts AND
proves `incSegFixedU1Prog.ptAt` equality at every visible index `j`! -/
theorem incSegFixedU1_decode_ptAt_eq {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (x₁ x₂ : shieldS0.Tok → ℕ) (c₁ c₂ : ShdU1Coins)
    (treeTE : MerkleLevels 11) (bnd startTag : Dig) (t : Tr)
    (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig) (eIn : Dig)
    (enc₁ enc₂ : Dig → List UInt8) (cr₁ cr₂ : Carry) (tr₁ tr₂ : MerkleLevels 15) (t₁ t₂ : Tr)
    (h1 : (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₁ c₁ treeTE bnd startTag t).res H (shdU1ExtV v) 4104
      = (some (enc₁, cr₁), tr₁, t₁))
    (h2 : (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₂ c₂ treeTE bnd startTag t).res H (shdU1ExtV v) 4104
      = (some (enc₂, cr₂), tr₂, t₂))
    (hBytes : enc₁ eIn = enc₂ eIn) :
    (∀ r ∈ shdU1OpenedCols v .te,
      (shdP_epTable (Hdr := Hdr) tag x₁ (shdU1EpBase c₁)).cols r = (shdP_epTable (Hdr := Hdr) tag x₂ (shdU1EpBase c₂)).cols r
        ∧ (shdP_epTable (Hdr := Hdr) tag x₁ (shdU1EpBase c₁)).salts r = (shdP_epTable (Hdr := Hdr) tag x₂ (shdU1EpBase c₂)).salts r)
    ∧ ∀ (j : ℕ),
        (∀ tid (r : Fin (2 ^ shdU1TreeDepthOf tid)), j = shdU1TreeBase tid + r.val → r.val ∈ shdU1OpenedCols v tid) →
        (∀ r ∈ shdU1OpenedCols v (.bnd ⟨0, by decide⟩),
          (shdU1_incTB Rp x₁ (shdU1IncRndOf c₁)).cols r = (shdU1_incTB Rp x₂ (shdU1IncRndOf c₂)).cols r
            ∧ (shdU1_incTB Rp x₁ (shdU1IncRndOf c₁)).salts r = (shdU1_incTB Rp x₂ (shdU1IncRndOf c₂)).salts r) →
        (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₁ c₁ treeTE bnd startTag t).ptAt H (shdU1ExtV v) 4104 j
          = (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₂ c₂ treeTE bnd startTag t).ptAt H (shdU1ExtV v) 4104 j := by
  let V := shdVi tag Rp embDigest bInRow
  let G := rcIncGeom V 28
  let vf := shdU1ExtV v
  have h167 := shdP_inc_slotsFixedLen tag Rp embDigest (embFoldL Rp.inp) bInRow
  have hV_aR : V.lay.aRows = 41 := (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).1
  have hV_hR : V.lay.hRows = 76 := (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.1
  have hV_ns : V.lay.ns = 4 := rfl
  have hV_mR : V.lay.mRows = 12 := by unfold Lay.mRows; rw [hV_ns]
  unfold incSegFixedU1Prog at h1 h2
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 41 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 12 12 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (trChallengeFp2VecKeyed_ptLen Lq (by omega) key 15 _) (trChallengeFp2VecKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  obtain ⟨⟨osl1, tsl1⟩, hsl1, h1⟩ := res_andThen_hyp_bind ((stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 _ [] 0 {} _).congr (h167 _)) h1
  obtain ⟨⟨mO₁, tm1⟩, hm1, h1⟩ := res_andThen_hyp_bind (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _) h1
  obtain ⟨⟨oa1, ta1⟩, ha1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _) h1
  obtain ⟨⟨oh1, th1⟩, hh1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _) h1
  obtain ⟨⟨oe1, te1⟩, he1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _) h1
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 41 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 12 12 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (trChallengeFp2VecKeyed_ptLen Lq (by omega) key 15 _) (trChallengeFp2VecKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  obtain ⟨⟨osl2, tsl2⟩, hsl2, h2⟩ := res_andThen_hyp_bind ((stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 _ [] 0 {} _).congr (h167 _)) h2
  obtain ⟨⟨mO₂, tm2⟩, hm2, h2⟩ := res_andThen_hyp_bind (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _) h2
  obtain ⟨⟨oa2, ta2⟩, ha2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _) h2
  obtain ⟨⟨oh2, th2⟩, hh2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _) h2
  obtain ⟨⟨oe2, te2⟩, he2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _) h2
  cases osl1 with | none => cases h1 | some vsl1 =>
  cases osl2 with | none => cases h2 | some vsl2 =>
  rcases vsl1 with ⟨sps₁, recs₁, acc₁⟩
  rcases vsl2 with ⟨sps₂, recs₂, acc₂⟩
  cases oa1 with | none => cases h1 | some aO₁ =>
  cases oa2 with | none => cases h2 | some aO₂ =>
  cases oh1 with | none => cases h1 | some hO₁ =>
  cases oh2 with | none => cases h2 | some hO₂ =>
  cases oe1 with | none => cases h1 | some eO₁ =>
  cases oe2 with | none => cases h2 | some eO₂ =>
  simp only [Option.isSome_some, Bool.and_true] at h1 h2 hm1 hm2 ha1 ha2 hh1 hh2 he1 he2
  split at h1; swap; · simp only [PProg.res, Prod.mk.injEq] at h1; cases h1.1
  rename_i hact1'; simp only [PProg.res, Prod.mk.injEq, Option.some.injEq] at h1
  split at h2; swap; · simp only [PProg.res, Prod.mk.injEq] at h2; cases h2.1
  rename_i hact2'; simp only [PProg.res, Prod.mk.injEq, Option.some.injEq] at h2
  obtain ⟨⟨hEnc1, -⟩, -⟩ := h1; obtain ⟨⟨hEnc2, -⟩, -⟩ := h2
  rw [hact1'] at hm1 ha1 hh1 he1; rw [hact2'] at hm2 ha2 hh2 he2
  have hsegOk : ∀ (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) (ch : List Fp2) (actSl : Bool) (tSl0 : Tr) (bSl : ℕ)
      (trM : MerkleLevels 12) (bM : ℕ) (gA : OpenGeom) (trA : MerkleLevels 14) (hdrA : Bool) (bA : ℕ)
      (gH : OpenGeom) (trH : MerkleLevels 14) (hdrH : Bool) (bH : ℕ) (gE : OpenGeom) (hdrE : Bool) (bE : ℕ)
      (bRoot aRoot hRoot mRoot : Dig)
      (sps : List SlotProof) (recs : List SlotRec) (acc : Acc)
      (tsl tm ta th te : Tr) (mO : Exec.Block.MaskOpening) (aO hO eO : Exec.Block.OpeningZk),
      (stSlotsProveFixedProg Lq hL20 key (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN)
        (shdP_incSlotData tag Rp embDigest bInRow ch (shdP_incTA x (shdU1IncRndOf c).toR13)
          (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch) (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c))
          (shdU1_incTB Rp x (shdU1IncRndOf c)) (shdU1IncRndOf c).toR13)
        Fp2.zero Fp2.zero Fp2.zero 4 actSl [] 0 {} tSl0).res H vf bSl = (some (sps, recs, acc), tsl) →
      (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij true (shdP_incM (shdU1IncRndOf c).toR13) 4 trM (acc.fs ++ acc.hostFs) tsl).res H vf bM = (mO, tm) →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 3 41 3 gA (shdP_incTA x (shdU1IncRndOf c).toR13) trA true hdrA acc.claims.a tm).res H vf bA = (some aO, ta) →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 4 76 4 gH (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch) trH true hdrH (acc.claims.h ++ [V.lay.logupSumClaim]) ta).res H vf bH = (some hO, th) →
      (openingAuditFixedProg Lq hL20 key shdP_epPrm 11 1 6 1 gE (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c)) treeTE true hdrE acc.claims.inp th).res H vf bE = (some eO, te) →
      let sg : StageSeg := ⟨some bRoot, ⟨aRoot, hRoot, mRoot, sps, mO, aO, hO⟩, [eO]⟩
      CoreCanon sg.core ∧ CoreShape G.g sg.core ∧ sg.bRoot.isSome = G.hasB ∧ List.Forall₂ CloseOk G.closes sg.closes := by
    intro x c ch actSl tSl0 bSl trM bM gA trA hdrA bA gH trH hdrH bH gE hdrE bE bRoot aRoot hRoot mRoot
      sps recs acc tsl tm ta th te mO aO hO eO hsl hm ha hh he
    have hSlCS := stSlotsProveFixedProg_canon_shape Lq hL20 key (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN)
      _ _ _ (fun _ _ _ _ _ => ofK_canon shdP_U shdP_hbij _)
      (fun _ _ _ df _ _ => ⟨stgPrivVals_canon shdP_U shdP_hbij _ _ _ _ df.tabs, stgPrivVals_length shdP_U shdP_hbij _ _ _ _ df.tabs⟩)
      Fp2.zero Fp2.zero Fp2.zero H vf 4 actSl [] 0 {} tSl0 bSl sps recs acc tsl hsl
    have hmSp := zkBMaskFixedProg_res_spec Lq hL20 key shdP_U shdP_hbij (shdP_incM (shdU1IncRndOf c).toR13) 4 trM (acc.fs ++ acc.hostFs) tsl H vf bM
    rw [hm] at hmSp; dsimp only at hmSp
    have haSp := openingAuditFixedProg_res_spec Lq hL20 key shdP_stgPrm 14 3 41 3
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl gA (shdP_incTA x (shdU1IncRndOf c).toR13)
      (shdP_incTA_rows_len x (shdU1IncRndOf c).toR13)
      (fun j => (mkPcsTable_cols_length ..).trans (shdP_incTA_rows_len x (shdU1IncRndOf c).toR13))
      (mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _) trA true hdrA acc.claims.a tm H vf bA aO (congrArg Prod.fst ha)
    have hhSp := openingAuditFixedProg_res_spec Lq hL20 key shdP_stgPrm 14 4 76 4
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl gH (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch)
      (shdP_incTH_rows_len Rp embDigest x (shdU1IncRndOf c).toR13 ch)
      (fun j => (mkPcsTable_cols_length ..).trans (shdP_incTH_rows_len Rp embDigest x (shdU1IncRndOf c).toR13 ch))
      (mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _) trH true hdrH _ ta H vf bH hO (congrArg Prod.fst hh)
    have heSp := openingAuditFixedProg_res_spec Lq hL20 key shdP_epPrm 11 1 6 1
      (by norm_num [shdP_epPrm, PcsPrm.nn]) rfl gE (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c))
      (shdP_epTable_rows_length (Hdr := Hdr) tag x (shdU1EpBase c))
      (fun j => by rw [shdP_epTable_cols_length, shdP_epTable_rows_length])
      (shdP_epTable_cols_canon (Hdr := Hdr) tag x (shdU1EpBase c)) treeTE true hdrE _ th H vf bE eO (congrArg Prod.fst he)
    refine ⟨⟨hSlCS.2.1, hmSp.1, haSp.1, hhSp.1⟩, ?_, rfl, ?_⟩
    · refine ⟨hSlCS.1.trans (by
          change 4 = (incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14).geomSlots.length
          rw [(shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.2.2]; rfl),
        fun i p sh tm hp hsh htm => hSlCS.2.2 i p sh tm hp (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add]),
        hmSp.2.2.1, hmSp.2.2.2.1, hmSp.2.2.2.2.1,
        fun col hcol => ⟨(hmSp.2.2.2.2.2 col hcol).1, (hmSp.2.2.2.2.2 col hcol).2.1.trans hV_mR.symm, (hmSp.2.2.2.2.2 col hcol).2.2⟩,
        fun o ho => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact ⟨haSp.2.2.2.1, haSp.2.2.1, haSp.2.2.2.2.1, fun col hcol => ⟨(haSp.2.2.2.2.2 col hcol).1, (haSp.2.2.2.2.2 col hcol).2.2⟩⟩
          · exact ⟨hhSp.2.2.2.1, hhSp.2.2.1, hhSp.2.2.2.2.1, fun col hcol => ⟨(hhSp.2.2.2.2.2 col hcol).1, (hhSp.2.2.2.2.2 col hcol).2.2⟩⟩,
        haSp.2.1, hhSp.2.1,
        fun col hcol => (haSp.2.2.2.2.2 col hcol).2.1.trans hV_aR.symm,
        fun col hcol => (hhSp.2.2.2.2.2 col hcol).2.1.trans hV_hR.symm⟩
    · exact List.Forall₂.cons ⟨heSp.1, ⟨heSp.2.1, heSp.2.2.1, heSp.2.2.2.1, heSp.2.2.2.2.1, heSp.2.2.2.2.2⟩,
        by dsimp only [V]; unfold shdVi shdP_incV incVAt; dsimp only; decide⟩ List.Forall₂.nil
  have htrSlEq : tsl1 = tsl2 := by
    have e1 : _ = tsl1 := congrArg Prod.snd hsl1
    have e2 : _ = tsl2 := congrArg Prod.snd hsl2
    rw [← e1, ← e2]
    exact (stSlotsProveFixedProg_shape_indep Lq hL20 key _ _ _ _ Fp2.zero Fp2.zero Fp2.zero H vf 4 _ [] [] 0 {} {} _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1
  have hgt : G.g.slots.length = G.g.terms.length := by
    change (incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14).geomSlots.length
      = (incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14).geomTerms.length
    rw [(shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.2.2]; rfl
  rw [← hEnc1, ← hEnc2] at hBytes
  have hSegEq := (rdStageBody_enc_inj G hgt
    (by dsimp only [G, V]; unfold rcIncGeom shdVi shdP_incV incVAt IncV.geom mGeom; dsimp only; decide)
    (by dsimp only [G, V]; unfold rcIncGeom shdVi shdP_incV incVAt IncV.geom mGeom; dsimp only; decide)
    rfl bnd startTag _ _ eIn eIn
    (hsegOk x₁ c₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sps₁ recs₁ acc₁ tsl1 tm1 ta1 th1 te1 mO₁ aO₁ hO₁ eO₁ hsl1 hm1 ha1 hh1 he1)
    (hsegOk x₂ c₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sps₂ recs₂ acc₂ tsl2 tm2 ta2 th2 te2 mO₂ aO₂ hO₂ eO₂ hsl2 hm2 ha2 hh2 he2)
    hBytes).1
  clear hsegOk
  have hspsEq : sps₁ = sps₂ := congrArg (fun sg => sg.core.slots) hSegEq
  have hmOEq' : mO₁ = mO₂ := congrArg (fun sg => sg.core.maskOpen) hSegEq
  have haOEq : aO₁ = aO₂ := congrArg (fun sg => sg.core.aOpen) hSegEq
  have hhOEq : hO₁ = hO₂ := congrArg (fun sg => sg.core.hOpen) hSegEq
  have heOEq : eO₁ = eO₂ := by
    have := congrArg StageSeg.closes hSegEq; simpa using this
  subst hspsEq hmOEq' haOEq hhOEq heOEq htrSlEq
  have htmEq : tm1 = tm2 := by
    have e1 := congrArg Prod.snd hm1; have e2 := congrArg Prod.snd hm2
    rw [zkBMaskFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst htmEq
  have htaEq : ta1 = ta2 := by
    have e1 := congrArg Prod.snd ha1; have e2 := congrArg Prod.snd ha2
    rw [openingAuditFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst htaEq
  have hthEq : th1 = th2 := by
    have e1 := congrArg Prod.snd hh1; have e2 := congrArg Prod.snd hh2
    rw [openingAuditFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst hthEq
  have hmOEq := (congrArg Prod.fst hm1).trans (congrArg Prod.fst hm2).symm
  have hTECols := openingAuditFixedProg_cols_eq Lq hL20 key shdP_epPrm 11 1 6 1
    (by norm_num [shdP_epPrm, PcsPrm.nn]) rfl _ _ _ treeTE treeTE true true _ _ _ _ th1 H vf _ eO₁
    (congrArg Prod.fst he1) (congrArg Prod.fst he2)
  have hACols := openingAuditFixedProg_cols_eq Lq hL20 key shdP_stgPrm 14 3 41 3
    (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl _ _ _ _ _ true true _ _ _ _ tm1 H vf _ aO₁
    (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)
  have hHCols := openingAuditFixedProg_cols_eq Lq hL20 key shdP_stgPrm 14 4 76 4
    (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl _ _ _ _ _ true true _ _ _ _ ta1 H vf _ hO₁
    (congrArg Prod.fst hh1) (congrArg Prod.fst hh2)
  have hMCols := zkBMaskFixedProg_cols_eq Lq hL20 key _ _ 4 _ _ _ _ tsl1 H vf _ hmOEq
  refine ⟨fun r hr => hTECols r (by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase at hr; dsimp only at hr
      have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + openingAuditFixedLen 3 41 3 shdP_stgPrm.nQ + openingAuditFixedLen 4 76 4 shdP_stgPrm.nQ + 1 + 6 + 1 + 1
          = 4104 + incSegFixedU1Len - 64 := by unfold incSegFixedU1Len zkBMaskFixedLen openingAuditFixedLen shdP_stgPrm; norm_num
      simpa only [hidx] using hr),
    fun j hVis hB0Cols => ?_⟩
  unfold incSegFixedU1Prog
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 15 38 (by omega) _ _ _ _ H vf 4104 j fun r hr =>
      hB0Cols r.val (hVis (.bnd ⟨0, by decide⟩) r hr)) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 14 41 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 14 41 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 14 41 (by omega) _ _ _ _ H vf _ j fun r hr =>
      hACols r.val (by
        have ho := hVis (.a ⟨0, by decide⟩) r (by unfold shdU1TreeBase; exact hr)
        unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase at ho
        dsimp only at ho; simp only [true_or, ↓reduceIte] at ho
        have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + 3 + 41 + 3 + 1
            = 4104 + incSegFixedU1Len - 73 - 149 - 64 := by unfold incSegFixedU1Len zkBMaskFixedLen; norm_num
        simpa only [hidx] using ho)) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 12 12 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 12 12 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 12 12 (by omega) _ _ _ _ H vf _ j fun r hr =>
      hMCols r.val (by
        have ho := hVis (.m ⟨0, by decide⟩) r (by unfold shdU1TreeBase; exact hr)
        unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase at ho
        dsimp only at ho; simp only [↓reduceIte] at ho
        have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + 2 * 4 + 5
            = 4104 + incSegFixedU1Len - 73 - 149 - 112 - 64 := by unfold incSegFixedU1Len; norm_num
        simpa only [hidx] using ho)) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trChallengeFp2VecKeyed_ptLen Lq (by omega) key 15 _) (trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 14 76 (by omega) _ _ _ _ H vf _ j fun r hr =>
      hHCols r.val (by
        have ho := hVis (.h ⟨0, by decide⟩) r (by unfold shdU1TreeBase; exact hr)
        unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase at ho
        dsimp only at ho; simp only [true_or, ↓reduceIte] at ho
        have hidx : 4104 + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 15 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 167 + zkBMaskFixedLen 4 + openingAuditFixedLen 3 41 3 shdP_stgPrm.nQ + 4 + 76 + 4 + 1
            = 4104 + incSegFixedU1Len - 73 - 64 := by unfold incSegFixedU1Len zkBMaskFixedLen openingAuditFixedLen shdP_stgPrm; norm_num
        simpa only [hidx] using ho)) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  have hact1_ok := u1_stSlotsProveFixedProg_active_true hsl1
  rw [hact1_ok] at hsl1 hsl2 ⊢
  refine ptAt_andThen_step_res ((stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 true [] 0 {} _).congr (h167 _))
    ((stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 true [] 0 {} _).congr (h167 _)) hsl1 hsl2
    (fun _ => stSlotsProveFixedProg_ptAt_eq Lq hL20 key _ _ _ _ Fp2.zero Fp2.zero Fp2.zero H vf 4 [] [] 0 {} {} _ _ j sps₁ recs₁ recs₂ acc₁ acc₂ tsl1 tsl1 hsl1 hsl2) fun _ => ?_
  dsimp only; simp only [hact1', hact2']
  refine ptAt_andThen_step_res (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij true _ 4 _ _ tsl1)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij true _ 4 _ _ tsl1) hm1 hm2
    (fun _ => zkBMaskFixedProg_ptAt_eq Lq hL20 key _ _ 4 _ _ _ _ tsl1 H vf _ j hmOEq) fun _ => ?_
  dsimp only
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ true _ _ tm1)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ true _ _ tm1) ha1 ha2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ true true _ _ _ _ tm1 H vf _ j aO₁ (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)) fun _ => ?_
  simp only [Option.isSome_some, Bool.and_self]
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ true _ _ ta1)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ true _ _ ta1) hh1 hh2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ true true _ _ _ _ ta1 H vf _ j hO₁ (congrArg Prod.fst hh1) (congrArg Prod.fst hh2)) fun _ => ?_
  simp only [Option.isSome_some, Bool.and_self]
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE true _ _ th1)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE true _ _ th1) he1 he2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key shdP_epPrm 11 1 6 1 _ _ _ treeTE treeTE true true _ _ _ _ th1 H vf _ j eO₁ (congrArg Prod.fst he1) (congrArg Prod.fst he2)) fun _ => ?_
  dsimp only; split <;> rfl

/-- **Interior W16R2 Block `k : Fin 26` active wire recovery & `ptAt` equality**:
from equal encoded block bytes `enc₁ endTag = enc₂ endTag`, extracts equal `B_k` opened cols/salts AND
proves `blkSegFixedU1Prog.ptAt` equality at every visible index `j`! -/
theorem blkSegFixedU1_decode_ptAt_eq (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x₁ x₂ : shieldS0.Tok → ℕ) (hx₁ : (classifyModelP Rp).admissible x₁) (hx₂ : (classifyModelP Rp).admissible x₂)
    (c₁ c₂ : ShdU1Coins) (k : Fin 26) (cr₁ cr₂ : Carry) (treeBPrev : MerkleLevels 15)
    (bnd startTag : Dig) (t : Tr) (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig) (endTag : Dig)
    (enc₁ enc₂ : Dig → List UInt8) (cr₁' cr₂' : Carry) (tr₁ tr₂ : MerkleLevels 15) (t₁ t₂ : Tr)
    (h1 : (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x₁ hx₁ c₁ k true cr₁ treeBPrev bnd startTag t).res H (shdU1ExtV v) (143971 + blkStepFixedU1Len * k.val)
      = (some (enc₁, cr₁'), tr₁, t₁))
    (h2 : (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x₂ hx₂ c₂ k true cr₂ treeBPrev bnd startTag t).res H (shdU1ExtV v) (143971 + blkStepFixedU1Len * k.val)
      = (some (enc₂, cr₂'), tr₂, t₂))
    (hBytes : enc₁ endTag = enc₂ endTag) :
    (∀ r ∈ shdU1OpenedCols v (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).cols r
        = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).cols r
      ∧ (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).salts r
        = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).salts r)
    ∧ ∀ (j : ℕ),
        (∀ tid (r : Fin (2 ^ shdU1TreeDepthOf tid)), j = shdU1TreeBase tid + r.val → r.val ∈ shdU1OpenedCols v tid) →
        (∀ r ∈ shdU1OpenedCols v (.bnd ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).cols r
            = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).cols r
          ∧ (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).salts r
            = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).salts r) →
        (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x₁ hx₁ c₁ k true cr₁ treeBPrev bnd startTag t).ptAt H (shdU1ExtV v) (143971 + blkStepFixedU1Len * k.val) j
        = (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x₂ hx₂ c₂ k true cr₂ treeBPrev bnd startTag t).ptAt H (shdU1ExtV v) (143971 + blkStepFixedU1Len * k.val) j := by
  let base := 143971 + blkStepFixedU1Len * k.val
  let s : Fin 28 := ⟨k.val + 1, by omega⟩
  have hs0 : s.val ≠ 0 := by dsimp [s]; omega
  have hs27 : s.val ≠ 27 := by dsimp [s]; omega
  let P := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val
  let sg : SegGeom := ⟨shdU1_blkGeom50, shdU1_blkDim, 0, 28, k.val + 1, 38, 2⟩
  let vf := shdU1ExtV v
  have h1258 := shdU1_blk_slotsFixedLen tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR k.val k.isLt
  have hgeom50 : P.geom = shdU1_blkGeom50 := shdU1_Pk0_geom tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val
  have hsf := shdU1_sgeom_facts k.val k.isLt
  unfold blkSegFixedU1Prog at h1 h2
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 2504 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 12 50 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) h1
  replace h1 := res_andThen_hyp (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) h1
  replace h1 := res_andThen_hyp (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 2606 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  obtain ⟨⟨osl1, tsl1⟩, hsl1, h1⟩ := res_andThen_hyp_bind ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _).congr h1258) h1
  obtain ⟨⟨mO₁, tm1⟩, hm1, h1⟩ := res_andThen_hyp_bind (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _) h1
  obtain ⟨⟨oa1, ta1⟩, ha1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _) h1
  obtain ⟨⟨oh1, th1⟩, hh1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _) h1
  obtain ⟨⟨ob1, tb1⟩, hb1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _) h1
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 2504 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 12 50 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) h2
  replace h2 := res_andThen_hyp (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) h2
  replace h2 := res_andThen_hyp (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 15 2606 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  obtain ⟨⟨osl2, tsl2⟩, hsl2, h2⟩ := res_andThen_hyp_bind ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _).congr h1258) h2
  obtain ⟨⟨mO₂, tm2⟩, hm2, h2⟩ := res_andThen_hyp_bind (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _) h2
  obtain ⟨⟨oa2, ta2⟩, ha2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _) h2
  obtain ⟨⟨oh2, th2⟩, hh2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _) h2
  obtain ⟨⟨ob2, tb2⟩, hb2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _) h2
  cases osl1 with | none => cases h1 | some vsl1 =>
  cases osl2 with | none => cases h2 | some vsl2 =>
  rcases vsl1 with ⟨sps₁, recs₁, acc₁⟩
  rcases vsl2 with ⟨sps₂, recs₂, acc₂⟩
  cases oa1 with | none => cases h1 | some aO₁ =>
  cases oa2 with | none => cases h2 | some aO₂ =>
  cases oh1 with | none => cases h1 | some hO₁ =>
  cases oh2 with | none => cases h2 | some hO₂ =>
  cases ob1 with | none => cases h1 | some bO₁ =>
  cases ob2 with | none => cases h2 | some bO₂ =>
  simp only [Option.isSome_some, Bool.and_true] at h1 h2 hm1 hm2 ha1 ha2 hh1 hh2 hb1 hb2
  split at h1; swap; · simp only [PProg.res, Prod.mk.injEq] at h1; cases h1.1
  rename_i hact1'; simp only [PProg.res, Prod.mk.injEq, Option.some.injEq] at h1
  split at h2; swap; · simp only [PProg.res, Prod.mk.injEq] at h2; cases h2.1
  rename_i hact2'; simp only [PProg.res, Prod.mk.injEq, Option.some.injEq] at h2
  obtain ⟨⟨hEnc1, -⟩, -⟩ := h1; obtain ⟨⟨hEnc2, -⟩, -⟩ := h2
  rw [hact1'] at hm1 ha1 hh1 hb1; rw [hact2'] at hm2 ha2 hh2 hb2
  have hsegOk : ∀ (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) (cr : Carry)
      (b g a : Fp2) (actSl : Bool) (tSl0 : Tr) (bSl : ℕ)
      (trM : MerkleLevels 12) (bM : ℕ) (gA : OpenGeom) (trA : MerkleLevels 15) (hdrA : Bool) (bA : ℕ)
      (gH : OpenGeom) (trH : MerkleLevels 15) (hdrH : Bool) (bH : ℕ) (gB : OpenGeom) (hdrB : Bool) (bB : ℕ)
      (bRoot aRoot hRoot mRoot : Dig)
      (sps : List SlotProof) (recs : List SlotRec) (acc : Acc) (tsl tm ta th tb : Tr)
      (mO : Exec.Block.MaskOpening) (aO hO bO : Exec.Block.OpeningZk),
      let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x hx k.val k.isLt
      let TBp := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
      let TBn := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      (slotsProveFixedProg Lq hL20 key P (blkU1SlotData P w (blkU1TA w (shdU1BlkRndOf c k)) TBp TBn (shdU1BlkRndOf c k)) b g a 23 actSl [] 0 {} tSl0).res H vf bSl = (some (sps, recs, acc), tsl) →
      (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij true (blkU1TM (shdU1BlkRndOf c k)) 23 trM (acc.fs ++ acc.hostFs) tsl).res H vf bM = (mO, tm) →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 111 2504 36 gA (blkU1TA w (shdU1BlkRndOf c k)) trA true hdrA acc.claims.a tm).res H vf bA = (some aO, ta) →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 45 2606 9 gH (blkU1TH w (shdU1BlkRndOf c k) (b, g, a)) trH true hdrH (acc.claims.h ++ [P.logupSumClaim]) ta).res H vf bH = (some hO, th) →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 2 38 2 gB TBp treeBPrev true hdrB (cr.pending ++ acc.claims.inp) th).res H vf bB = (some bO, tb) →
      let seg : Segment := ⟨some bRoot, ⟨aRoot, hRoot, mRoot, sps, mO, aO, hO⟩, bO, none⟩
      CoreCanon seg.core ∧ CoreShape sg.g seg.core ∧ seg.bRoot.isSome = sg.commits
        ∧ HidingCanon seg.inOpen ∧ HidingShape sg.ed sg.incoming.1 sg.incoming.2 seg.inOpen
        ∧ seg.outOpen.isSome = sg.closes ∧ ∀ o ∈ seg.outOpen, HidingCanon o ∧ HidingShape sg.ed 1 sg.eRows o := by
    intro x hx c cr b g a actSl tSl0 bSl trM bM gA trA hdrA bA gH trH hdrH bH gB hdrB bB bRoot aRoot hRoot mRoot
      sps recs acc tsl tm ta th tb mO aO hO bO w TBp TBn hsl hm ha hh hb
    have hSlCS := slotsProveFixedProg_canon_shape Lq hL20 key P _ _ _
      (fun s' _ _ _ _ => by cases P.kind s' <;> exact ofK_canon shdP_U shdP_hbij _)
      (fun _ _ _ df _ _ => ⟨stgPrivVals_canon shdP_U shdP_hbij _ _ _ _ df.tabs, stgPrivVals_length shdP_U shdP_hbij _ _ _ _ df.tabs⟩)
      b g a H vf 23 actSl [] 0 {} tSl0 bSl sps recs acc tsl hsl
    have hmSp := zkBMaskFixedProg_res_spec Lq hL20 key shdP_U shdP_hbij (blkU1TM (shdU1BlkRndOf c k)) 23 trM (acc.fs ++ acc.hostFs) tsl H vf bM
    rw [hm] at hmSp; dsimp only at hmSp
    have haSp := openingAuditFixedProg_res_spec_nQ Lq hL20 key w16r2Prm 15 111 2504 36 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl (by norm_num) gA (blkU1TA w (shdU1BlkRndOf c k)) (blkU1TA_rows_len w _)
      (fun j => by rw [blkU1TA_cols_len, blkU1TA_rows_len]) (blkU1TA_cols_canon w _) trA true hdrA acc.claims.a tm H vf bA aO (congrArg Prod.fst ha)
    have hhSp := openingAuditFixedProg_res_spec_nQ Lq hL20 key w16r2Prm 15 45 2606 9 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl (by norm_num) gH (blkU1TH w (shdU1BlkRndOf c k) (b, g, a)) (blkU1TH_rows_len w _ _)
      (fun j => by rw [blkU1TH_cols_len, blkU1TH_rows_len]) (blkU1TH_cols_canon w _ _) trH true hdrH _ ta H vf bH hO (congrArg Prod.fst hh)
    have hTBsp := shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hbSp := openingAuditFixedProg_res_spec_nQ Lq hL20 key w16r2Prm 15 2 38 2 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl (by norm_num) gB TBp hTBsp.rows_len hTBsp.cols_len hTBsp.cols_canon
      treeBPrev true hdrB _ th H vf bB bO (congrArg Prod.fst hb)
    refine ⟨⟨hSlCS.2.1, hmSp.1, haSp.1, hhSp.1⟩, ?_, hsf.2.2.2.2.1.symm,
      hbSp.1, ?_, hsf.2.2.2.2.2.1.symm, fun _ ho => by cases ho⟩
    · refine ⟨hSlCS.1.trans (by dsimp only [sg]; decide),
        fun i p sh tm hp hsh htm => hSlCS.2.2 i p sh tm hp (by rw [Nat.zero_add, hgeom50]; exact hsh) (by rw [Nat.zero_add, hgeom50]; exact htm),
        hmSp.2.2.1, hmSp.2.2.2.1, hmSp.2.2.2.2.1, hmSp.2.2.2.2.2,
        fun o ho => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact ⟨haSp.2.2.2.1, haSp.2.2.1, haSp.2.2.2.2.1, fun col hcol => ⟨(haSp.2.2.2.2.2 col hcol).1, (haSp.2.2.2.2.2 col hcol).2.2⟩⟩
          · exact ⟨hhSp.2.2.2.1, hhSp.2.2.1, hhSp.2.2.2.2.1, fun col hcol => ⟨(hhSp.2.2.2.2.2 col hcol).1, (hhSp.2.2.2.2.2 col hcol).2.2⟩⟩,
        haSp.2.1, hhSp.2.1, fun col hcol => (haSp.2.2.2.2.2 col hcol).2.1, fun col hcol => (hhSp.2.2.2.2.2 col hcol).2.1⟩
    · exact ⟨hbSp.2.1, hbSp.2.2.1, hbSp.2.2.2.1, hbSp.2.2.2.2.1, hbSp.2.2.2.2.2⟩
  have htrSlEq : tsl1 = tsl2 := by
    have e1 : _ = tsl1 := congrArg Prod.snd hsl1
    have e2 : _ = tsl2 := congrArg Prod.snd hsl2
    rw [← e1, ← e2]
    exact (slotsProveFixedProg_shape_indep Lq hL20 key P P _ _ (fun _ => rfl) rfl rfl rfl rfl
      (fun s' hist dr => by cases P.define s' hist dr <;> simp [TabsShapeEq.refl])
      _ _ _ H vf 23 _ [] [] 0 {} {} _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1
  rw [← hEnc1, ← hEnc2] at hBytes
  have hSegEq := (rdSegBody_enc_inj sg hsf.1 hsf.2.1 hsf.2.2.1 hsf.2.2.2.1
    bnd startTag _ _ endTag endTag
    (hsegOk x₁ hx₁ c₁ cr₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sps₁ recs₁ acc₁ tsl1 tm1 ta1 th1 tb1 mO₁ aO₁ hO₁ bO₁ hsl1 hm1 ha1 hh1 hb1)
    (hsegOk x₂ hx₂ c₂ cr₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sps₂ recs₂ acc₂ tsl2 tm2 ta2 th2 tb2 mO₂ aO₂ hO₂ bO₂ hsl2 hm2 ha2 hh2 hb2)
    hBytes).1
  clear hsegOk
  have hspsEq : sps₁ = sps₂ := congrArg (fun x => x.core.slots) hSegEq
  have hmOEq' : mO₁ = mO₂ := congrArg (fun x => x.core.maskOpen) hSegEq
  have haOEq : aO₁ = aO₂ := congrArg (fun x => x.core.aOpen) hSegEq
  have hhOEq : hO₁ = hO₂ := congrArg (fun x => x.core.hOpen) hSegEq
  have hbOEq : bO₁ = bO₂ := congrArg Segment.inOpen hSegEq
  subst hspsEq hmOEq' haOEq hhOEq hbOEq htrSlEq
  have htmEq : tm1 = tm2 := by
    have e1 := congrArg Prod.snd hm1; have e2 := congrArg Prod.snd hm2
    rw [zkBMaskFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst htmEq
  have htaEq : ta1 = ta2 := by
    have e1 := congrArg Prod.snd ha1; have e2 := congrArg Prod.snd ha2
    rw [openingAuditFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst htaEq
  have hthEq : th1 = th2 := by
    have e1 := congrArg Prod.snd hh1; have e2 := congrArg Prod.snd hh2
    rw [openingAuditFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst hthEq
  have hmOEq := (congrArg Prod.fst hm1).trans (congrArg Prod.fst hm2).symm
  have hBPrevCols := openingAuditFixedProg_cols_eq_nQ Lq hL20 key w16r2Prm 15 2 38 2 280 70
    (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl _ _ _ treeBPrev treeBPrev true true _ _ _ _ th1 H vf _ bO₁
    (congrArg Prod.fst hb1) (congrArg Prod.fst hb2)
  have hACols := openingAuditFixedProg_cols_eq_nQ Lq hL20 key w16r2Prm 15 111 2504 36 280 70
    (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl _ _ _ _ _ true true _ _ _ _ tm1 H vf _ aO₁
    (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)
  have hHCols := openingAuditFixedProg_cols_eq_nQ Lq hL20 key w16r2Prm 15 45 2606 9 280 70
    (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl _ _ _ _ _ true true _ _ _ _ ta1 H vf _ hO₁
    (congrArg Prod.fst hh1) (congrArg Prod.fst hh2)
  have hMCols := zkBMaskFixedProg_cols_eq Lq hL20 key _ _ 23 _ _ _ _ tsl1 H vf _ hmOEq
  refine ⟨fun r hr => hBPrevCols r (by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase at hr
      dsimp only at hr; rw [ite_eq_left k.isLt] at hr
      have hidx : 143971 + blkStepFixedU1Len * k.val + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + openingAuditFixedLen 111 2504 36 w16r2Prm.nQ + openingAuditFixedLen 45 2606 9 w16r2Prm.nQ + 2 + 38 + 2 + 1
          = 143971 + blkStepFixedU1Len * k.val + blkSegFixedU1Len - 70 := by
        simp only [blkSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, w16r2Prm]; omega
      rw [hidx]; exact hr),
    fun j hVis hBNextCols => ?_⟩
  unfold blkSegFixedU1Prog
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 15 38 (by omega) _ _ _ _ H vf base j fun r hr =>
      hBNextCols r.val (hVis (.bnd ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) r (by
        unfold shdU1TreeBase; dsimp only; rw [ite_eq_right (by omega)]; simp only [base, Nat.add_sub_cancel] at hr ⊢; exact hr))) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 15 2504 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 15 2504 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 15 2504 (by omega) _ _ _ _ H vf _ j fun r hr => by
      have hdA : shdU1TreeDepthOf (.a s) = 15 := by unfold shdU1TreeDepthOf shdU1AHDepth; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
      have hQA : shdU1TreeQOf (.a s) = 280 := by unfold shdU1TreeQOf; dsimp only; rw [ite_eq_right (by omega)]
      have hSqA : shdU1TreeSqLen (.a s) = 70 := by unfold shdU1TreeSqLen; rw [hQA]
      have ho := hVis (.a s) (Fin.cast (by rw [hdA]) r) (by
        unfold shdU1TreeBase; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]; simp only [s, Nat.add_sub_cancel, Fin.val_cast] at hr ⊢; omega)
      refine hACols r.val ?_
      dsimp only [Fin.val_cast] at ho
      unfold shdU1OpenedCols shdU1TreeSqBase at ho; dsimp only at ho; rw [hdA, hQA, hSqA, ite_eq_right hs0, ite_eq_right hs27] at ho
      have hidx : 143971 + blkStepFixedU1Len * k.val + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + 111 + 2504 + 36 + 1
          = 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 2731 - 70 := by
        simp only [s, Nat.add_sub_cancel, blkSegFixedU1Len, zkBMaskFixedLen]; omega
      rw [hidx]; exact ho) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 12 50 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 12 50 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 12 50 (by omega) _ _ _ _ H vf _ j fun r hr => by
      have ho := hVis (.m s) r (by
        unfold shdU1TreeBase; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]; simp only [s, Nat.add_sub_cancel] at hr ⊢; omega)
      refine hMCols r.val ?_
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase at ho; dsimp only at ho; rw [ite_eq_right hs0, ite_eq_right hs27] at ho
      have hidx : 143971 + blkStepFixedU1Len * k.val + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + 2 * 23 + 5
          = 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 2731 - 2722 - 64 := by
        simp only [s, Nat.add_sub_cancel, blkSegFixedU1Len]; omega
      rw [hidx]; exact ho) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (trChallengeFp2Keyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 15 2606 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 15 2606 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 15 2606 (by omega) _ _ _ _ H vf _ j fun r hr => by
      have hdH : shdU1TreeDepthOf (.h s) = 15 := by unfold shdU1TreeDepthOf shdU1AHDepth; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
      have hQH : shdU1TreeQOf (.h s) = 280 := by unfold shdU1TreeQOf; dsimp only; rw [ite_eq_right (by omega)]
      have hSqH : shdU1TreeSqLen (.h s) = 70 := by unfold shdU1TreeSqLen; rw [hQH]
      have ho := hVis (.h s) (Fin.cast (by rw [hdH]) r) (by
        unfold shdU1TreeBase; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]; simp only [s, Nat.add_sub_cancel, Fin.val_cast] at hr ⊢; omega)
      refine hHCols r.val ?_
      dsimp only [Fin.val_cast] at ho
      unfold shdU1OpenedCols shdU1TreeSqBase at ho; dsimp only at ho; rw [hdH, hQH, hSqH, ite_eq_right hs0, ite_eq_right hs27] at ho
      have hidx : 143971 + blkStepFixedU1Len * k.val + (2 ^ 15 + (2 ^ 15 - 1)) + 1 + 1 + 3 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 1 + 1 + 1 + (2 ^ 15 + (2 ^ 15 - 1)) + 3 + 1258 + zkBMaskFixedLen 23 + openingAuditFixedLen 111 2504 36 w16r2Prm.nQ + 45 + 2606 + 9 + 1
          = 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 70 := by
        simp only [s, Nat.add_sub_cancel, blkSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, w16r2Prm]; omega
      rw [hidx]; exact ho) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  have hact1_ok := u1_slotsProveFixedProg_active_true hsl1
  rw [hact1_ok] at hsl1 hsl2 ⊢
  refine ptAt_andThen_step_res ((slotsProveFixedProg_ptLen Lq hL20 key P _ _ _ _ 23 true [] 0 {} _).congr h1258)
    ((slotsProveFixedProg_ptLen Lq hL20 key P _ _ _ _ 23 true [] 0 {} _).congr h1258) hsl1 hsl2
    (fun _ => slotsProveFixedProg_ptAt_eq Lq hL20 key P _ _ _ _ _ H vf 23 [] [] 0 {} {} _ _ j sps₁ recs₁ recs₂ acc₁ acc₂ tsl1 tsl1 hsl1 hsl2) fun _ => ?_
  dsimp only; simp only [hact1', hact2']
  refine ptAt_andThen_step_res (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij true _ 23 _ _ tsl1)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij true _ 23 _ _ tsl1) hm1 hm2
    (fun _ => zkBMaskFixedProg_ptAt_eq Lq hL20 key _ _ 23 _ _ _ _ tsl1 H vf _ j hmOEq) fun _ => ?_
  dsimp only
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ true _ _ tm1)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ true _ _ tm1) ha1 ha2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ true true _ _ _ _ tm1 H vf _ j aO₁ (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)) fun _ => ?_
  simp only [Option.isSome_some, Bool.and_self]
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ true _ _ ta1)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ true _ _ ta1) hh1 hh2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ true true _ _ _ _ ta1 H vf _ j hO₁ (congrArg Prod.fst hh1) (congrArg Prod.fst hh2)) fun _ => ?_
  simp only [Option.isSome_some, Bool.and_self]
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev true _ _ th1)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev true _ _ th1) hb1 hb2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key w16r2Prm 15 2 38 2 _ _ _ treeBPrev treeBPrev true true _ _ _ _ th1 H vf _ j bO₁ (congrArg Prod.fst hb1) (congrArg Prod.fst hb2)) fun _ => ?_
  dsimp only; split <;> rfl

private def BlkSegSndEqU1 (a b : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr) : Prop :=
  a.2 = b.2

private theorem blkSegFixedU1Prog_snd_cr_indep (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins)
    (k0 : Fin 26) (cr₁ cr₂ : Carry) (treeB : MerkleLevels 15) (bnd startTag : Dig) (t : Tr)
    (H : QB Lq → Dig) (vf : ℕ → Dig) (base : ℕ) :
    BlkSegSndEqU1
      ((blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c k0 true cr₁ treeB bnd startTag t).res H vf base)
      ((blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c k0 true cr₂ treeB bnd startTag t).res H vf base) := by
  unfold blkSegFixedU1Prog
  have h1258 := shdU1_blk_slotsFixedLen tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR k0.val k0.isLt
  refine res_andThen_self (B := BlkSegSndEqU1) (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (merkleTableProg_ptLen Lq (by omega) tag 15 2504 (by omega) _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (merkleTableProg_ptLen Lq (by omega) tag 12 50 (by omega) _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (trChallengeFp2Keyed_ptLen Lq (by omega) key _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (trChallengeFp2Keyed_ptLen Lq (by omega) key _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (trChallengeFp2Keyed_ptLen Lq (by omega) key _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (merkleTableProg_ptLen Lq (by omega) tag 15 2606 (by omega) _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _).congr h1258) fun slR => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _) fun _ => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _) fun aR => ?_
  refine res_andThen_self (B := BlkSegSndEqU1) (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _) fun hR => ?_
  refine res_andThen_rel (A := fun (a b : Option Exec.Block.OpeningZk × Tr) => a.2 = b.2) (B := BlkSegSndEqU1)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB _ _ _ _)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB _ _ _ _)
    (by rw [openingAuditFixedProg_res_tr, openingAuditFixedProg_res_tr])
    fun bR₁ bR₂ hbTr => ?_
  rcases slR with ⟨so, _⟩; rcases aR with ⟨ao, _⟩; rcases hR with ⟨ho, _⟩
  rcases bR₁ with ⟨bo₁, bt₁⟩; rcases bR₂ with ⟨bo₂, bt₂⟩; dsimp only at hbTr; subst hbTr
  cases so with
  | none => rfl
  | some _ =>
    cases ao with
    | none => rfl
    | some _ =>
      cases ho with
      | none => rfl
      | some _ =>
        cases bo₁ <;> cases bo₂ <;> simp only [BlkSegSndEqU1, PProg.res] <;> (try split) <;> rfl

private theorem u1_seg_snd_trans
    {a b c : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr}
    {o₁ o₂ : Option ((Dig → List UInt8) × Carry)} {tr₁ tr₂ : MerkleLevels 15} {t₁ t₂ : Tr}
    (hs1 : SegShapeRelU1 a b) (hs2 : BlkSegSndEqU1 b c)
    (ha : a = (o₁, tr₁, t₁)) (hc : c = (o₂, tr₂, t₂)) :
    tr₁ = tr₂ ∧ t₁ = t₂ := by
  subst ha; subst hc
  exact ⟨hs1.1.trans (congrArg Prod.fst hs2), hs1.2.1.trans (congrArg Prod.snd hs2)⟩

/-- **Inductive 26-block W16R2 chain active wire recovery & `ptAt` equality**. -/
theorem blkChainFixedU1_decode_ptAt_eq (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x₁ x₂ : shieldS0.Tok → ℕ) (hx₁ : (classifyModelP Rp).admissible x₁) (hx₂ : (classifyModelP Rp).admissible x₂)
    (c₁ c₂ : ShdU1Coins) (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
      (cr₁ cr₂ : Carry) (treeB : MerkleLevels 15) (bnd startTag : Dig) (t : Tr)
      (bs : List (List UInt8)) (cr₁' cr₂' : Carry) (tr₁ tr₂ : MerkleLevels 15) (t₁ t₂ : Tr) (e₁ e₂ : Dig),
      (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x₁ hx₁ c₁ startIdx count hEnd true cr₁ treeB bnd startTag t).res H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx)
        = (some (bs, cr₁'), tr₁, t₁, e₁) →
      (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x₂ hx₂ c₂ startIdx count hEnd true cr₂ treeB bnd startTag t).res H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx)
        = (some (bs, cr₂'), tr₂, t₂, e₂) →
      (∀ (k : Fin 26), startIdx ≤ k.val → k.val < startIdx + count →
        ∀ r ∈ shdU1OpenedCols v (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).cols r
            = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).cols r
          ∧ (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).salts r
            = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).salts r)
      ∧ ∀ (j : ℕ),
          (∀ tid (r : Fin (2 ^ shdU1TreeDepthOf tid)), j = shdU1TreeBase tid + r.val → r.val ∈ shdU1OpenedCols v tid) →
          (∀ r ∈ shdU1OpenedCols v (.bnd ⟨startIdx + count, by omega⟩),
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨startIdx + count, by omega⟩).cols r
              = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨startIdx + count, by omega⟩).cols r
            ∧ (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨startIdx + count, by omega⟩).salts r
              = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨startIdx + count, by omega⟩).salts r) →
          (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
            x₁ hx₁ c₁ startIdx count hEnd true cr₁ treeB bnd startTag t).ptAt H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx) j
          = (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
            x₂ hx₂ c₂ startIdx count hEnd true cr₂ treeB bnd startTag t).ptAt H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx) j := by
  intro startIdx count
  induction count generalizing startIdx with
  | zero =>
    intro hEnd cr₁ cr₂ treeB bnd startTag t bs cr₁' cr₂' tr₁ tr₂ t₁ t₂ e₁ e₂ _ _
    exact ⟨fun k h1 h2 => by omega, fun _ _ _ => by simp only [blkChainFixedU1Prog, PProg.ptAt]⟩
  | succ count ihRec =>
    intro hEnd cr₁ cr₂ treeB bnd startTag t bs cr₁' cr₂' tr₁ tr₂ t₁ t₂ e₁ e₂ h1 h2
    let base := 143971 + blkStepFixedU1Len * startIdx
    let vf := shdU1ExtV v
    let k0 : Fin 26 := ⟨startIdx, by omega⟩
    unfold blkChainFixedU1Prog at h1 h2
    obtain ⟨⟨ob1, trb1, tb1⟩, hb1, h1⟩ := res_andThen_hyp_bind (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ k0 true cr₁ treeB bnd startTag t) h1
    replace h1 := res_andThen_hyp (posTagKeyed_ptLen Lq (by omega) key _) (posTagKeyed_res ..) h1
    obtain ⟨⟨ob2, trb2, tb2⟩, hb2, h2⟩ := res_andThen_hyp_bind (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ k0 true cr₂ treeB bnd startTag t) h2
    replace h2 := res_andThen_hyp (posTagKeyed_ptLen Lq (by omega) key _) (posTagKeyed_res ..) h2
    cases ob1 with
    | none =>
      obtain ⟨_, _, h1⟩ := res_andThen_hyp_bind (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ (startIdx + 1) count (by omega) false _ trb1 bnd _ tb1) h1
      cases h1
    | some vb1 =>
    cases ob2 with
    | none =>
      obtain ⟨_, _, h2⟩ := res_andThen_hyp_bind (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ (startIdx + 1) count (by omega) false _ trb2 bnd _ tb2) h2
      cases h2
    | some vb2 =>
    rcases vb1 with ⟨enc₁, cr1'⟩; rcases vb2 with ⟨enc₂, cr2'⟩
    have hstep : base + blkSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * (startIdx + 1) := by dsimp [base]; unfold blkStepFixedU1Len; ring
    rw [hstep] at h1 h2
    obtain ⟨⟨orc1, trc1, tc1, ec1⟩, hrc1, h1⟩ := res_andThen_hyp_bind (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ (startIdx + 1) count (by omega) true cr1' trb1 bnd _ tb1) h1
    obtain ⟨⟨orc2, trc2, tc2, ec2⟩, hrc2, h2⟩ := res_andThen_hyp_bind (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ (startIdx + 1) count (by omega) true cr2' trb2 bnd _ tb2) h2
    cases orc1 with | none => cases h1 | some vc1 =>
    cases orc2 with | none => cases h2 | some vc2 =>
    rcases vc1 with ⟨bs₁, cro1⟩; rcases vc2 with ⟨bs₂, cro2⟩
    simp only [PProg.res, Prod.mk.injEq, Option.some.injEq] at h1 h2
    have hCons := h1.1.1.trans h2.1.1.symm
    simp only [List.cons.injEq] at hCons
    obtain ⟨hBytes, hbsEq⟩ := hCons
    subst hbsEq
    have hTrEq : trb1 = trb2 ∧ tb1 = tb2 :=
      u1_seg_snd_trans
        (blkSegFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x₁ x₂ hx₁ hx₂ c₁ c₂ k0 true cr₁ cr₁ rfl treeB bnd startTag t H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx))
        (blkSegFixedU1Prog_snd_cr_indep Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x₂ hx₂ c₂ k0 cr₁ cr₂ treeB bnd startTag t H (shdU1ExtV v) (143971 + blkStepFixedU1Len * startIdx))
        hb1 hb2
    obtain ⟨htrbEq, htbEq⟩ := hTrEq
    subst htrbEq htbEq
    have hBlk0 := blkSegFixedU1_decode_ptAt_eq Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x₁ x₂ hx₁ hx₂ c₁ c₂ k0 cr₁ cr₂ treeB bnd startTag t H v (posTagOfV vf (base + blkSegFixedU1Len))
      enc₁ enc₂ cr1' cr2' trb1 trb1 tb1 tb1 hb1 hb2 hBytes
    have ih := ihRec (startIdx + 1) (by omega) cr1' cr2' trb1 bnd (posTagOfV vf (base + blkSegFixedU1Len)) tb1
      bs₁ cro1 cro2 trc1 trc2 tc1 tc2 ec1 ec2 hrc1 hrc2
    refine ⟨fun k hk1 hk2 => ?_, fun j hVis hBEnd => ?_⟩
    · by_cases hk : k.val = startIdx
      · have hkf : k = k0 := Fin.ext hk; subst hkf; exact hBlk0.1
      · exact ih.1 k (by omega) (by omega)
    · have hBNext : ∀ r ∈ shdU1OpenedCols v (.bnd ⟨startIdx + 1, by omega⟩),
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨startIdx + 1, by omega⟩).cols r
            = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨startIdx + 1, by omega⟩).cols r
          ∧ (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨startIdx + 1, by omega⟩).salts r
            = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨startIdx + 1, by omega⟩).salts r := by
        cases count with
        | zero => exact hBEnd
        | succ c' => exact ih.1 ⟨startIdx + 1, by omega⟩ le_rfl (by dsimp only; omega)
      unfold blkChainFixedU1Prog
      refine ptAt_andThen_step_res
        (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ k0 true cr₁ treeB bnd startTag t)
        (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ k0 true cr₂ treeB bnd startTag t)
        hb1 hb2 (fun _ => hBlk0.2 j hVis hBNext) fun _ => ?_
      dsimp only [Option.isSome_some]
      refine ptAt_andThen_self (posTagKeyed_ptLen Lq (by omega) key tb1) (posTagKeyed_res ..) fun _ => ?_
      rw [show 143971 + blkStepFixedU1Len * startIdx + blkSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * (startIdx + 1) by unfold blkStepFixedU1Len; ring]
      refine ptAt_andThen_step_res
        (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁ hx₁ c₁ (startIdx + 1) count (by omega) true cr1' trb1 bnd _ tb1)
        (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂ hx₂ c₂ (startIdx + 1) count (by omega) true cr2' trb1 bnd _ tb1)
        hrc1 hrc2
        (fun _ => by
          have hfin : (⟨startIdx + 1 + count, by omega⟩ : Fin 27) = ⟨startIdx + (count + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← hfin] at hBEnd
          exact ih.2 j hVis hBEnd)
        fun _ => rfl

/-- **W16R2 Stage `OUT-C` active wire recovery & `ptAt` equality** (when `verdict₁ = verdict₂`):
from equal encoded Stage `OUT-C` bytes `enc₁ eOut = enc₂ eOut`, extracts equal `B_26` opened cols/salts AND
proves `outcSegFixedU1Prog.ptAt` equality at every visible index `j`! -/
theorem outcSegFixedU1_decode_ptAt_eq (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ)
    (x₁ x₂ : shieldS0.Tok → ℕ) (hx₁ : (classifyModelP Rp).admissible x₁) (hx₂ : (classifyModelP Rp).admissible x₂)
    (hVerd : (classifySpecP Rp x₁).getD 0 = (classifySpecP Rp x₂).getD 0)
    (c₁ c₂ : ShdU1Coins) (cr₁ cr₂ : Carry) (treeB26 : MerkleLevels 15)
    (bnd startTag : Dig) (t : Tr) (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig) (eOut : Dig)
    (enc₁ enc₂ : Dig → List UInt8) (t₁ t₂ : Tr)
    (h1 : (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x₁ hx₁ c₁ true cr₁ treeB26 bnd startTag t).res H (shdU1ExtV v) shdU1OutcBase
      = (some enc₁, t₁))
    (h2 : (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x₂ hx₂ c₂ true cr₂ treeB26 bnd startTag t).res H (shdU1ExtV v) shdU1OutcBase
      = (some enc₂, t₂))
    (hBytes : enc₁ eOut = enc₂ eOut) :
    (∀ r ∈ shdU1OpenedCols v (.bnd ⟨26, by omega⟩),
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨26, by omega⟩).cols r
        = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨26, by omega⟩).cols r
      ∧ (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₁) (shdU1BlkRndOf c₁) x₁ hx₁ ⟨26, by omega⟩).salts r
        = (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c₂) (shdU1BlkRndOf c₂) x₂ hx₂ ⟨26, by omega⟩).salts r)
    ∧ ∀ (j : ℕ),
        (∀ tid (r : Fin (2 ^ shdU1TreeDepthOf tid)), j = shdU1TreeBase tid + r.val → r.val ∈ shdU1OpenedCols v tid) →
        (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
          x₁ hx₁ c₁ true cr₁ treeB26 bnd startTag t).ptAt H (shdU1ExtV v) shdU1OutcBase j
        = (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
          x₂ hx₂ c₂ true cr₂ treeB26 bnd startTag t).ptAt H (shdU1ExtV v) shdU1OutcBase j := by
  let base := shdU1OutcBase
  let s : Fin 28 := ⟨27, by decide⟩
  let vf := shdU1ExtV v
  set vd := (classifySpecP Rp x₂).getD 0
  let V := shdU1Vo tag Rp wDigest bOutRow vd
  let G := shdU1Go tag Rp wDigest bOutRow
  have hLay0 : V.lay = (shdU1Vo tag Rp wDigest bOutRow 0).lay := by
    change outcLay (rcVerdict (shdP_outcPub Rp wDigest) vd) 14 = outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14
    rw [rc_outcLay_verdict, rc_outcLay_verdict]
  have hBlk0 : V.blk = (shdU1Vo tag Rp wDigest bOutRow 0).blk := rfl
  have hGeom0 : V.geom = (shdU1Vo tag Rp wDigest bOutRow 0).geom := by
    change mGeom V.lay V.blk _ _ = mGeom (shdU1Vo tag Rp wDigest bOutRow 0).lay (shdU1Vo tag Rp wDigest bOutRow 0).blk _ _
    rw [hLay0, hBlk0]
  have h290 := shdP_outc_slotsFixedLen tag Rp wDigest bOutRow vd
  have hV_aR : V.lay.aRows = 76 := by rw [hLay0]; exact (shdP_outcLay_nums Rp wDigest).1
  have hV_hR : V.lay.hRows = 38 := by rw [hLay0]; exact (shdP_outcLay_nums Rp wDigest).2.1
  have hV_mR : V.lay.mRows = 20 := by
    have hns : V.lay.ns = 8 := by rw [hLay0]; rfl
    unfold Lay.mRows; rw [hns]
  unfold outcSegFixedU1Prog at h1 h2
  rw [hVerd] at h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 12 20 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h1
  replace h1 := res_andThen_hyp (trChallengeFp2VecKeyed_ptLen Lq (by omega) key 2 _) (trChallengeFp2VecKeyed_res ..) h1
  replace h1 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 38 (by omega) _ _) (merkleTableProg_res ..) h1
  replace h1 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h1
  obtain ⟨⟨osl1, tsl1⟩, hsl1, h1⟩ := res_andThen_hyp_bind ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 8 _ [] 0 {} _).congr h290) h1
  obtain ⟨⟨mO₁, tm1⟩, hm1, h1⟩ := res_andThen_hyp_bind (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _) h1
  obtain ⟨⟨oa1, ta1⟩, ha1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _) h1
  obtain ⟨⟨oh1, th1⟩, hh1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _) h1
  obtain ⟨⟨ob1, tb1⟩, hb1, h1⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _) h1
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 12 20 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) h2
  replace h2 := res_andThen_hyp (trChallengeFp2VecKeyed_ptLen Lq (by omega) key 2 _) (trChallengeFp2VecKeyed_res ..) h2
  replace h2 := res_andThen_hyp (merkleTableProg_ptLen Lq (by omega) tag 14 38 (by omega) _ _) (merkleTableProg_res ..) h2
  replace h2 := res_andThen_hyp (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) h2
  obtain ⟨⟨osl2, tsl2⟩, hsl2, h2⟩ := res_andThen_hyp_bind ((slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 8 _ [] 0 {} _).congr h290) h2
  obtain ⟨⟨mO₂, tm2⟩, hm2, h2⟩ := res_andThen_hyp_bind (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _) h2
  obtain ⟨⟨oa2, ta2⟩, ha2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _) h2
  obtain ⟨⟨oh2, th2⟩, hh2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _) h2
  obtain ⟨⟨ob2, tb2⟩, hb2, h2⟩ := res_andThen_hyp_bind (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 _ _ _ _) h2
  cases osl1 with | none => cases h1 | some vsl1 =>
  cases osl2 with | none => cases h2 | some vsl2 =>
  rcases vsl1 with ⟨sps₁, recs₁, acc₁⟩
  rcases vsl2 with ⟨sps₂, recs₂, acc₂⟩
  cases oa1 with | none => cases h1 | some aO₁ =>
  cases oa2 with | none => cases h2 | some aO₂ =>
  cases oh1 with | none => cases h1 | some hO₁ =>
  cases oh2 with | none => cases h2 | some hO₂ =>
  cases ob1 with | none => cases h1 | some bO₁ =>
  cases ob2 with | none => cases h2 | some bO₂ =>
  simp only [Option.isSome_some, Bool.and_true] at h1 h2 hm1 hm2 ha1 ha2 hh1 hh2 hb1 hb2
  split at h1; swap; · simp only [PProg.res, Prod.mk.injEq] at h1; cases h1.1
  rename_i hact1'; simp only [PProg.res, Prod.mk.injEq, Option.some.injEq] at h1
  split at h2; swap; · simp only [PProg.res, Prod.mk.injEq] at h2; cases h2.1
  rename_i hact2'; simp only [PProg.res, Prod.mk.injEq, Option.some.injEq] at h2
  have h1_1 := h1.1; have h2_1 := h2.1
  rw [hact1'] at hm1 ha1 hh1 hb1; rw [hact2'] at hm2 ha2 hh2 hb2
  have hsegOk : ∀ (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) (cr : Carry)
      (b g a : Fp2) (actSl : Bool) (tSl0 : Tr) (bSl : ℕ)
      (trM : MerkleLevels 12) (bM : ℕ) (gA : OpenGeom) (trA : MerkleLevels 14) (hdrA : Bool) (bA : ℕ)
      (gH : OpenGeom) (trH : MerkleLevels 14) (hdrH : Bool) (bH : ℕ) (gB : OpenGeom) (hdrB : Bool) (bB : ℕ)
      (aRoot hRoot mRoot : Dig)
      (sps : List SlotProof) (recs : List SlotRec) (acc : Acc) (tsl tm ta th tb : Tr)
      (mO : Exec.Block.MaskOpening) (aO hO bO : Exec.Block.OpeningZk),
      let w := outcWitness_of_adm Rp houtPub x hx
      let TB26 := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨26, by omega⟩
      (slotsProveFixedProg Lq hL20 key V.bp (shdP_outcSlotData tag Rp wDigest bOutRow vd w (shdP_outcTA Rp w (shdU1OutcRndOf c)) TB26 (shdU1OutcRndOf c)) b g a 8 actSl [] 0 {} tSl0).res H vf bSl = (some (sps, recs, acc), tsl) →
      (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij true (shdP_outcM (shdU1OutcRndOf c)) 8 trM (acc.fs ++ acc.hostFs) tsl).res H vf bM = (mO, tm) →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 29 76 16 gA (shdP_outcTA Rp w (shdU1OutcRndOf c)) trA true hdrA acc.claims.a tm).res H vf bA = (some aO, ta) →
      (openingAuditFixedProg Lq hL20 key shdP_stgPrm 14 10 38 5 gH (shdP_outcTH Rp w (shdU1OutcRndOf c) g a) trH true hdrH (acc.claims.h ++ [V.lay.logupSumClaim]) ta).res H vf bH = (some hO, th) →
      (openingAuditFixedProg Lq hL20 key w16r2Prm 15 2 38 2 gB TB26 treeB26 true hdrB (cr.pending ++ acc.claims.inp) th).res H vf bB = (some bO, tb) →
      let seg : StageSeg := ⟨none, ⟨aRoot, hRoot, mRoot, sps, mO, aO, hO⟩, [bO]⟩
      CoreCanon seg.core ∧ CoreShape G.g seg.core ∧ seg.bRoot.isSome = G.hasB ∧ List.Forall₂ CloseOk G.closes seg.closes := by
    intro x hx c cr b g a actSl tSl0 bSl trM bM gA trA hdrA bA gH trH hdrH bH gB hdrB bB aRoot hRoot mRoot
      sps recs acc tsl tm ta th tb mO aO hO bO w TB26 hsl hm ha hh hb
    have hSlCS := slotsProveFixedProg_canon_shape Lq hL20 key V.bp _ _ _
      (fun s' _ _ _ _ => by cases (shdVo tag Rp wDigest bOutRow vd).bp.kind s' <;> exact ofK_canon shdP_U shdP_hbij _)
      (fun _ _ _ df _ _ => ⟨stgPrivVals_canon shdP_U shdP_hbij _ _ _ _ df.tabs, stgPrivVals_length shdP_U shdP_hbij _ _ _ _ df.tabs⟩)
      b g a H vf 8 actSl [] 0 {} tSl0 bSl sps recs acc tsl hsl
    have hmSp := zkBMaskFixedProg_res_spec Lq hL20 key shdP_U shdP_hbij (shdP_outcM (shdU1OutcRndOf c)) 8 trM (acc.fs ++ acc.hostFs) tsl H vf bM
    rw [hm] at hmSp; dsimp only at hmSp
    have haSp := openingAuditFixedProg_res_spec Lq hL20 key shdP_stgPrm 14 29 76 16
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl gA (shdP_outcTA Rp w (shdU1OutcRndOf c))
      (shdP_outcTA_rows_len Rp w _) (fun j => (mkPcsTable_cols_length ..).trans (shdP_outcTA_rows_len Rp w _))
      (mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _) trA true hdrA acc.claims.a tm H vf bA aO (congrArg Prod.fst ha)
    have hhSp := openingAuditFixedProg_res_spec Lq hL20 key shdP_stgPrm 14 10 38 5
      (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl gH (shdP_outcTH Rp w (shdU1OutcRndOf c) g a)
      (shdP_outcTH_rows_len Rp w _ g a) (fun j => (mkPcsTable_cols_length ..).trans (shdP_outcTH_rows_len Rp w _ g a))
      (mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _) trH true hdrH _ ta H vf bH hO (congrArg Prod.fst hh)
    have hTBsp := shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨26, by omega⟩
    have hbSp := openingAuditFixedProg_res_spec_nQ Lq hL20 key w16r2Prm 15 2 38 2 280 70
      (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl (by norm_num) gB TB26 hTBsp.rows_len hTBsp.cols_len hTBsp.cols_canon
      treeB26 true hdrB _ th H vf bB bO (congrArg Prod.fst hb)
    refine ⟨⟨hSlCS.2.1, hmSp.1, haSp.1, hhSp.1⟩, ?_, rfl, ?_⟩
    · change CoreShape (shdU1Vo tag Rp wDigest bOutRow 0).geom _
      rw [← hGeom0]
      refine ⟨hSlCS.1.trans (by
          change 8 = V.lay.geomSlots.length
          rw [hLay0]
          change 8 = (outcLay (shdP_outcPub Rp wDigest) 14).geomSlots.length
          rw [(shdP_outcLay_nums Rp wDigest).2.2.2]; rfl),
        fun i p sh tm hp hsh htm => hSlCS.2.2 i p sh tm hp (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add]),
        hmSp.2.2.1, hmSp.2.2.2.1, hmSp.2.2.2.2.1,
        fun col hcol => ⟨(hmSp.2.2.2.2.2 col hcol).1, (hmSp.2.2.2.2.2 col hcol).2.1.trans hV_mR.symm, (hmSp.2.2.2.2.2 col hcol).2.2⟩,
        fun o ho => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact ⟨haSp.2.2.2.1, haSp.2.2.1, haSp.2.2.2.2.1, fun col hcol => ⟨(haSp.2.2.2.2.2 col hcol).1, (haSp.2.2.2.2.2 col hcol).2.2⟩⟩
          · exact ⟨hhSp.2.2.2.1, hhSp.2.2.1, hhSp.2.2.2.2.1, fun col hcol => ⟨(hhSp.2.2.2.2.2 col hcol).1, (hhSp.2.2.2.2.2 col hcol).2.2⟩⟩,
        haSp.2.1, hhSp.2.1,
        fun col hcol => (haSp.2.2.2.2.2 col hcol).2.1.trans hV_aR.symm,
        fun col hcol => (hhSp.2.2.2.2.2 col hcol).2.1.trans hV_hR.symm⟩
    · exact List.Forall₂.cons ⟨hbSp.1, ⟨hbSp.2.1, hbSp.2.2.1, hbSp.2.2.2.1, hbSp.2.2.2.2.1, hbSp.2.2.2.2.2⟩,
        by unfold shdU1Vo shdU1_outcV outcVAt; dsimp only; decide⟩ List.Forall₂.nil
  have htrSlEq : tsl1 = tsl2 := by
    have e1 : _ = tsl1 := congrArg Prod.snd hsl1
    have e2 : _ = tsl2 := congrArg Prod.snd hsl2
    rw [← e1, ← e2]
    exact (slotsProveFixedProg_shape_indep Lq hL20 key V.bp V.bp _ _ (fun _ => rfl) rfl rfl rfl rfl
      (fun s' hist dr => by cases V.bp.define s' hist dr <;> simp [TabsShapeEq.refl])
      _ _ _ H vf 8 _ [] [] 0 {} {} _ _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1
  have hgt : G.g.slots.length = G.g.terms.length := by
    change (outcLay (shdP_outcPub Rp wDigest) 14).geomSlots.length
      = (outcLay (shdP_outcPub Rp wDigest) 14).geomTerms.length
    rw [(shdP_outcLay_nums Rp wDigest).2.2.2]; rfl
  rw [← h1_1, ← h2_1] at hBytes
  have hSegEq := (rdStageBody_enc_inj G hgt
    (by dsimp only [G]; unfold shdU1Go rcOutcGeom shdU1Vo shdU1_outcV outcVAt OutcV.geom mGeom; dsimp only; decide)
    (by dsimp only [G]; unfold shdU1Go rcOutcGeom shdU1Vo shdU1_outcV outcVAt OutcV.geom mGeom; dsimp only; decide)
    rfl bnd startTag _ _ eOut eOut
    (hsegOk x₁ hx₁ c₁ cr₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sps₁ recs₁ acc₁ tsl1 tm1 ta1 th1 tb1 mO₁ aO₁ hO₁ bO₁ hsl1 hm1 ha1 hh1 hb1)
    (hsegOk x₂ hx₂ c₂ cr₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sps₂ recs₂ acc₂ tsl2 tm2 ta2 th2 tb2 mO₂ aO₂ hO₂ bO₂ hsl2 hm2 ha2 hh2 hb2)
    hBytes).1
  clear hsegOk
  have hspsEq : sps₁ = sps₂ := congrArg (fun x => x.core.slots) hSegEq
  have hmOEq' : mO₁ = mO₂ := congrArg (fun x => x.core.maskOpen) hSegEq
  have haOEq : aO₁ = aO₂ := congrArg (fun x => x.core.aOpen) hSegEq
  have hhOEq : hO₁ = hO₂ := congrArg (fun x => x.core.hOpen) hSegEq
  have hbOEq : bO₁ = bO₂ := by
    have := congrArg StageSeg.closes hSegEq; simpa using this
  subst hspsEq hmOEq' haOEq hhOEq hbOEq htrSlEq
  have htmEq : tm1 = tm2 := by
    have e1 := congrArg Prod.snd hm1; have e2 := congrArg Prod.snd hm2
    rw [zkBMaskFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst htmEq
  have htaEq : ta1 = ta2 := by
    have e1 := congrArg Prod.snd ha1; have e2 := congrArg Prod.snd ha2
    rw [openingAuditFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst htaEq
  have hthEq : th1 = th2 := by
    have e1 := congrArg Prod.snd hh1; have e2 := congrArg Prod.snd hh2
    rw [openingAuditFixedProg_res_tr] at e1 e2
    exact e1.symm.trans e2
  subst hthEq
  have hmOEq := (congrArg Prod.fst hm1).trans (congrArg Prod.fst hm2).symm
  have hB26Cols := openingAuditFixedProg_cols_eq_nQ Lq hL20 key w16r2Prm 15 2 38 2 280 70
    (by norm_num [w16r2Prm, PcsPrm.nn]) rfl rfl _ _ _ treeB26 treeB26 true true _ _ _ _ th1 H vf _ bO₁
    (congrArg Prod.fst hb1) (congrArg Prod.fst hb2)
  have hACols := openingAuditFixedProg_cols_eq Lq hL20 key shdP_stgPrm 14 29 76 16
    (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl _ _ _ _ _ true true _ _ _ _ tm1 H vf _ aO₁
    (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)
  have hHCols := openingAuditFixedProg_cols_eq Lq hL20 key shdP_stgPrm 14 10 38 5
    (by norm_num [shdP_stgPrm, PcsPrm.nn]) rfl _ _ _ _ _ true true _ _ _ _ ta1 H vf _ hO₁
    (congrArg Prod.fst hh1) (congrArg Prod.fst hh2)
  have hMCols := zkBMaskFixedProg_cols_eq Lq hL20 key _ _ 8 _ _ _ _ tsl1 H vf _ hmOEq
  refine ⟨fun r hr => hB26Cols r (by
      unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase at hr
      dsimp only at hr; rw [ite_eq_right (by omega)] at hr
      have hidx : shdU1OutcBase + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + openingAuditFixedLen 29 76 16 shdP_stgPrm.nQ + openingAuditFixedLen 10 38 5 shdP_stgPrm.nQ + 2 + 38 + 2 + 1
          = shdU1OutcBase + outcSegFixedU1Len - 70 := by
        simp only [outcSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, shdP_stgPrm]; omega
      rw [hidx]; exact hr),
    fun j hVis => ?_⟩
  unfold outcSegFixedU1Prog
  rw [hVerd]
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 14 76 (by omega) _ _ _ _ H vf _ j fun r hr =>
      hACols r.val (by
        have ho := hVis (.a s) r (by unfold shdU1TreeBase; dsimp only [s, base] at hr ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte]; omega)
        unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase at ho
        dsimp only [s] at ho; simp only [Nat.reduceEqDiff, or_true, ↓reduceIte] at ho
        have hidx : shdU1OutcBase + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + 29 + 76 + 16 + 1
            = shdU1OutcBase + outcSegFixedU1Len - 113 - 118 - 64 := by
          simp only [outcSegFixedU1Len, zkBMaskFixedLen]; omega
        rw [hidx]; exact ho)) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (Nat.le_trans (by decide) hL20) tag 12 20 (Nat.le_trans (by decide) hL20) _ _)
    (merkleTableProg_ptLen Lq (Nat.le_trans (by decide) hL20) tag 12 20 (Nat.le_trans (by decide) hL20) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (Nat.le_trans (by decide) hL20) tag 12 20 (Nat.le_trans (by decide) hL20) _ _ _ _ H vf _ j fun r hr =>
      hMCols r.val (by
        have ho := hVis (.m s) r (by unfold shdU1TreeBase; dsimp only [s]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [hr]; simp only [Nat.add_assoc]; rw [show 1 + (1 + (2 ^ 14 + (2 ^ 14 - 1 + (3 + r.val)))) = 2 + (32767 + (3 + r.val)) by omega])
        unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1TreeQOf shdU1TreeSqBase at ho
        dsimp only [s] at ho; simp only [Nat.reduceEqDiff, ↓reduceIte] at ho
        have hidx : shdU1OutcBase + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + 2 * 8 + 5
            = shdU1OutcBase + outcSegFixedU1Len - 113 - 118 - 186 - 64 := by
          simp only [outcSegFixedU1Len]; omega
        rw [hidx]; exact ho)) fun _ => ?_
  refine ptAt_andThen_self (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (trAbsorbKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_self (trChallengeFp2VecKeyed_ptLen Lq (Nat.le_trans (by decide) hL20) key 2 _) (trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (Nat.le_trans (by decide) hL20) tag 14 38 (Nat.le_trans (by decide) hL20) _ _)
    (merkleTableProg_ptLen Lq (Nat.le_trans (by decide) hL20) tag 14 38 (Nat.le_trans (by decide) hL20) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (Nat.le_trans (by decide) hL20) tag 14 38 (Nat.le_trans (by decide) hL20) _ _ _ _ H vf _ j fun r hr =>
      hHCols r.val (by
        have ho := hVis (.h s) r (by unfold shdU1TreeBase; dsimp only [s]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [hr]; simp only [Nat.add_assoc]; rw [show 1 + (1 + (2 ^ 14 + (2 ^ 14 - 1 + (3 + (2 ^ 12 + (2 ^ 12 - 1 + (1 + (2 + r.val)))))))) = 2 + (32767 + (3 + (8191 + (3 + r.val)))) by omega])
        unfold shdU1OpenedCols shdU1TreeSqLen shdU1TreeDepthOf shdU1AHDepth shdU1TreeQOf shdU1TreeSqBase at ho
        dsimp only [s] at ho; simp only [Nat.reduceEqDiff, or_true, ↓reduceIte] at ho
        have hidx : shdU1OutcBase + 1 + 1 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + (2 ^ 12 + (2 ^ 12 - 1)) + 1 + 2 + (2 ^ 14 + (2 ^ 14 - 1)) + 3 + 290 + zkBMaskFixedLen 8 + openingAuditFixedLen 29 76 16 shdP_stgPrm.nQ + 10 + 38 + 5 + 1
            = shdU1OutcBase + outcSegFixedU1Len - 113 - 64 := by
          simp only [outcSegFixedU1Len, zkBMaskFixedLen, openingAuditFixedLen, shdP_stgPrm]; omega
        rw [hidx]; exact ho)) fun _ => ?_
  refine ptAt_andThen_self (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (absorbRootKeyed_res ..) fun _ => ?_
  have hact1_ok := u1_slotsProveFixedProg_active_true hsl1
  rw [hact1_ok] at hsl1 hsl2 ⊢
  refine ptAt_andThen_step_res ((slotsProveFixedProg_ptLen Lq hL20 key V.bp _ _ _ _ 8 true [] 0 {} _).congr h290)
    ((slotsProveFixedProg_ptLen Lq hL20 key V.bp _ _ _ _ 8 true [] 0 {} _).congr h290) hsl1 hsl2
    (fun _ => slotsProveFixedProg_ptAt_eq Lq hL20 key V.bp _ _ _ _ _ H vf 8 [] [] 0 {} {} _ _ j sps₁ recs₁ recs₂ acc₁ acc₂ tsl1 tsl1 hsl1 hsl2) fun _ => ?_
  dsimp only; simp only [hact1', hact2']
  refine ptAt_andThen_step_res (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij true _ 8 _ _ tsl1)
    (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij true _ 8 _ _ tsl1) hm1 hm2
    (fun _ => zkBMaskFixedProg_ptAt_eq Lq hL20 key _ _ 8 _ _ _ _ tsl1 H vf _ j hmOEq) fun _ => ?_
  dsimp only
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ true _ _ tm1)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ true _ _ tm1) ha1 ha2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ true true _ _ _ _ tm1 H vf _ j aO₁ (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)) fun _ => ?_
  simp only [Option.isSome_some, Bool.and_self]
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ true _ _ ta1)
    (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ true _ _ ta1) hh1 hh2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ true true _ _ _ _ ta1 H vf _ j hO₁ (congrArg Prod.fst hh1) (congrArg Prod.fst hh2)) fun _ => ?_
  simp only [Option.isSome_some, Bool.and_self]
  refine ptAt_andThen_step_res (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 true _ _ th1)
    (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeB26 true _ _ th1) hb1 hb2
    (fun _ => openingAuditFixedProg_ptAt_eq Lq hL20 key w16r2Prm 15 2 38 2 _ _ _ treeB26 treeB26 true true _ _ _ _ th1 H vf _ j bO₁ (congrArg Prod.fst hb1) (congrArg Prod.fst hb2)) fun _ => ?_
  dsimp only; split <;> rfl

private theorem u1_scProveFixedProg_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) :
    ∀ (n : ℕ) (act : Bool) (wp : WProver n) (t : Tr),
      PProgResIndepH (scProveFixedProg Lq hL20 key n act wp t)
  | 0, _, _, _ => .ret _
  | n + 1, act, wp, t => by
    unfold scProveFixedProg
    refine .andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbFp2Keyed_res ..) fun _ => ?_
    refine .andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (.of_eq fun _ _ _ => trChallengeFp2Keyed_res ..) fun _ => ?_
    refine .andThen (scProveFixedProg_ptLen Lq hL20 key n _ _ _) (u1_scProveFixedProg_resIndepH Lq hL20 key n _ _ _) fun _ => .ret _

private theorem u1_slotProveFixedProg_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (act : Bool) (hist : Hist) (acc : Acc) (t : Tr) :
    PProgResIndepH (slotProveFixedProg Lq hL20 key P D s act hist acc t) := by
  unfold slotProveFixedProg
  refine .andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ t) (.of_eq fun _ _ _ => trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (.of_eq fun _ _ _ => trChallengeFp2Keyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbFp2Keyed_res ..) fun _ => ?_
  refine .andThen (scProveFixedProg_ptLen Lq hL20 key _ _ _ _) (u1_scProveFixedProg_resIndepH Lq hL20 key _ _ _ _) fun _ => ?_
  refine .andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbFp2Keyed_res ..) fun _ => .ret _

private theorem u1_stSlotsProveFixedProg_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (elog : ℕ → ℕ) (D : SlotData P) (b g a : Fp2) :
    ∀ (m : ℕ) (act : Bool) (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr),
      PProgResIndepH (stSlotsProveFixedProg Lq hL20 key P elog D b g a m act recs s acc t)
  | 0, _, _, _, _, _ => fun _ _ _ _ => rfl
  | m + 1, act, recs, s, acc, t => by
    unfold stSlotsProveFixedProg
    refine .andThen (slotProveFixedProg_ptLen Lq hL20 key _ _ s act _ acc t) (u1_slotProveFixedProg_resIndepH Lq hL20 key _ _ s act _ acc t) fun r => ?_
    cases r.1 with
    | none =>
      refine .andThen (stSlotsProveFixedProg_ptLen Lq hL20 key P elog D b g a m false recs (s + 1) acc r.2)
        (u1_stSlotsProveFixedProg_resIndepH Lq hL20 key P elog D b g a m false recs (s + 1) acc r.2) fun _ => .ret _
    | some _ =>
      refine .andThen (stSlotsProveFixedProg_ptLen Lq hL20 key P elog D b g a m true _ (s + 1) _ r.2)
        (u1_stSlotsProveFixedProg_resIndepH Lq hL20 key P elog D b g a m true _ (s + 1) _ r.2) fun r2 => by cases r2.1 <;> exact .ret _

private theorem u1_slotsProveFixedProg_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (b g a : Fp2) :
    ∀ (m : ℕ) (act : Bool) (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr),
      PProgResIndepH (slotsProveFixedProg Lq hL20 key P D b g a m act recs s acc t)
  | 0, _, _, _, _, _ => fun _ _ _ _ => rfl
  | m + 1, act, recs, s, acc, t => by
    unfold slotsProveFixedProg
    refine .andThen (slotProveFixedProg_ptLen Lq hL20 key P D s act _ acc t) (u1_slotProveFixedProg_resIndepH Lq hL20 key P D s act _ acc t) fun r => ?_
    cases r.1 with
    | none =>
      refine .andThen (slotsProveFixedProg_ptLen Lq hL20 key P D b g a m false recs (s + 1) acc r.2)
        (u1_slotsProveFixedProg_resIndepH Lq hL20 key P D b g a m false recs (s + 1) acc r.2) fun _ => .ret _
    | some _ =>
      refine .andThen (slotsProveFixedProg_ptLen Lq hL20 key P D b g a m true _ (s + 1) _ r.2)
        (u1_slotsProveFixedProg_resIndepH Lq hL20 key P D b g a m true _ (s + 1) _ r.2) fun r2 => by cases r2.1 <;> exact .ret _

private theorem u1_zkBMaskFixedProg_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (act : Bool) (M : MTable) (S : ℕ) (tr : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr) :
    PProgResIndepH (zkBMaskFixedProg Lq hL20 key shdP_U shdP_hbij act M S tr fs t) := by
  unfold zkBMaskFixedProg
  refine .andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key t) (.of_eq fun _ _ _ => trChallengeFp2Keyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbFp2Keyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _) (.of_eq fun _ _ _ => trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbFp2Keyed_res ..) fun _ => ?_
  refine .andThen (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _) (.of_eq fun _ _ _ => trSqueezeVecKeyed_res ..) fun _ => .ret _

private theorem u1_openingAuditFixedProg_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (d nc rw ng : ℕ) (g : OpenGeom) (T : Table) (tr : MerkleLevels d)
    (act hdr : Bool) (cl : List Exec.Block.ZClaim) (t : Tr) :
    PProgResIndepH (openingAuditFixedProg Lq hL20 key prm d nc rw ng g T tr act hdr cl t) := by
  unfold openingAuditFixedProg
  refine .andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ t) (.of_eq fun _ _ _ => trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _) (.of_eq fun _ _ _ => trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbVecsFixed_ptLen Lq hL20 key _ _ _) (.of_eq fun _ _ _ => trAbsorbVecsFixed_res ..) fun _ => ?_
  refine .andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbFp2Keyed_res ..) fun _ => ?_
  refine .andThen (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _) (.of_eq fun _ _ _ => trSqueezeVecKeyed_res ..) fun _ => .ret _

private theorem incSegFixedU1Prog_resIndepH {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (x : shieldS0.Tok → ℕ) (c : ShdU1Coins)
    (treeTE : MerkleLevels 11) (bnd startTag : Dig) (t : Tr) :
    PProgResIndepH (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x c treeTE bnd startTag t) := by
  unfold incSegFixedU1Prog
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 14 41 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 12 12 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key 15 _) (.of_eq fun _ _ _ => trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (stSlotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ _ 4 _ [] 0 {} _) (u1_stSlotsProveFixedProg_resIndepH Lq hL20 key _ _ _ _ _ _ 4 _ [] 0 {} _) fun slR => ?_
  refine .andThen (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 4 _ _ _) (u1_zkBMaskFixedProg_resIndepH Lq hL20 key _ _ 4 _ _ _) fun _ => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key shdP_stgPrm 14 3 41 3 _ _ _ _ _ _ _) fun aOR => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key shdP_stgPrm 14 4 76 4 _ _ _ _ _ _ _) fun hOR => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key shdP_epPrm 11 1 6 1 _ _ treeTE _ _ _ _) fun eOR => ?_
  cases slR.1 <;> cases aOR.1 <;> cases hOR.1 <;> cases eOR.1 <;> (try split_ifs) <;> exact .ret _

private theorem blkSegFixedU1Prog_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins)
    (k : Fin 26) (act : Bool) (cr : Carry) (treeBPrev : MerkleLevels 15) (bnd startTag : Dig) (t : Tr) :
    PProgResIndepH (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx c k act cr treeBPrev bnd startTag t) := by
  unfold blkSegFixedU1Prog
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 15 38 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 15 2504 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 12 50 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (.of_eq fun _ _ _ => trChallengeFp2Keyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (.of_eq fun _ _ _ => trChallengeFp2Keyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key _) (.of_eq fun _ _ _ => trChallengeFp2Keyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 15 2606 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _) (u1_slotsProveFixedProg_resIndepH Lq hL20 key _ _ _ _ _ 23 _ [] 0 {} _) fun slR => ?_
  refine .andThen (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 23 _ _ _) (u1_zkBMaskFixedProg_resIndepH Lq hL20 key _ _ 23 _ _ _) fun _ => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key w16r2Prm 15 111 2504 36 _ _ _ _ _ _ _) fun aOR => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key w16r2Prm 15 45 2606 9 _ _ _ _ _ _ _) fun hOR => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key w16r2Prm 15 2 38 2 _ _ treeBPrev _ _ _ _) fun bOR => ?_
  cases slR.1 <;> cases aOR.1 <;> cases hOR.1 <;> cases bOR.1 <;> (try split_ifs) <;> exact .ret _

private theorem blkChainFixedU1Prog_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26) (act : Bool) (cr : Carry) (trB : MerkleLevels 15) (bnd st : Dig) (t : Tr),
      PProgResIndepH (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx c startIdx count hEnd act cr trB bnd st t)
  | _, 0, _, _, _, _, _, _, _ => fun _ _ _ _ => by simp only [blkChainFixedU1Prog, PProg.res]
  | startIdx, count + 1, hEnd, act, cr, trB, bnd, st, t => by
    unfold blkChainFixedU1Prog
    refine .andThen (blkSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx c _ act cr trB bnd st t)
      (blkSegFixedU1Prog_resIndepH Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx c _ act cr trB bnd st t) fun r => ?_
    refine .andThen (posTagKeyed_ptLen Lq (by omega) key r.2.2) (.of_eq fun _ _ _ => posTagKeyed_res ..) fun eTag => ?_
    refine .andThen (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx c (startIdx + 1) count (by omega) _ _ _ bnd eTag r.2.2)
      (blkChainFixedU1Prog_resIndepH Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x hx c (startIdx + 1) count (by omega) _ _ _ bnd eTag r.2.2) fun rest => ?_
    cases r.1 <;> cases rest.1 <;> exact .ret _

private theorem outcSegFixedU1Prog_resIndepH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ) (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins)
    (act : Bool) (cr : Carry) (trB26 : MerkleLevels 15) (bnd st : Dig) (t : Tr) :
    PProgResIndepH (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow x hx c act cr trB26 bnd st t) := by
  unfold outcSegFixedU1Prog
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 14 76 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 12 20 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _) (.of_eq fun _ _ _ => trAbsorbKeyed_res ..) fun _ => ?_
  refine .andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key 2 _) (.of_eq fun _ _ _ => trChallengeFp2VecKeyed_res ..) fun _ => ?_
  refine .andThen (merkleTableProg_ptLen Lq (by omega) tag 14 38 (by omega) _ _) (.of_eq fun _ _ _ => merkleTableProg_res ..) fun _ => ?_
  refine .andThen (absorbRootKeyed_ptLen Lq hL20 key _ _ _ _ _ _) (.of_eq fun _ _ _ => absorbRootKeyed_res ..) fun _ => ?_
  refine .andThen (slotsProveFixedProg_ptLen Lq hL20 key _ _ _ _ _ 8 _ [] 0 {} _) (u1_slotsProveFixedProg_resIndepH Lq hL20 key _ _ _ _ _ 8 _ [] 0 {} _) fun slR => ?_
  refine .andThen (zkBMaskFixedProg_ptLen Lq hL20 key shdP_U shdP_hbij _ _ 8 _ _ _) (u1_zkBMaskFixedProg_resIndepH Lq hL20 key _ _ 8 _ _ _) fun _ => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key shdP_stgPrm 14 29 76 16 _ _ _ _ _ _ _) fun aOR => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key shdP_stgPrm 14 10 38 5 _ _ _ _ _ _ _) fun hOR => ?_
  refine .andThen (openingAuditFixedProg_ptLen Lq hL20 key w16r2Prm 15 2 38 2 _ _ trB26 _ _ _ _) (u1_openingAuditFixedProg_resIndepH Lq hL20 key w16r2Prm 15 2 38 2 _ _ trB26 _ _ _ _) fun bOR => ?_
  cases slR.1 <;> cases aOR.1 <;> cases hOR.1 <;> cases bOR.1 <;> (try split_ifs) <;> exact .ret _

/-- Static W16R2 visibility predicate: every non-leaf point is visible, and a leaf `id` is visible iff
its column index lies in `shdU1OpenedCols v id.1`. -/
def shdU1IsVisibleAt {Lq : ℕ} (sched : Fin shdU1_zkResPts → ShdU1PtSpec Lq)
    (v : Fin shdU1_zkResPts → Dig) (i : Fin shdU1_zkResPts) : Prop :=
  match sched i with
  | .leaf id => id.2.val ∈ shdU1OpenedCols v id.1
  | _ => True

/-- **Whole-run W16R2 functional visibility theorem**: on any non-refused `v`, equal `outOf` implies
equal `ptsOf` at every visible index `i` (`shdU1IsVisibleAt sched v i`)! -/
theorem shdU1_runFixedProg_ptsOf_eq {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (sched : Fin shdU1_zkResPts → ShdU1PtSpec Lq)
    (hLeafSched : ∀ (tid : ShdTreeId) (r : Fin (2 ^ shdU1TreeDepthOf tid))
      (hlt : shdU1TreeBase tid + r.val < shdU1_zkResPts),
      sched ⟨shdU1TreeBase tid + r.val, hlt⟩ = .leaf ⟨tid, r⟩)
    (x₁ x₂ : {x // (classifyModelP Rp).admissible x}) (c₁ c₂ : ShdU1Coins)
    (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig) (i : Fin shdU1_zkResPts)
    (hng : ¬ shdU1RunRefused (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig v)
    (hvis : shdU1IsVisibleAt sched v i)
    (hOutEq : PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₁ c₁) v
      = PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₂ c₂) v) :
    PProg.ptsOf (shdP_zkPad Lq hL20) (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₁ c₁) H v i
      = PProg.ptsOf (shdP_zkPad Lq hL20) (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₂ c₂) H v i := by
  suffices hpt : (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₁ c₁).ptAt H (shdU1ExtV v) 0 i.val
      = (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₂ c₂).ptAt H (shdU1ExtV v) 0 i.val by
    unfold PProg.ptsOf
    rw [show extend v = shdU1ExtV v from rfl, hpt]
  let vf := shdU1ExtV v
  have hVisIdx : ∀ tid (r : Fin (2 ^ shdU1TreeDepthOf tid)), i.val = shdU1TreeBase tid + r.val → r.val ∈ shdU1OpenedCols v tid := by
    intro tid r hr
    have hlt : shdU1TreeBase tid + r.val < shdU1_zkResPts := hr ▸ i.isLt
    have hiEq : i = ⟨shdU1TreeBase tid + r.val, hlt⟩ := Fin.ext hr
    rw [hiEq] at hvis
    unfold shdU1IsVisibleAt at hvis
    rw [hLeafSched tid r hlt] at hvis
    exact hvis
  have ha1 := not_shdU1RunRefused_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₁ c₁ v hng
  have ha2 := not_shdU1RunRefused_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₂ c₂ v hng
  have hIncH : ∀ (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (H' : QB Lq → Dig),
      (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c (levelsOfV vf 11 0) (vf 4101) (posTagOfV vf 4102) ⟨vf 4101, 0, key⟩).res H' vf 4104
      = (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c (levelsOfV vf 11 0) (vf 4101) (posTagOfV vf 4102) ⟨vf 4101, 0, key⟩).res (fun _ => default) vf 4104 :=
    fun x c H' => incSegFixedU1Prog_resIndepH Lq hL20 tag key Rp embDigest bInRow x.1 c _ _ _ _ H' (fun _ => default) vf 4104
  have hBlkNoH : ∀ (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins)
      (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26) (act : Bool) (cr : Carry) (trB : MerkleLevels 15) (bnd st : Dig) (t' : Tr) (base : ℕ),
      (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x.1 x.2 c startIdx count hEnd act cr trB bnd st t').res H vf base
      = (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x.1 x.2 c startIdx count hEnd act cr trB bnd st t').res (fun _ => default) vf base :=
    fun x c startIdx count hEnd act cr trB bnd st t' base =>
      blkChainFixedU1Prog_resIndepH Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x.1 x.2 c startIdx count hEnd act cr trB bnd st t' H (fun _ => default) vf base
  have hOutNoH : ∀ (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins)
      (act : Bool) (cr : Carry) (trB26 : MerkleLevels 15) (bnd st : Dig) (t' : Tr) (base : ℕ),
      (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow x.1 x.2 c act cr trB26 bnd st t').res H vf base
      = (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow x.1 x.2 c act cr trB26 bnd st t').res (fun _ => default) vf base :=
    fun x c act cr trB26 bnd st t' base =>
      outcSegFixedU1Prog_resIndepH Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow x.1 x.2 c act cr trB26 bnd st t' H (fun _ => default) vf base
  rw [shdU1_runFixedProg_outOf_eq, shdU1_runFixedProg_outOf_eq] at hOutEq
  unfold shdU1RunActive at ha1 ha2
  obtain ⟨incEnc1, incEnc2, cr0_1, cr0_2, trB0_1, trB0_2, tInc1, tInc2,
    blkBs1, blkBs2, cr26_1, cr26_2, trB26_1, trB26_2, tBlk1, tBlk2, eBlk1, eBlk2,
    outEnc1, outEnc2, tOut1, tOut2,
    hInc1, hInc2, hBlk1, hBlk2, hOut1, hOut2, hVerd, hIncBytes, hBlkBytes, hOutBytes⟩ :=
    shdU1RunOutOf_active_eq hdr refused v _ _ _ _ _ _ _ _ ha1 ha2 hOutEq
  have hIncSh : (trB0_1 = trB0_2 ∧ tInc1 = tInc2)
      ∧ cr0_1.pending.map Exec.Block.ZClaim.parts = cr0_2.pending.map Exec.Block.ZClaim.parts := by
    have h := incSegFixedU1Prog_shape_indep (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x₁.1 x₂.1 c₁ c₂
      (levelsOfV vf 11 0) (vf 4101) (posTagOfV vf 4102) ⟨vf 4101, 0, key⟩ (fun _ => default) vf 4104
    exact (fun {a b : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr} (hr : SegShapeRelU1 a b)
      (ha : a = (some (incEnc1, cr0_1), trB0_1, tInc1)) (hb : b = (some (incEnc2, cr0_2), trB0_2, tInc2)) => by
      subst ha; subst hb; exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩) h hInc1 hInc2
  obtain ⟨⟨htrB0Eq, htIncEq⟩, hCr0Parts⟩ := hIncSh
  subst htrB0Eq htIncEq
  have hBlkSh : (trB26_1, tBlk1, eBlk1) = (trB26_2, tBlk2, eBlk2)
      ∧ cr26_1.pending.map Exec.Block.ZClaim.parts = cr26_2.pending.map Exec.Block.ZClaim.parts := by
    have h := blkChainFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x₁.1 x₂.1 x₁.2 x₂.2 c₁ c₂ (fun _ => default) vf 0 26 (by omega) true cr0_1 cr0_2 trB0_1 (vf 4101) (posTagOfV vf (4104 + incSegFixedU1Len)) tInc1 (4104 + incSegFixedU1Len + 2) hCr0Parts
    exact (fun {a b : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig} (hr : ChainShapeRelU1 a b)
      (ha : a = (some (blkBs1, cr26_1), trB26_1, tBlk1, eBlk1)) (hb : b = (some (blkBs2, cr26_2), trB26_2, tBlk2, eBlk2)) => by
      subst ha; subst hb; exact hr) h hBlk1 hBlk2
  obtain ⟨hBlkTrEq, hCr26Parts⟩ := hBlkSh
  have htrB26Eq : trB26_1 = trB26_2 := congrArg Prod.fst hBlkTrEq
  have htBlkEq : tBlk1 = tBlk2 := congrArg (fun p => p.2.1) hBlkTrEq
  have heBlkEq : eBlk1 = eBlk2 := congrArg (fun p => p.2.2) hBlkTrEq
  subst htrB26Eq htBlkEq heBlkEq
  have htOutEq : tOut1 = tOut2 := by
    have h := outcSegFixedU1Prog_shape_indep Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x₁.1 x₂.1 x₁.2 x₂.2 c₁ c₂ true cr26_1 cr26_2 hCr26Parts trB26_1 (vf 4101) eBlk1 tBlk1 (fun _ => default) vf
      (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26)
    exact (fun {a b : Option (Dig → List UInt8) × Tr} (hr : OutcShapeRelU1 a b)
      (ha : a = (some outEnc1, tOut1)) (hb : b = (some outEnc2, tOut2)) => by
      subst ha; subst hb; exact hr.1) h hOut1 hOut2
  subst htOutEq; subst hBlkBytes
  have hPosB0 : 4104 + incSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * 0 := by unfold incSegFixedU1Len; norm_num
  have hB26 : 4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 = shdU1OutcBase := by unfold incSegFixedU1Len shdU1OutcBase; omega
  have hInc1H := (hIncH x₁ c₁ H).trans hInc1
  have hInc2H := (hIncH x₂ c₂ H).trans hInc2
  have hBlk1H := (hBlkNoH x₁ c₁ 0 26 (by omega) true cr0_1 trB0_1 (vf 4101) (posTagOfV vf (4104 + incSegFixedU1Len)) tInc1 (4104 + incSegFixedU1Len + 2)).trans hBlk1
  have hBlk2H := (hBlkNoH x₂ c₂ 0 26 (by omega) true cr0_2 trB0_1 (vf 4101) (posTagOfV vf (4104 + incSegFixedU1Len)) tInc1 (4104 + incSegFixedU1Len + 2)).trans hBlk2
  have hOut1H := (hOutNoH x₁ c₁ true cr26_1 trB26_1 (vf 4101) eBlk1 tBlk1 (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26)).trans hOut1
  have hOut2H := (hOutNoH x₂ c₂ true cr26_2 trB26_1 (vf 4101) eBlk1 tBlk1 (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26)).trans hOut2
  have hIncDec := incSegFixedU1_decode_ptAt_eq (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow
    x₁.1 x₂.1 c₁ c₂ (levelsOfV vf 11 0) (vf 4101) (posTagOfV vf 4102) ⟨vf 4101, 0, key⟩ H v
    (posTagOfV vf (4104 + incSegFixedU1Len)) incEnc1 incEnc2 cr0_1 cr0_2 trB0_1 trB0_1 tInc1 tInc1
    hInc1H hInc2H hIncBytes
  have hBlkDec := blkChainFixedU1_decode_ptAt_eq Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
    x₁.1 x₂.1 x₁.2 x₂.2 c₁ c₂ H v 0 26 (by omega) cr0_1 cr0_2 trB0_1 (vf 4101) (posTagOfV vf (4104 + incSegFixedU1Len)) tInc1
    blkBs1 cr26_1 cr26_2 trB26_1 trB26_1 tBlk1 tBlk1 eBlk1 eBlk1
    (by rw [← hPosB0]; exact hBlk1H) (by rw [← hPosB0]; exact hBlk2H)
  have hOutDec := outcSegFixedU1_decode_ptAt_eq Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
    x₁.1 x₂.1 x₁.2 x₂.2 hVerd c₁ c₂ cr26_1 cr26_2 trB26_1 (vf 4101) eBlk1 tBlk1 H v
    (posTagOfV vf (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 + outcSegFixedU1Len))
    outEnc1 outEnc2 tOut1 tOut1 (by rw [← hB26]; exact hOut1H) (by rw [← hB26]; exact hOut2H) hOutBytes
  unfold shdU1_runFixedProg
  refine ptAt_andThen_same (merkleTableProg_ptLen Lq (by omega) tag 11 6 (by omega) _ _) (merkleTableProg_ptLen Lq (by omega) tag 11 6 (by omega) _ _) (merkleTableProg_res ..) (merkleTableProg_res ..)
    (fun _ => merkleTableProg_ptAt_eq Lq (by omega) tag 11 6 (by omega) _ _ _ _ H vf 0 i.val fun r hr =>
      hIncDec.1 r.val (hVisIdx .te r hr)) fun _ => ?_
  dsimp only
  refine ptAt_andThen_same (shdU1_hdrPProgF_ptLen Lq hL20 key (hw hdr) hfit _ _) (shdU1_hdrPProgF_ptLen Lq hL20 key (hw hdr) hfit _ _) (shdU1_hdrPProgF_res ..) (shdU1_hdrPProgF_res ..)
    (fun _ => by rw [hVerd]) fun _ => ?_
  dsimp only
  refine ptAt_andThen_self (posTagKeyed_ptLen Lq (by omega) key _) (posTagKeyed_res ..) fun _ => ?_
  have hBase4104 : 0 + (2 ^ 11 + (2 ^ 11 - 1)) + 7 + 2 = 4104 := by norm_num
  rw [hBase4104]
  refine ptAt_andThen_step_res (incSegFixedU1Prog_ptLen Lq hL20 tag key Rp embDigest bInRow x₁.1 c₁ _ _ _ _)
    (incSegFixedU1Prog_ptLen Lq hL20 tag key Rp embDigest bInRow x₂.1 c₂ _ _ _ _) hInc1H hInc2H
    (fun _ => hIncDec.2 i.val hVisIdx (hBlkDec.1 ⟨0, by decide⟩ le_rfl (by decide))) fun _ => ?_
  dsimp only [Option.isSome_some]
  refine ptAt_andThen_self (posTagKeyed_ptLen Lq (by omega) key tInc1) (posTagKeyed_res ..) fun _ => ?_
  refine ptAt_andThen_step_res (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₁.1 x₁.2 c₁ 0 26 (by omega) true cr0_1 trB0_1 _ _ tInc1)
    (blkChainFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig x₂.1 x₂.2 c₂ 0 26 (by omega) true cr0_2 trB0_1 _ _ tInc1) hBlk1H hBlk2H
    (fun _ => by rw [hPosB0]; exact hBlkDec.2 i.val hVisIdx hOutDec.1) fun _ => ?_
  dsimp only [Option.isSome_some]
  refine ptAt_andThen_step_res (outcSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow x₁.1 x₁.2 c₁ true cr26_1 trB26_1 _ eBlk1 tBlk1)
    (outcSegFixedU1Prog_ptLen Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow x₂.1 x₂.2 c₂ true cr26_2 trB26_1 _ eBlk1 tBlk1) hOut1H hOut2H
    (fun _ => by rw [hB26]; exact hOutDec.2 i.val hVisIdx) fun _ => ?_
  dsimp only
  refine ptAt_andThen_self (posTagKeyed_ptLen Lq (by omega) key tOut1) (posTagKeyed_res ..) fun _ => ?_
  rfl

open Classical in
/-- **Full-run `ShdU1RunVisSpec`** for `shdU1_runFixedProg` (using `Classical.choose` on the
functional visibility theorem `shdU1_runFixedProg_ptsOf_eq`). -/
noncomputable def shdU1_runVisSpec {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (sched : Fin shdU1_zkResPts → ShdU1PtSpec Lq)
    (hLeafSched : ∀ (tid : ShdTreeId) (r : Fin (2 ^ shdU1TreeDepthOf tid))
      (hlt : shdU1TreeBase tid + r.val < shdU1_zkResPts),
      sched ⟨shdU1TreeBase tid + r.val, hlt⟩ = .leaf ⟨tid, r⟩) :
    ShdU1RunVisSpec Lq hL20
      (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig) refused where
  G := shdU1RunRefused (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig
  isVisibleAt := shdU1IsVisibleAt sched
  vp := fun o H v i =>
    if h : ∃ p : {x // (classifyModelP Rp).admissible x} × ShdU1Coins,
        PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig p.1 p.2) v = o then
      let p := Classical.choose h
      PProg.ptsOf (shdP_zkPad Lq hL20) (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig p.1 p.2) H v i
    else shdP_zkPad Lq hL20 i.val (v i)
  hvis_ok := fun x c H v i hng hvis => by
    have hex : ∃ p : {x // (classifyModelP Rp).admissible x} × ShdU1Coins,
        PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig p.1 p.2) v
        = PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c) v := ⟨(x, c), rfl⟩
    rw [dite_eq_left hex]
    exact shdU1_runFixedProg_ptsOf_eq Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig sched hLeafSched x (Classical.choose hex).1 c (Classical.choose hex).2
      H v i hng hvis (Classical.choose_spec hex).symm
  href := fun x c v hg =>
    shdU1_runFixedProg_outOf_refused Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c v hg

theorem shdU1_runVisSpec_G_eq {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (sched : Fin shdU1_zkResPts → ShdU1PtSpec Lq)
    (hLeafSched : ∀ (tid : ShdTreeId) (r : Fin (2 ^ shdU1TreeDepthOf tid))
      (hlt : shdU1TreeBase tid + r.val < shdU1_zkResPts),
      sched ⟨shdU1TreeBase tid + r.val, hlt⟩ = .leaf ⟨tid, r⟩) :
    (shdU1_runVisSpec Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig sched hLeafSched).G
    = shdU1RunRefused (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow blkDig :=
  rfl

open Classical in
/-- **MASTER `ShdU1ZKCountWitness` FOR `shdU1_honestRunP_zk` (`shdU1_zkCountWitness`)**:
discharges ALL 24 fields of `HonestShieldU1ZK.ShdU1ZKCountWitness` for the concrete 28-segment
W16R2 Shieldstral-1.0-3B T128 (`export_u1`) honest prover (`shdU1_honestRunP_zk`), using
`shdU1_runFixedProg` and `shdU1ZKCountWitness_of_schedule`! -/
noncomputable def shdU1_zkCountWitness {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hdig : ∀ r v (k : Fin 26), digest (honestStmt hdr r v) k.val = blkDig k) :
    ShdU1ZKCountWitness Rp Lq hL20 tag key shdU1_runDomain (hw hdr).shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp) check0 paths digest bndCheckV)
      (shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
        (checkField shdU1_blkOpenGeom) embDigest bInRow wDigest bOutRow check0 digest
        shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag shdU1EpBase).base :=
  if hne : Nonempty {x // (classifyModelP Rp).admissible x} then
    let x₀ := Classical.choice hne
    let c₀ : ShdU1Coins := default
    let hSlice := fun x c => shdU1_runFixedSliceSpec hL20 hsep Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c
    let rawSched := shdU1_runFixedSched tag Rp ioIn ioOut embDigest bInRow wDigest bOutRow
    let sched := finishSchedU1 Lq rawSched
      (fun j L R hj hs => let hb := (hSlice x₀ c₀).hnode_bounds j L R (Nat.zero_le _) (by omega) hs; ⟨hb.2.1, hb.2.2⟩)
      (fun j hj htr => (hSlice x₀ c₀).htr_lt j (Nat.zero_le _) (by omega) htr)
    have hLeafSched : ∀ (tid : ShdTreeId) (r : Fin (2 ^ shdU1TreeDepthOf tid))
        (hlt : shdU1TreeBase tid + r.val < shdU1_zkResPts),
        sched ⟨shdU1TreeBase tid + r.val, hlt⟩ = .leaf ⟨tid, r⟩ := fun tid r hlt => by
      have hltPts : shdU1TreeBase tid + r.val < shdU1_zkPts := shdU1TreeBase_add_lt tid r
      unfold sched finishSchedU1
      rw [dite_eq_left hltPts]
      have hraw := shdU1_runFixedSched_leaf_at tag Rp ioIn ioOut embDigest bInRow wDigest bOutRow tid r
      split <;> rename_i hs <;> (dsimp only [rawSched] at hs; rw [hraw] at hs; try cases hs)
      rfl
    let visSpec := shdU1_runVisSpec Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig sched hLeafSched
    have hdom35 : shdU1_runDomain.length ≠ 35 := by rw [shdU1_runDomain_length]; norm_num
    have hdom37 : shdU1_runDomain.length ≠ 37 := by rw [shdU1_runDomain_length]; norm_num
    have hBnd := shdU1_runFixedProg_bounds hL20 hsep Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig
    shdU1ZKCountWitness_of_schedule Rp Lq hL20 tag key shdU1_runDomain (hw hdr).shape hsep hdom35 hdom37
      _ _ (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag shdU1EpBase).base
      (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig)
      (shdU1_runFixedProg_run Lq hL20 tag key Rp hR hV131072 hweights hinPub houtPub hw preA preB
        check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow wDigest bOutRow blkDig hdig)
      hBnd.1 hBnd.2.1 hBnd.2.2.1 hBnd.2.2.2.1
      visSpec
      hBnd.2.2.2.2
      sched
      (shdU1_runScheduleMatch hL20 hsep Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x₀ c₀)
      (fun v hng i hnv => by
        have hni : ¬ shdU1IsVisibleAt sched v i := fun hv => hnv ⟨hng, hv⟩
        unfold shdU1IsVisibleAt at hni
        cases hsi : sched i with
        | leaf id => exact ⟨id, rfl⟩
        | node _ _ _ => rw [hsi] at hni; exact absurd trivial hni
        | tr _ _ _ => rw [hsi] at hni; exact absurd trivial hni)
      (fun x v hng i id hnv hsi c d => by
        have hni : ¬ shdU1IsVisibleAt sched v i := fun hv => hnv ⟨hng, hv⟩
        unfold shdU1IsVisibleAt at hni; rw [hsi] at hni
        exact shdU1_runFixedProg_setLeaf_outOf Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c id d v hni)
  else
    { prog := fun x _ => absurd ⟨x⟩ hne
      hprog := fun _ x _ => absurd ⟨x⟩ hne
      hk := fun x _ => absurd ⟨x⟩ hne
      habs := fun x _ => absurd ⟨x⟩ hne
      hq := fun x _ => absurd ⟨x⟩ hne
      hdep := fun x _ => absurd ⟨x⟩ hne
      h512 := shdU1Coins_h512
      visSpec :=
        { G := fun _ => True
          isVisibleAt := fun _ _ => False
          vp := fun _ _ v i => shdP_zkPad Lq hL20 i.val (v i)
          hvis_ok := fun x _ _ _ _ _ _ => absurd ⟨x⟩ hne
          href := fun x _ _ _ => absurd ⟨x⟩ hne }
      hkCount := fun x _ => absurd ⟨x⟩ hne
      kOf := fun x _ _ => absurd ⟨x⟩ hne
      hkind := fun x _ _ _ => absurd ⟨x⟩ hne
      hcntT := fun x _ => absurd ⟨x⟩ hne
      hcntL := fun x _ => absurd ⟨x⟩ hne
      hcntN := fun x _ => absurd ⟨x⟩ hne
      hcntD := fun x _ => absurd ⟨x⟩ hne
      hfreshT := fun x _ _ _ _ => absurd ⟨x⟩ hne
      hfreshL := fun x _ _ _ _ => absurd ⟨x⟩ hne
      hfreshN := fun x _ _ _ _ => absurd ⟨x⟩ hne
      hpairs := fun x _ _ _ _ => absurd ⟨x⟩ hne
      hdeps := fun x _ _ => absurd ⟨x⟩ hne
      hleaf_hid := fun x _ _ _ _ _ _ => absurd ⟨x⟩ hne
      hhid_card := fun _ hng => absurd trivial hng
      hcond_hid := fun x _ _ _ _ _ _ _ => absurd ⟨x⟩ hne }

/-- Bridge helper for Wave 5 (`HonestShieldU1ZKProgInst.lean`): when an admissible witness exists,
`(shdU1_zkCountWitness ...).prog` equals `shdU1_runFixedProg ...`. -/
theorem shdU1_zkCountWitness_prog_eq {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hdig : ∀ r v (k : Fin 26), digest (honestStmt hdr r v) k.val = blkDig k)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) :
    (shdU1_zkCountWitness Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
      hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
      wDigest bOutRow blkDig hdig).prog
    = shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig := by
  unfold shdU1_zkCountWitness
  rw [dite_eq_left hne]; rfl

/-- Bridge helper for Wave 5 (`HonestShieldU1ZKProgInst.lean`): when an admissible witness exists,
`(shdU1_zkCountWitness ...).visSpec.G` equals `shdU1RunRefused ...`. -/
theorem shdU1_zkCountWitness_visSpec_G {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hdig : ∀ r v (k : Fin 26), digest (honestStmt hdr r v) k.val = blkDig k)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) :
    (shdU1_zkCountWitness Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
      hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
      wDigest bOutRow blkDig hdig).visSpec.G
    = shdU1RunRefused (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig := by
  unfold shdU1_zkCountWitness
  rw [dite_eq_left hne]; rfl

/-- Bridge helper for Wave 5 (`HonestShieldU1ZKProgInst.lean`): when no admissible witness exists,
`(shdU1_zkCountWitness ...).visSpec.G v` is `True`. -/
theorem shdU1_zkCountWitness_visSpec_G_empty {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hdig : ∀ r v (k : Fin 26), digest (honestStmt hdr r v) k.val = blkDig k)
    (hne : ¬ Nonempty {x // (classifyModelP Rp).admissible x}) (v : Fin shdU1_zkResPts → Dig) :
    (shdU1_zkCountWitness Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
      hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
      wDigest bOutRow blkDig hdig).visSpec.G v = True := by
  unfold shdU1_zkCountWitness
  rw [dite_eq_right hne]

end VisibilityAndCountWitnessU1

end ZK60.HonestShieldU1
