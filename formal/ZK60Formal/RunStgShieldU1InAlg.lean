/-
D63 Item 6 (W16R2 Shieldstral `export_u1`), Wave 1B (IN-C half): **the stage IN-C W16R2 boundary-coupled algebraic
soundness adapter**.

In W16R2 Shieldstral (`export_u1`), `E_in` stays at `ogEp = (11, 8, 256, 768, 64)` and stage IN-C (`A_in`, `H_in`,
`M_in`, `shdP_incV`) stays at `ogStage = (14, 12, 256, 6016, 64)`, while boundary `B_in` moves from R13's
`(h=16, lc=14, Q=256, e=24448)` to W16R2's `(h=15, lc=14, Q=280, e=8052)` (`2 * 8052 < 2^15 - (2^14 + 280 - 1)`).
All pure IN-C algebra (`IncSem`, `IncRun`, `IncQzc`, `IncTzc`, `IncEval`, `IncTab`, `IncVals`, `IncZS`, `InX`, `InAH`,
`DzRun`, `EmbFold`, `stg_hLuStg`, `shd_ΛO`) is reused verbatim; this file supplies only the W16R2 boundary-coupled
twins:

* `shdIncDataW16`, `shd_ΛIW16`, `shd_hLuStg_w16`, `shdIncDataW16_X`;
* `shdIncDataKW16`, `shdIncDataW16_proj_*`, `inGood_proj_w16`, `shdIncDataKW16_vid_injective`,
  `not_stgLkInKW16_nil_of_not_inGood`, `shdIncDataKW16_tok`, `shdIncDataKW16_X`, `shdIncDataKW16_m`,
  `shdIncDataKW16_qTup`, `shdIncDataKW16_tTup`, `inLogUp_KW16_iff`, `stgLkInKW16_iff`, `shdLuInAt_of_KW16`;
* `shdIncLayW16`, `shdIncLayW16_*`, `shdIncLayW16_bosTmpl`, `shd_inSat_of_goodK_w16`;
* `shdQzcR_vals_w16`, `shdTzcR_vals_w16`;
* `shd_hLI_of_slots_w16`, `vwLoc_shdIncDataKW16`, `shdIncDataKW16_head`, `shd_inc_qt_w16`, `shd_hLI_of_sum_w16`,
  `shd_inc_qt_run_w16`, `shd_hLI_run_w16`, `shd_hLI_of_rd_w16`, `shd_hLI_runR_w16`;
* `shd_bosTmpl_of_rd_w16`, `vwLoc_shdIncDataW16`, `shdIncDataW16_head`, `shdIncDataKW16_tok_head`,
  `shd_inSat_join_w16`, `shd_inGood_of_lu_w16`, `shd_bt_rd_w16`, `shd_tok_rd_w16`, `shd_inSat_rd_w16`,
  `shd_hdinX_gen_w16`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunStgShieldU1OutAlg
import ZK60Formal.RunStgShieldInXRun

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.ProtocolClassify

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)

private theorem bin_radius_w16 : 2 * 8052 < 2 ^ 15 - (2 ^ 14 + 280 - 1) := by norm_num

/-! ## 1. Concrete W16R2 IN-C data, `shd_ΛIW16`, and `shd_hLuStg_w16` -/

section StageInLuW16

/-- Concrete W16R2 IN-C `InData` reader from `A_in` (`rA = 41`, `ogStage` at `iA`) and `B_in` (`rB = 38`, W16R2 at `iB`). -/
noncomputable def shdIncDataW16 {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ) (v : StgVw Lq) :
    InData GF shieldS0.Tok (Fin P.V) 12 :=
  inDataOf P 12 (tagEmb : GF)
    (fun t => stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
      ((incLay I 14).aOff incA_TOK) 12 v (msbBits 12 t.val))
    (fun t c => stgPlB U tag h64 14 15 280 8052 38 iB 0 19 v
      (Fin.append (msbBits 7 t.val) c))
    Epad
    (fun j => stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
      ((incLay I 14).aOff incA_MULT) 17 v (msbBits 17 j.val))

/-- Concrete W16R2 `ΛI` at `B_in` view position `iB` (`pf.off 0 + 2`) and `A_in` view position `iA` (`pf.off 0 + 5`). -/
noncomputable def shd_ΛIW16 {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ) :
    StgVw Lq → List (List UInt8 × K) → Prop :=
  stgLkIn (K := K) (shdIncDataW16 U tag h64 P I Epad iB iA)

/-- **CONCRETE W16R2 SHIELDSTRAL `hLuStg`** at `shd_ΛIW16` (`shdP_eI = 2^19`) and `shd_ΛO` (`shdP_eO = 2^16`). -/
theorem shd_hLuStg_w16 {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (absOf : QB Lq → Option (List UInt8))
    (P : InPublic shieldS0) (hV : P.V ≤ 2 ^ 17) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (O : OutcPub)
    (iB hdrIn hdrOut : ℕ) :
    (stgLkSqV 15 hdrIn shdP_eI absOf (shd_ΛIW16 (K := K) U tag h64 P I Epad iB hdrIn)).Rbr
      ∧ shdP_eI ≤ 2 ^ 26 ∧ 15 * shdP_eI ≤ 3 * 2 ^ 26
      ∧ (stgLkSqV 2 hdrOut shdP_eO absOf (shd_ΛO U tag h64 O hdrOut)).Rbr
      ∧ shdP_eO ≤ 2 ^ 26 :=
  stg_hLuStg hdrIn hdrOut absOf _ hV _ _ _

/-- **`shd_ΛIW16`'s `B_in` reader is the pinned W16R2 `B_in` matrix** (`bxUxVW16` at rows `38`), read as the plane
`(offset 0, log 19)` at the bits `Fin.append (msbBits 7 t) c`. -/
theorem shdIncDataW16_X {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : StageV.IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ) (v : StgVw Lq) (t : shieldS0.Tok) (c : Fin 12 → Bool) :
    (shdIncDataW16 U tag h64 P I Epad iB iA v).X t c
      = Exec.Block.Join.W16.piB K
          (Exec.Block.Join.planeZ U 14 38 280 (bxUxVW16 tag Lq h64 38 iB v)
            ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ (Fin.append (msbBits 7 t.val) c)) :=
  rfl

end StageInLuW16

/-! ## 2. The `K`-valued W16R2 IN-C data, projection, and base-field bridge -/

section DataKW16

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **Stage IN-C's W16R2 data over `K`**: the token words, the W16R2 `B_in` rows and the multiplicities unprojected; the
public fields are the images of `shdIncDataW16`'s. -/
noncomputable def shdIncDataKW16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ) (v : StgVw Lq) :
    InData K shieldS0.Tok (Fin P.V) 12 where
  tag := algebraMap GF K (shdIncDataW16 U tag h64 P I Epad iB iA v).tag
  tok t := stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_TOK) 12 v (msbBits 12 t.val)
  X t c := stgPlK U tag h64 14 15 280 8052 38 iB 0 19 v (Fin.append (msbBits 7 t.val) c)
  cq t := algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).cq t)
  vid j := algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).vid j)
  E j c := algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).E j c)
  ctl j := algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).ctl j)
  m j := stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_MULT) 17 v (msbBits 17 j.val)

variable (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
  (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ) (v : StgVw Lq)

theorem shdIncDataW16_proj_tok (t : shieldS0.Tok) :
    (shdIncDataW16 U tag h64 P I Epad iB iA v).tok t
      = Exec.Block.Join.W16.piB K ((shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t) :=
  rfl

theorem shdIncDataW16_proj_X (t : shieldS0.Tok) (c : Fin 12 → Bool) :
    (shdIncDataW16 U tag h64 P I Epad iB iA v).X t c
      = Exec.Block.Join.W16.piB K ((shdIncDataKW16 U tag h64 P I Epad iB iA v).X t c) :=
  rfl

theorem shdIncDataW16_proj_m (j : Fin P.V) :
    (shdIncDataW16 U tag h64 P I Epad iB iA v).m j
      = Exec.Block.Join.W16.piB K ((shdIncDataKW16 U tag h64 P I Epad iB iA v).m j) :=
  rfl

/-- **A `K`-valued good lookup is a good lookup of the W16R2 projection.** -/
theorem inGood_proj_w16 (h : InGood (shdIncDataKW16 U tag h64 P I Epad iB iA v)) :
    InGood (shdIncDataW16 U tag h64 P I Epad iB iA v) := by
  intro t
  obtain ⟨j, hid, hX, hc⟩ := h t
  refine ⟨j, ?_, ?_, ?_⟩
  · rw [shdIncDataW16_proj_tok]
    have e : (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t
        = algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).vid j) := hid.symm
    rw [e, Exec.Block.Join.W16.piB_alg]
  · funext c
    rw [shdIncDataW16_proj_X]
    have e : (shdIncDataKW16 U tag h64 P I Epad iB iA v).X t c
        = algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).E j c) := congrFun hX c
    rw [e, Exec.Block.Join.W16.piB_alg]
  · exact (algebraMap GF K).injective hc

/-- The ids of the `K`-valued W16R2 data are distinct (`V ≤ 2^17 < p`). -/
theorem shdIncDataKW16_vid_injective (hP : P.Valid) :
    Function.Injective (shdIncDataKW16 U tag h64 P I Epad iB iA v).vid := by
  intro a b hab
  exact inDataOf_vid_injective P hP 12 _ _ _ _ _ ((algebraMap GF K).injective hab)

/-- **`hdinX`'s direction at the `K`-valued W16R2 predicate**: a projection that is not a good lookup dooms the entrant. -/
theorem not_stgLkInKW16_nil_of_not_inGood [Fintype K] [DecidableEq K] (hP : P.Valid)
    (hbad : ¬ InGood (shdIncDataW16 U tag h64 P I Epad iB iA v)) :
    ¬ stgLkInG (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA) v [] :=
  not_stgLkInG_nil_of_not_inGood (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA) v hP.V2
    (shdIncDataKW16_vid_injective U tag h64 P I Epad iB iA v hP)
    (fun hg => hbad (inGood_proj_w16 U tag h64 P I Epad iB iA v hg))

theorem shdIncDataKW16_tok (t : shieldS0.Tok) :
    (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t
      = algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).tok t) :=
  stgPlK_eq_alg U tag h64 _ _ _ _ _ _ _ _ ogStage_lc_le ogStage_h_le ogStage_radius v _

theorem shdIncDataKW16_X (t : shieldS0.Tok) (c : Fin 12 → Bool) :
    (shdIncDataKW16 U tag h64 P I Epad iB iA v).X t c
      = algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).X t c) :=
  stgPlK_eq_alg U tag h64 14 15 280 8052 38 iB 0 19 (by norm_num) (by norm_num) bin_radius_w16 v _

theorem shdIncDataKW16_m (j : Fin P.V) :
    (shdIncDataKW16 U tag h64 P I Epad iB iA v).m j
      = algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).m j) :=
  stgPlK_eq_alg U tag h64 _ _ _ _ _ _ _ _ ogStage_lc_le ogStage_h_le ogStage_radius v _

theorem shdIncDataKW16_qTup (r : Fin 12 → K) (t : shieldS0.Tok) :
    qTup (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) r t
      = qTup (algebraMap GF K) (shdIncDataW16 U tag h64 P I Epad iB iA v) r t := by
  have hX : (fun b => (RingHom.id K) ((shdIncDataKW16 U tag h64 P I Epad iB iA v).X t b))
      = (fun b => algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).X t b)) := by
    funext b
    rw [RingHom.id_apply, shdIncDataKW16_X]
  unfold qTup
  rw [hX, RingHom.id_apply, shdIncDataKW16_tok]
  rfl

theorem shdIncDataKW16_tTup (r : Fin 12 → K) (j : Fin P.V) :
    tTup (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) r j
      = tTup (algebraMap GF K) (shdIncDataW16 U tag h64 P I Epad iB iA v) r j :=
  rfl

/-- **The `K`-valued W16R2 LogUp relation is the projected one.** -/
theorem inLogUp_KW16_iff [DecidableEq K] (ω : InChal K 12) (H : Helpers shieldS0.Tok Empty (Fin P.V) K) :
    InLogUp (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) ω H
      ↔ InLogUp (algebraMap GF K) (shdIncDataW16 U tag h64 P I Epad iB iA v) ω H := by
  have hA : (fun l => fold ω.1.1.1 ω.1.1.2 (inA (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) ω.2 l))
      = (fun l => fold ω.1.1.1 ω.1.1.2 (inA (algebraMap GF K) (shdIncDataW16 U tag h64 P I Epad iB iA v) ω.2 l)) := by
    funext l
    rcases l with t | e | e
    · show fold _ _ (qTup _ _ _ t) = fold _ _ (qTup _ _ _ t)
      rw [shdIncDataKW16_qTup]
    · exact e.elim
    · exact e.elim
  have hm : (fun j => (RingHom.id K) ((shdIncDataKW16 U tag h64 P I Epad iB iA v).m j))
      = (fun j => algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).m j)) := by
    funext j
    rw [RingHom.id_apply, shdIncDataKW16_m]
  unfold InLogUp
  rw [hA, hm]
  rfl

/-- **The `K`-valued W16R2 predicate is `stgLkIn` at `shdIncDataW16`.** -/
theorem stgLkInKW16_iff (τ : List (List UInt8 × K)) :
    stgLkInG (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA) v τ
      ↔ stgLkIn (K := K) (shdIncDataW16 U tag h64 P I Epad iB iA) v τ := by
  have hpoly : incClearedPolyG (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v)
      = incClearedPoly (K := K) (shdIncDataW16 U tag h64 P I Epad iB iA v) := by
    funext y
    rw [incClearedPoly_eq_G]
    unfold incClearedPolyG
    have hq : (fun t => fold (y 0) (y 1)
          (qTup (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) (fun c => y ⟨3 + c.val, by omega⟩) t))
        = (fun t => fold (y 0) (y 1)
          (qTup (algebraMap GF K) (shdIncDataW16 U tag h64 P I Epad iB iA v) (fun c => y ⟨3 + c.val, by omega⟩) t)) := by
      funext t
      rw [shdIncDataKW16_qTup]
    have hm : (fun j => (RingHom.id K) ((shdIncDataKW16 U tag h64 P I Epad iB iA v).m j))
        = (fun j => algebraMap GF K ((shdIncDataW16 U tag h64 P I Epad iB iA v).m j)) := by
      funext j
      rw [RingHom.id_apply, shdIncDataKW16_m]
    rw [hq, hm]
    rfl
  unfold stgLkInG stgLkIn
  rw [hpoly]

end DataKW16

section NeedKW16

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}

/-- **`ShdLuInAtK` at the `K`-valued W16R2 data gives `ShdLuInAt` at `shdIncDataW16`.** -/
theorem shdLuInAt_of_KW16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ShdLuInAtK U key domain Pof hdrLen bgaOf absOf (shdIncDataKW16 U tag h64 P I Epad iB iA) G Lg τ) :
    ShdLuInAt U key domain Pof hdrLen bgaOf absOf (shdIncDataW16 U tag h64 P I Epad iB iA) G Lg τ := by
  intro hdr core ch rs hrd
  obtain ⟨hl, H, hH⟩ := h hdr core ch rs hrd
  exact ⟨hl, H, (inLogUp_KW16_iff U tag h64 P I Epad iB iA _ _ H).mp hH⟩

end NeedKW16

/-! ## 3. Stage IN-C W16R2 cube layout -/

section IncLayW16

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
  (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
  (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ) (v : StgVw Lq)

/-- **Stage IN-C's W16R2 cube layout for the `K`-valued data.** -/
noncomputable def shdIncLayW16 (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1)) :
    IncLayout (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) 12 17 where
  pos := fun t => msbBits 12 t.val
  vpos := fun j => msbBits 17 j.val
  pos_inj := shdPos_inj
  vpos_inj := shdVpos_inj hV
  tok := fun b => stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_TOK) 12 v b
  bq := fun ω b => mleAt (fun c => (shdIncDataKW16 U tag h64 P I Epad iB iA v).X (shdTokOf b) c) ω.2
  supp := fun b => if msbIndex 12 b < I.tokens then 1 else 0
  u0 := fun b => if msbIndex 12 b < 1 then 1 else 0
  pt := fun b => if I.isTemplate (msbIndex 12 b) then 1 else 0
  kap := fun b => ((I.kappa (msbIndex 12 b) : ℕ) : K)
  cq := fun ω b => if I.ctlQ (msbIndex 12 b) then ω.1.1.1 ^ 2 else 0
  g := fun ω => ω.1.1.2 * algebraMap GF K ((tagEmb : ℕ) : GF)
  bos := ((I.bos : ℕ) : K)
  m := fun b => stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_MULT) 17 v b
  suppv := fun b => if msbIndex 17 b < I.v then 1 else 0
  tau := fun ω b => if h : msbIndex 17 b < P.V then
      fold ω.1.1.1 ω.1.1.2 (tTup (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) ω.2 ⟨msbIndex 17 b, h⟩)
    else 0
  supp1 := by
    intro t
    have ht : t.val < 128 := t.isLt
    show (if msbIndex 12 (msbBits 12 t.val) < I.tokens then (1 : K) else 0) = 1
    rw [msbIndex_msbBits 12 t.val (by omega), htok]
    exact ite_eq_left ht
  supp0 := by
    intro b hb
    show (if msbIndex 12 b < I.tokens then (1 : K) else 0) = 0
    refine ite_eq_right (fun h => hb ⟨⟨msbIndex 12 b, ?_⟩, msbBits_msbIndex 12 b⟩)
    show msbIndex 12 b < 128
    rw [← htok]
    exact h
  tok_pos := fun _ => rfl
  bq_pos := by
    intro ω t
    show mleAt (fun c => (shdIncDataKW16 U tag h64 P I Epad iB iA v).X (shdTokOf (msbBits 12 t.val)) c) ω.2 = _
    rw [shdTokOf_pos]
    rfl
  cq_pos := by
    intro ω t
    have ht : t.val < 128 := t.isLt
    show (if I.ctlQ (msbIndex 12 (msbBits 12 t.val)) then ω.1.1.1 ^ 2 else 0)
      = ω.1.1.1 ^ 2 * algebraMap GF K ((ctlPos P t : ℕ) : GF)
    rw [msbIndex_msbBits 12 t.val (by omega), hcq t]
    rcases ctlPos_cases P t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, map_one, mul_one]
      exact ite_eq_left (decide_eq_true h1)
    · rw [h2, map_zero, mul_zero]
      exact ite_eq_right (fun h => h1 (of_decide_eq_true h))
  g_eq := fun _ => rfl
  suppv1 := by
    intro j
    have hj : j.val < P.V := j.isLt
    show (if msbIndex 17 (msbBits 17 j.val) < I.v then (1 : K) else 0) = 1
    rw [msbIndex_msbBits 17 j.val (by omega), hv]
    exact ite_eq_left hj
  suppv0 := by
    intro c hc
    show (if msbIndex 17 c < I.v then (1 : K) else 0) = 0
    refine ite_eq_right (fun h => hc ⟨⟨msbIndex 17 c, ?_⟩, msbBits_msbIndex 17 c⟩)
    rw [← hv]
    exact h
  m_pos := fun _ => rfl
  tau_pos := by
    intro ω j
    have hj : j.val < P.V := j.isLt
    exact lay_dite_idx (fun j' => fold ω.1.1.1 ω.1.1.2
      (tTup (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA v) ω.2 j')) 0 j _
      (msbIndex_msbBits 17 j.val (by omega))

variable (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
  (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))

theorem shdIncLayW16_pos (t : shieldS0.Tok) :
    (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).pos t = msbBits 12 t.val := rfl

theorem shdIncLayW16_u0 (b : Fin 12 → Bool) :
    (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).u0 b = if msbIndex 12 b < 1 then 1 else 0 := rfl

theorem shdIncLayW16_pt (b : Fin 12 → Bool) :
    (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).pt b = if I.isTemplate (msbIndex 12 b) then 1 else 0 := rfl

theorem shdIncLayW16_kap (b : Fin 12 → Bool) :
    (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).kap b = ((I.kappa (msbIndex 12 b) : ℕ) : K) := rfl

theorem shdIncLayW16_bos :
    (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).bos = ((I.bos : ℕ) : K) := rfl

/-- **The W16R2 layout's BOS and template facts are the public data's.** -/
theorem shdIncLayW16_bosTmpl (hbos : I.bos = P.bos) (hT : ∀ t : shieldS0.Tok, I.isTemplate t.val = P.isT t)
    (hk : ∀ t : shieldS0.Tok, I.kappa t.val = P.kap t)
    (h : IncBosTmpl (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq)) :
    (∀ t : shieldS0.Tok, (t : ℕ) = 0 → (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t = ((P.bos : ℕ) : K))
      ∧ (∀ t : shieldS0.Tok, P.isT t = true →
        (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t = ((P.kap t : ℕ) : K)) := by
  obtain ⟨hb, htm⟩ := h
  refine ⟨fun t h0 => ?_, fun t hi => ?_⟩
  · have ht : t.val < 128 := t.isLt
    have hu : (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).u0
        ((shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).pos t) = 1 := by
      rw [shdIncLayW16_pos, shdIncLayW16_u0, msbIndex_msbBits 12 t.val (by omega)]
      exact ite_eq_left (by omega)
    have e := hb t hu
    rw [shdIncLayW16_bos, RingHom.id_apply, hbos] at e
    exact e
  · have ht : t.val < 128 := t.isLt
    have hp : (shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).pt
        ((shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq).pos t) = 1 := by
      rw [shdIncLayW16_pos, shdIncLayW16_pt, msbIndex_msbBits 12 t.val (by omega), hT t]
      exact ite_eq_left hi
    have e := htm t hp
    rw [shdIncLayW16_pos, shdIncLayW16_kap, msbIndex_msbBits 12 t.val (by omega), hk t, RingHom.id_apply] at e
    exact e

/-- **A `K`-valued good lookup with the BOS and template facts gives `InSat` of the projected W16R2 data.** -/
theorem shd_inSat_of_goodK_w16 (hP : P.Valid)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (hg : InGood (shdIncDataKW16 U tag h64 P I Epad iB iA v))
    (hb : ∀ t : shieldS0.Tok, (t : ℕ) = 0 → (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t = ((P.bos : ℕ) : K))
    (ht : ∀ t : shieldS0.Tok, P.isT t = true →
      (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t = ((P.kap t : ℕ) : K)) :
    InSat P (fun t => (shdIncDataW16 U tag h64 P I Epad iB iA v).tok t)
      (fun p => (shdIncDataW16 U tag h64 P I Epad iB iA v).X p.1 (msbBits 12 p.2.val)) := by
  have _ := hP
  refine in_inSat P 12 (tagEmb : GF) (fun t => (shdIncDataW16 U tag h64 P I Epad iB iA v).tok t)
    (fun t c => (shdIncDataW16 U tag h64 P I Epad iB iA v).X t c) Epad
    (fun j => (shdIncDataW16 U tag h64 P I Epad iB iA v).m j) (fun i => msbBits 12 i.val) hE
    (inGood_proj_w16 U tag h64 P I Epad iB iA v hg) (fun t h0 => ?_) (fun t hi => ?_)
  · show Exec.Block.Join.W16.piB K ((shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t) = _
    rw [hb t h0, lay_natCast_alg, Exec.Block.Join.W16.piB_alg]
  · show Exec.Block.Join.W16.piB K ((shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t) = _
    rw [ht t hi, lay_natCast_alg, Exec.Block.Join.W16.piB_alg]

end IncLayW16

/-! ## 4. SIC_QZC and SIC_TZC table identification at W16R2 boundary geometry -/

section IncValsW16

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **SIC_QZC'S TABLES AT `(b, 0)` ARE THE W16R2 LAYOUT'S FIELDS.** -/
theorem shdQzcR_vals_w16 (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA rA rH iH rX : ℕ) (hrA : rA = 41) (hrX : rX = 38)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hcsO : ∀ z, csIO w .out z = claimSem U rX 14 280 (bxUxVW16 tag Lq h64 rX iB w) z)
    (ch : List Fp2) (hl : ch.length = 15) (hch : ∀ a ∈ ch, a.Canon)
    (hti : Vi.pub.tiLog = 12) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19) (hGb : Vi.geo.bLogN = 14)
    (hlc : ∀ cx, 0 < (Vi.bp cx).logCols) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hv : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    {N : ℕ} (hN : N = 13) (b : Fin 12 → Bool) :
    let cs := stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w
    let L := shdIncLayW16 U tag h64 P Vi.pub Epad iB iA w hv hV htok hcq
    let ω := incChalOf U ch
    shdQzcR U hbij Vi ch cs N b 0 = L.supp b ∧ shdQzcR U hbij Vi ch cs N b 1 = L.u0 b
      ∧ shdQzcR U hbij Vi ch cs N b 2 = L.pt b ∧ shdQzcR U hbij Vi ch cs N b 3 = L.kap b
      ∧ shdQzcR U hbij Vi ch cs N b 4 = L.cq ω b ∧ shdQzcR U hbij Vi ch cs N b 5 = L.tok b
      ∧ shdQzcR U hbij Vi ch cs N b 6
          = (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w).1 b
      ∧ shdQzcR U hbij Vi ch cs N b 7 = L.bq ω b := by
  intro cs L ω
  subst hrA hrX
  set I := Vi.pub with hI
  set G := Vi.geo with hG
  set cx := incCtx I ch with hcx
  set P' := StageV.atLog (Vi.bp cx) (incElog I G.bLogN 1) with hP'
  set x : Fin N → K := fun i => (bit (cptS 12 b i) : K) with hx
  have hidx : msbIndex 12 b < 2 ^ I.tiLog := by rw [hti]; exact msbIndex_lt 12 b
  have hsn : 2 ^ I.tiLog = 2 ^ 12 := by rw [hti]
  have hNlt : 12 < N := by omega
  have g0 : shdQzcR U hbij Vi ch cs N b 0 = stgTabK U hbij P' cs 12 1 x (.pub (supp I.tokens (2 ^ I.tiLog))) := rfl
  have g1 : shdQzcR U hbij Vi ch cs N b 1 = stgTabK U hbij P' cs 12 1 x (.pub (supp 1 (2 ^ I.tiLog))) := rfl
  have g2 : shdQzcR U hbij Vi ch cs N b 2 = stgTabK U hbij P' cs 12 1 x
      (.pub ((List.range (2 ^ I.tiLog)).map (fun t => if I.isTemplate t then Fp2.one else Fp2.zero))) := rfl
  have g3 : shdQzcR U hbij Vi ch cs N b 3 = stgTabK U hbij P' cs 12 1 x
      (.pub ((List.range (2 ^ I.tiLog)).map (fun t => kI (I.kappa t)))) := rfl
  have g4 : shdQzcR U hbij Vi ch cs N b 4 = stgTabK U hbij P' cs 12 1 x
      (.pub ((List.range (2 ^ I.tiLog)).map (fun t => if I.ctlQ t then cx.beta.mul cx.beta else Fp2.zero))) := rfl
  have g5 : shdQzcR U hbij Vi ch cs N b 5 = stgTabK U hbij P' cs 12 1 x
      (.priv ⟨.a, [((incLay I G.bLogN).aOff incA_TOK, Fp2.one)], (incLay I G.bLogN).aLog.getD incA_TOK 0,
        rhoC 0 ((incLay I G.bLogN).aLog.getD incA_TOK 0),
        (incLay I G.bLogN).aMaskBase + 2 * ((incLay I G.bLogN).prefixA 1 + 0), 0⟩) := rfl
  have g6 : shdQzcR U hbij Vi ch cs N b 6 = stgTabK U hbij P' cs 12 1 x
      (.priv ⟨.h, [(((incLay I G.bLogN).hOff incH_Q).1, Fp2.one), (((incLay I G.bLogN).hOff incH_Q).2, Block.fp2U)],
        (incLay I G.bLogN).hLog.getD incH_Q 0, rhoC 0 ((incLay I G.bLogN).hLog.getD incH_Q 0),
        (incLay I G.bLogN).hMaskBase + 2 * ((incLay I G.bLogN).prefixH 1 + 0), 0⟩) := rfl
  have g7 : shdQzcR U hbij Vi ch cs N b 7 = stgTabK U hbij P' cs 12 1 x
      (.priv ⟨.out, [(0, Fp2.one)], I.bInLog, rhoC (I.tiLog - I.tBits) I.tiLog ++ fixedC cx.rEmb, G.bInRow, 0⟩) := rfl
  have hpub : ∀ pv : List Fp2, pv.length = 2 ^ I.tiLog →
      stgTabK U hbij P' cs 12 1 x (.pub pv) = (pv.getD (msbIndex 12 b) Fp2.zero).toK U := by
    intro pv hpv
    exact stgTabK_pub_cptS U hbij P' cs 12 b hN pv (by rw [hpv, hsn])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g0, hpub _ (by simp [supp]), supp_getD_toK U _ _ _ hidx]
    rfl
  · rw [g1, hpub _ (by simp [supp]), supp_getD_toK U _ _ _ hidx]
    rfl
  · rw [g2, hpub _ (by simp), rangeMap_getD _ _ hidx]
    show _ = (if I.isTemplate (msbIndex 12 b) then (1 : K) else 0)
    by_cases ht : I.isTemplate (msbIndex 12 b) = true
    · simp only [ht, ↓reduceIte, Fp2.toK_one]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Fp2.toK_zero]
  · rw [g3, hpub _ (by simp), rangeMap_getD _ _ hidx, kI_nat_toK U _ (hkap _)]
    rfl
  · rw [g4, hpub _ (by simp), rangeMap_getD _ _ hidx]
    show _ = (if I.ctlQ (msbIndex 12 b) then ω.1.1.1 ^ 2 else 0)
    by_cases ht : I.ctlQ (msbIndex 12 b) = true
    · simp only [ht, ↓reduceIte, Fp2.toK_mul U hU, sq]
      rfl
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Fp2.toK_zero]
  · rw [g5]
    refine (stgTabK_priv_cptS U hbij hU P' cs 41 ogStage.lc ogStage.Q
      (stgIOX tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA w) (by decide) 12 b hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < I.tiLog; omega) (by simp [rhoC]) (by exact hlc cx)
      (by intro c hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 12 b hNlt _ [((incLay I 14).aOff incA_TOK, Fp2.one)] .a
      (by rw [hGb]) (by show I.tiLog = 12; exact hti) rfl]
    rfl
  · rw [g6]
    refine (stgTabK_priv_cptS U hbij hU P' cs rH ogStage.lc ogStage.Q
      (stgIOX tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) (by decide) 12 b hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < I.tiLog; omega) (by simp [rhoC]) (by exact hlc cx)
      (by intro c hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 12 b hNlt _
      [(((incLay I 14).hOff incH_Q).1, Fp2.one), (((incLay I 14).hOff incH_Q).2, Block.fp2U)] .h
      (by rw [hGb]) (by show I.tiLog = 12; exact hti) rfl]
    rfl
  · have hrE : cx.rEmb.length = 12 := by
      show (ch.drop 3).length = 12
      rw [List.length_drop, hl]
    have hrEc : ∀ a ∈ cx.rEmb, a.Canon := fun a ha => hch a (List.mem_of_mem_drop ha)
    have hlen : (rhoC (I.tiLog - I.tBits) I.tiLog ++ fixedC cx.rEmb).length = I.bInLog := by
      simp [rhoC, fixedC, hrE, hti, htB, hbIn]
    rw [g7]
    refine (stgTabK_priv_cptS U hbij hU P' cs 38 14 280 (bxUxVW16 tag Lq h64 38 iB w) (by norm_num) 12 b hN _
      (by exact hcsO) (by exact List.cons_ne_nil _ _) (by show 0 < I.bInLog; rw [hbIn]; norm_num) (by exact hlen)
      (by show 0 < G.bLogN; omega)
      (by
        intro c hc w' hw
        rcases List.mem_append.mp hc with hc | hc
        · simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw
        · simp only [fixedC, List.mem_map] at hc
          obtain ⟨a, ha, rfl⟩ := hc
          have he := Block.Coord.fixed.inj hw
          subst he
          exact hrEc _ ha)).trans ?_
    have e1 : ∀ z, Block.Join.privZ U 14 38 280 (bxUxVW16 tag Lq h64 38 iB w)
        ⟨.out, [(0, Fp2.one)], I.bInLog, rhoC (I.tiLog - I.tBits) I.tiLog ++ fixedC cx.rEmb, G.bInRow, 0⟩ z
        = Block.Join.privZ U 14 38 280 (bxUxVW16 tag Lq h64 38 iB w) ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ z := by
      intro z
      unfold Block.Join.privZ
      show Block.claimK 14 38 280 _ ([(0, Fp2.one)].map fun sc => (⟨sc.1, I.bInLog, sc.2.toK U, z⟩ : Block.PartK K))
        = Block.claimK 14 38 280 _ ([(0, Fp2.one)].map fun sc => (⟨sc.1, 19, sc.2.toK U, z⟩ : Block.PartK K))
      rw [hbIn]
    rw [e1, privZ_mleF U P' 14 38 280 _ (by norm_num) _ (List.cons_ne_nil _ _) (by norm_num)]
    have hpt : (fun a : Fin 19 => Block.ptK U (Block.xrK 12 x)
          (rhoC (I.tiLog - I.tBits) I.tiLog ++ fixedC cx.rEmb) a.val)
        = Fin.append (fun i : Fin 7 => (bit (b ⟨5 + i.val, by omega⟩) : K))
            (fun c : Fin 12 => (ch.getD (3 + c.val) Fp2.zero).toK U) := by
      funext a
      change Fin (7 + 12) at a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · rw [Fin.append_left]
        have hi : (Fin.castAdd 12 i).val = i.val := rfl
        rw [hi]
        have hq : i.val < I.tiLog - (I.tiLog - I.tBits) := by rw [hti, htB]; have := i.isLt; omega
        rw [Block.ptK, List.getElem?_append_left (by simp [rhoC]; omega)]
        have h2 := ptK_rhoC U (Block.xrK 12 x) (I.tiLog - I.tBits) I.tiLog i.val hq
        unfold Block.ptK at h2
        rw [h2, hti, htB]
        exact xrK_cptS 12 b (5 + i.val) (by omega) hNlt
      · rw [Fin.append_right]
        have hi : (Fin.natAdd 7 i).val = 7 + i.val := rfl
        rw [hi, ptK_rhoC_fixed U (Block.xrK 12 x) (I.tiLog - I.tBits) I.tiLog cx.rEmb (7 + i.val)
          (by rw [hti, htB]; omega)]
        have hsub : 7 + i.val - (I.tiLog - (I.tiLog - I.tBits)) = i.val := by rw [hti, htB]; omega
        rw [hsub]
        show ((ch.drop 3).getD i.val Fp2.zero).toK U = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    rw [hpt]
    have h7 := Block.Join.W16.Qkv.mleAt_app' (a := 7) (b := 12)
      (Block.Join.planeZ U 14 38 280 (bxUxVW16 tag Lq h64 38 iB w) ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩)
      (fun i : Fin 7 => (bit (b ⟨5 + i.val, by omega⟩) : K)) (fun c : Fin 12 => (ch.getD (3 + c.val) Fp2.zero).toK U)
    rw [h7, mleAt_bit]
    show _ = mleAt (fun c => stgPlK U tag h64 14 15 280 8052 38 iB 0 19 w
      (Fin.append (msbBits 7 (msbIndex 12 b % 128)) c)) (fun c : Fin 12 => (ch.getD (3 + c.val) Fp2.zero).toK U)
    have hlow : msbBits 7 (msbIndex 12 b % 128) = fun i : Fin 7 => b ⟨5 + i.val, by omega⟩ :=
      funext (bits7_low b)
    rw [hlow]
    rfl

/-- **SIC_TZC'S TABLES AT `(c, 0)` ARE THE W16R2 LAYOUT'S FIELDS** (with `hEmb`, `hVV`). -/
theorem shdTzcR_vals_w16 (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA rA rH iH : ℕ) (hrA : rA = 41)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (ch : List Fp2) (hl : ch.length = 15) (hch : ∀ a ∈ ch, a.Canon)
    (hvoc : Vi.pub.vocLog = 17) (hGb : Vi.geo.bLogN = 14) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hv : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    {N : ℕ} (hN : N = 18) (c : Fin 17 → Bool) :
    let cs := stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w
    let L := shdIncLayW16 U tag h64 P Vi.pub Epad iB iA w hv hV htok hcq
    let ω := incChalOf U ch
    shdTzcR U hbij Vi ch cs N c 0 = L.suppv c ∧ shdTzcR U hbij Vi ch cs N c 1 = L.tau ω c
      ∧ shdTzcR U hbij Vi ch cs N c 2 = L.m c
      ∧ shdTzcR U hbij Vi ch cs N c 3
          = (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w).2.1 c := by
  intro cs L ω
  subst hrA
  set I := Vi.pub with hI
  set G := Vi.geo with hG
  set cx := incCtx I ch with hcx
  set P' := StageV.atLog (Vi.bp cx) (incElog I G.bLogN 2) with hP'
  set x : Fin N → K := fun i => (bit (cptS 17 c i) : K) with hx
  have hidx : msbIndex 17 c < 2 ^ I.vocLog := by rw [hvoc]; exact msbIndex_lt 17 c
  have hsn : 2 ^ I.vocLog = 2 ^ 17 := by rw [hvoc]
  have hNlt : 17 < N := by omega
  have hidxV : msbIndex 17 c < P.V := by rw [hVV]; exact msbIndex_lt 17 c
  have g0 : shdTzcR U hbij Vi ch cs N c 0 = stgTabK U hbij P' cs 17 1 x (.pub (supp I.v (2 ^ I.vocLog))) := rfl
  have g1 : shdTzcR U hbij Vi ch cs N c 1 = stgTabK U hbij P' cs 17 1 x (.pub cx.tauTab) := rfl
  have g2 : shdTzcR U hbij Vi ch cs N c 2 = stgTabK U hbij P' cs 17 1 x
      (.priv ⟨.a, [((incLay I G.bLogN).aOff incA_MULT, Fp2.one)], (incLay I G.bLogN).aLog.getD incA_MULT 0,
        rhoC 0 ((incLay I G.bLogN).aLog.getD incA_MULT 0),
        (incLay I G.bLogN).aMaskBase + 2 * ((incLay I G.bLogN).prefixA 2 + 0), 0⟩) := rfl
  have g3 : shdTzcR U hbij Vi ch cs N c 3 = stgTabK U hbij P' cs 17 1 x
      (.priv ⟨.h, [(((incLay I G.bLogN).hOff incH_TAB).1, Fp2.one),
          (((incLay I G.bLogN).hOff incH_TAB).2, Block.fp2U)],
        (incLay I G.bLogN).hLog.getD incH_TAB 0, rhoC 0 ((incLay I G.bLogN).hLog.getD incH_TAB 0),
        (incLay I G.bLogN).hMaskBase + 2 * ((incLay I G.bLogN).prefixH 2 + 0), 0⟩) := rfl
  have hpub : ∀ pv : List Fp2, pv.length = 2 ^ I.vocLog →
      stgTabK U hbij P' cs 17 1 x (.pub pv) = (pv.getD (msbIndex 17 c) Fp2.zero).toK U := by
    intro pv hpv
    exact stgTabK_pub_cptS U hbij P' cs 17 c hN pv (by rw [hpv, hsn])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g0, hpub _ (by simp [supp]), supp_getD_toK U _ _ _ hidx]
    rfl
  · have hgemb : cx.gEmb.Canon := Fp2.canon_mulBase _ _
    have hrE : cx.rEmb.length = 12 := by
      show (ch.drop 3).length = 12
      rw [List.length_drop, hl]
    have hrEc : ∀ a ∈ cx.rEmb, a.Canon := fun a ha => hch a (List.mem_of_mem_drop ha)
    rw [g1, hpub _ (by simp [cx, incCtx, tauTable]), show cx.tauTab = tauTable I (I.embFold cx.rEmb) cx.beta cx.gEmb
      from rfl]
    unfold tauTable
    dsimp only
    rw [rangeMap_getD _ _ hidx]
    have hidxv : msbIndex 17 c < I.v := by rw [hv]; exact hidxV
    rw [ite_eq_left hidxv, tauRow_toK U hU I _ _ _ hgemb _ (by have := msbIndex_lt 17 c; omega)]
    show _ = (if h : msbIndex 17 c < P.V then
      fold ω.1.1.1 ω.1.1.2 (tTup (RingHom.id K) (shdIncDataKW16 U tag h64 P I Epad iB iA w) ω.2 ⟨msbIndex 17 c, h⟩)
      else 0)
    rw [dite_eq_left hidxV]
    have hE := hEmb cx.rEmb hrE hrEc ⟨msbIndex 17 c, hidxV⟩
    simp only [fold, tTup, RingHom.id_apply]
    have hgE : cx.gEmb.toK U = (ch.getD 1 Fp2.zero).toK U * algebraMap GF K ((tagEmb : ℕ) : GF) := by
      show ((ch.getD 1 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagEmb))).toK U = _
      rw [Fp2.toK_mulBase, Fp.new_toGF_ofNat _ (by unfold tagEmb; norm_num)]
    have hrK : (fun c : Fin 12 => (cx.rEmb.getD c Fp2.zero).toK U) = ω.2 := by
      funext c'
      show ((ch.drop 3).getD c'.val Fp2.zero).toK U = (ch.getD (3 + c'.val) Fp2.zero).toK U
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    rw [hrK] at hE
    rw [hE, hgE]
    have hctl : (if I.ctl (msbIndex 17 c) then (cx.beta.toK U) ^ 2 else 0)
        = (cx.beta.toK U) ^ 2 * algebraMap GF K ((ctl P (msbIndex 17 c) : ℕ) : GF) := by
      unfold IncPub.ctl ctl
      rw [hns]
      by_cases hc : msbIndex 17 c < P.ns
      · simp [hc]
      · simp [hc]
    rw [hctl]
    show (msbIndex 17 c : K) + _ * _ + _ + _ = algebraMap GF K ((msbIndex 17 c : ℕ) : GF)
      + (ch.getD 1 Fp2.zero).toK U * algebraMap GF K ((tagEmb : ℕ) : GF)
      + (ch.getD 0 Fp2.zero).toK U * mleAt (fun b => algebraMap GF K (Epad ⟨msbIndex 17 c, hidxV⟩ b)) ω.2
      + (ch.getD 0 Fp2.zero).toK U ^ 2 * algebraMap GF K ((ctl P (msbIndex 17 c) : ℕ) : GF)
    have hβ : cx.beta.toK U = (ch.getD 0 Fp2.zero).toK U := rfl
    rw [hβ]
    simp only [map_natCast]
    ring
  · rw [g2]
    refine (stgTabK_priv_cptS U hbij hU P' cs 41 ogStage.lc ogStage.Q
      (stgIOX tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA w) (by decide) 17 c hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < I.vocLog; omega) (by simp [rhoC]) (by exact hlc cx)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 17 c hNlt _ [((incLay I 14).aOff incA_MULT, Fp2.one)] .a
      (by rw [hGb]) (by show I.vocLog = 17; exact hvoc) rfl]
    rfl
  · rw [g3]
    refine (stgTabK_priv_cptS U hbij hU P' cs rH ogStage.lc ogStage.Q
      (stgIOX tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) (by decide) 17 c hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < I.vocLog; omega) (by simp [rhoC]) (by exact hlc cx)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 17 c hNlt _
      [(((incLay I 14).hOff incH_TAB).1, Fp2.one), (((incLay I 14).hOff incH_TAB).2, Block.fp2U)] .h
      (by rw [hGb]) (by show I.vocLog = 17; exact hvoc) rfl]
    rfl

end IncValsW16

/-! ## 5. Cube, Join, and Run-level `hLI` at W16R2 boundary geometry -/

section IncCubeW16

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}

/-- **`hLI_stg`'s conclusion at `shd_ΛIW16` from the slots' conclusions at the W16R2 layout.** -/
theorem shd_hLI_of_slots_w16 {nu : ℕ} (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA : ℕ)
    (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))
    (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB Lq → Option (List UInt8))
    (hdOf : StgVw Lq → IncHelpers K 12 17 nu)
    (G : QB Lq → Dig) (Lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ShdIncSlotsAt U key domain Pof hdrLen bgaOf absOf (shdIncDataKW16 U tag h64 P I Epad iB iA)
      (fun v => shdIncLayW16 U tag h64 P I Epad iB iA v hv hV htok hcq) hdOf G Lg τ) :
    StgLkAtV U key domain Pof 15 hdrLen bgaOf absOf (shd_ΛIW16 U tag h64 P I Epad iB iA) G Lg τ :=
  stgLkAtV_of_luIn U key domain Pof hdrLen bgaOf absOf (shdIncDataW16 U tag h64 P I Epad iB iA) G Lg τ
    (shdLuInAt_of_KW16 U tag h64 P I Epad iB iA key domain Pof hdrLen bgaOf absOf G Lg τ
      (shdLuInAtK_of_slots U key domain Pof hdrLen bgaOf absOf _ _ hdOf G Lg τ h))

end IncCubeW16

section IncLocKW16

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (tag : MTag) (h64 : 64 ≤ Lq)

/-- **The `K`-valued W16R2 IN-C data reads the view below `n`** (its `A_in` and `B_in` roots below `n`). -/
theorem vwLoc_shdIncDataKW16 (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (iB iA n : ℕ) (hA : iA < n) (hB : iB < n) :
    VwLoc n (shdIncDataKW16 U tag h64 P I Epad iB iA) := by
  intro v v' h1 h2
  have eA : ∀ lc h Q e r, stgIOX (K := K) tag h64 lc h Q e r iA v = stgIOX tag h64 lc h Q e r iA v' :=
    fun lc h Q e r => stgIOX_loc tag h64 lc h Q e r iA n hA v v' h1 h2
  have eB : ∀ lc h Q e r, stgIOX (K := K) tag h64 lc h Q e r iB v = stgIOX tag h64 lc h Q e r iB v' :=
    fun lc h Q e r => stgIOX_loc tag h64 lc h Q e r iB n hB v v' h1 h2
  simp only [shdIncDataKW16, shdIncDataW16, stgPlK, stgPlB, eA, eB]

/-- **At a reading, the W16R2 `K`-valued data at the head's view is the data at `τ`'s view.** -/
theorem shdIncDataKW16_head (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (iB hdrLen : ℕ) (hB : iB < hdrLen + 4) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs) :
    shdIncDataKW16 U tag h64 P I Epad iB hdrLen
        (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = shdIncDataKW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) := by
  obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 15 hdrLen bgaOf G τ hdr core ch rs hrd
  rw [← h1]
  exact vw_take absOf Lg (hdrLen + 4) (hdrLen + 4) le_rfl _
    (vwLoc_shdIncDataKW16 U tag h64 P I Epad iB hdrLen (hdrLen + 4) (by omega) hB) τ

end IncLocKW16

section IncQtW16

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **SIC_QZC'S AND SIC_TZC'S CONCLUSIONS FROM THEIR DEFINE POLYNOMIALS VANISHING** (W16R2 boundary). -/
theorem shd_inc_qt_w16 (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB iA rA rH iH rX : ℕ) (hrA : rA = 41) (hrX : rX = 38)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hcsO : ∀ z, csIO w .out z = claimSem U rX 14 280 (bxUxVW16 tag Lq h64 rX iB w) z)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (ch : List Fp2) (hl : ch.length = 15) (hch : ∀ a ∈ ch, a.Canon)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hv : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (hd1 hd2 : List (List Fp2)) (hhd1 : hd1.length = 1) (hhd2 : hd2.length = 2)
    (hz1 : ∀ y : Fin (P0.draws 1) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd1 1 (stgWords U hbij y) = 0)
    (hz2 : ∀ y : Fin (P0.draws 2) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd2 2 (stgWords U hbij y) = 0) :
    QzcHolds (incQ (shdIncLayW16 U tag h64 P Vi.pub Epad iB iA w hv hV htok hcq) (incChalOf U ch)
        (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w))
      (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
      ((shdIncLayW16 U tag h64 P Vi.pub Epad iB iA w hv hV htok hcq).g (incChalOf U ch))
      (shdIncLayW16 U tag h64 P Vi.pub Epad iB iA w hv hV htok hcq).bos
    ∧ TzcHolds (incT (shdIncLayW16 U tag h64 P Vi.pub Epad iB iA w hv hV htok hcq) (incChalOf U ch)
        (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)) (incChalOf U ch).1.2 := by
  have hN1 : stgN P0 1 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vi.pub.tiLog + 1 = 13; omega
  have hN2 : stgN P0 2 = 18 := by unfold stgN; rw [stg_slotShape hP]; show Vi.pub.vocLog + 1 = 18; omega
  have hq := inc_qzc_clauses U hbij hU tag h64 P0 Vi ch hch hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    csIO w hlt hIO1 hd1 hhd1 hz1 12 hti
  have ht := inc_tzc_clauses U hbij hU tag h64 P0 Vi ch hch hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    csIO w hlt hd2 hhd2 hz2 17 hvoc
  have hvq := fun b => shdQzcR_vals_w16 U hbij tag h64 hU P Vi Epad iB iA rA rH iH rX hrA hrX csIO w hcsO ch hl hch
    hti htB hbIn hGb hlc hkap hv hV htok hcq hN1 b
  have hvt := fun c => shdTzcR_vals_w16 U hbij tag h64 hU P Vi Epad iB iA rA rH iH hrA csIO w ch hl hch hvoc hGb hlc
    hns hVV hEmb hv hV htok hcq hN2 c
  refine ⟨qzcHolds_of_vals _ _ _
    (fun b j => shdQzcR U hbij Vi ch (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (stgN P0 1) b j)
    ((kI Vi.pub.bos).toK U) ((incCtx Vi.pub ch).gEmb.toK U)
    (fun b => (hvq b).1) (fun b => (hvq b).2.1) (fun b => (hvq b).2.2.1) (fun b => (hvq b).2.2.2.1)
    (fun b => (hvq b).2.2.2.2.1) (fun b => (hvq b).2.2.2.2.2.1) (fun b => (hvq b).2.2.2.2.2.2.1)
    (fun b => (hvq b).2.2.2.2.2.2.2) (kI_nat_toK U _ hbos) (gEmb_toK U Vi.pub ch) (fun b => hq b), ?_⟩
  exact tzcHolds_of_vals _ _ _
    (fun c j => shdTzcR U hbij Vi ch (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (stgN P0 2) c j)
    (fun c => (hvt c).1) (fun c => (hvt c).2.1) (fun c => (hvt c).2.2.1) (fun c => (hvt c).2.2.2) (fun c => ht c)

end IncQtW16

section IncSumW16

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}

/-- **`hLI_stg`'s conclusion at `shd_ΛIW16` from the slots' clauses at every reading and the two sum facts.** -/
theorem shd_hLI_of_sum_w16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB hdrLen rH iH : ℕ) (hB : iB < hdrLen + 4)
    (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))
    (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB Lq → Option (List UInt8))
    (G : QB Lq → Dig) (Lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hqt : ∀ hdr core ch rs, StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq).g (incChalOf U ch))
        (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq).bos
      ∧ TzcHolds (incT (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ))) (incChalOf U ch).1.2)
    (hsum : ShdIncSumAt U tag h64 I rH iH (stgVw absOf Lg τ)) :
    StgLkAtV U key domain Pof 15 hdrLen bgaOf absOf (shd_ΛIW16 U tag h64 P I Epad iB hdrLen) G Lg τ := by
  have hK : ShdLuInAtK U key domain Pof hdrLen bgaOf absOf (shdIncDataKW16 U tag h64 P I Epad iB hdrLen) G Lg τ :=
    shdLuInAtK_of_slotsT U key domain Pof hdrLen bgaOf absOf (shdIncDataKW16 U tag h64 P I Epad iB hdrLen)
      (stgVw absOf Lg τ) (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq)
      (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)) G Lg τ
      (fun hdr core ch rs hrd => by
        obtain ⟨hl, hq, ht⟩ := hqt hdr core ch rs hrd
        exact ⟨hl, hq, ht, hsum.1, hsum.2⟩)
      (fun hdr core ch rs hrd =>
        shdIncDataKW16_head U tag h64 P I Epad iB hdrLen hB key domain Pof bgaOf absOf G Lg τ hdr core ch rs hrd)
  exact stgLkAtV_of_luIn U key domain Pof hdrLen bgaOf absOf (shdIncDataW16 U tag h64 P I Epad iB hdrLen) G Lg τ
    (shdLuInAt_of_KW16 U tag h64 P I Epad iB hdrLen key domain Pof hdrLen bgaOf absOf G Lg τ hK)

/-- **`shd_hLI_of_sum_w16` with the two sum facts required only at the readings.** -/
theorem shd_hLI_of_rd_w16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB hdrLen rH iH : ℕ) (hB : iB < hdrLen + 4)
    (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))
    (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB Lq → Option (List UInt8))
    (G : QB Lq → Dig) (Lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hqt : ∀ hdr core ch rs, StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq).g (incChalOf U ch))
        (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq).bos
      ∧ TzcHolds (incT (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ))) (incChalOf U ch).1.2)
    (hsum : ∀ hdr core ch rs, StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      ShdIncSumAt U tag h64 I rH iH (stgVw absOf Lg τ)) :
    StgLkAtV U key domain Pof 15 hdrLen bgaOf absOf (shd_ΛIW16 U tag h64 P I Epad iB hdrLen) G Lg τ := by
  have hK : ShdLuInAtK U key domain Pof hdrLen bgaOf absOf (shdIncDataKW16 U tag h64 P I Epad iB hdrLen) G Lg τ :=
    shdLuInAtK_of_slotsT U key domain Pof hdrLen bgaOf absOf (shdIncDataKW16 U tag h64 P I Epad iB hdrLen)
      (stgVw absOf Lg τ) (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq)
      (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)) G Lg τ
      (fun hdr core ch rs hrd => by
        obtain ⟨hl, hq, ht⟩ := hqt hdr core ch rs hrd
        exact ⟨hl, hq, ht, (hsum hdr core ch rs hrd).1, (hsum hdr core ch rs hrd).2⟩)
      (fun hdr core ch rs hrd =>
        shdIncDataKW16_head U tag h64 P I Epad iB hdrLen hB key domain Pof bgaOf absOf G Lg τ hdr core ch rs hrd)
  exact stgLkAtV_of_luIn U key domain Pof hdrLen bgaOf absOf (shdIncDataW16 U tag h64 P I Epad iB hdrLen) G Lg τ
    (shdLuInAt_of_KW16 U tag h64 P I Epad iB hdrLen key domain Pof hdrLen bgaOf absOf G Lg τ hK)

end IncSumW16

section IncRunW16

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **NO DOOMED R0 ENTRANT: SIC_QZC'S AND SIC_TZC'S CONCLUSIONS AT EVERY READING** (W16R2 boundary). -/
theorem shd_inc_qt_run_w16 (hU : U ^ 2 = algebraMap GF K 7) (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n)
    (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen iB rA rH rX : ℕ) (hrA : rA = 41) (hrX : rX = 38)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hcsO : ∀ w z, csIO w .out z = claimSem U rX 14 280 (bxUxVW16 tag Lq h64 rX iB w) z)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (hR : D.r0 0 = stgDefsV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO) sshDgI)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    ∀ hdr core ch rs, StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq).g (incChalOf U ch))
        (shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq).bos
      ∧ TzcHolds (incT (shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)))
        (incChalOf U ch).1.2 := by
  intro hdr core ch rs hrd
  obtain ⟨hch, hl⟩ := stg_rd_chal key domain _ 15 hdrLen _ G τ hdr core ch rs hrd
  have hmem : ∀ k, k < 3 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 15 hdrLen _ G τ hdr core ch rs hrd (hgt ch) (hgeom ch) acc t' hacc).1
  have hcore3 : 3 ≤ rs.length := by rw [hrsl, hslen, ← (hP ch).2]; exact hsl
  have hz1 := stg_inc_def_zero key domain hs Lq hL pf rd hL64 hv U hbij D hD n hi hin tag h64 P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO hIOl hR G lg τ hno hdr core ch rs hrd (hP ch) (hgt ch)
    (hgeom ch) 1 (hmem 1 (by norm_num) hd1)
  have hz2 := stg_inc_def_zero key domain hs Lq hL pf rd hL64 hv U hbij D hD n hi hin tag h64 P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO hIOl hR G lg τ hno hdr core ch rs hrd (hP ch) (hgt ch)
    (hgeom ch) 2 (hmem 2 (by norm_num) hd2)
  refine ⟨hl, shd_inc_qt_w16 U hbij tag h64 hU P P0 Vi Epad iB hdrLen rA rH (hdrLen + 4 + 15) rX hrA hrX csIO _
    (hcsO _) hIO1 ch hl hch (hP ch) hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq
    ((rs.take 1).map Block.SlotRec.draws) ((rs.take 2).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_take]; omega) hz1 hz2⟩

/-- **`hLI_stg`'S CONCLUSION AT A RUN WITH NO DOOMED R0 ENTRANT, GIVEN THE TWO SUM FACTS** (W16R2 boundary). -/
theorem shd_hLI_run_w16 (hU : U ^ 2 = algebraMap GF K 7) (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n)
    (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen iB rA rH rX : ℕ) (hB : iB < hdrLen + 4)
    (hrA : rA = 41) (hrX : rX = 38)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hcsO : ∀ w z, csIO w .out z = claimSem U rX 14 280 (bxUxVW16 tag Lq h64 rX iB w) z)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (hR : D.r0 0 = stgDefsV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO) sshDgI)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (hsum : ShdIncSumAt U tag h64 Vi.pub rH (hdrLen + 4 + 15)
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)) :
    StgLkAtV U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (shd_ΛIW16 U tag h64 P Vi.pub Epad iB hdrLen) G lg τ :=
  shd_hLI_of_sum_w16 U tag h64 P Vi.pub Epad iB hdrLen rH (hdrLen + 4 + 15) hB hvP hV htok hcq key domain
    (fun ch => Vi.bp (incCtx Vi.pub ch)) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ
    (shd_inc_qt_run_w16 key domain hs Lq hL pf rd hL64 hv U hbij D hD hU n hi hin tag h64 P P0 Vi Epad n0 hdrLen iB rA
      rH rX hrA hrX csIO hIOl hcsO hIO1 hR hP hgt hgeom hsl hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb
      hvP hV htok hcq G lg τ hno) hsum

/-- **`shd_hLI_run_w16` with the two sum facts required only at the readings.** -/
theorem shd_hLI_runR_w16 (hU : U ^ 2 = algebraMap GF K 7) (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n)
    (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen iB rA rH rX : ℕ) (hB : iB < hdrLen + 4)
    (hrA : rA = 41) (hrX : rX = 38)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hcsO : ∀ w z, csIO w .out z = claimSem U rX 14 280 (bxUxVW16 tag Lq h64 rX iB w) z)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (hR : D.r0 0 = stgDefsV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO) sshDgI)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (hsum : ∀ hdr core ch rs, StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ShdIncSumAt U tag h64 Vi.pub rH (hdrLen + 4 + 15)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)) :
    StgLkAtV U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (shd_ΛIW16 U tag h64 P Vi.pub Epad iB hdrLen) G lg τ :=
  shd_hLI_of_rd_w16 U tag h64 P Vi.pub Epad iB hdrLen rH (hdrLen + 4 + 15) hB hvP hV htok hcq key domain
    (fun ch => Vi.bp (incCtx Vi.pub ch)) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ
    (shd_inc_qt_run_w16 key domain hs Lq hL pf rd hL64 hv U hbij D hD hU n hi hin tag h64 P P0 Vi Epad n0 hdrLen iB rA
      rH rX hrA hrX csIO hIOl hcsO hIO1 hR hP hgt hgeom hsl hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb
      hvP hV htok hcq G lg τ hno) hsum

end IncRunW16

/-! ## 6. BOS/Template and `hdinX` contrapositive at W16R2 boundary geometry -/

section IncBTW16

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **THE BOS AND TEMPLATE FACTS OF `A_TOK` AT EVERY READING** (W16R2 boundary), from SIC_QZC's clauses there. -/
theorem shd_bosTmpl_of_rd_w16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB hdrLen rH iH : ℕ)
    (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))
    (hbos : I.bos = P.bos) (hT : ∀ t : shieldS0.Tok, I.isTemplate t.val = P.isT t)
    (hk : ∀ t : shieldS0.Tok, I.kappa t.val = P.kap t)
    (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB Lq → Option (List UInt8))
    (G : QB Lq → Dig) (Lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hqt : ∀ hdr core ch rs, StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      QzcHolds (incQ (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq).g (incChalOf U ch))
        (shdIncLayW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq).bos) :
    ∀ hdr core ch rs, StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      (∀ t : shieldS0.Tok, (t : ℕ) = 0 →
          (shdIncDataKW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ)).tok t = ((P.bos : ℕ) : K))
        ∧ (∀ t : shieldS0.Tok, P.isT t = true →
          (shdIncDataKW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ)).tok t = ((P.kap t : ℕ) : K)) := by
  intro hdr core ch rs hrd
  exact shdIncLayW16_bosTmpl U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) hv hV htok hcq hbos hT hk
    (incBosTmpl_of_qzc (RingHom.id K) _ _ (incChalOf U ch) _ (hqt hdr core ch rs hrd))

end IncBTW16

section InXHeadW16

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (tag : MTag) (h64 : 64 ≤ Lq)

/-- **The projected W16R2 IN-C data reads the view below `n`.** -/
theorem vwLoc_shdIncDataW16 (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (iB iA n : ℕ) (hA : iA < n) (hB : iB < n) :
    VwLoc n (shdIncDataW16 U tag h64 P I Epad iB iA) := by
  intro v v' h1 h2
  have eA : ∀ lc h Q e r, stgIOX (K := K) tag h64 lc h Q e r iA v = stgIOX tag h64 lc h Q e r iA v' :=
    fun lc h Q e r => stgIOX_loc tag h64 lc h Q e r iA n hA v v' h1 h2
  have eB : ∀ lc h Q e r, stgIOX (K := K) tag h64 lc h Q e r iB v = stgIOX tag h64 lc h Q e r iB v' :=
    fun lc h Q e r => stgIOX_loc tag h64 lc h Q e r iB n hB v v' h1 h2
  simp only [shdIncDataW16, stgPlB, eA, eB]

/-- **At a reading, the projected W16R2 data at the head's view is the data at `τ`'s view.** -/
theorem shdIncDataW16_head (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (iB hdrLen : ℕ) (hB : iB < hdrLen + 4) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs) :
    shdIncDataW16 U tag h64 P I Epad iB hdrLen
        (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = shdIncDataW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ) := by
  obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 15 hdrLen bgaOf G τ hdr core ch rs hrd
  rw [← h1]
  exact vw_take absOf Lg (hdrLen + 4) (hdrLen + 4) le_rfl _
    (vwLoc_shdIncDataW16 U tag h64 P I Epad iB hdrLen (hdrLen + 4) (by omega) hB) τ

/-- **At a reading, the W16R2 token plane at the head's view is the one at `τ`'s view.** -/
theorem shdIncDataKW16_tok_head (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (iB hdrLen : ℕ) (_hB : iB < hdrLen + 4) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs) (t : shieldS0.Tok) :
    (shdIncDataKW16 U tag h64 P I Epad iB hdrLen
        (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))).tok t
      = (shdIncDataKW16 U tag h64 P I Epad iB hdrLen (stgVw absOf Lg τ)).tok t := by
  simp only [shdIncDataKW16, stgPlK]
  rw [stgIOX_head tag h64 _ _ _ _ _ hdrLen hdrLen (by omega) key domain Pof bgaOf absOf G Lg τ hdr core ch rs hrd]

/-- **The join (d)** (W16R2 boundary): a good lookup of the projected W16R2 data at a view, with the BOS and template
facts and the token plane the token words `tokW`, is `InSat` of `tokW` and the `B_in` plane at `msbBits 12 i`. -/
theorem shd_inSat_join_w16 (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (iB iA : ℕ) (v : StgVw Lq) (tokW : shieldS0.Tok → GF)
    (hgood : InGood (shdIncDataW16 U tag h64 P I Epad iB iA v))
    (hb : ∀ t : shieldS0.Tok, (t : ℕ) = 0 → (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t = ((P.bos : ℕ) : K))
    (ht : ∀ t : shieldS0.Tok, P.isT t = true →
      (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t = ((P.kap t : ℕ) : K))
    (htk : ∀ t : shieldS0.Tok, (shdIncDataKW16 U tag h64 P I Epad iB iA v).tok t = algebraMap GF K (tokW t)) :
    InSat P tokW (fun p => (shdIncDataW16 U tag h64 P I Epad iB iA v).X p.1 (msbBits 12 p.2.val)) := by
  have htw : (fun t => (shdIncDataW16 U tag h64 P I Epad iB iA v).tok t) = tokW := by
    funext t
    rw [shdIncDataW16_proj_tok, htk t, Exec.Block.Join.W16.piB_alg]
  have hsat := in_inSat P 12 (tagEmb : GF) (fun t => (shdIncDataW16 U tag h64 P I Epad iB iA v).tok t)
    (fun t c => (shdIncDataW16 U tag h64 P I Epad iB iA v).X t c) Epad
    (fun j => (shdIncDataW16 U tag h64 P I Epad iB iA v).m j) (fun i => msbBits 12 i.val) hE hgood
    (fun t h0 => by
      show (shdIncDataW16 U tag h64 P I Epad iB iA v).tok t = _
      rw [shdIncDataW16_proj_tok, hb t h0, lay_natCast_alg, Exec.Block.Join.W16.piB_alg])
    (fun t hi => by
      show (shdIncDataW16 U tag h64 P I Epad iB iA v).tok t = _
      rw [shdIncDataW16_proj_tok, ht t hi, lay_natCast_alg, Exec.Block.Join.W16.piB_alg])
  rw [htw] at hsat
  exact hsat

end InXHeadW16

section InXSatW16

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **(c) An alive head LogUp state is a good lookup** of the projected W16R2 data at its view. -/
theorem shd_inGood_of_lu_w16 (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (hPV : P.Valid) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB hdrLen eI : ℕ) (absOf : QB Lq → Option (List UInt8))
    (lg : List (QB Lq × Dig)) (tr : List (TItem × Dig))
    (hlu : (stgLkSqV 15 hdrLen eI absOf (shd_ΛIW16 U tag h64 P I Epad iB hdrLen)).St lg tr []) :
    InGood (shdIncDataW16 U tag h64 P I Epad iB hdrLen (stgVw absOf lg tr)) := by
  by_contra hbad
  exact not_stgLkInKW16_nil_of_not_inGood U tag h64 P I Epad iB hdrLen (stgVw absOf lg tr) hPV hbad
    ((stgLkInKW16_iff U tag h64 P I Epad iB hdrLen (stgVw absOf lg tr) []).mpr hlu)

omit [Fintype K] [DecidableEq K] in
/-- **(b) SIC_QZC's define polynomial vanishing gives the BOS and template facts** of the token plane (W16R2 boundary). -/
theorem shd_bt_rd_w16 (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0)
    (P0 : Block.BlockParams) (Vi : IncV) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iB hdrLen rH Rr : ℕ)
    (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K) (w : StgVw Lq)
    (ch : List Fp2) (hl : ch.length = 15) (hch : ∀ a ∈ ch, a.Canon) (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (hbosP : Vi.pub.bos = P.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = P.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = P.kap t)
    (hd1 hd2 : List (List Fp2)) (hhd1 : hd1.length = 1) (hhd2 : hd2.length = 2)
    (hz1 : ∀ y : Fin (P0.draws 1) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (stgCsIOm U Rr 8 256 38 14 280 XI (bxUxVW16 tag Lq h64 38 iB)) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd1 1 (stgWords U hbij y) = 0)
    (hz2 : ∀ y : Fin (P0.draws 2) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (stgCsIOm U Rr 8 256 38 14 280 XI (bxUxVW16 tag Lq h64 38 iB)) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd2 2 (stgWords U hbij y) = 0) :
    (∀ t : shieldS0.Tok, (t : ℕ) = 0 →
        (shdIncDataKW16 U tag h64 P Vi.pub Epad iB hdrLen w).tok t = ((P.bos : ℕ) : K))
      ∧ (∀ t : shieldS0.Tok, P.isT t = true →
        (shdIncDataKW16 U tag h64 P Vi.pub Epad iB hdrLen w).tok t = ((P.kap t : ℕ) : K)) := by
  obtain ⟨hq, -⟩ := shd_inc_qt_w16 U hbij tag h64 hU P P0 Vi Epad iB hdrLen 41 rH (hdrLen + 4 + 15) 38 rfl rfl
    (stgCsIOm U Rr 8 256 38 14 280 XI (bxUxVW16 tag Lq h64 38 iB)) w (fun _ => rfl)
    (ssh_hIO1m U hbij hU Vi Rr 8 256 38 14 280 XI (bxUxVW16 tag Lq h64 38 iB) (le_of_eq hGb))
    ch hl hch hP hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hd1 hd2 hhd1 hhd2 hz1 hz2
  exact shdIncLayW16_bosTmpl U tag h64 P Vi.pub Epad iB hdrLen w hvP hV htok hcq hbosP hTP hkP
    (incBosTmpl_of_qzc (RingHom.id K) _ _ (incChalOf U ch) _ hq)

omit [Fintype K] [DecidableEq K] in
/-- **(a) INC-00's define polynomial vanishing: the `A_in` token plane at every token position is the input endpoint's
entry, hence the token word** (W16R2 boundary). -/
theorem shd_tok_rd_w16 (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq) (P0 : Block.BlockParams)
    (Vi : IncV) (ch : List Fp2) (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch))) (hdrLen iB rH Rr : ℕ) (hRr : 0 < Rr)
    (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K) (w : StgVw Lq) (hlt : Vi.pub.lt ≤ ogStage.lc)
    (hrl : 0 < (Vi.bp (incCtx Vi.pub ch)).logCols)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hti : Vi.pub.tiLog = 12) (hlw8 : clog2 Vi.pub.inEpWords = 8) (htok : Vi.pub.tokens = 128)
    (hGb : Vi.geo.bLogN = 14) (tokW : shieldS0.Tok → GF)
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < Rr) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI w ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokW t))
    (hz0 : ∀ y : Fin (P0.draws 0) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (stgCsIOm U Rr 8 256 38 14 280 XI (bxUxVW16 tag Lq h64 38 iB)) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) [] 0 (stgWords U hbij y) = 0) :
    ∀ t : shieldS0.Tok, stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 hdrLen
      ((incLay Vi.pub 14).aOff incA_TOK) 12 w (msbBits 12 t.val) = algebraMap GF K (tokW t) := by
  intro t
  have ht : t.val < 128 := t.isLt
  have hinw : Vi.pub.inEpWords = 256 := by rw [← hpow, hlw8]; norm_num
  have hR : t.val / 2 ^ 8 < Rr := by rw [Nat.div_eq_of_lt (by omega)]; exact hRr
  have h0 := hz0 (fun a => (bit (mb (clog2 Vi.pub.inEpWords) t.val a) : K))
  rw [ssh_inc0_Φ_tok U hbij tag h64 hU P0 Vi ch hP ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
      hdrLen (hdrLen + 4 + 15) Rr 38 14 280 XI (bxUxVW16 tag Lq h64 38 iB) w hlt (by decide) hrl hep hpow hti hlw8
      t.val (by rw [htok]; exact ht) (by rw [hinw]; omega) hR, hXI t hR] at h0
  rw [← hGb]
  exact (sub_eq_zero.mp h0).symm

/-- **`InSat` AT A READING WHERE THE DRAWING DEFINE STATES AND THE LOGUP STATE ARE ALIVE** (W16R2 boundary). -/
theorem shd_inSat_rd_w16 (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0)
    (hPV : P.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (n0 hdrLen iB rH rX Rr : ℕ) (hB : iB < hdrLen + 4) (hrX : rX = 38) (hRr : 0 < Rr)
    (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K)
    (hIOl : VwLoc (hdrLen + (7 + 15)) (stgCsIOm U Rr 8 256 rX 14 280 XI (bxUxVW16 tag Lq h64 rX iB)))
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (hbosP : Vi.pub.bos = P.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = P.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = P.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (eI : ℕ)
    (tokW : shieldS0.Tok → GF)
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < Rr) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩
        = algebraMap GF K (tokW t))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      G τ hdr core ch rs)
    (hal : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
          (stgCsIOm U Rr 8 256 rX 14 280 XI (bxUxVW16 tag Lq h64 rX iB))) sshDgI k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) [])
    (hlu : (stgLkSqV 15 hdrLen eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (shd_ΛIW16 U tag h64 P Vi.pub Epad iB hdrLen)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)) []) :
    InSat P tokW (fun p => (shdIncDataW16 U tag h64 P Vi.pub Epad iB hdrLen
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val)) := by
  subst hrX
  obtain ⟨hch, hl⟩ := stg_rd_chal key domain _ 15 hdrLen _ G τ hdr core ch rs hrd
  have hmem : ∀ k, k < 3 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 15 hdrLen _ G τ hdr core ch rs hrd (hgt ch) (hgeom ch) acc t' hacc).1
  have hcore3 : 3 ≤ rs.length := by rw [hrsl, hslen, ← (hP ch).2]; exact hsl
  have hz : ∀ k, k < 3 → 0 < P0.draws k → ∀ y : Fin (P0.draws k) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch))
      (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (stgCsIOm U Rr 8 256 38 14 280 XI (bxUxVW16 tag Lq h64 38 iB))
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
      (Fp2.zero, Fp2.zero, Fp2.zero) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 :=
    fun k hk hdk => stg_inc_def_zero_al key domain hs Lq hL U hbij tag h64 P0 Vi n0 hdrLen
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH _ hIOl G lg τ hdr core ch rs hrd (hP ch) (hgt ch)
      (hgeom ch) k (hmem k hk hdk) (hal k (hmem k hk hdk))
  obtain ⟨hbK, htK⟩ := shd_bt_rd_w16 Lq U hbij hU tag h64 P P0 Vi Epad iB hdrLen rH Rr XI
    (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) ch hl hch (hP ch) hti hvoc
    htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP
    ((rs.take 1).map Block.SlotRec.draws) ((rs.take 2).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_take]; omega)
    (hz 1 (by norm_num) hd1) (hz 2 (by norm_num) hd2)
  have htokA := shd_tok_rd_w16 Lq U hbij hU tag h64 P0 Vi ch (hP ch) hdrLen iB rH Rr hRr XI
    (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hlt (hlc _) hep hpow hti hlw8
    htok hGb tokW hXI (hz 0 (by norm_num) hd0)
  have hgood := shd_inGood_of_lu_w16 Lq U tag h64 P hPV Vi.pub Epad iB hdrLen eI
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg _ hlu
  have hTk := shdIncDataKW16_tok_head U tag h64 P Vi.pub Epad iB hdrLen hB key domain _ _
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ hdr core ch rs hrd
  exact shd_inSat_join_w16 U tag h64 P Vi.pub Epad hE iB hdrLen _ tokW hgood (fun t h0 => (hTk t).trans (hbK t h0))
    (fun t hi => (hTk t).trans (htK t hi)) (fun t => (hTk t).trans (htokA t))

/-- **`hdinX` AT THE STAGE, GENERIC** (W16R2 boundary): on every transcript, if `tokW` are the input endpoint's entries
at the run's view (`hXI`) and `planes` is the W16R2 `B_in` plane at every reading's head view (`hpl`), then
`¬ InSat P tokW planes` is stage IN-C's doom (`StgDoomAtV`). -/
theorem shd_hdinX_gen_w16 (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0)
    (hPV : P.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (n0 hdrLen iB rA rH rX Rr : ℕ) (hB : iB < hdrLen + 4) (hrA : rA = 41) (hrX : rX = 38) (hRr : 0 < Rr)
    (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K)
    (hIOl : VwLoc (hdrLen + (7 + 15)) (stgCsIOm U Rr 8 256 rX 14 280 XI (bxUxVW16 tag Lq h64 rX iB)))
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (hbosP : Vi.pub.bos = P.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = P.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = P.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (eI : ℕ) (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (tokW : shieldS0.Tok → GF) (planes : shieldS0.Pos → GF)
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < Rr) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩
        = algebraMap GF K (tokW t))
    (hpl : ∀ hdr core ch rs, StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ∀ p : shieldS0.Pos, planes p = (shdIncDataW16 U tag h64 P Vi.pub Epad iB hdrLen
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val))
    (hnot : ¬ InSat P tokW planes) :
    StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      hostOf (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) F
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (stgCsIOm U Rr 8 256 rX 14 280 XI (bxUxVW16 tag Lq h64 rX iB)))
      sshDgI eI (shd_ΛIW16 U tag h64 P Vi.pub Epad iB hdrLen) G lg τ := by
  subst hrA
  intro hdr core ch rs hrd
  by_contra hnd
  have hal : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
        (stgCsIOm U Rr 8 256 rX 14 280 XI (bxUxVW16 tag Lq h64 rX iB))) sshDgI k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) [] := by
    intro k hk
    by_contra h
    exact hnd (Or.inl ⟨k, hk, h⟩)
  have hlu : (stgLkSqV 15 hdrLen eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (shd_ΛIW16 U tag h64 P Vi.pub Epad iB hdrLen)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)) [] := by
    by_contra h
    exact hnd (Or.inr (Or.inl h))
  apply hnot
  have hpe : planes = fun p => (shdIncDataW16 U tag h64 P Vi.pub Epad iB hdrLen
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val) :=
    funext (hpl hdr core ch rs hrd)
  rw [hpe]
  exact shd_inSat_rd_w16 key domain hs Lq hL U hbij hU tag h64 P hPV P0 Vi Epad hE n0 hdrLen iB rH rX Rr hB hrX hRr XI
    hIOl hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP
    hkP hep hpow hlw8 G lg τ eI tokW hXI hdr core ch rs hrd hal hlu

end InXSatW16

end ZK60.ProtocolClassify
