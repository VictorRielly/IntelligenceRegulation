/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S3b (profile J, `w16b6j-dev-v1`): **stage IN-C's cover on J.**

W16R2's IN-C cover (`shd_hdinX_gen_w16`, `RunStgShieldU1InAlg.lean`, not edited) reads `B_in` through its boundary
decoder (`stgPlB … 14 15 280 8052 38 iB 0 19`, `bxUxVW16 … 38 iB`); J has no `B_in` root: its IN-C IO claims on `B_in`
are `ioSem` on J's plane `0` (`jCsIOI`, `JRunProf.lean`), read at `ev := jcsEv` (S1). This file ports the cover with the
reader swapped, keeping W16R2's proofs (each twin is named after its W16R2 original):

* `jcsiData` / `jcsiDataK` (W16R2's `shdIncDataW16` / `shdIncDataKW16`): the `A_in` token and multiplicity planes as
  W16R2's, and as `B_in`'s row `t` at column bits `c` J's word `X (4096·t + msbIndex c)` read at the view (`jXv`), in
  `K` (`jcsiDataK`) and projected by `piB` (`jcsiData`); `jcsi_inGood_proj` (a `K`-valued good lookup is a good lookup
  of the projection; J's words need not be base-field values, so the LogUp predicate is taken over the UNPROJECTED
  data: **`jcsi_ΛI := stgLkInG (RingHom.id K) jcsiDataK`**, L63's corrected `ΛI`, with `.Rbr` at `shdP_eI`
  `jcsi_lu_rbr`);
* `jcsiLay`, `jcsiLay_bosTmpl` (W16R2's `shdIncLayW16`, `shdIncLayW16_bosTmpl`);
* **`jcsi_inc0_Φ_tok`** (W16R2's `ssh_inc0_Φ_tok` at `jCsIOI`): INC-00's define polynomial at a token's bits is the
  endpoint matrix entry minus the `A_in` token plane; the endpoint functional is `claimSem` of the endpoint matrix
  (`hepX`, ruling (b)'s extraction as an equation);
* **`jcsiQzcR_vals`** (W16R2's `shdQzcR_vals_w16`): the `B_in` table is read by `jcsi_bin_row` (S3a); `jcsiTzcR_vals`;
  `jcsi_inc_qt` (W16R2's `shd_inc_qt_w16`, `hIO1` by `jcsi_ioDeg`);
* `jcsi_bt_rd`, `jcsi_tok_rd`, `jcsi_inGood_of_lu`, `jcsiDataK_tok_head`, `jcsi_inSat_join`, **`jcsi_inSat_rd`**,
  **`jcsi_hdinX_gen`** (W16R2's `shd_bt_rd_w16` … `shd_hdinX_gen_w16`): a failing `InSat` of the endpoint's token words
  and J's plane `0` at a reading's head view dooms every IN-C reading (`StgDoomAtV` at `sshΦIC … (jCsIOI …)` and
  `jcsi_ΛI`);
* **`jcsi_doom_of_not_rel`**: at the installed reading (`π := piB`, `pix0 := jcsPix0`), a refused `jcsInRel` (S1)
  dooms every IN-C reading, given the token words `tokX G` the endpoint matrix's entries at the view (`hXI`; W16R2
  supplies this from the endpoint's closeness `CloseIn`, ruling (c): named here) and the view's matrix being J's matrix
  (`hX`, S4) with J's root before IN-C's root operations (`hpos`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.InC
import ZK60Formal.RunStgShieldU1InAlg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg jcsi_bin_row)
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open scoped ENNReal

/-! ## 1. Stage IN-C's data on J, the projection, and the LogUp predicate -/

section Data

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **Stage IN-C's data on J, in the base field** (W16R2's `shdIncDataW16` with J's `B_in` reader): the `A_in` token
and multiplicity planes as W16R2's (`A_in` at header index `iA`), and as `B_in`'s row `t` at the column bits `c` J's word
`4096·t + msbIndex c` of plane `0` read at the view, projected by `piB`. -/
noncomputable def jcsiData (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (v : StgVw Lq) : InData GF shieldS0.Tok (Fin P.V) 12 :=
  inDataOf P 12 (tagEmb : GF)
    (fun t => stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
      ((incLay I 14).aOff incA_TOK) 12 v (msbBits 12 t.val))
    (fun t c => Exec.Block.Join.W16.piB K (jXv xJ pos v (t.val * 4096 + msbIndex 12 c)))
    Epad
    (fun j => stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
      ((incLay I 14).aOff incA_MULT) 17 v (msbBits 17 j.val))

/-- **Stage IN-C's data on J, over `K`**: the token words, J's `B_in` words and the multiplicities unprojected; the
public fields are the images of `jcsiData`'s. -/
noncomputable def jcsiDataK (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (v : StgVw Lq) : InData K shieldS0.Tok (Fin P.V) 12 where
  tag := algebraMap GF K (jcsiData U tag h64 P I Epad iA xJ pos v).tag
  tok t := stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_TOK) 12 v (msbBits 12 t.val)
  X t c := jXv xJ pos v (t.val * 4096 + msbIndex 12 c)
  cq t := algebraMap GF K ((jcsiData U tag h64 P I Epad iA xJ pos v).cq t)
  vid j := algebraMap GF K ((jcsiData U tag h64 P I Epad iA xJ pos v).vid j)
  E j c := algebraMap GF K ((jcsiData U tag h64 P I Epad iA xJ pos v).E j c)
  ctl j := algebraMap GF K ((jcsiData U tag h64 P I Epad iA xJ pos v).ctl j)
  m j := stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_MULT) 17 v (msbBits 17 j.val)

/-- **Stage IN-C's LogUp predicate on J**: `szSt` of the cleared polynomial of the UNPROJECTED data (L63's corrected
`ΛI` at `jcsiDataK`). -/
noncomputable def jcsi_ΛI (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) : StgVw Lq → List (List UInt8 × K) → Prop :=
  stgLkInG (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos)

variable (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
  (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  (pos : ℕ) (v : StgVw Lq)

/-- **`.Rbr` of J's IN-C LogUp sequence at `shdP_eI = 2^19`** (`V ≤ 2^17`). -/
theorem jcsi_lu_rbr [Fintype K] [DecidableEq K] (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8))
    (hV : P.V ≤ 2 ^ 17) :
    (stgLkSqV 15 hdrLen shdP_eI absOf (jcsi_ΛI U tag h64 P I Epad iA xJ pos)).Rbr :=
  stgLkInG_rbr (RingHom.id K) hdrLen absOf _ hV

theorem jcsiData_proj_tok (t : shieldS0.Tok) :
    (jcsiData U tag h64 P I Epad iA xJ pos v).tok t
      = Exec.Block.Join.W16.piB K ((jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t) :=
  rfl

theorem jcsiData_proj_X (t : shieldS0.Tok) (c : Fin 12 → Bool) :
    (jcsiData U tag h64 P I Epad iA xJ pos v).X t c
      = Exec.Block.Join.W16.piB K ((jcsiDataK U tag h64 P I Epad iA xJ pos v).X t c) :=
  rfl

/-- **A `K`-valued good lookup is a good lookup of the projection** (J's `inGood_proj_w16`): its token words, rows and
classes are base-field images, which `piB` recovers. -/
theorem jcsi_inGood_proj (h : InGood (jcsiDataK U tag h64 P I Epad iA xJ pos v)) :
    InGood (jcsiData U tag h64 P I Epad iA xJ pos v) := by
  intro t
  obtain ⟨j, hid, hX, hc⟩ := h t
  refine ⟨j, ?_, ?_, ?_⟩
  · rw [jcsiData_proj_tok]
    have e : (jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t
        = algebraMap GF K ((jcsiData U tag h64 P I Epad iA xJ pos v).vid j) := hid.symm
    rw [e, Exec.Block.Join.W16.piB_alg]
  · funext c
    rw [jcsiData_proj_X]
    have e : (jcsiDataK U tag h64 P I Epad iA xJ pos v).X t c
        = algebraMap GF K ((jcsiData U tag h64 P I Epad iA xJ pos v).E j c) := congrFun hX c
    rw [e, Exec.Block.Join.W16.piB_alg]
  · exact (algebraMap GF K).injective hc

/-- The ids of J's `K`-valued data are distinct (`V ≤ 2^17 < p`). -/
theorem jcsiDataK_vid_injective (hP : P.Valid) :
    Function.Injective (jcsiDataK U tag h64 P I Epad iA xJ pos v).vid := by
  intro a b hab
  exact inDataOf_vid_injective P hP 12 _ _ _ _ _ ((algebraMap GF K).injective hab)

/-- **J's `A_in` token plane is a base-field value** (`stgPlK_eq_alg` at the stage geometry, as W16R2's). -/
theorem jcsiDataK_tok (t : shieldS0.Tok) :
    (jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t
      = algebraMap GF K ((jcsiData U tag h64 P I Epad iA xJ pos v).tok t) :=
  stgPlK_eq_alg U tag h64 _ _ _ _ _ _ _ _ ogStage_lc_le ogStage_h_le ogStage_radius v _

/-- **`hdinX`'s direction at J's predicate**: a projection that is not a good lookup dooms the LogUp entrant. -/
theorem jcsi_not_lk_nil [Fintype K] [DecidableEq K] (hP : P.Valid)
    (hbad : ¬ InGood (jcsiData U tag h64 P I Epad iA xJ pos v)) :
    ¬ jcsi_ΛI U tag h64 P I Epad iA xJ pos v [] :=
  not_stgLkInG_nil_of_not_inGood (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos) v hP.V2
    (jcsiDataK_vid_injective U tag h64 P I Epad iA xJ pos v hP)
    (fun hg => hbad (jcsi_inGood_proj U tag h64 P I Epad iA xJ pos v hg))

end Data

/-! ## 2. Stage IN-C's cube layout on J -/

section Lay

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
  (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
  (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  (pos : ℕ) (v : StgVw Lq)

/-- **Stage IN-C's cube layout for J's `K`-valued data** (W16R2's `shdIncLayW16`, `bq` reading J's words). -/
noncomputable def jcsiLay (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1)) :
    IncLayout (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos v) 12 17 where
  pos := fun t => msbBits 12 t.val
  vpos := fun j => msbBits 17 j.val
  pos_inj := shdPos_inj
  vpos_inj := shdVpos_inj hV
  tok := fun b => stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_TOK) 12 v b
  bq := fun ω b => mleAt (fun c => (jcsiDataK U tag h64 P I Epad iA xJ pos v).X (shdTokOf b) c) ω.2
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
      fold ω.1.1.1 ω.1.1.2 (tTup (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos v) ω.2 ⟨msbIndex 17 b, h⟩)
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
    show mleAt (fun c => (jcsiDataK U tag h64 P I Epad iA xJ pos v).X (shdTokOf (msbBits 12 t.val)) c) ω.2 = _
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
      (tTup (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos v) ω.2 j')) 0 j _
      (msbIndex_msbBits 17 j.val (by omega))

variable (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
  (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))

theorem jcsiLay_pos (t : shieldS0.Tok) :
    (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).pos t = msbBits 12 t.val := rfl

theorem jcsiLay_u0 (b : Fin 12 → Bool) :
    (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).u0 b = if msbIndex 12 b < 1 then 1 else 0 := rfl

theorem jcsiLay_pt (b : Fin 12 → Bool) :
    (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).pt b = if I.isTemplate (msbIndex 12 b) then 1 else 0 :=
  rfl

theorem jcsiLay_kap (b : Fin 12 → Bool) :
    (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).kap b = ((I.kappa (msbIndex 12 b) : ℕ) : K) := rfl

theorem jcsiLay_bos :
    (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).bos = ((I.bos : ℕ) : K) := rfl

/-- **The layout's BOS and template facts are the public data's** (J's `shdIncLayW16_bosTmpl`). -/
theorem jcsiLay_bosTmpl (hbos : I.bos = P.bos) (hT : ∀ t : shieldS0.Tok, I.isTemplate t.val = P.isT t)
    (hk : ∀ t : shieldS0.Tok, I.kappa t.val = P.kap t)
    (h : IncBosTmpl (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq)) :
    (∀ t : shieldS0.Tok, (t : ℕ) = 0 → (jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t = ((P.bos : ℕ) : K))
      ∧ (∀ t : shieldS0.Tok, P.isT t = true →
        (jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t = ((P.kap t : ℕ) : K)) := by
  obtain ⟨hb, htm⟩ := h
  refine ⟨fun t h0 => ?_, fun t hi => ?_⟩
  · have ht : t.val < 128 := t.isLt
    have hu : (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).u0
        ((jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).pos t) = 1 := by
      rw [jcsiLay_pos, jcsiLay_u0, msbIndex_msbBits 12 t.val (by omega)]
      exact ite_eq_left (by omega)
    have e := hb t hu
    rw [jcsiLay_bos, RingHom.id_apply, hbos] at e
    exact e
  · have ht : t.val < 128 := t.isLt
    have hp : (jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).pt
        ((jcsiLay U tag h64 P I Epad iA xJ pos v hv hV htok hcq).pos t) = 1 := by
      rw [jcsiLay_pos, jcsiLay_pt, msbIndex_msbBits 12 t.val (by omega), hT t]
      exact ite_eq_left hi
    have e := htm t hp
    rw [jcsiLay_pos, jcsiLay_kap, msbIndex_msbBits 12 t.val (by omega), hk t, RingHom.id_apply] at e
    exact e

end Lay

/-! ## 3. INC-00 on J: the `A_in` token plane is the endpoint's entry -/

section Phi

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {L : ℕ} (h64 : 64 ≤ L)

/-- **INC-00'S DEFINE POLYNOMIAL AT THE BITS OF A TOKEN POSITION, ON J** (W16R2's `ssh_inc0_Φ_tok` at `jCsIOI`, the
endpoint functional `claimSem` of the endpoint matrix by `hepX`): the input endpoint matrix's entry of the word minus
the `A_in` token plane at the position's twelve bits (stage IN-C at `tiLog = 12`, `lw = 8`). -/
theorem jcsi_inc0_Φ_tok (hU : U ^ 2 = algebraMap GF K 7) (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch))) (lc h Q eC rA rH iA iH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw L → Block.ZClaim → K)
    (Rr : ℕ) (XI : StgVw L → Fin Rr → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z)
    (v : StgVw L) (hlc : Vi.pub.lt ≤ lc) (hlc0 : 0 < lc)
    (hrl : 0 < (Vi.bp (incCtx Vi.pub ch)).logCols)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hti : Vi.pub.tiLog = 12) (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (x0 : ℕ) (hT : x0 < Vi.pub.tokens) (hx0 : x0 < Vi.pub.inEpWords) (hR : x0 / 2 ^ 8 < Rr) :
    stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
        (stgCsv U tag h64 lc h Q eC rA rH iA iH (jCsIOI U jcsEv xJ pos epX) v)
        (Fp2.zero, Fp2.zero, Fp2.zero) [] 0
        (stgWords U hbij (fun a : Fin (P0.draws 0) => (bit (ProtocolClassify.mb (clog2 Vi.pub.inEpWords) x0 a) : K)))
      = XI v ⟨x0 / 2 ^ 8, hR⟩ ⟨x0 % 2 ^ 8, by have := Nat.mod_lt x0 (Nat.two_pow_pos 8); omega⟩
        - stgPlK U tag h64 lc h Q eC rA iA ((incLay Vi.pub Vi.geo.bLogN).aOff incA_TOK) 12 v (msbBits 12 x0) := by
  -- the slot's data
  set I := Vi.pub with hI
  set G := Vi.geo with hG
  set P := Vi.bp (incCtx I ch) with hPdef
  set lw := clog2 I.inEpWords with hlw
  set L0 := incLay I G.bLogN with hL0
  set csIO := jCsIOI U jcsEv xJ pos epX with hcsIO
  set cs := stgCsv U tag h64 lc h Q eC rA rH iA iH csIO v with hcs
  set y0 : Fin (P0.draws 0) → K := fun a => bit (ProtocolClassify.mb lw x0 a) with hy0
  set w := stgWords U hbij y0 with hw
  set bs : Fin (stgN P0 0) → Bool := fun i => decide (i.val < lw) && ProtocolClassify.mb lw x0 i with hbs
  have hIO0 : StgCsIODeg U hbij I.epLogN (IncPrivIO0 I) csIO :=
    jcsi_ioDeg U hbij hU xJ pos I.epLogN epX Rr 8 256 XI hepX (IncPrivIO0 I)
      (fun p hp _ => le_trans (min_le_left _ _) (le_of_eq (hp.2.trans hlw8)))
  have hdraws : P0.draws 0 = lw := by rw [hP.1]; rfl
  have hN : stgN P0 0 = lw + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have hwl : w.length = lw := by rw [hw, stgWords_length, hdraws]
  have hlw8' : lw = 8 := hlw8
  have hx0w : x0 < 2 ^ lw := by rw [hlw, hpow]; exact hx0
  let restTabs : List Block.Tab :=
    [.pub (supp I.tokens I.inEpWords),
     .priv ⟨.a, [(L0.aOff incA_TOK, Fp2.one)], L0.aLog.getD incA_TOK 0,
       fixedC (List.replicate (I.tiLog - lw) Fp2.zero) ++ rhoC 0 lw,
       L0.aMaskBase + 2 * (L0.prefixA 0 + 0), 0⟩,
     .priv ⟨.inp, [(0, Fp2.one)], lw, rhoC 0 lw, G.epDataRows, 0⟩]
  let tabs : List Block.Tab := .eq (w.take lw) 0 :: restTabs
  let poly : List Fp2 → Fp2 := fun vals => (vg vals 0).mul ((vg vals 3).sub ((vg vals 1).mul (vg vals 2)))
  have hdefP : P.define 0 ⟨Fp2.zero, Fp2.zero, Fp2.zero, []⟩ w = .ok ⟨tabs, poly, []⟩ := incDefIO_ok I G w
  have hdefA : (atLog P (incElog I G.bLogN 0)).define 0
      ⟨(Fp2.zero, Fp2.zero, Fp2.zero).1, (Fp2.zero, Fp2.zero, Fp2.zero).2.1, (Fp2.zero, Fp2.zero, Fp2.zero).2.2,
        ([] ++ [w]).take 0⟩ (([] ++ [w]).getD 0 []) = .ok ⟨tabs, poly, []⟩ := incDefIO_ok I G w
  have hok : ∀ t ∈ tabs, TabPrivOK (IncPrivIO0 I) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · intro p hp; cases hp
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_inc_io0 I _
    · exact absurd ht List.not_mem_nil
  have hcanT : ∀ t ∈ tabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht
    · cases he; exact fun a ha => stgWords_canon U hbij y0 a (List.mem_of_mem_take ha)
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  let polyK : (ℕ → K) → K := fun g => g 0 * (g 3 - g 1 * g 2)
  have hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (poly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0) := by
    intro vals hv
    show ((vg vals 0).mul ((vg vals 3).sub ((vg vals 1).mul (vg vals 2)))).toK U = _
    rw [Fp2.toK_mul U hU, Fp2.toK_sub U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _),
        Fp2.toK_mul U hU, vg_toK_map, vg_toK_map, vg_toK_map, vg_toK_map]
  have hpDeg : ∀ g : ℕ → (Fin (stgN P0 0) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE 3 (fun x => polyK (fun idx => g idx x)) := by
    intro g hg
    have hsub : IndDegLE 2 (fun x => g 3 x - g 1 x * g 2 x) :=
      IndDegLE.sub (IndDegLE.mono (hg 3) (by norm_num)) (IndDegLE.mul (hg 1) (hg 2))
    simpa using IndDegLE.mul (hg 0) hsub
  obtain ⟨heqSp, hdeg⟩ := stgSpT_eval_and_deg U hbij hU tag h64 P0 (atLog P (incElog I G.bLogN 0)) hP
    lc h Q eC rA rH iA iH (IncPrivIO0 I) csIO v hlc hIO0 (Fp2.zero, Fp2.zero, Fp2.zero) ([] ++ [w]) 0 lw 1 3 rfl
    tabs poly [] hdefA hok hcanT polyK hpK hpDeg
  -- tabsFit
  have hsuppl : (supp I.tokens I.inEpWords).length = I.inEpWords := by simp [supp]
  have hfit : tabsFit lw tabs := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · show 0 + (w.take lw).length ≤ lw
      rw [List.length_take]; omega
    rcases List.mem_cons.mp ht with rfl | ht
    · show (supp I.tokens I.inEpWords).length = 2 ^ lw
      rw [hsuppl, hlw, hpow]
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    · exact absurd ht List.not_mem_nil
  -- unfold the define polynomial
  have hsp : stgSpTC U hbij P0 P (incElog I G.bLogN) cs (Fp2.zero, Fp2.zero, Fp2.zero) ([] ++ [w]) 0
      = stgSpT U hbij P0 (atLog P (incElog I G.bLogN 0)) cs (Fp2.zero, Fp2.zero, Fp2.zero) ([] ++ [w]) 0 := rfl
  have hkind : P.kind 0 = .standalone := rfl
  unfold stgΦBC
  rw [hdefP]
  dsimp only
  rw [hsp, ite_eq_left ⟨hdeg, fun _ hm => absurd hm List.not_mem_nil⟩, hkind]
  dsimp only
  rw [heqSp]
  simp only [ite_eq_left hfit]
  unfold cubeSum
  -- the eq table at a cube point is the indicator of x0's point
  have hg0 : ∀ b : Fin (stgN P0 0) → Bool,
      stgTabK U hbij (atLog P (incElog I G.bLogN 0)) cs lw 1 (fun i => (bit (b i) : K)) (.eq (w.take lw) 0)
        = if b = bs then 1 else 0 := by
    intro b
    have hlen : (w.take lw).length = lw := by rw [List.length_take]; omega
    show (if 0 + (w.take lw).length ≤ lw then Block.selK lw 1 (fun i => (bit (b i) : K)) *
        eqPoly (fun a : Fin (w.take lw).length => (((w.take lw).getD a Fp2.zero).toK U))
          (fun a : Fin (w.take lw).length => Block.xrK lw (fun i => (bit (b i) : K)) (0 + a)) else 0) = _
    rw [ite_eq_left (by omega)]
    have hsel : Block.selK lw 1 (fun i => (bit (b i) : K)) = 1 - bit (b ⟨lw, by omega⟩) := by
      unfold Block.selK Block.yeK
      rw [Finset.prod_range_one, Nat.add_zero, xg_bitv b lw (by omega)]
    rw [hsel, eqPoly_bits _ (fun a => ProtocolClassify.mb lw x0 a) (fun a => if h : a < stgN P0 0 then b ⟨a, h⟩ else false)
      (fun a => ((w.take lw).getD a Fp2.zero).toK U) (fun a => Block.xrK lw (fun i => (bit (b i) : K)) (0 + a))
      (fun a ha => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), ← List.getD_eq_getElem?_getD]
        rw [hw, stgWords_getD_toK U hbij y0 a (by omega)])
      (fun a ha => by
        unfold Block.xrK
        rw [zero_add, ite_eq_left (by omega), xg_bitv b a (by omega), dite_eq_left (by omega)])]
    by_cases hb : b = bs
    · subst hb
      have hl : (bs ⟨lw, by omega⟩) = false := by simp [hbs]
      rw [hl, ite_eq_left, ite_eq_left rfl]
      · simp [bit]
      · intro a ha
        rw [dite_eq_left (by omega)]
        simp [hbs, show a < lw by omega]
    · rw [ite_eq_right hb]
      by_cases ha : ∀ a, a < (w.take lw).length → ProtocolClassify.mb lw x0 a = (if h : a < stgN P0 0 then b ⟨a, h⟩ else false)
      · have hl : b ⟨lw, by omega⟩ = true := by
          by_contra hl
          apply hb
          funext i
          by_cases hi : i.val < lw
          · have := ha i.val (by omega)
            rw [dite_eq_left i.isLt] at this
            simp [hbs, hi, ← this]
          · have hil : i = ⟨lw, by omega⟩ := Fin.ext (by have h1 : i.val < lw + 1 := lt_of_lt_of_eq i.isLt hN; show i.val = lw; omega)
            rw [hil]
            simp only [hbs, lt_irrefl, decide_false, Bool.false_and]
            simpa using hl
        rw [hl]
        simp [bit]
      · rw [ite_eq_right ha, mul_zero]
  -- the point's readers
  have hxr : ∀ a, a < lw → Block.xrK lw (fun i => (bit (bs i) : K)) a = bit (ProtocolClassify.mb lw x0 a) := by
    intro a ha
    unfold Block.xrK
    rw [ite_eq_left ha, xg_bitv _ a (by omega)]
    simp [hbs, ha]
  have hsel : Block.selK lw 1 (fun i => (bit (bs i) : K)) = 1 := by
    unfold Block.selK Block.yeK
    rw [Finset.prod_range_one, Nat.add_zero, xg_bitv _ lw (by omega)]
    simp [bit, hbs]
  have hcm : Block.cmK lw 1 (fun i => (bit (bs i) : K)) 0 = 0 := by
    unfold Block.cmK Block.yeK
    rw [Nat.add_zero, xg_bitv _ lw (by omega)]
    simp [bit, hbs]
  -- the support table at x0's point is one
  have hg1 : stgTabK U hbij (atLog P (incElog I G.bLogN 0)) cs lw 1 (fun i => (bit (bs i) : K))
      (.pub (supp I.tokens I.inEpWords)) = 1 := by
    show (if (supp I.tokens I.inEpWords).length = 2 ^ lw then Block.selK lw 1 (fun i => (bit (bs i) : K)) *
        mleAt (fun b' : Fin lw → Bool => ((supp I.tokens I.inEpWords).getD (msbIndex lw b') Fp2.zero).toK U)
          (fun a : Fin lw => Block.xrK lw (fun i => (bit (bs i) : K)) a) else 0) = 1
    have hx : (fun a : Fin lw => Block.xrK lw (fun i => (bit (bs i) : K)) a)
        = fun a => bit (msbBits lw x0 a) := by
      funext a
      rw [hxr a a.isLt, mb_eq_msbBits]
    rw [hx, mleAt_bit, msbIndex_msbBits lw x0 hx0w]
    have hz : (supp I.tokens I.inEpWords).getD x0 Fp2.zero = Fp2.one := by
      simp [supp, List.getD_eq_getElem?_getD, hx0, hT]
    rw [hz, Fp2.toK_one, ite_eq_left (by rw [hsuppl, hlw, hpow]), hsel, one_mul]
  -- the endpoint table at x0's point is the matrix entry
  have hep' : (atLog P (incElog I G.bLogN 0)).endpointLogN = 8 := by
    show incElog I G.bLogN 0 = 8
    unfold incElog; rw [ite_eq_left rfl, hep]
  have hg3 : stgTabK U hbij (atLog P (incElog I G.bLogN 0)) cs lw 1 (fun i => (bit (bs i) : K))
      (.priv ⟨.inp, [(0, Fp2.one)], lw, rhoC 0 lw, G.epDataRows, 0⟩)
      = XI v ⟨x0 / 2 ^ 8, hR⟩ ⟨x0 % 2 ^ 8, by have := Nat.mod_lt x0 (Nat.two_pow_pos 8); omega⟩ :=
    (hepX v _).trans (ssh_endClaim_bool U hbij hU _ 8 hep' Rr 256 (XI v) lw 1 hN _ lw G.epDataRows x0 rfl
      (by omega) (by omega) hx0w hR hxr hsel hcm)
  -- the token table at x0's point is the `A_in` token plane at `msbBits 12 x0`
  have hlwle : lw ≤ I.tiLog := by omega
  have hbs' : (fun i : Fin (stgN P0 0) => (bit (bs i) : K))
      = fun i => (bit (cptS lw (fun a : Fin lw => ProtocolClassify.mb lw x0 a) i) : K) := by
    funext i
    by_cases hi : i.val < lw
    · simp [hbs, cptS, hi]
    · simp [hbs, cptS, hi]
  have hg2 : stgTabK U hbij (atLog P (incElog I G.bLogN 0)) cs lw 1 (fun i => (bit (bs i) : K))
      (.priv ⟨.a, [(L0.aOff incA_TOK, Fp2.one)], L0.aLog.getD incA_TOK 0,
        fixedC (List.replicate (I.tiLog - lw) Fp2.zero) ++ rhoC 0 lw, L0.aMaskBase + 2 * (L0.prefixA 0 + 0), 0⟩)
      = stgPlK U tag h64 lc h Q eC rA iA (L0.aOff incA_TOK) 12 v (msbBits 12 x0) := by
    rw [hbs']
    refine (stgTabK_priv_cptS U hbij hU (atLog P (incElog I G.bLogN 0)) cs rA lc Q
      (stgIOX tag h64 lc h Q eC rA iA v) hlc0 lw _ hN _ (fun _ => rfl) (List.cons_ne_nil _ _)
      (by show 0 < I.tiLog; omega)
      (by show (fixedC (List.replicate (I.tiLog - lw) Fp2.zero) ++ rhoC 0 lw).length = I.tiLog
          simp [rhoC, fixedC]; omega)
      (by exact hrl)
      (by
        intro c hc w' hw'
        rcases List.mem_append.mp hc with hc | hc
        · simp only [fixedC, List.mem_map, List.mem_replicate] at hc
          obtain ⟨a, ⟨-, rfl⟩, rfl⟩ := hc
          have he := Block.Coord.fixed.inj hw'
          subst he
          exact Fp2.canon_zero
        · simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw')).trans ?_
    refine (privZ_slog U lc rA Q _ _ ⟨.a, [(L0.aOff incA_TOK, Fp2.one)], 12, [], 0, 0⟩ (by rfl)
      (by show I.tiLog = 12; exact hti) _).trans ?_
    rw [privZ_mleF U (atLog P (incElog I G.bLogN 0)) lc rA Q _ hlc0 _ (List.cons_ne_nil _ _) (by norm_num)]
    have hz : (fun a : Fin 12 => Block.ptK U (Block.xrK lw (fun i : Fin (stgN P0 0) =>
          (bit (cptS lw (fun a : Fin lw => ProtocolClassify.mb lw x0 a) i) : K)))
          (fixedC (List.replicate (I.tiLog - lw) Fp2.zero) ++ rhoC 0 lw) a.val)
        = fun a => (bit (msbBits 12 x0 a) : K) := by
      funext a
      have ha := a.isLt
      rw [ptK_fixZ_rho U _ (I.tiLog - lw) lw a.val (by omega)]
      by_cases ham : a.val < I.tiLog - lw
      · rw [ite_eq_left ham]
        have hb : msbBits 12 x0 a = false := by
          unfold msbBits
          have hd : x0 / 2 ^ (12 - 1 - a.val) = 0 :=
            Nat.div_eq_of_lt (lt_of_lt_of_le hx0w (Nat.pow_le_pow_right (by norm_num) (by omega)))
          rw [hd]
          simp
        rw [hb]
        simp [bit]
      · rw [ite_eq_right ham, xrK_cptS lw _ (a.val - (I.tiLog - lw)) (by omega) (by omega)]
        show (bit (ProtocolClassify.mb lw x0 (a.val - (I.tiLog - lw))) : K) = bit (msbBits 12 x0 a)
        unfold ProtocolClassify.mb msbBits
        have he : lw - 1 - (a.val - (I.tiLog - lw)) = 12 - 1 - a.val := by omega
        rw [he]
    show mleAt _ (fun a : Fin 12 => _) = _
    rw [hz, mleAt_bit]
    rfl
  rw [Finset.sum_eq_single bs]
  · simp only [polyK, tabs, restTabs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [hg0, ite_eq_left rfl, hg1, hg2, hg3, one_mul, one_mul]
  · intro b _ hb
    simp only [polyK, tabs, restTabs, List.map_cons, List.map_nil, List.getD_cons_zero]
    rw [hg0, ite_eq_right hb, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end Phi

/-! ## 4. SIC_QZC and SIC_TZC on J -/

section Vals

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **SIC_QZC'S TABLES AT `(b, 0)` ARE J'S LAYOUT'S FIELDS** (W16R2's `shdQzcR_vals_w16`; the `B_in` table is J's plane
`0` by `jcsi_bin_row`). -/
theorem jcsiQzcR_vals (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA rA rH iH : ℕ) (hrA : rA = 41)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw Lq → Block.ZClaim → K)
    (w : StgVw Lq)
    (ch : List Fp2) (_hl : ch.length = 15) (_hch : ∀ a ∈ ch, a.Canon)
    (hti : Vi.pub.tiLog = 12) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19) (hGb : Vi.geo.bLogN = 14)
    (hlc : ∀ cx, 0 < (Vi.bp cx).logCols) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hv : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    {N : ℕ} (hN : N = 13) (b : Fin 12 → Bool) :
    let cs := stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w
    let L := jcsiLay U tag h64 P Vi.pub Epad iA xJ pos w hv hV htok hcq
    let ω := incChalOf U ch
    shdQzcR U hbij Vi ch cs N b 0 = L.supp b ∧ shdQzcR U hbij Vi ch cs N b 1 = L.u0 b
      ∧ shdQzcR U hbij Vi ch cs N b 2 = L.pt b ∧ shdQzcR U hbij Vi ch cs N b 3 = L.kap b
      ∧ shdQzcR U hbij Vi ch cs N b 4 = L.cq ω b ∧ shdQzcR U hbij Vi ch cs N b 5 = L.tok b
      ∧ shdQzcR U hbij Vi ch cs N b 6
          = (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w).1 b
      ∧ shdQzcR U hbij Vi ch cs N b 7 = L.bq ω b := by
  intro cs L ω
  subst hrA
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
  · have g7' : shdQzcR U hbij Vi ch cs N b 7 = stgTabK U hbij P' cs 12 1 x
        (.priv ⟨.out, [(0, Fp2.one)], 19, rhoC 5 12 ++ fixedC cx.rEmb, G.bInRow, 0⟩) := by
      rw [g7, hbIn, hti, htB]
    have e7 : stgTabK U hbij P' cs 12 1 x (.priv ⟨.out, [(0, Fp2.one)], 19, rhoC 5 12 ++ fixedC cx.rEmb, G.bInRow, 0⟩)
        = mleAt (fun c => jXv xJ pos w (msbIndex 7 (fun i : Fin 7 => b ⟨5 + i.val, by omega⟩) * 4096
            + msbIndex 12 c)) (fun c : Fin 12 => (cx.rEmb.getD c.val Fp2.zero).toK U) :=
      jcsi_bin_row U hbij hU (jXv xJ pos w) P' hN b cx.rEmb G.bInRow
    have hlow : msbIndex 7 (fun i : Fin 7 => b ⟨5 + i.val, by omega⟩) = msbIndex 12 b % 128 := by
      rw [← funext (bits7_low b)]
      exact msbIndex_msbBits 7 (msbIndex 12 b % 128) (lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num))
    have hrK : (fun c : Fin 12 => (cx.rEmb.getD c.val Fp2.zero).toK U) = ω.2 := by
      funext c'
      show ((ch.drop 3).getD c'.val Fp2.zero).toK U = (ch.getD (3 + c'.val) Fp2.zero).toK U
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    rw [g7', e7, hlow, hrK]
    rfl

/-- **SIC_TZC'S TABLES AT `(c, 0)` ARE J'S LAYOUT'S FIELDS** (W16R2's `shdTzcR_vals_w16`, with `hEmb`, `hVV`). -/
theorem jcsiTzcR_vals (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA rA rH iH : ℕ) (hrA : rA = 41)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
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
    let L := jcsiLay U tag h64 P Vi.pub Epad iA xJ pos w hv hV htok hcq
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
      fold ω.1.1.1 ω.1.1.2 (tTup (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos w) ω.2 ⟨msbIndex 17 c, h⟩)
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

/-- **SIC_QZC'S AND SIC_TZC'S CONCLUSIONS FROM THEIR DEFINE POLYNOMIALS VANISHING, ON J** (W16R2's `shd_inc_qt_w16`;
`hIO1` by `jcsi_ioDeg`). -/
theorem jcsi_inc_qt (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA rA rH iH : ℕ) (hrA : rA = 41)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw Lq → Block.ZClaim → K)
    (Rr : ℕ) (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z) (w : StgVw Lq)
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
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd1 1 (stgWords U hbij y) = 0)
    (hz2 : ∀ y : Fin (P0.draws 2) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd2 2 (stgWords U hbij y) = 0) :
    QzcHolds (incQ (jcsiLay U tag h64 P Vi.pub Epad iA xJ pos w hv hV htok hcq) (incChalOf U ch)
        (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w))
      (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
      ((jcsiLay U tag h64 P Vi.pub Epad iA xJ pos w hv hV htok hcq).g (incChalOf U ch))
      (jcsiLay U tag h64 P Vi.pub Epad iA xJ pos w hv hV htok hcq).bos
    ∧ TzcHolds (incT (jcsiLay U tag h64 P Vi.pub Epad iA xJ pos w hv hV htok hcq) (incChalOf U ch)
        (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)) (incChalOf U ch).1.2 := by
  have hN1 : stgN P0 1 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vi.pub.tiLog + 1 = 13; omega
  have hN2 : stgN P0 2 = 18 := by unfold stgN; rw [stg_slotShape hP]; show Vi.pub.vocLog + 1 = 18; omega
  have hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) (jCsIOI U jcsEv xJ pos epX) :=
    jcsi_ioDeg U hbij hU xJ pos Vi.geo.bLogN epX Rr 8 256 XI hepX (IncPrivIO1 Vi.pub)
      (fun p hp hcm => absurd (hp.1.symm.trans hcm) (by decide))
  have hq := inc_qzc_clauses U hbij hU tag h64 P0 Vi ch hch hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (jCsIOI U jcsEv xJ pos epX) w hlt hIO1 hd1 hhd1 hz1 12 hti
  have ht := inc_tzc_clauses U hbij hU tag h64 P0 Vi ch hch hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (jCsIOI U jcsEv xJ pos epX) w hlt hd2 hhd2 hz2 17 hvoc
  have hvq := fun b => jcsiQzcR_vals U hbij tag h64 hU P Vi Epad iA rA rH iH hrA xJ pos epX w ch hl hch
    hti htB hbIn hGb hlc hkap hv hV htok hcq hN1 b
  have hvt := fun c => jcsiTzcR_vals U hbij tag h64 hU P Vi Epad iA rA rH iH hrA xJ pos
    (jCsIOI U jcsEv xJ pos epX) w ch hl hch hvoc hGb hlc hns hVV hEmb hv hV htok hcq hN2 c
  refine ⟨qzcHolds_of_vals _ _ _
    (fun b j => shdQzcR U hbij Vi ch (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (stgN P0 1) b j)
    ((kI Vi.pub.bos).toK U) ((incCtx Vi.pub ch).gEmb.toK U)
    (fun b => (hvq b).1) (fun b => (hvq b).2.1) (fun b => (hvq b).2.2.1) (fun b => (hvq b).2.2.2.1)
    (fun b => (hvq b).2.2.2.2.1) (fun b => (hvq b).2.2.2.2.2.1) (fun b => (hvq b).2.2.2.2.2.2.1)
    (fun b => (hvq b).2.2.2.2.2.2.2) (kI_nat_toK U _ hbos) (gEmb_toK U Vi.pub ch) (fun b => hq b), ?_⟩
  exact tzcHolds_of_vals _ _ _
    (fun c j => shdTzcR U hbij Vi ch (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (stgN P0 2) c j)
    (fun c => (hvt c).1) (fun c => (hvt c).2.1) (fun c => (hvt c).2.2.1) (fun c => (hvt c).2.2.2) (fun c => ht c)

end Vals

/-! ## 5. The head reading, the join, and `InSat` at a non-doomed IN-C reading on J -/

section Head

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **At a reading, J's token plane at the head's view is the one at `τ`'s view** (J's `shdIncDataKW16_tok_head`). -/
theorem jcsiDataK_tok_head (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (hdrLen : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs) (t : shieldS0.Tok) :
    (jcsiDataK U tag h64 P I Epad hdrLen xJ pos
        (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))).tok t
      = (jcsiDataK U tag h64 P I Epad hdrLen xJ pos (stgVw absOf Lg τ)).tok t := by
  simp only [jcsiDataK, stgPlK]
  rw [stgIOX_head tag h64 _ _ _ _ _ hdrLen hdrLen (by omega) key domain Pof bgaOf absOf G Lg τ hdr core ch rs hrd]

/-- **At a reading, J's matrix at the head's view is the one at `τ`'s view**, J's root before the head's end. -/
theorem jcsi_jXv_head (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos hdrLen : ℕ)
    (hpos : pos < hdrLen + 4) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs) :
    jXv xJ pos
        (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = jXv xJ pos (stgVw absOf Lg τ) := by
  obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 15 hdrLen bgaOf G τ hdr core ch rs hrd
  rw [← h1]
  exact vw_take absOf Lg (hdrLen + 4) (hdrLen + 4) le_rfl _ (vwLoc_jXv xJ pos (hdrLen + 4) hpos) τ

/-- **The join, on J** (J's `shd_inSat_join_w16`): a good lookup of J's projected data at a view, with the BOS and
template facts and the token plane the token words `tokW`, is `InSat` of `tokW` and J's `B_in` words at `msbBits 12 i`. -/
theorem jcsi_inSat_join (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (v : StgVw Lq)
    (tokW : shieldS0.Tok → GF)
    (hgood : InGood (jcsiData U tag h64 P I Epad iA xJ pos v))
    (hb : ∀ t : shieldS0.Tok, (t : ℕ) = 0 → (jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t = ((P.bos : ℕ) : K))
    (ht : ∀ t : shieldS0.Tok, P.isT t = true →
      (jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t = ((P.kap t : ℕ) : K))
    (htk : ∀ t : shieldS0.Tok, (jcsiDataK U tag h64 P I Epad iA xJ pos v).tok t = algebraMap GF K (tokW t)) :
    InSat P tokW (fun p => (jcsiData U tag h64 P I Epad iA xJ pos v).X p.1 (msbBits 12 p.2.val)) := by
  have htw : (fun t => (jcsiData U tag h64 P I Epad iA xJ pos v).tok t) = tokW := by
    funext t
    rw [jcsiData_proj_tok, htk t, Exec.Block.Join.W16.piB_alg]
  have hsat := in_inSat P 12 (tagEmb : GF) (fun t => (jcsiData U tag h64 P I Epad iA xJ pos v).tok t)
    (fun t c => (jcsiData U tag h64 P I Epad iA xJ pos v).X t c) Epad
    (fun j => (jcsiData U tag h64 P I Epad iA xJ pos v).m j) (fun i => msbBits 12 i.val) hE hgood
    (fun t h0 => by
      show (jcsiData U tag h64 P I Epad iA xJ pos v).tok t = _
      rw [jcsiData_proj_tok, hb t h0, lay_natCast_alg, Exec.Block.Join.W16.piB_alg])
    (fun t hi => by
      show (jcsiData U tag h64 P I Epad iA xJ pos v).tok t = _
      rw [jcsiData_proj_tok, ht t hi, lay_natCast_alg, Exec.Block.Join.W16.piB_alg])
  rw [htw] at hsat
  exact hsat

/-- **(c) An alive head LogUp state is a good lookup** of J's projected data at its view (J's
`shd_inGood_of_lu_w16`). -/
theorem jcsi_inGood_of_lu [Fintype K] [DecidableEq K] (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0)
    (hPV : P.Valid) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (hdrLen eI : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (absOf : QB Lq → Option (List UInt8))
    (lg : List (QB Lq × Dig)) (tr : List (TItem × Dig))
    (hlu : (stgLkSqV 15 hdrLen eI absOf (jcsi_ΛI U tag h64 P I Epad hdrLen xJ pos)).St lg tr []) :
    InGood (jcsiData U tag h64 P I Epad hdrLen xJ pos (stgVw absOf lg tr)) := by
  by_contra hbad
  exact jcsi_not_lk_nil U tag h64 P I Epad hdrLen xJ pos (stgVw absOf lg tr) hPV hbad hlu

end Head

section Rd

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **(b) SIC_QZC's define polynomial vanishing gives the BOS and template facts** of the token plane, on J (J's
`shd_bt_rd_w16`). -/
theorem jcsi_bt_rd (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0)
    (P0 : Block.BlockParams) (Vi : IncV) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (hdrLen rH : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw Lq → Block.ZClaim → K)
    (Rr : ℕ) (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z) (w : StgVw Lq)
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
        (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd1 1 (stgWords U hbij y) = 0)
    (hz2 : ∀ y : Fin (P0.draws 2) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd2 2 (stgWords U hbij y) = 0) :
    (∀ t : shieldS0.Tok, (t : ℕ) = 0 →
        (jcsiDataK U tag h64 P Vi.pub Epad hdrLen xJ pos w).tok t = ((P.bos : ℕ) : K))
      ∧ (∀ t : shieldS0.Tok, P.isT t = true →
        (jcsiDataK U tag h64 P Vi.pub Epad hdrLen xJ pos w).tok t = ((P.kap t : ℕ) : K)) := by
  obtain ⟨hq, -⟩ := jcsi_inc_qt U hbij tag h64 hU P P0 Vi Epad hdrLen 41 rH (hdrLen + 4 + 15) rfl xJ pos epX Rr XI
    hepX w ch hl hch hP hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hd1 hd2 hhd1 hhd2 hz1 hz2
  exact jcsiLay_bosTmpl U tag h64 P Vi.pub Epad hdrLen xJ pos w hvP hV htok hcq hbosP hTP hkP
    (incBosTmpl_of_qzc (RingHom.id K) _ _ (incChalOf U ch) _ hq)

/-- **(a) INC-00's define polynomial vanishing: the `A_in` token plane at every token position is the input endpoint's
entry, hence the token word**, on J (J's `shd_tok_rd_w16`). -/
theorem jcsi_tok_rd (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (tag : MTag) (h64 : 64 ≤ Lq) (P0 : Block.BlockParams)
    (Vi : IncV) (ch : List Fp2) (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch))) (hdrLen rH : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw Lq → Block.ZClaim → K)
    (Rr : ℕ) (hRr : 0 < Rr) (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z) (w : StgVw Lq) (hlt : Vi.pub.lt ≤ ogStage.lc)
    (hrl : 0 < (Vi.bp (incCtx Vi.pub ch)).logCols)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hti : Vi.pub.tiLog = 12) (hlw8 : clog2 Vi.pub.inEpWords = 8) (htok : Vi.pub.tokens = 128)
    (hGb : Vi.geo.bLogN = 14) (tokW : shieldS0.Tok → GF)
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < Rr) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI w ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokW t))
    (hz0 : ∀ y : Fin (P0.draws 0) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) [] 0 (stgWords U hbij y) = 0) :
    ∀ t : shieldS0.Tok, stgPlK U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 hdrLen
      ((incLay Vi.pub 14).aOff incA_TOK) 12 w (msbBits 12 t.val) = algebraMap GF K (tokW t) := by
  intro t
  have ht : t.val < 128 := t.isLt
  have hinw : Vi.pub.inEpWords = 256 := by rw [← hpow, hlw8]; norm_num
  have hR : t.val / 2 ^ 8 < Rr := by rw [Nat.div_eq_of_lt (by omega)]; exact hRr
  have h0 := hz0 (fun a => (bit (ProtocolClassify.mb (clog2 Vi.pub.inEpWords) t.val a) : K))
  rw [jcsi_inc0_Φ_tok U hbij tag h64 hU P0 Vi ch hP ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
      hdrLen (hdrLen + 4 + 15) xJ pos epX Rr XI hepX w hlt (by decide) hrl hep hpow hti hlw8
      t.val (by rw [htok]; exact ht) (by rw [hinw]; omega) hR, hXI t hR] at h0
  rw [← hGb]
  exact (sub_eq_zero.mp h0).symm

end Rd

/-! ## 6. `InSat` at a non-doomed reading and the doom, on J -/

section Sat

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`InSat` AT A READING WHERE THE DRAWING DEFINE STATES AND THE LOGUP STATE ARE ALIVE, ON J** (J's
`shd_inSat_rd_w16`): the endpoint's token words `tokW` and J's `B_in` words at the head's view. -/
theorem jcsi_inSat_rd (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0)
    (hPV : P.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (n0 hdrLen rH Rr : ℕ) (hRr : 0 < Rr)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw Lq → Block.ZClaim → K)
    (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K) (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z)
    (hIOl : VwLoc (hdrLen + (7 + 15)) (jCsIOI U jcsEv xJ pos epX))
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
          (jCsIOI U jcsEv xJ pos epX)) sshDgI k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) [])
    (hlu : (stgLkSqV 15 hdrLen eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (jcsi_ΛI U tag h64 P Vi.pub Epad hdrLen xJ pos)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)) []) :
    InSat P tokW (fun p => (jcsiData U tag h64 P Vi.pub Epad hdrLen xJ pos
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val)) := by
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
        (jCsIOI U jcsEv xJ pos epX)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
      (Fp2.zero, Fp2.zero, Fp2.zero) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 :=
    fun k hk hdk => stg_inc_def_zero_al key domain hs Lq hL U hbij tag h64 P0 Vi n0 hdrLen
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH _ hIOl G lg τ hdr core ch rs hrd (hP ch) (hgt ch)
      (hgeom ch) k (hmem k hk hdk) (hal k (hmem k hk hdk))
  obtain ⟨hbK, htK⟩ := jcsi_bt_rd U hbij hU tag h64 P P0 Vi Epad hdrLen rH xJ pos epX Rr XI hepX
    (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) ch hl hch (hP ch) hti hvoc
    htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP
    ((rs.take 1).map Block.SlotRec.draws) ((rs.take 2).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_take]; omega)
    (hz 1 (by norm_num) hd1) (hz 2 (by norm_num) hd2)
  have htokA := jcsi_tok_rd U hbij hU tag h64 P0 Vi ch (hP ch) hdrLen rH xJ pos epX Rr hRr XI hepX
    (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hlt (hlc _) hep hpow hti hlw8
    htok hGb tokW hXI (hz 0 (by norm_num) hd0)
  have hgood := jcsi_inGood_of_lu U tag h64 P hPV Vi.pub Epad hdrLen eI xJ pos
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg _ hlu
  have hTk := jcsiDataK_tok_head U tag h64 P Vi.pub Epad hdrLen xJ pos key domain _ _
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ hdr core ch rs hrd
  exact jcsi_inSat_join U tag h64 P Vi.pub Epad hE hdrLen xJ pos _ tokW hgood
    (fun t h0 => (hTk t).trans (hbK t h0)) (fun t hi => (hTk t).trans (htK t hi)) (fun t => (hTk t).trans (htokA t))

/-- **`hdinX` AT STAGE IN-C, ON J** (J's `shd_hdinX_gen_w16`): on every transcript, if `tokW` are the input endpoint's
entries at the run's view (`hXI`) and `planes` is J's `B_in` reading at every reading's head view (`hpl`), then
`¬ InSat P tokW planes` is stage IN-C's doom (`StgDoomAtV` at `sshΦIC … (jCsIOI …)` and `jcsi_ΛI`). -/
theorem jcsi_hdinX_gen (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0)
    (hPV : P.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (n0 hdrLen rA rH Rr : ℕ) (hrA : rA = 41) (hRr : 0 < Rr)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw Lq → Block.ZClaim → K)
    (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K) (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z)
    (hIOl : VwLoc (hdrLen + (7 + 15)) (jCsIOI U jcsEv xJ pos epX))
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
      ∀ p : shieldS0.Pos, planes p = (jcsiData U tag h64 P Vi.pub Epad hdrLen xJ pos
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val))
    (hnot : ¬ InSat P tokW planes) :
    StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      hostOf (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) F
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ pos epX))
      sshDgI eI (jcsi_ΛI U tag h64 P Vi.pub Epad hdrLen xJ pos) G lg τ := by
  subst hrA
  intro hdr core ch rs hrd
  by_contra hnd
  have hal : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
        (jCsIOI U jcsEv xJ pos epX)) sshDgI k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) [] := by
    intro k hk
    by_contra h
    exact hnd (Or.inl ⟨k, hk, h⟩)
  have hlu : (stgLkSqV 15 hdrLen eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (jcsi_ΛI U tag h64 P Vi.pub Epad hdrLen xJ pos)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)) [] := by
    by_contra h
    exact hnd (Or.inr (Or.inl h))
  apply hnot
  have hpe : planes = fun p => (jcsiData U tag h64 P Vi.pub Epad hdrLen xJ pos
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val) :=
    funext (hpl hdr core ch rs hrd)
  rw [hpe]
  exact jcsi_inSat_rd key domain hs Lq hL U hbij hU tag h64 P hPV P0 Vi Epad hE n0 hdrLen rH Rr hRr xJ pos epX XI
    hepX hIOl hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq
    hbosP hTP hkP hep hpow hlw8 G lg τ eI tokW hXI hdr core ch rs hrd hal hlu

end Sat

/-! ## 7. IN-C's relation on J (`jcsInRel`, S1) refused gives the doom -/

section Rel

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **The stage's reading of `B_in` is `jcsInRel`'s plane**: at the installed column map `jcsPix0` and projection
`piB`, J's plane `0` is IN-C's `B_in` reading (`jcsiData`'s `X` at `msbBits 12 i`) wherever the view's matrix is `X`. -/
theorem jcsi_tie (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (v : StgVw Lq) (X : ℕ → K) (hX : jXv xJ pos v = X) :
    jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 X 0
      = fun p => (jcsiData U tag h64 P I Epad iA xJ pos v).X p.1 (msbBits 12 p.2.val) := by
  funext p
  have hi : p.2.val < 2 ^ 12 := by
    have h1 : p.2.val < 3072 := p.2.isLt
    omega
  rw [jcsiData_proj_X]
  show Exec.Block.Join.W16.piB K (X (0 * ZK60.J.width + jcsPix0 p))
    = Exec.Block.Join.W16.piB K (jXv xJ pos v (p.1.val * 4096 + msbIndex 12 (msbBits 12 p.2.val)))
  rw [msbIndex_msbBits 12 p.2.val hi, hX, jcsPix0_eq, zero_mul, zero_add]

variable [Fintype K] [DecidableEq K]

/-- **IN-C'S DOOM FROM A REFUSED `jcsInRel`, ON J** (S3's conclusion): at the installed reading (`π := piB`,
`pix0 := jcsPix0`), if the token words `tokX G` are the input endpoint matrix's entries at the view (`hXI`; W16R2
derives this from the endpoint's closeness `CloseIn`, ruling (c), named here), the view's matrix is J's matrix (`hX`,
S4) and J's root lies before IN-C's root operations (`hpos`), a refused `jcsInRel` dooms every IN-C reading at `τ`
(`StgDoomAtV` at `sshΦIC … (jCsIOI U jcsEv xJ pos epX)` and `jcsi_ΛI`). -/
theorem jcsi_doom_of_not_rel (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 hdrLen rA rH Rr : ℕ) (hrA : rA = 41) (hRr : 0 < Rr)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hpos : pos < hdrLen + 4)
    (epX : StgVw Lq → Block.ZClaim → K) (hepL : VwLoc (hdrLen + (7 + 15)) epX)
    (XI : StgVw Lq → Fin Rr → Fin (2 ^ 8 + 256) → K) (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (eI : ℕ) (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (tokX : (QB Lq → Dig) → shieldS0.Tok → GF) (X : (QB Lq → Dig) → ℕ → K)
    -- the token words are the endpoint matrix's entries at the view (W16R2: from `CloseIn`, ruling (c))
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < Rr) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩
        = algebraMap GF K (tokX G t))
    -- the view's matrix is J's matrix (S4)
    (hX : jXv xJ pos (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) = X G)
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 tokX X G) :
    StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      hostOf (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) F
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ pos epX))
      sshDgI eI (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad hdrLen xJ pos) G lg τ :=
  jcsi_hdinX_gen key domain hs Lq hL U hbij hU tag h64 Rp.inp hPV P0 Vi Epad hE n0 hdrLen rA rH Rr hrA hRr xJ pos epX
    XI hepX (vwLoc_jCsIOI U jcsEv xJ pos (hdrLen + (7 + 15)) (by omega) epX hepL) hP hgt hgeom hsl hd0 hd1 hd2 hti
    hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hostOf F eI G lg τ
    (tokX G) (jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 (X G) 0) hXI
    (fun hdr core ch rs hrd p => congrFun (jcsi_tie U tag h64 Rp.inp Vi.pub Epad hdrLen xJ pos _ (X G)
      ((jcsi_jXv_head xJ pos hdrLen hpos key domain _ _ (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ hdr
        core ch rs hrd).trans hX)) p)
    hnot

end Rel

/-! ## 8. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- The fixture's IN-C public data: `128` tokens, `V = 2`, BOS `1`, no template. -/
def jcsiFixI : IncPub := ⟨128, 0, 0, 2, 1, 0, fun _ => false, fun _ => 0, 0, 8, zeroDig, id⟩

/-- The fixture's input tables (`jcsoRp`'s: `V = 2`, BOS `1`, zero embedding) are valid (`InPublic.Valid`). -/
theorem jcsi_fixP_valid : (jcsoRp 1).inp.Valid :=
  ⟨by decide, by show 2 ≤ 2 ^ 17; norm_num, by decide,
    fun _ _ => by show Block.i16 (0 : ℤ); unfold Block.i16; norm_num, fun _ => by show 0 < 2; norm_num,
    by decide⟩

/-- **The LogUp entrant's doom is inhabited at a concrete J reading**: with J's words constantly `1` and the padded
embedding table zero, no position's `B_in` row is a table row, so the empty IN-C LogUp state is already doomed
(`jcsi_not_lk_nil`), over the base field. -/
theorem jcsi_lu_bad (v : StgVw 64) :
    ¬ jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0 v [] := by
  refine jcsi_not_lk_nil (0 : GF) MTag.legacy le_rfl _ _ _ 0 _ 0 v jcsi_fixP_valid ?_
  intro h
  obtain ⟨j, -, hX, -⟩ := h ⟨0, by decide⟩
  have e1 : Exec.Block.Join.W16.piB GF (1 : GF) = 0 := congrFun hX (fun _ => false)
  have e2 : Exec.Block.Join.W16.piB GF (algebraMap GF GF 1) = 1 := Exec.Block.Join.W16.piB_alg 1
  rw [map_one] at e2
  exact one_ne_zero (e2.symm.trans e1)

/-- **The LogUp round bound, evaluated below `1`**: from a doomed IN-C LogUp state at most `shdP_eI = 2^19` of the
`|K|` challenges escape (`jcsi_lu_rbr`), and `2^19/|K| < 1` over every extension of the base field. -/
theorem jcsi_lu_bound_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] :
    ((shdP_eI : ℕ) : ℝ≥0∞) / Fintype.card K < 1 := by
  have hK : shdP_eI < Fintype.card K := by
    have hgf : Fintype.card GF ≤ Fintype.card K :=
      Fintype.card_le_of_injective _ (algebraMap GF K).injective
    have hgP : Fintype.card GF = gP := ZMod.card gP
    have he : shdP_eI = 2 ^ 19 := rfl
    unfold gP at hgP
    omega
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- The component's non-vacuity (gate convention): at a concrete J reading over the base field the IN-C LogUp entrant
is doomed (the bad event the cover's LogUp clause starts from is inhabited), and its round bound `2^19/|K|`
evaluates below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := StgVw 64
  premises v :=
    ¬ jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0 v []
  honestAccepts _ := ((shdP_eI : ℕ) : ℝ≥0∞) / Fintype.card GF < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => [], []), jcsi_lu_bad _, jcsi_lu_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat
