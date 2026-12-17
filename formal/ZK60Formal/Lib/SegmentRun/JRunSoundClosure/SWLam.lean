/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 4: **IN-C's LogUp data and predicate `Λ` generic in the
column extractor.**

FINDING J7c-2: the v1 IN-C stack reads the stage's `A_in` table through v1's two-query leaf. This file restates the
bottom of that stack with the column extractor `cx : SWExt.ColEx Lq` a parameter (each twin is its v1 original's name
with `G` appended, the pair `tag h64` replaced by `cx`):

* the stage matrix and planes: **`stgIOXG`**, **`stgPlBG`**, **`stgPlKG`**, `stgPlBG_eq_piB`, `stgIOXG_base`,
  **`stgPlKG_eq_alg`**, `stgIOXG_loc`, **`stgIOXG_head`** (the v1 originals in `RunStgShieldIOLink`, `RunStgShieldLu`,
  `RunStgShieldLuK`, `RunStgShieldLuBase`, `RunStgShieldIncJoin`, `RunStgShieldInXRun`);
* `InCSat`'s sections 1 and 2: **`jcsiDataG`**, **`jcsiDataKG`**, **`jcsi_ΛIG`** (the LogUp predicate `Λ` of the
  IN-C windows), `jcsi_lu_rbrG`, `jcsi_inGood_projG`, `jcsiDataK_vid_injectiveG`, `jcsiDataK_tokG`,
  **`jcsi_not_lk_nilG`**, the cube layout **`jcsiLayG`** and `jcsiLay_bosTmplG`;
* v1 cross-checks at `SWExt.cxV1`: **`stgIOXG_v1`**, `stgPlKG_v1`, `stgPlBG_v1`, `jcsiDataG_v1`, `jcsiDataKG_v1`,
  **`jcsi_ΛIG_v1`** (each by `rfl`); S's `Λ` is `jcsi_ΛIG` at `SWExt.cxS`.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the salted extractor `cxS`, a concrete J reading's IN-C
LogUp entrant is doomed (J's words constantly `1`, the embedding table zero), and the round bound `2^19/|K|` evaluates
below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWExt

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg jcsi_bin_row)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open scoped ENNReal

/-! ## 0. The stage matrix and planes, generic in the extractor -/

section Mat

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} (cx : ColEx L)

/-- The message rows decoded from the matrix extracted for the root at view position `i` (`stgCsvG`'s reading). -/
noncomputable def stgIOXG (lc h Q e r i : ℕ) (v : StgVw L) : Fin r → Fin (2 ^ lc + Q) → K :=
  decodeRows (encGL (K := K) lc h Q) e (uxG cx h r (v.1 i) (Block.absAt v.2 i))

end Mat

section Pl

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- Base-projected stage plane at `(off, log)` from the matrix extracted at view position `i` (`stgIOXG` + `planeZ` +
`piB`). -/
noncomputable def stgPlBG {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (cx : ColEx Lq) (lc h Q e rows i off log : ℕ)
    (v : StgVw Lq) (b : Fin log → Bool) : GF :=
  Exec.Block.Join.W16.piB K
    (Exec.Block.Join.planeZ U lc rows Q (stgIOXG cx lc h Q e rows i v)
      ⟨.a, [(off, Fp2.one)], log, [], 0, 0⟩ b)

/-- The stage plane at `(off, log)` of the matrix extracted at view position `i`, BEFORE the base projection
(`stgPlBG` is `piB` of it). -/
noncomputable def stgPlKG (U : K) (cx : ColEx Lq) (lc h Q e rows i off log : ℕ)
    (v : StgVw Lq) (b : Fin log → Bool) : K :=
  Exec.Block.Join.planeZ U lc rows Q (stgIOXG cx lc h Q e rows i v) ⟨.a, [(off, Fp2.one)], log, [], 0, 0⟩ b

theorem stgPlBG_eq_piB (U : K) (cx : ColEx Lq) (lc h Q e rows i off log : ℕ)
    (v : StgVw Lq) (b : Fin log → Bool) :
    stgPlBG U cx lc h Q e rows i off log v b
      = Exec.Block.Join.W16.piB K (stgPlKG U cx lc h Q e rows i off log v b) :=
  rfl

/-- **Every entry of the matrix a stage reads at a view is a base value** (within the unique-decoding radius). -/
theorem stgIOXG_base (cx : ColEx Lq) (lc h Q e rows i : ℕ) (hlc : lc ≤ 32) (hh : h ≤ 32)
    (he : 2 * e < 2 ^ h - (2 ^ lc + Q - 1)) (v : StgVw Lq) (r : Fin rows) (t : Fin (2 ^ lc + Q)) :
    ∃ g : GF, stgIOXG (K := K) cx lc h Q e rows i v r t = algebraMap GF K g := by
  have hext : RowFormExt (lagForm (Nat.two_pow_pos lc) (rootFp_isPrimitiveRoot (k := lc) hlc)) (RWL (K := K) lc) := by
    rw [RWL_of_le lc hlc]
    exact lagForm_ext _ _
  unfold stgIOXG uxG
  exact Exec.Block.Join.decodeRows_base (Exec.Block.Join.ptsB h) (Exec.Block.Join.ptsB_injective h hh) _ (RWL lc)
    hext (Nat.two_pow_pos lc) e he _ r t

/-- **The unprojected stage plane is the embedded projected one.** -/
theorem stgPlKG_eq_alg (U : K) (cx : ColEx Lq) (lc h Q e rows i off log : ℕ) (hlc : lc ≤ 32)
    (hh : h ≤ 32) (he : 2 * e < 2 ^ h - (2 ^ lc + Q - 1)) (v : StgVw Lq) (b : Fin log → Bool) :
    stgPlKG U cx lc h Q e rows i off log v b
      = algebraMap GF K (stgPlBG U cx lc h Q e rows i off log v b) := by
  have hmem : stgPlKG U cx lc h Q e rows i off log v b ∈ Exec.Block.Join.baseR K := by
    refine Exec.Block.Join.planeZ_base U lc rows Q _ (fun r t => ?_)
      (⟨.a, [(off, Fp2.one)], log, [], 0, 0⟩ : Block.Priv) (fun sc hsc => ?_) b
    · obtain ⟨g, hg⟩ := stgIOXG_base (K := K) cx lc h Q e rows i hlc hh he v r t
      exact ⟨g, hg.symm⟩
    · simp only [List.mem_singleton] at hsc
      subst hsc
      rw [Fp2.toK_one]
      exact (Exec.Block.Join.baseR K).one_mem
  obtain ⟨g, hg⟩ := hmem
  rw [stgPlBG_eq_piB, ← hg, Exec.Block.Join.W16.piB_alg]

end Pl

section Loc

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (cx : ColEx Lq)

/-- The matrix extracted at view position `i` reads the view below `n > i`. -/
theorem stgIOXG_loc (lc h Q e r i n : ℕ) (hi : i < n) (v v' : StgVw Lq) (h1 : ∀ j, j < n → v.1 j = v'.1 j)
    (h2 : v.2.take n = v'.2.take n) :
    stgIOXG (K := K) cx lc h Q e r i v = stgIOXG cx lc h Q e r i v' := by
  unfold stgIOXG
  rw [h1 i hi, ssh_absAt_eq v.2 v'.2 n i hi h2]

/-- **At a reading, a matrix extracted below the head reads the same at the head's view and at `τ`'s.** -/
theorem stgIOXG_head (lc h Q e r i hdrLen : ℕ) (hi : i < hdrLen + 4) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs) :
    stgIOXG (K := K) cx lc h Q e r i
        (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = stgIOXG cx lc h Q e r i (stgVw absOf Lg τ) := by
  obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 15 hdrLen bgaOf G τ hdr core ch rs hrd
  rw [← h1]
  exact vw_take absOf Lg (hdrLen + 4) (hdrLen + 4) le_rfl _
    (fun v v' e1 e2 => stgIOXG_loc cx lc h Q e r i (hdrLen + 4) hi v v' e1 e2) τ

end Loc

/-! ## 1. Stage IN-C's data on J, the projection, and the LogUp predicate -/

section Data

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **Stage IN-C's data on J, in the base field** (W16R2's `shdIncDataW16` with J's `B_in` reader): the `A_in` token
and multiplicity planes as W16R2's (`A_in` at header index `iA`), and as `B_in`'s row `t` at the column bits `c` J's word
`4096·t + msbIndex c` of plane `0` read at the view, projected by `piB`. -/
noncomputable def jcsiDataG (U : K) (cx : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (v : StgVw Lq) : InData GF shieldS0.Tok (Fin P.V) 12 :=
  inDataOf P 12 (tagEmb : GF)
    (fun t => stgPlBG U cx ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
      ((incLay I 14).aOff incA_TOK) 12 v (msbBits 12 t.val))
    (fun t c => Exec.Block.Join.W16.piB K (jXv xJ pos v (t.val * 4096 + msbIndex 12 c)))
    Epad
    (fun j => stgPlBG U cx ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
      ((incLay I 14).aOff incA_MULT) 17 v (msbBits 17 j.val))

/-- **Stage IN-C's data on J, over `K`**: the token words, J's `B_in` words and the multiplicities unprojected; the
public fields are the images of `jcsiDataG`'s. -/
noncomputable def jcsiDataKG (U : K) (cx : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (v : StgVw Lq) : InData K shieldS0.Tok (Fin P.V) 12 where
  tag := algebraMap GF K (jcsiDataG U cx P I Epad iA xJ pos v).tag
  tok t := stgPlKG U cx ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_TOK) 12 v (msbBits 12 t.val)
  X t c := jXv xJ pos v (t.val * 4096 + msbIndex 12 c)
  cq t := algebraMap GF K ((jcsiDataG U cx P I Epad iA xJ pos v).cq t)
  vid j := algebraMap GF K ((jcsiDataG U cx P I Epad iA xJ pos v).vid j)
  E j c := algebraMap GF K ((jcsiDataG U cx P I Epad iA xJ pos v).E j c)
  ctl j := algebraMap GF K ((jcsiDataG U cx P I Epad iA xJ pos v).ctl j)
  m j := stgPlKG U cx ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_MULT) 17 v (msbBits 17 j.val)

/-- **Stage IN-C's LogUp predicate on J**: `szSt` of the cleared polynomial of the UNPROJECTED data (L63's corrected
`ΛI` at `jcsiDataKG`). -/
noncomputable def jcsi_ΛIG (U : K) (cx : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) : StgVw Lq → List (List UInt8 × K) → Prop :=
  stgLkInG (RingHom.id K) (jcsiDataKG U cx P I Epad iA xJ pos)

variable (U : K) (cx : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
  (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  (pos : ℕ) (v : StgVw Lq)

/-- **`.Rbr` of J's IN-C LogUp sequence at `shdP_eI = 2^19`** (`V ≤ 2^17`). -/
theorem jcsi_lu_rbrG [Fintype K] [DecidableEq K] (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8))
    (hV : P.V ≤ 2 ^ 17) :
    (stgLkSqV 15 hdrLen shdP_eI absOf (jcsi_ΛIG U cx P I Epad iA xJ pos)).Rbr :=
  stgLkInG_rbr (RingHom.id K) hdrLen absOf _ hV

theorem jcsiData_proj_tokG (t : shieldS0.Tok) :
    (jcsiDataG U cx P I Epad iA xJ pos v).tok t
      = Exec.Block.Join.W16.piB K ((jcsiDataKG U cx P I Epad iA xJ pos v).tok t) :=
  rfl

theorem jcsiData_proj_XG (t : shieldS0.Tok) (c : Fin 12 → Bool) :
    (jcsiDataG U cx P I Epad iA xJ pos v).X t c
      = Exec.Block.Join.W16.piB K ((jcsiDataKG U cx P I Epad iA xJ pos v).X t c) :=
  rfl

/-- **A `K`-valued good lookup is a good lookup of the projection** (J's `inGood_proj_w16`): its token words, rows and
classes are base-field images, which `piB` recovers. -/
theorem jcsi_inGood_projG (h : InGood (jcsiDataKG U cx P I Epad iA xJ pos v)) :
    InGood (jcsiDataG U cx P I Epad iA xJ pos v) := by
  intro t
  obtain ⟨j, hid, hX, hc⟩ := h t
  refine ⟨j, ?_, ?_, ?_⟩
  · rw [jcsiData_proj_tokG]
    have e : (jcsiDataKG U cx P I Epad iA xJ pos v).tok t
        = algebraMap GF K ((jcsiDataG U cx P I Epad iA xJ pos v).vid j) := hid.symm
    rw [e, Exec.Block.Join.W16.piB_alg]
  · funext c
    rw [jcsiData_proj_XG]
    have e : (jcsiDataKG U cx P I Epad iA xJ pos v).X t c
        = algebraMap GF K ((jcsiDataG U cx P I Epad iA xJ pos v).E j c) := congrFun hX c
    rw [e, Exec.Block.Join.W16.piB_alg]
  · exact (algebraMap GF K).injective hc

/-- The ids of J's `K`-valued data are distinct (`V ≤ 2^17 < p`). -/
theorem jcsiDataK_vid_injectiveG (hP : P.Valid) :
    Function.Injective (jcsiDataKG U cx P I Epad iA xJ pos v).vid := by
  intro a b hab
  exact inDataOf_vid_injective P hP 12 _ _ _ _ _ ((algebraMap GF K).injective hab)

/-- **J's `A_in` token plane is a base-field value** (`stgPlKG_eq_alg` at the stage geometry, as W16R2's). -/
theorem jcsiDataK_tokG (t : shieldS0.Tok) :
    (jcsiDataKG U cx P I Epad iA xJ pos v).tok t
      = algebraMap GF K ((jcsiDataG U cx P I Epad iA xJ pos v).tok t) :=
  stgPlKG_eq_alg U cx _ _ _ _ _ _ _ _ ogStage_lc_le ogStage_h_le ogStage_radius v _

/-- **`hdinX`'s direction at J's predicate**: a projection that is not a good lookup dooms the LogUp entrant. -/
theorem jcsi_not_lk_nilG [Fintype K] [DecidableEq K] (hP : P.Valid)
    (hbad : ¬ InGood (jcsiDataG U cx P I Epad iA xJ pos v)) :
    ¬ jcsi_ΛIG U cx P I Epad iA xJ pos v [] :=
  not_stgLkInG_nil_of_not_inGood (RingHom.id K) (jcsiDataKG U cx P I Epad iA xJ pos) v hP.V2
    (jcsiDataK_vid_injectiveG U cx P I Epad iA xJ pos v hP)
    (fun hg => hbad (jcsi_inGood_projG U cx P I Epad iA xJ pos v hg))

end Data

/-! ## 2. Stage IN-C's cube layout on J -/

section Lay

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
  (U : K) (cx : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
  (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  (pos : ℕ) (v : StgVw Lq)

/-- **Stage IN-C's cube layout for J's `K`-valued data** (W16R2's `shdIncLayW16`, `bq` reading J's words). -/
noncomputable def jcsiLayG (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1)) :
    IncLayout (RingHom.id K) (jcsiDataKG U cx P I Epad iA xJ pos v) 12 17 where
  pos := fun t => msbBits 12 t.val
  vpos := fun j => msbBits 17 j.val
  pos_inj := shdPos_inj
  vpos_inj := shdVpos_inj hV
  tok := fun b => stgPlKG U cx ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_TOK) 12 v b
  bq := fun ω b => mleAt (fun c => (jcsiDataKG U cx P I Epad iA xJ pos v).X (shdTokOf b) c) ω.2
  supp := fun b => if msbIndex 12 b < I.tokens then 1 else 0
  u0 := fun b => if msbIndex 12 b < 1 then 1 else 0
  pt := fun b => if I.isTemplate (msbIndex 12 b) then 1 else 0
  kap := fun b => ((I.kappa (msbIndex 12 b) : ℕ) : K)
  cq := fun ω b => if I.ctlQ (msbIndex 12 b) then ω.1.1.1 ^ 2 else 0
  g := fun ω => ω.1.1.2 * algebraMap GF K ((tagEmb : ℕ) : GF)
  bos := ((I.bos : ℕ) : K)
  m := fun b => stgPlKG U cx ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA
    ((incLay I 14).aOff incA_MULT) 17 v b
  suppv := fun b => if msbIndex 17 b < I.v then 1 else 0
  tau := fun ω b => if h : msbIndex 17 b < P.V then
      fold ω.1.1.1 ω.1.1.2 (tTup (RingHom.id K) (jcsiDataKG U cx P I Epad iA xJ pos v) ω.2 ⟨msbIndex 17 b, h⟩)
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
    show mleAt (fun c => (jcsiDataKG U cx P I Epad iA xJ pos v).X (shdTokOf (msbBits 12 t.val)) c) ω.2 = _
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
      (tTup (RingHom.id K) (jcsiDataKG U cx P I Epad iA xJ pos v) ω.2 j')) 0 j _
      (msbIndex_msbBits 17 j.val (by omega))

variable (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
  (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))

theorem jcsiLay_posG (t : shieldS0.Tok) :
    (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).pos t = msbBits 12 t.val := rfl

theorem jcsiLay_u0G (b : Fin 12 → Bool) :
    (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).u0 b = if msbIndex 12 b < 1 then 1 else 0 := rfl

theorem jcsiLay_ptG (b : Fin 12 → Bool) :
    (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).pt b = if I.isTemplate (msbIndex 12 b) then 1 else 0 :=
  rfl

theorem jcsiLay_kapG (b : Fin 12 → Bool) :
    (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).kap b = ((I.kappa (msbIndex 12 b) : ℕ) : K) := rfl

theorem jcsiLay_bosG :
    (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).bos = ((I.bos : ℕ) : K) := rfl

/-- **The layout's BOS and template facts are the public data's** (J's `shdIncLayW16_bosTmpl`). -/
theorem jcsiLay_bosTmplG (hbos : I.bos = P.bos) (hT : ∀ t : shieldS0.Tok, I.isTemplate t.val = P.isT t)
    (hk : ∀ t : shieldS0.Tok, I.kappa t.val = P.kap t)
    (h : IncBosTmpl (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq)) :
    (∀ t : shieldS0.Tok, (t : ℕ) = 0 → (jcsiDataKG U cx P I Epad iA xJ pos v).tok t = ((P.bos : ℕ) : K))
      ∧ (∀ t : shieldS0.Tok, P.isT t = true →
        (jcsiDataKG U cx P I Epad iA xJ pos v).tok t = ((P.kap t : ℕ) : K)) := by
  obtain ⟨hb, htm⟩ := h
  refine ⟨fun t h0 => ?_, fun t hi => ?_⟩
  · have ht : t.val < 128 := t.isLt
    have hu : (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).u0
        ((jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).pos t) = 1 := by
      rw [jcsiLay_posG, jcsiLay_u0G, msbIndex_msbBits 12 t.val (by omega)]
      exact ite_eq_left (by omega)
    have e := hb t hu
    rw [jcsiLay_bosG, RingHom.id_apply, hbos] at e
    exact e
  · have ht : t.val < 128 := t.isLt
    have hp : (jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).pt
        ((jcsiLayG U cx P I Epad iA xJ pos v hv hV htok hcq).pos t) = 1 := by
      rw [jcsiLay_posG, jcsiLay_ptG, msbIndex_msbBits 12 t.val (by omega), hT t]
      exact ite_eq_left hi
    have e := htm t hp
    rw [jcsiLay_posG, jcsiLay_kapG, msbIndex_msbBits 12 t.val (by omega), hk t, RingHom.id_apply] at e
    exact e

end Lay

/-! ## 3. v1 cross-checks -/

section V1

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (tag : MTag) (h64 : 64 ≤ Lq)

theorem stgIOXG_v1 (lc h Q e r i : ℕ) :
    stgIOXG (K := K) (cxV1 tag Lq h64) lc h Q e r i = stgIOX tag h64 lc h Q e r i := rfl

theorem stgPlKG_v1 (lc h Q e rows i off log : ℕ) :
    stgPlKG U (cxV1 tag Lq h64) lc h Q e rows i off log = stgPlK U tag h64 lc h Q e rows i off log := rfl

theorem stgPlBG_v1 (lc h Q e rows i off log : ℕ) :
    stgPlBG U (cxV1 tag Lq h64) lc h Q e rows i off log = stgPlB U tag h64 lc h Q e rows i off log := rfl

variable (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)

theorem jcsiDataG_v1 : jcsiDataG U (cxV1 tag Lq h64) P I Epad iA xJ pos = jcsiData U tag h64 P I Epad iA xJ pos := rfl

theorem jcsiDataKG_v1 :
    jcsiDataKG U (cxV1 tag Lq h64) P I Epad iA xJ pos = jcsiDataK U tag h64 P I Epad iA xJ pos := rfl

theorem jcsi_ΛIG_v1 : jcsi_ΛIG U (cxV1 tag Lq h64) P I Epad iA xJ pos = jcsi_ΛI U tag h64 P I Epad iA xJ pos := rfl

end V1

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- **The salted LogUp entrant's doom is inhabited at a concrete J reading**: at the salted extractor, with J's words
constantly `1` and the padded embedding table zero, no position's `B_in` row is a table row, so the empty IN-C LogUp
state is already doomed (`jcsi_not_lk_nilG`). -/
theorem jcsi_lu_badS (v : StgVw 64) :
    ¬ jcsi_ΛIG (K := GF) 0 (cxS MTag.legacy 64 le_rfl) (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0
      v [] := by
  refine jcsi_not_lk_nilG (0 : GF) (cxS MTag.legacy 64 le_rfl) _ _ _ 0 _ 0 v jcsi_fixP_valid ?_
  intro h
  obtain ⟨j, -, hX, -⟩ := h ⟨0, by decide⟩
  have e1 : Exec.Block.Join.W16.piB GF (1 : GF) = 0 := congrFun hX (fun _ => false)
  have e2 : Exec.Block.Join.W16.piB GF (algebraMap GF GF 1) = 1 := Exec.Block.Join.W16.piB_alg 1
  rw [map_one] at e2
  exact one_ne_zero (e2.symm.trans e1)

/-- Premises: at the salted extractor, a concrete J reading's IN-C LogUp entrant is doomed (the bad event the cover's
LogUp clause starts from is inhabited); honest: its round bound `2^19/|K|` evaluates below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := StgVw 64
  premises v :=
    ¬ jcsi_ΛIG (K := GF) 0 (cxS MTag.legacy 64 le_rfl) (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0
      v []
  honestAccepts _ := ((shdP_eI : ℕ) : ℝ≥0∞) / Fintype.card GF < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => [], []), jcsi_lu_badS _, jcsi_lu_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
