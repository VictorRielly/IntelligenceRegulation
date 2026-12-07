/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 8: **`InCSat`'s reading and doom sections generic in the
column extractor** (FINDING J7c-2; `InCSat` sections 5 to 7, each twin its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx Lq`, proofs unchanged):

* `jcsiDataK_tok_headG`, `jcsi_jXv_headG`, `jcsi_inSat_joinG`, `jcsi_inGood_of_luG`: the head-view facts and the join;
* `jcsi_bt_rdG`, `jcsi_tok_rdG`, **`jcsi_inSat_rdG`**, **`jcsi_hdinX_genG`**: a failing `InSat` of the endpoint's token
  words and J's plane `0` at a reading's head view dooms every IN-C reading (`StgDoomAtV` at `SWExt.sshΦICG xE …` and
  `SWLam.jcsi_ΛIG xE …`);
* `jcsi_tieG`, **`jcsi_doom_of_not_relG`**: at the installed reading a refused `jcsInRel` dooms every IN-C reading,
  given `hXI` (the token words are the endpoint matrix's entries at the view), `hX` and `hpos` as in v1.

At S the instance is `xE := SWExt.cxS …` (salted single-query leaf); at v1 `xE := SWExt.cxV1 …` gives back the v1
statements (`SWLam`'s cross-checks).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the salted extractor, the view a reading of the empty log
produces dooms the IN-C LogUp entrant (`SWLam.jcsi_lu_badS`, the bad event the doom lemmas start from is inhabited), and
the round bound `2^19/|K|` evaluates below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSatA

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatB

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure ZK60.Lib.SegmentRun.JRunSoundClosure.Stages
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg jcsi_bin_row)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatA
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open scoped ENNReal

/-! ## 5. The head reading, the join, and `InSat` at a non-doomed IN-C reading on J -/

section Head

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **At a reading, J's token plane at the head's view is the one at `τ`'s view** (J's `shdIncDataKW16_tok_head`). -/
theorem jcsiDataK_tok_headG (U : K) (xE : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (hdrLen : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (key : Option Dig) (domain : List UInt8)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8)) (G : QB Lq → Dig) (Lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 15 hdrLen bgaOf G τ hdr core ch rs) (t : shieldS0.Tok) :
    (jcsiDataKG U xE P I Epad hdrLen xJ pos
        (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))).tok t
      = (jcsiDataKG U xE P I Epad hdrLen xJ pos (stgVw absOf Lg τ)).tok t := by
  simp only [jcsiDataKG, stgPlKG]
  rw [stgIOXG_head xE _ _ _ _ _ hdrLen hdrLen (by omega) key domain Pof bgaOf absOf G Lg τ hdr core ch rs hrd]

/-- **At a reading, J's matrix at the head's view is the one at `τ`'s view**, J's root before the head's end. -/
theorem jcsi_jXv_headG (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos hdrLen : ℕ)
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
theorem jcsi_inSat_joinG (U : K) (xE : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin P.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (P.emb j i : GF))
    (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (v : StgVw Lq)
    (tokW : shieldS0.Tok → GF)
    (hgood : InGood (jcsiDataG U xE P I Epad iA xJ pos v))
    (hb : ∀ t : shieldS0.Tok, (t : ℕ) = 0 → (jcsiDataKG U xE P I Epad iA xJ pos v).tok t = ((P.bos : ℕ) : K))
    (ht : ∀ t : shieldS0.Tok, P.isT t = true →
      (jcsiDataKG U xE P I Epad iA xJ pos v).tok t = ((P.kap t : ℕ) : K))
    (htk : ∀ t : shieldS0.Tok, (jcsiDataKG U xE P I Epad iA xJ pos v).tok t = algebraMap GF K (tokW t)) :
    InSat P tokW (fun p => (jcsiDataG U xE P I Epad iA xJ pos v).X p.1 (msbBits 12 p.2.val)) := by
  have htw : (fun t => (jcsiDataG U xE P I Epad iA xJ pos v).tok t) = tokW := by
    funext t
    rw [jcsiData_proj_tokG, htk t, Exec.Block.Join.W16.piB_alg]
  have hsat := in_inSat P 12 (tagEmb : GF) (fun t => (jcsiDataG U xE P I Epad iA xJ pos v).tok t)
    (fun t c => (jcsiDataG U xE P I Epad iA xJ pos v).X t c) Epad
    (fun j => (jcsiDataG U xE P I Epad iA xJ pos v).m j) (fun i => msbBits 12 i.val) hE hgood
    (fun t h0 => by
      show (jcsiDataG U xE P I Epad iA xJ pos v).tok t = _
      rw [jcsiData_proj_tokG, hb t h0, lay_natCast_alg, Exec.Block.Join.W16.piB_alg])
    (fun t hi => by
      show (jcsiDataG U xE P I Epad iA xJ pos v).tok t = _
      rw [jcsiData_proj_tokG, ht t hi, lay_natCast_alg, Exec.Block.Join.W16.piB_alg])
  rw [htw] at hsat
  exact hsat

/-- **(c) An alive head LogUp state is a good lookup** of J's projected data at its view (J's
`shd_inGood_of_lu_w16`). -/
theorem jcsi_inGood_of_luG [Fintype K] [DecidableEq K] (U : K) (xE : ColEx Lq) (P : InPublic shieldS0)
    (hPV : P.Valid) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (hdrLen eI : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (absOf : QB Lq → Option (List UInt8))
    (lg : List (QB Lq × Dig)) (tr : List (TItem × Dig))
    (hlu : (stgLkSqV 15 hdrLen eI absOf (jcsi_ΛIG U xE P I Epad hdrLen xJ pos)).St lg tr []) :
    InGood (jcsiDataG U xE P I Epad hdrLen xJ pos (stgVw absOf lg tr)) := by
  by_contra hbad
  exact jcsi_not_lk_nilG U xE P I Epad hdrLen xJ pos (stgVw absOf lg tr) hPV hbad hlu

end Head

section Rd

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **(b) SIC_QZC's define polynomial vanishing gives the BOS and template facts** of the token plane, on J (J's
`shd_bt_rd_w16`). -/
theorem jcsi_bt_rdG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (xE : ColEx Lq) (P : InPublic shieldS0)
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
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd1 1 (stgWords U hbij y) = 0)
    (hz2 : ∀ y : Fin (P0.draws 2) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd2 2 (stgWords U hbij y) = 0) :
    (∀ t : shieldS0.Tok, (t : ℕ) = 0 →
        (jcsiDataKG U xE P Vi.pub Epad hdrLen xJ pos w).tok t = ((P.bos : ℕ) : K))
      ∧ (∀ t : shieldS0.Tok, P.isT t = true →
        (jcsiDataKG U xE P Vi.pub Epad hdrLen xJ pos w).tok t = ((P.kap t : ℕ) : K)) := by
  obtain ⟨hq, -⟩ := jcsi_inc_qtG U hbij xE hU P P0 Vi Epad hdrLen 41 rH (hdrLen + 4 + 15) rfl xJ pos epX Rr XI
    hepX w ch hl hch hP hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hd1 hd2 hhd1 hhd2 hz1 hz2
  exact jcsiLay_bosTmplG U xE P Vi.pub Epad hdrLen xJ pos w hvP hV htok hcq hbosP hTP hkP
    (incBosTmpl_of_qzc (RingHom.id K) _ _ (incChalOf U ch) _ hq)

/-- **(a) INC-00's define polynomial vanishing: the `A_in` token plane at every token position is the input endpoint's
entry, hence the token word**, on J (J's `shd_tok_rd_w16`). -/
theorem jcsi_tok_rdG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (xE : ColEx Lq) (P0 : Block.BlockParams)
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
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) [] 0 (stgWords U hbij y) = 0) :
    ∀ t : shieldS0.Tok, stgPlKG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 hdrLen
      ((incLay Vi.pub 14).aOff incA_TOK) 12 w (msbBits 12 t.val) = algebraMap GF K (tokW t) := by
  intro t
  have ht : t.val < 128 := t.isLt
  have hinw : Vi.pub.inEpWords = 256 := by rw [← hpow, hlw8]; norm_num
  have hR : t.val / 2 ^ 8 < Rr := by rw [Nat.div_eq_of_lt (by omega)]; exact hRr
  have h0 := hz0 (fun a => (bit (ProtocolClassify.mb (clog2 Vi.pub.inEpWords) t.val a) : K))
  rw [jcsi_inc0_Φ_tokG U hbij xE hU P0 Vi ch hP ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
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
theorem jcsi_inSat_rdG (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx Lq) (P : InPublic shieldS0)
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
        (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
          (jCsIOI U jcsEv xJ pos epX)) sshDgI k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) [])
    (hlu : (stgLkSqV 15 hdrLen eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (jcsi_ΛIG U xE P Vi.pub Epad hdrLen xJ pos)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)) []) :
    InSat P tokW (fun p => (jcsiDataG U xE P Vi.pub Epad hdrLen xJ pos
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
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH hdrLen (hdrLen + 4 + 15)
        (jCsIOI U jcsEv xJ pos epX)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
      (Fp2.zero, Fp2.zero, Fp2.zero) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 :=
    fun k hk hdk => stg_inc_def_zero_alG key domain hs Lq hL U hbij xE P0 Vi n0 hdrLen
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH _ hIOl G lg τ hdr core ch rs hrd (hP ch) (hgt ch)
      (hgeom ch) k (hmem k hk hdk) (hal k (hmem k hk hdk))
  obtain ⟨hbK, htK⟩ := jcsi_bt_rdG U hbij hU xE P P0 Vi Epad hdrLen rH xJ pos epX Rr XI hepX
    (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) ch hl hch (hP ch) hti hvoc
    htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP
    ((rs.take 1).map Block.SlotRec.draws) ((rs.take 2).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_take]; omega)
    (hz 1 (by norm_num) hd1) (hz 2 (by norm_num) hd2)
  have htokA := jcsi_tok_rdG U hbij hU xE P0 Vi ch (hP ch) hdrLen rH xJ pos epX Rr hRr XI hepX
    (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hlt (hlc _) hep hpow hti hlw8
    htok hGb tokW hXI (hz 0 (by norm_num) hd0)
  have hgood := jcsi_inGood_of_luG U xE P hPV Vi.pub Epad hdrLen eI xJ pos
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg _ hlu
  have hTk := jcsiDataK_tok_headG U xE P Vi.pub Epad hdrLen xJ pos key domain _ _
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ hdr core ch rs hrd
  exact jcsi_inSat_joinG U xE P Vi.pub Epad hE hdrLen xJ pos _ tokW hgood
    (fun t h0 => (hTk t).trans (hbK t h0)) (fun t hi => (hTk t).trans (htK t hi)) (fun t => (hTk t).trans (htokA t))

/-- **`hdinX` AT STAGE IN-C, ON J** (J's `shd_hdinX_gen_w16`): on every transcript, if `tokW` are the input endpoint's
entries at the run's view (`hXI`) and `planes` is J's `B_in` reading at every reading's head view (`hpl`), then
`¬ InSat P tokW planes` is stage IN-C's doom (`StgDoomAtV` at `sshΦICG … (jCsIOI …)` and `jcsi_ΛIG`). -/
theorem jcsi_hdinX_genG (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx Lq) (P : InPublic shieldS0)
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
      ∀ p : shieldS0.Pos, planes p = (jcsiDataG U xE P Vi.pub Epad hdrLen xJ pos
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val))
    (hnot : ¬ InSat P tokW planes) :
    StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      hostOf (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) F
      (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ pos epX))
      sshDgI eI (jcsi_ΛIG U xE P Vi.pub Epad hdrLen xJ pos) G lg τ := by
  subst hrA
  intro hdr core ch rs hrd
  by_contra hnd
  have hal : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
        (jCsIOI U jcsEv xJ pos epX)) sshDgI k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) [] := by
    intro k hk
    by_contra h
    exact hnd (Or.inl ⟨k, hk, h⟩)
  have hlu : (stgLkSqV 15 hdrLen eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (jcsi_ΛIG U xE P Vi.pub Epad hdrLen xJ pos)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)) [] := by
    by_contra h
    exact hnd (Or.inr (Or.inl h))
  apply hnot
  have hpe : planes = fun p => (jcsiDataG U xE P Vi.pub Epad hdrLen xJ pos
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ Block.rootOpsA (Vi.bp (incCtx Vi.pub ch)) core)))).X p.1 (msbBits 12 p.2.val) :=
    funext (hpl hdr core ch rs hrd)
  rw [hpe]
  exact jcsi_inSat_rdG key domain hs Lq hL U hbij hU xE P hPV P0 Vi Epad hE n0 hdrLen rH Rr hRr xJ pos epX XI
    hepX hIOl hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq
    hbosP hTP hkP hep hpow hlw8 G lg τ eI tokW hXI hdr core ch rs hrd hal hlu

end Sat

/-! ## 7. IN-C's relation on J (`jcsInRel`, S1) refused gives the doom -/

section Rel

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **The stage's reading of `B_in` is `jcsInRel`'s plane**: at the installed column map `jcsPix0` and projection
`piB`, J's plane `0` is IN-C's `B_in` reading (`jcsiDataG`'s `X` at `msbBits 12 i`) wherever the view's matrix is `X`. -/
theorem jcsi_tieG (U : K) (xE : ColEx Lq) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (v : StgVw Lq) (X : ℕ → K) (hX : jXv xJ pos v = X) :
    jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 X 0
      = fun p => (jcsiDataG U xE P I Epad iA xJ pos v).X p.1 (msbBits 12 p.2.val) := by
  funext p
  have hi : p.2.val < 2 ^ 12 := by
    have h1 : p.2.val < 3072 := p.2.isLt
    omega
  rw [jcsiData_proj_XG]
  show Exec.Block.Join.W16.piB K (X (0 * ZK60.J.width + jcsPix0 p))
    = Exec.Block.Join.W16.piB K (jXv xJ pos v (p.1.val * 4096 + msbIndex 12 (msbBits 12 p.2.val)))
  rw [msbIndex_msbBits 12 p.2.val hi, hX, jcsPix0_eq, zero_mul, zero_add]

variable [Fintype K] [DecidableEq K]

/-- **IN-C'S DOOM FROM A REFUSED `jcsInRel`, ON J** (S3's conclusion): at the installed reading (`π := piB`,
`pix0 := jcsPix0`), if the token words `tokX G` are the input endpoint matrix's entries at the view (`hXI`; W16R2
derives this from the endpoint's closeness `CloseIn`, ruling (c), named here), the view's matrix is J's matrix (`hX`,
S4) and J's root lies before IN-C's root operations (`hpos`), a refused `jcsInRel` dooms every IN-C reading at `τ`
(`StgDoomAtV` at `sshΦICG … (jCsIOI U jcsEv xJ pos epX)` and `jcsi_ΛIG`). -/
theorem jcsi_doom_of_not_relG (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx Lq)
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
      (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ pos epX))
      sshDgI eI (jcsi_ΛIG U xE Rp.inp Vi.pub Epad hdrLen xJ pos) G lg τ :=
  jcsi_hdinX_genG key domain hs Lq hL U hbij hU xE Rp.inp hPV P0 Vi Epad hE n0 hdrLen rA rH Rr hrA hRr xJ pos epX
    XI hepX (vwLoc_jCsIOI U jcsEv xJ pos (hdrLen + (7 + 15)) (by omega) epX hepL) hP hgt hgeom hsl hd0 hd1 hd2 hti
    hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hostOf F eI G lg τ
    (tokX G) (jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 (X G) 0) hXI
    (fun hdr core ch rs hrd p => congrFun (jcsi_tieG U xE Rp.inp Vi.pub Epad hdrLen xJ pos _ (X G)
      ((jcsi_jXv_headG xJ pos hdrLen hpos key domain _ _ (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ hdr
        core ch rs hrd).trans hX)) p)
    hnot

end Rel

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- Premises: at the salted extractor, the view of the empty log and transcript (as `stgVw` builds it) dooms the IN-C
LogUp entrant. Honest: the LogUp round bound `2^19/|K|` evaluates below `1` over the base field. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Option (List UInt8)
  premises absOf :=
    ¬ jcsi_ΛIG (K := GF) 0 (cxS MTag.legacy 64 le_rfl) (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0
      (stgVw absOf [] []) []
  honestAccepts _ := ((shdP_eI : ℕ) : ℝ≥0∞) / Fintype.card GF < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => none, jcsi_lu_badS _, jcsi_lu_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatB
