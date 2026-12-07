/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 6: **more W16R2 stage lemmas below the IN-C cover,
generic in the column extractor** (FINDING J7c-2; each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged):

* `stgΦBC_sa_evalTG` (`RunStgShieldIncZS`): a standalone define polynomial with no `eq` table is its table side's
  cube sum;
* **`ssh_inc0_Φ_boolG`** (`RunStgShieldDzPhi`): INC-00's define polynomial at a word past the tokens is the input
  endpoint's claim;
* **`stg_inc_def_zero_alG`** (`RunStgShieldInXRun`): an alive define state at a reading makes IN-C's define polynomial
  vanish at every draw;
* `ShdIncSumAtG` (`RunStgShieldIncJoin`), `shd_incSum_of_lscG` (`RunStgShieldIncSum`): the sum facts at the extracted
  helpers.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the zero helper family satisfies both sum facts (they are
satisfiable), while a family whose `u` has one nonzero value fails `Σ u = 0` (failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBaseA

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape (ClassifyRunPublicP)
open scoped ENNReal

/-! ## 1. Standalone define polynomials -/

section Sa

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

open Classical in
/-- **A STANDALONE DEFINE POLYNOMIAL WITH NO `eq` TABLE IS ITS TABLE SIDE'S CUBE SUM.** -/
theorem stgΦBC_sa_evalTG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (elog : ℕ → ℕ) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k n e sdeg : ℕ)
    (hIOd : StgCsIODeg U hbij (elog k) pOk csIO)
    (hhd : hd.length = k)
    (hkind : P.kind k = .standalone) (hsh : Block.slotShape P k = (n, e, sdeg))
    (w : List Fp2) (tabs : List Block.Tab) (poly : List Fp2 → Fp2)
    (hdef : P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ w = .ok ⟨tabs, poly, []⟩)
    (hok : ∀ t ∈ tabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ tabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyK : (ℕ → K) → K)
    (hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (poly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDeg : ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyK (fun idx => g idx x))) :
    stgΦBC U hbij P0 P elog (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd k w
      = if tabsFit n tabs then
          cubeSum (fun x : Fin (stgN P0 k) → K => polyK (fun idx =>
            (tabs.map (stgTabK U hbij (StageV.atLog P (elog k))
              (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD idx 0))
        else 0 := by
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  have htake : (hd ++ [w]).take k = hd := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hgetD : (hd ++ [w]).getD k [] = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hhd]
  have hdef' : (StageV.atLog P (elog k)).define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [w]).take k⟩
      ((hd ++ [w]).getD k []) = .ok ⟨tabs, poly, []⟩ := by
    rw [htake, hgetD]; exact hdef
  obtain ⟨heqSp, hdegSp⟩ := stgSpT_eval_and_degG U hbij hU xE P0 (StageV.atLog P (elog k)) hP
    lc h Q eC rA rH iA iH pOk csIO v hlc hIOd bga (hd ++ [w]) k n e sdeg hsh _ _ _ hdef' hok hcan
    polyK hpK hpDeg
  have hsp : stgSpTC U hbij P0 P elog cs bga (hd ++ [w]) k
      = stgSpT U hbij P0 (StageV.atLog P (elog k)) cs bga (hd ++ [w]) k := rfl
  have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpTC U hbij P0 P elog cs bga (hd ++ [w]) k)
      ∧ ∀ hk ∈ ([] : List (ℕ × Fp2)), IndDegLE (Block.slotShape P0 hk.1).2.2
          (stgSpTC U hbij P0 P elog cs bga (hd ++ [w]) hk.1) :=
    ⟨hdegSp, fun _ hm => absurd hm List.not_mem_nil⟩
  unfold stgΦBC
  rw [hdef]
  dsimp only
  rw [ite_eq_left hguard, hkind]
  dsimp only
  rw [hsp, heqSp]
  by_cases hfit : tabsFit n tabs
  · simp only [hfit, ↓reduceIte]
    rfl
  · simp only [hfit, ↓reduceIte]
    unfold cubeSum; simp

end Sa

/-! ## 2. INC-00 past the tokens -/

section Dz

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ} (xE : ColEx L)

/-- **INC-00'S DEFINE POLYNOMIAL AT THE BITS OF A WORD PAST THE TOKENS IS THE INPUT ENDPOINT'S CLAIM AT THAT WORD'S
CUBE POINT** (main bits `x0`'s, extension bit `0`). -/
theorem ssh_inc0_Φ_boolG (hU : U ^ 2 = algebraMap GF K 7) (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch))) (lc h Q eC rA rH iA iH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L) (hlc : Vi.pub.lt ≤ lc)
    (hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) csIO)
    (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords) (x0 : ℕ) (hT : Vi.pub.tokens ≤ x0)
    (hx0 : x0 < Vi.pub.inEpWords) :
    stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
        (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) (Fp2.zero, Fp2.zero, Fp2.zero) [] 0
        (stgWords U hbij (fun a : Fin (P0.draws 0) => (bit (mb (clog2 Vi.pub.inEpWords) x0 a) : K)))
      = csIO v .inp (Block.buildClaim (atLog (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN 0))
          ⟨.inp, [(0, Fp2.one)], clog2 Vi.pub.inEpWords, rhoC 0 (clog2 Vi.pub.inEpWords), Vi.geo.epDataRows, 0⟩
          (Block.claimPoint ⟨.inp, [(0, Fp2.one)], clog2 Vi.pub.inEpWords, rhoC 0 (clog2 Vi.pub.inEpWords),
              Vi.geo.epDataRows, 0⟩
            ((stgWords U hbij (fun i : Fin (stgN P0 0) =>
              (bit (decide (i.val < clog2 Vi.pub.inEpWords) && mb (clog2 Vi.pub.inEpWords) x0 i) : K))).take
              (clog2 Vi.pub.inEpWords)))
          (Block.oneMinusProd ((stgWords U hbij (fun i : Fin (stgN P0 0) =>
              (bit (decide (i.val < clog2 Vi.pub.inEpWords) && mb (clog2 Vi.pub.inEpWords) x0 i) : K))).drop
              (clog2 Vi.pub.inEpWords)))
          (Block.maskCoef ((stgWords U hbij (fun i : Fin (stgN P0 0) =>
              (bit (decide (i.val < clog2 Vi.pub.inEpWords) && mb (clog2 Vi.pub.inEpWords) x0 i) : K))).drop
              (clog2 Vi.pub.inEpWords)) 0) Fp2.zero) := by
  -- the slot's data
  set I := Vi.pub with hI
  set G := Vi.geo with hG
  set P := Vi.bp (incCtx I ch) with hPdef
  set lw := clog2 I.inEpWords with hlw
  set L0 := incLay I G.bLogN with hL0
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  set y0 : Fin (P0.draws 0) → K := fun a => bit (mb lw x0 a) with hy0
  set w := stgWords U hbij y0 with hw
  set bs : Fin (stgN P0 0) → Bool := fun i => decide (i.val < lw) && mb lw x0 i with hbs
  have hdraws : P0.draws 0 = lw := by rw [hP.1]; rfl
  have hN : stgN P0 0 = lw + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have hwl : w.length = lw := by rw [hw, stgWords_length, hdraws]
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
  obtain ⟨heqSp, hdeg⟩ := stgSpT_eval_and_degG U hbij hU xE P0 (atLog P (incElog I G.bLogN 0)) hP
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
    rw [hsel, eqPoly_bits _ (fun a => mb lw x0 a) (fun a => if h : a < stgN P0 0 then b ⟨a, h⟩ else false)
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
      by_cases ha : ∀ a, a < (w.take lw).length → mb lw x0 a = (if h : a < stgN P0 0 then b ⟨a, h⟩ else false)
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
  -- the support table at x0's point is zero
  have hg1 : stgTabK U hbij (atLog P (incElog I G.bLogN 0)) cs lw 1 (fun i => (bit (bs i) : K))
      (.pub (supp I.tokens I.inEpWords)) = 0 := by
    show (if (supp I.tokens I.inEpWords).length = 2 ^ lw then Block.selK lw 1 (fun i => (bit (bs i) : K)) *
        mleAt (fun b' : Fin lw → Bool => ((supp I.tokens I.inEpWords).getD (msbIndex lw b') Fp2.zero).toK U)
          (fun a : Fin lw => Block.xrK lw (fun i => (bit (bs i) : K)) a) else 0) = 0
    have hx : (fun a : Fin lw => Block.xrK lw (fun i => (bit (bs i) : K)) a)
        = fun a => bit (msbBits lw x0 a) := by
      funext a
      unfold Block.xrK
      rw [ite_eq_left a.isLt, xg_bitv bs a (by omega)]
      simp [hbs, a.isLt, mb_eq_msbBits]
    have hx0w : x0 < 2 ^ lw := by rw [hlw, hpow]; exact hx0
    rw [hx, mleAt_bit, msbIndex_msbBits lw x0 hx0w]
    have hz : (supp I.tokens I.inEpWords).getD x0 Fp2.zero = Fp2.zero := by
      simp [supp, List.getD_eq_getElem?_getD, hx0, Nat.not_lt.mpr hT]
    rw [hz, Fp2.toK_zero]
    split_ifs <;> simp
  rw [Finset.sum_eq_single bs]
  · simp only [polyK, tabs, restTabs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [hg0, ite_eq_left rfl, hg1]
    simp only [zero_mul, sub_zero, one_mul]
    rfl
  · intro b _ hb
    simp only [polyK, tabs, restTabs, List.map_cons, List.map_nil, List.getD_cons_zero]
    rw [hg0, ite_eq_right hb, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end Dz

/-! ## 3. An alive define state at a reading -/

section Zero

variable {K : Type} [Field K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **AN ALIVE DEFINE STATE AT A READING: STAGE IN-C'S DEFINE POLYNOMIAL VANISHES AT EVERY DRAW**, over the claims at
`τ`'s view (`stg_inc_def_zero` with the reading's alive state in place of the run-level entrant). -/
theorem stg_inc_def_zero_alG (xE : ColEx Lq)
    (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      G τ hdr core ch rs)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (k : ℕ) (hk : k ∈ stgDrawing P0)
    (hal : (stgDefSqV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) []) :
    ∀ y : Fin (P0.draws k) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
      (Fp2.zero, Fp2.zero, Fp2.zero) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := by
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← hP.2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  have hz := stg_def_zero_of_alive key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI G lg τ
    hdr core ch rs hrd hP hgeom hgt k hkl.le hal
  obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
  obtain ⟨h1, -⟩ := stg_rd_def key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs hrd hgt k q hq
  have hcsv : stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
            ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))))
      = stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) := by
    rw [← h1]
    exact vw_take _ lg (hdrLen + (7 + 15)) _ (by unfold stgDefPos; omega) _
      (vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) _ (by omega) (by omega) csIO hIOl) τ
  intro y
  rw [← hcsv]
  exact hz y

end Zero

/-! ## 4. The sum facts -/

section SumAt

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}

/-- **The two sum facts at `τ`'s view** (defined, not assumed): the `H` opening's value-0 LogUp sum claim
`Σ h_q − Σ h_tab + Σ u = 0` and SIC_ZS's `Σ u = 0`, at the helpers read as the `H_in` planes (`shdIncHdG`). -/
def ShdIncSumAtG (U : K) (xE : ColEx Lq) (I : IncPub) (rH iH : ℕ) (w : StgVw Lq) : Prop :=
  IncSum (shdIncHdG U xE I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
    ∧ ∑ j, (shdIncHdG U xE I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w).2.2 j = 0

end SumAt

section Sum

open ZK60.Exec.Block ZK60.Exec.Block.Join

variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)

/-- **`IncSum` from the `H` opening's value-0 LogUp sum claim** at `shdIncHdG`'s matrix. -/
theorem shd_incSum_of_lscG (hU : U ^ 2 = algebraMap GF K 7) (I : IncPub) (hti : I.tiLog = 12)
    (hvoc : I.vocLog = 17) (hlt : I.lt = 12) (rH iH : ℕ) (w : StgVw Lq)
    (h : claimSem U rH ogStage.lc ogStage.Q (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)
      (incLay I 14).logupSumClaim = 0) :
    IncSum (shdIncHdG U xE I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) := by
  rw [shd_lsc_sem U hU I hti hvoc hlt ogStage.lc rH ogStage.Q rfl] at h
  exact h

end Sum

/-! ## 5. Non-vacuity -/

/-- **The failure control's helper family fails `Σ u = 0`**: a constant-`1` `u` sums to `4096 ≠ 0` in the base field. -/
theorem sum_one_ne : (∑ _j : Fin 12 → Bool, (1 : GF)) ≠ 0 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  intro h0
  have hc : Fintype.card (Fin 12 → Bool) = 4096 := by simp
  rw [hc] at h0
  have hdvd : gP ∣ 4096 := (ZMod.natCast_eq_zero_iff 4096 gP).mp h0
  have hle : gP ≤ 4096 := Nat.le_of_dvd (by norm_num) hdvd
  norm_num [gP] at hle

/-- Premises (failure control): the helper family whose `u` is constantly `1` fails the second sum fact. Honest: the
zero helper family satisfies both sum facts (`IncSum` and `Σ u = 0`), so the facts are satisfiable. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (∑ _j : Fin 12 → Bool, (1 : GF)) ≠ 0
  honestAccepts _ := IncSum (K := GF) ((fun _ => 0, fun _ => 0, fun _ => 0) : IncHelpers GF 12 17 12)
    ∧ (∑ _j : Fin 12 → Bool, (0 : GF)) = 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), sum_one_ne, by unfold IncSum; simp, by simp⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
