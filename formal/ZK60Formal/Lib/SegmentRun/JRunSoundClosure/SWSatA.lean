/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 7: **`InCSat`'s INC-00 and value sections generic in the
column extractor** (FINDING J7c-2; `InCSat` sections 3 and 4, each twin its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx Lq`, proofs unchanged):

* **`jcsi_inc0_Φ_tokG`**: INC-00's define polynomial at a token's bits is the endpoint matrix entry minus the `A_in`
  token plane read through `xE`;
* **`jcsiQzcR_valsG`**, **`jcsiTzcR_valsG`**: the SIC_QZC / SIC_TZC table values at the extracted planes;
* **`jcsi_inc_qtG`**: SIC_QZC's and SIC_TZC's clause facts at the extracted layout.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the salted extractor every stage plane the IN-C data reads
is a base-field value (`stgPlKG_eq_alg`), and the salted LogUp entrant's doom is inhabited (`SWLam.jcsi_lu_badS`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBaseB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatA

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
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open scoped ENNReal

/-! ## 3. INC-00 on J: the `A_in` token plane is the endpoint's entry -/

section Phi

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ} (xE : ColEx L)

/-- **INC-00'S DEFINE POLYNOMIAL AT THE BITS OF A TOKEN POSITION, ON J** (W16R2's `ssh_inc0_Φ_tok` at `jCsIOI`, the
endpoint functional `claimSem` of the endpoint matrix by `hepX`): the input endpoint matrix's entry of the word minus
the `A_in` token plane at the position's twelve bits (stage IN-C at `tiLog = 12`, `lw = 8`). -/
theorem jcsi_inc0_Φ_tokG (hU : U ^ 2 = algebraMap GF K 7) (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2)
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
        (stgCsvG U xE lc h Q eC rA rH iA iH (jCsIOI U jcsEv xJ pos epX) v)
        (Fp2.zero, Fp2.zero, Fp2.zero) [] 0
        (stgWords U hbij (fun a : Fin (P0.draws 0) => (bit (ProtocolClassify.mb (clog2 Vi.pub.inEpWords) x0 a) : K)))
      = XI v ⟨x0 / 2 ^ 8, hR⟩ ⟨x0 % 2 ^ 8, by have := Nat.mod_lt x0 (Nat.two_pow_pos 8); omega⟩
        - stgPlKG U xE lc h Q eC rA iA ((incLay Vi.pub Vi.geo.bLogN).aOff incA_TOK) 12 v (msbBits 12 x0) := by
  -- the slot's data
  set I := Vi.pub with hI
  set G := Vi.geo with hG
  set P := Vi.bp (incCtx I ch) with hPdef
  set lw := clog2 I.inEpWords with hlw
  set L0 := incLay I G.bLogN with hL0
  set csIO := jCsIOI U jcsEv xJ pos epX with hcsIO
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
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
      = stgPlKG U xE lc h Q eC rA iA (L0.aOff incA_TOK) 12 v (msbBits 12 x0) := by
    rw [hbs']
    refine (stgTabK_priv_cptS U hbij hU (atLog P (incElog I G.bLogN 0)) cs rA lc Q
      (stgIOXG xE lc h Q eC rA iA v) hlc0 lw _ hN _ (fun _ => rfl) (List.cons_ne_nil _ _)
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
  {Lq : ℕ} (xE : ColEx Lq)

/-- **SIC_QZC'S TABLES AT `(b, 0)` ARE J'S LAYOUT'S FIELDS** (W16R2's `shdQzcR_vals_w16`; the `B_in` table is J's plane
`0` by `jcsi_bin_row`). -/
theorem jcsiQzcR_valsG (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA rA rH iH : ℕ) (hrA : rA = 41)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw Lq → Block.ZClaim → K)
    (w : StgVw Lq)
    (ch : List Fp2) (_hl : ch.length = 15) (_hch : ∀ a ∈ ch, a.Canon)
    (hti : Vi.pub.tiLog = 12) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19) (hGb : Vi.geo.bLogN = 14)
    (hlc : ∀ cx, 0 < (Vi.bp cx).logCols) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hv : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    {N : ℕ} (hN : N = 13) (b : Fin 12 → Bool) :
    let cs := stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w
    let L := jcsiLayG U xE P Vi.pub Epad iA xJ pos w hv hV htok hcq
    let ω := incChalOf U ch
    shdQzcR U hbij Vi ch cs N b 0 = L.supp b ∧ shdQzcR U hbij Vi ch cs N b 1 = L.u0 b
      ∧ shdQzcR U hbij Vi ch cs N b 2 = L.pt b ∧ shdQzcR U hbij Vi ch cs N b 3 = L.kap b
      ∧ shdQzcR U hbij Vi ch cs N b 4 = L.cq ω b ∧ shdQzcR U hbij Vi ch cs N b 5 = L.tok b
      ∧ shdQzcR U hbij Vi ch cs N b 6
          = (shdIncHdG U xE Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w).1 b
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
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA w) (by decide) 12 b hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < I.tiLog; omega) (by simp [rhoC]) (by exact hlc cx)
      (by intro c hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 12 b hNlt _ [((incLay I 14).aOff incA_TOK, Fp2.one)] .a
      (by rw [hGb]) (by show I.tiLog = 12; exact hti) rfl]
    rfl
  · rw [g6]
    refine (stgTabK_priv_cptS U hbij hU P' cs rH ogStage.lc ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) (by decide) 12 b hN _ (by intro _; rfl)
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
theorem jcsiTzcR_valsG (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (Vi : IncV)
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
    let cs := stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w
    let L := jcsiLayG U xE P Vi.pub Epad iA xJ pos w hv hV htok hcq
    let ω := incChalOf U ch
    shdTzcR U hbij Vi ch cs N c 0 = L.suppv c ∧ shdTzcR U hbij Vi ch cs N c 1 = L.tau ω c
      ∧ shdTzcR U hbij Vi ch cs N c 2 = L.m c
      ∧ shdTzcR U hbij Vi ch cs N c 3
          = (shdIncHdG U xE Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w).2.1 c := by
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
      fold ω.1.1.1 ω.1.1.2 (tTup (RingHom.id K) (jcsiDataKG U xE P I Epad iA xJ pos w) ω.2 ⟨msbIndex 17 c, h⟩)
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
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 iA w) (by decide) 17 c hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < I.vocLog; omega) (by simp [rhoC]) (by exact hlc cx)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 17 c hNlt _ [((incLay I 14).aOff incA_MULT, Fp2.one)] .a
      (by rw [hGb]) (by show I.vocLog = 17; exact hvoc) rfl]
    rfl
  · rw [g3]
    refine (stgTabK_priv_cptS U hbij hU P' cs rH ogStage.lc ogStage.Q
      (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w) (by decide) 17 c hN _ (by intro _; rfl)
      (by exact List.cons_ne_nil _ _) (by show 0 < I.vocLog; omega) (by simp [rhoC]) (by exact hlc cx)
      (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
    rw [privZ_eq_planeZ U _ _ _ _ 17 c hNlt _
      [(((incLay I 14).hOff incH_TAB).1, Fp2.one), (((incLay I 14).hOff incH_TAB).2, Block.fp2U)] .h
      (by rw [hGb]) (by show I.vocLog = 17; exact hvoc) rfl]
    rfl

/-- **SIC_QZC'S AND SIC_TZC'S CONCLUSIONS FROM THEIR DEFINE POLYNOMIALS VANISHING, ON J** (W16R2's `shd_inc_qt_w16`;
`hIO1` by `jcsi_ioDeg`). -/
theorem jcsi_inc_qtG (hU : U ^ 2 = algebraMap GF K 7) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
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
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd1 1 (stgWords U hbij y) = 0)
    (hz2 : ∀ y : Fin (P0.draws 2) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (Fp2.zero, Fp2.zero, Fp2.zero) hd2 2 (stgWords U hbij y) = 0) :
    QzcHolds (incQ (jcsiLayG U xE P Vi.pub Epad iA xJ pos w hv hV htok hcq) (incChalOf U ch)
        (shdIncHdG U xE Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w))
      (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
      ((jcsiLayG U xE P Vi.pub Epad iA xJ pos w hv hV htok hcq).g (incChalOf U ch))
      (jcsiLayG U xE P Vi.pub Epad iA xJ pos w hv hV htok hcq).bos
    ∧ TzcHolds (incT (jcsiLayG U xE P Vi.pub Epad iA xJ pos w hv hV htok hcq) (incChalOf U ch)
        (shdIncHdG U xE Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH w)) (incChalOf U ch).1.2 := by
  have hN1 : stgN P0 1 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vi.pub.tiLog + 1 = 13; omega
  have hN2 : stgN P0 2 = 18 := by unfold stgN; rw [stg_slotShape hP]; show Vi.pub.vocLog + 1 = 18; omega
  have hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) (jCsIOI U jcsEv xJ pos epX) :=
    jcsi_ioDeg U hbij hU xJ pos Vi.geo.bLogN epX Rr 8 256 XI hepX (IncPrivIO1 Vi.pub)
      (fun p hp hcm => absurd (hp.1.symm.trans hcm) (by decide))
  have hq := inc_qzc_clausesG U hbij hU xE P0 Vi ch hch hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (jCsIOI U jcsEv xJ pos epX) w hlt hIO1 hd1 hhd1 hz1 12 hti
  have ht := inc_tzc_clausesG U hbij hU xE P0 Vi ch hch hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (jCsIOI U jcsEv xJ pos epX) w hlt hd2 hhd2 hz2 17 hvoc
  have hvq := fun b => jcsiQzcR_valsG U hbij xE hU P Vi Epad iA rA rH iH hrA xJ pos epX w ch hl hch
    hti htB hbIn hGb hlc hkap hv hV htok hcq hN1 b
  have hvt := fun c => jcsiTzcR_valsG U hbij xE hU P Vi Epad iA rA rH iH hrA xJ pos
    (jCsIOI U jcsEv xJ pos epX) w ch hl hch hvoc hGb hlc hns hVV hEmb hv hV htok hcq hN2 c
  refine ⟨qzcHolds_of_vals _ _ _
    (fun b j => shdQzcR U hbij Vi ch (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (stgN P0 1) b j)
    ((kI Vi.pub.bos).toK U) ((incCtx Vi.pub ch).gEmb.toK U)
    (fun b => (hvq b).1) (fun b => (hvq b).2.1) (fun b => (hvq b).2.2.1) (fun b => (hvq b).2.2.2.1)
    (fun b => (hvq b).2.2.2.2.1) (fun b => (hvq b).2.2.2.2.2.1) (fun b => (hvq b).2.2.2.2.2.2.1)
    (fun b => (hvq b).2.2.2.2.2.2.2) (kI_nat_toK U _ hbos) (gEmb_toK U Vi.pub ch) (fun b => hq b), ?_⟩
  exact tzcHolds_of_vals _ _ _
    (fun c j => shdTzcR U hbij Vi ch (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH (jCsIOI U jcsEv xJ pos epX) w)
      (stgN P0 2) c j)
    (fun c => (hvt c).1) (fun c => (hvt c).2.1) (fun c => (hvt c).2.2.1) (fun c => (hvt c).2.2.2) (fun c => ht c)

end Vals

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- Premises: at the salted extractor a concrete J reading's IN-C LogUp entrant is doomed. Honest: every stage plane
read through the salted extractor at the stage geometry is the embedding of its base projection. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := StgVw 64
  premises v :=
    ¬ jcsi_ΛIG (K := GF) 0 (cxS MTag.legacy 64 le_rfl) (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0
      v []
  honestAccepts v := ∀ (i off log : ℕ) (b : Fin log → Bool),
    stgPlKG (K := GF) 0 (cxS MTag.legacy 64 le_rfl) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 i off log v b
      = algebraMap GF GF (stgPlBG (K := GF) 0 (cxS MTag.legacy 64 le_rfl) ogStage.lc ogStage.h ogStage.Q ogStage.e 41
        i off log v b)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => [], []), jcsi_lu_badS _, fun i off log b =>
    stgPlKG_eq_alg 0 _ _ _ _ _ 41 i off log ogStage_lc_le ogStage_h_le ogStage_radius _ b⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatA
