/-
Stage OUT-C's slots `1`-`7` at J's installed slot data, under the OUT-C `α` guard (item 2 of the J8 lane record,
session 14), from the legacy per-slot lemmas `HonestShield.outc_slot{1..7}_arith`.

J's OUT-C reader sends `.inp` (and `.out`) to `0`. The legacy reader `outcCs TA TH TB` reads `.inp` from `TB`; at the
empty table `tb0` it reads `0` too, so J's reader IS the legacy one on every commitment (`jOutAssign_agrees`), and the
legacy slot lemmas for slots `1`-`7` (which take any `TB`) apply as they stand.

* `tb0`, `outcCsL`, `outcCs_inp_tb0`: the empty boundary table and the legacy reader at it.
* `outc_priv_maskArith` (slots `1`, `3`), `outc_host_maskArith` (slots `2`, `4`, from `SlotKindsJ.HostAcc`),
  `outc_sa_maskArith` (slots `5`, `6`, `7`): `MaskTrueJ.SlotMaskArith` at the legacy instance.
* `outc_priv_scalar`: J's scalar at slots `1`, `3` is `outcPrivSum + c·G` (what slots `2`, `4` read).
* `OutAccJ`, `outAccJ_step`: the accumulator invariant (lengths, and `HostAcc` at slots `1`, `3` once written).
* `outc_edge_unsel`: `EdgeMaskArith` at slots `1`-`7` at every cursor meeting the invariant.
* `outc_loopMaskArith`: OUT-C's `LoopMaskArith` from slot `0`'s edge (`h0`, the selected slot).

Non-vacuity: `OutAccJ` at a concrete two-slot accumulator; failure control: the empty accumulator fails it at `2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SlotKindsJ
import ZK60Formal.Lib.SegmentRun.JHonest.ShapeOkJ
import ZK60Formal.HonestShieldStageOutArith

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.OutcSlotsJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.LoopArithJ
open ZK60.Lib.SegmentRun.JHonest.SlotAccJ
open ZK60.Lib.SegmentRun.JHonest.SlotKindsJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jOutAssign outSlot_eq_loopD outc_mTrue)

/-! ## 1. The empty boundary table -/

/-- The empty table: the legacy reader reads `.inp` from it as `0`. -/
def tb0 : Table := ⟨[], fun _ => [], fun _ => List.Vector.replicate 32 0⟩

/-- The legacy OUT-C reader at the empty boundary table. -/
noncomputable abbrev outcCsL (Rp : ClassifyRunPublicP shieldS0) {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x)
    (rnd : OutcRand) (gamma alpha : Fp2) : Block.Cm → Block.ZClaim → shdP_K :=
  outcCs (shdP_outcTA Rp w rnd) (shdP_outcTH Rp w rnd gamma alpha) tb0

theorem outcCs_inp_tb0 (TA TH : Table) (z : Block.ZClaim) : outcCs TA TH tb0 .inp z = 0 := by
  show ZK60.Exec.Link.claimSem shdP_U 38 14 0 (tabMat 38 14 []) z = 0
  unfold ZK60.Exec.Link.claimSem tabMat
  simp [fp_zero_toGF]

/-! ## 2. The accumulator invariant -/

/-- Lengths `= s`, and the private scalars of slots `1`, `3` once written (`X k + cs[k]·G k`). -/
def OutAccJ (X G : ℕ → shdP_K) (s : ℕ) (acc : Acc) : Prop :=
  acc.cs.length = s ∧ acc.scalars.length = s ∧ (1 < s → HostAcc acc 1 (X 1) (G 1)) ∧
    (3 < s → HostAcc acc 3 (X 3) (G 3))

theorem outAccJ_zero (X G : ℕ → shdP_K) : OutAccJ X G 0 {} :=
  ⟨rfl, rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

private theorem hostAcc_append (acc acc' : Acc) (k : ℕ) (X G : shdP_K) (c sc : Fp2)
    (hc : acc'.cs = acc.cs ++ [c]) (hs : acc'.scalars = acc.scalars ++ [sc]) (hlen : acc.cs.length = acc.scalars.length)
    (h : HostAcc acc k X G) : HostAcc acc' k X G := by
  obtain ⟨hk, hv⟩ := h
  refine ⟨by rw [hs]; simp; omega, ?_⟩
  rw [hs, hc, List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hv
  exact hv

private theorem hostAcc_new (acc acc' : Acc) (X G : shdP_K) (c sc : Fp2)
    (hc : acc'.cs = acc.cs ++ [c]) (hs : acc'.scalars = acc.scalars ++ [sc]) (hlen : acc.cs.length = acc.scalars.length)
    (hv : sc.toK shdP_U = X + c.toK shdP_U * G) :
    HostAcc acc' acc.scalars.length X G := by
  refine ⟨by rw [hs]; simp, ?_⟩
  have e1 : (acc.scalars ++ [sc]).getD acc.scalars.length Fp2.zero = sc := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have e2 : (acc.cs ++ [c]).getD acc.scalars.length Fp2.zero = c := by
    rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  rw [hs, hc, e1, e2]
  exact hv

/-- **One step keeps the invariant**: the step appends `c` and `sc`, and at slots `1`, `3` the new scalar is
`X s + c·G s`. -/
theorem outAccJ_step (X G : ℕ → shdP_K) (s : ℕ) (acc acc' : Acc) (c sc : Fp2)
    (hc : acc'.cs = acc.cs ++ [c]) (hs : acc'.scalars = acc.scalars ++ [sc])
    (hnew : s = 1 ∨ s = 3 → sc.toK shdP_U = X s + c.toK shdP_U * G s) (h : OutAccJ X G s acc) :
    OutAccJ X G (s + 1) acc' := by
  obtain ⟨hcl, hsl, h1, h3⟩ := h
  have hlen : acc.cs.length = acc.scalars.length := hcl.trans hsl.symm
  refine ⟨by rw [hc, List.length_append, hcl]; rfl, by rw [hs, List.length_append, hsl]; rfl, fun h => ?_, fun h => ?_⟩
  · by_cases h' : 1 < s
    · exact hostAcc_append acc acc' 1 _ _ c sc hc hs hlen (h1 h')
    · have hs1 : s = 1 := by omega
      subst hs1
      have := hostAcc_new acc acc' (X 1) (G 1) c sc hc hs hlen (hnew (Or.inl rfl))
      rwa [hsl] at this
  · by_cases h' : 3 < s
    · exact hostAcc_append acc acc' 3 _ _ c sc hc hs hlen (h3 h')
    · have hs3 : s = 3 := by omega
      subst hs3
      have := hostAcc_new acc acc' (X 3) (G 3) c sc hc hs hlen (hnew (Or.inr rfl))
      rwa [hsl] at this

/-! ## 3. Slots `1`-`7` at the legacy instance -/

section Legacy

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hOut : Rp.out.Valid) (wDigest : Dig) (bOutRow : ℕ)
  {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x) (rnd : OutcRand)
  (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (plane : Lane → List Fp) (pair : Fp2)
  (a : Fin 8 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

theorem outc_slotShape_at (s : ℕ) :
    slotShape (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) s = slotShape (shdVo tag Rp wDigest bOutRow w.v).bp s :=
  rfl

/-- OUT-C's slot selection is `none` off slot `0`. -/
theorem jOutcSel_ne0 (s : ℕ) (hs : s ≠ 0) : jOutcSel s = none := by
  unfold jOutcSel
  simp [hs]

/-- **J's slot polynomial at an OUT-C slot `s ≠ 0`** is the legacy `slotPolyK` at a reader agreeing everywhere. -/
theorem outc_poly_eq (hist : Hist) (hcs : ∀ c z, assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (s : ℕ) (hs : s ≠ 0) (df : SlotDef) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) (assign hist)
        (jOutcSel s) plane pair s df =
      slotPolyK (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) (outcCsL Rp w rnd hist.gamma hist.alpha) s df := by
  rw [jOutcSel_ne0 s hs]
  exact slotPolynomial_none_eq _ (fun _ => 14) s (assign hist) _ plane pair df (fun p _ z => hcs p.cm z)

include hOut in
/-- **Slots `1`, `3` (private)**: `SlotMaskArith`, and J's scalar is `outcPrivSum s + c·G s`. -/
theorem outc_priv_maskArith (hist : Hist) (hcs : ∀ c z, assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (s : ℕ) (hs : s = 1 ∨ s = 3) (acc : Acc) (dr : List Fp2) (df : SlotDef)
    (hdef : (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).define s hist dr = .ok df) (c : Fp2) :
    SlotMaskArith (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm
        salts s hist acc df c ∧
      ((sdJ (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm
        salts).scalar s hist acc df c).toK shdP_U =
        outcPrivSum Rp w s + c.toK shdP_U * gJ (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) 8 a bRe bIm uRe uIm
          salts s := by
  have hpe := outc_poly_eq tag Rp wDigest bOutRow w rnd assign plane pair hist hcs s (by omega) df
  rcases hs with rfl | rfl
  · obtain ⟨hdeg, hz, hh, hcan⟩ := outc_slot1_arith tag Rp wDigest bOutRow w tb0 rnd hist.gamma hist.alpha df hdef
    have hD : slotD (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) 1 = 4 := by
      unfold slotD
      rw [outc_slotShape_at, show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 1 = (12, 1, 4) from
        shdP_outc_slotShape tag Rp wDigest bOutRow w.v 1]
    have hk : (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).kind 1 = .priv := rfl
    have hz' : cubeSum (slotPolyK (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) 1 df) = outcPrivSum Rp w 1 := hz
    refine ⟨priv_maskArith _ assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts 1 hist acc df c hk (by rw [hD]; norm_num)
      (by rw [hpe, hD]; exact hdeg) hh hcan, ?_⟩
    rw [scalar_priv_toK _ assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts 1 hist acc df c hk]
    exact congrArg (· + _) ((congrArg cubeSum hpe).trans hz')
  · obtain ⟨hdeg, hz, hh, hcan⟩ := outc_slot3_arith tag Rp hOut wDigest bOutRow w tb0 rnd hist.gamma hist.alpha df hdef
    have hD : slotD (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) 3 = 2 := by
      unfold slotD
      rw [outc_slotShape_at, show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 3 = (12, 1, 2) from
        shdP_outc_slotShape tag Rp wDigest bOutRow w.v 3]
    have hk : (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).kind 3 = .priv := rfl
    have hz' : cubeSum (slotPolyK (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) 3 df) = outcPrivSum Rp w 3 := hz
    refine ⟨priv_maskArith _ assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts 3 hist acc df c hk (by rw [hD]; norm_num)
      (by rw [hpe, hD]; exact hdeg) hh hcan, ?_⟩
    rw [scalar_priv_toK _ assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts 3 hist acc df c hk]
    exact congrArg (· + _) ((congrArg cubeSum hpe).trans hz')

/-- The shape facts `host_maskArith` reads at the hosted slots `1`, `3`. -/
theorem outc_hostShape (k : ℕ) (hk : k = 1 ∨ k = 3) :
    k < 8 ∧ 0 < slotN (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) k ∧
      slotN (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) k < 64 ∧
      slotN (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) k * slotD (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) k
        + 2 ≤ 512 := by
  unfold slotN slotD
  rw [outc_slotShape_at]
  rcases hk with rfl | rfl
  · rw [show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 1 = (12, 1, 4) from
      shdP_outc_slotShape tag Rp wDigest bOutRow w.v 1]
    norm_num
  · rw [show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 3 = (12, 1, 2) from
      shdP_outc_slotShape tag Rp wDigest bOutRow w.v 3]
    norm_num

include hOut in
/-- **Slots `2`, `4` (hosting `1`, `3`)**: `SlotMaskArith` from the accumulator fact of the hosted slot. -/
theorem outc_host_maskArith (hist : Hist) (hcs : ∀ c z, assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (halphaCan : hist.alpha.Canon)
    (halphaNe : ∀ z : ℕ, z < 256 →
      hist.alpha.toK shdP_U ≠ (z : shdP_K) + (hist.gamma.mulBase (Fp.new (UInt64.ofNat StageV.tagU8))).toK shdP_U)
    (s : ℕ) (hs : s = 2 ∨ s = 4) (acc : Acc)
    (hacc : HostAcc acc (s - 1) (outcPrivSum Rp w (s - 1))
      (gJ (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) 8 a bRe bIm uRe uIm salts (s - 1)))
    (dr : List Fp2) (hdrLen : dr.length = (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).draws s)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).define s hist dr = .ok df) (c : Fp2) :
    SlotMaskArith (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm
      salts s hist acc df c := by
  have hpe := outc_poly_eq tag Rp wDigest bOutRow w rnd assign plane pair hist hcs s (by omega) df
  rcases hs with rfl | rfl
  · have hdl : dr.length = 7 := by rw [hdrLen]; rfl
    obtain ⟨hdeg, hz, hh, hcan⟩ := outc_slot2_arith tag Rp hOut wDigest bOutRow w tb0 rnd hist.gamma hist.alpha dr hdl
      hdrCan df hdef
    have hD : slotD (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) 2 = 3 := by
      unfold slotD
      rw [outc_slotShape_at, show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 2 = (1, 1, 3) from
        shdP_outc_slotShape tag Rp wDigest bOutRow w.v 2]
    have hz' : cubeSum (slotPolyK (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) 2 df) = (dr.getD 5 Fp2.zero).toK shdP_U * outcPrivSum Rp w 1 := hz
    exact host_maskArith _ assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts 2 hist acc df c 1 (dr.getD 5 Fp2.zero)
      (outcPrivSum Rp w 1) rfl (by rw [hD]; norm_num) (by rw [hpe, hD]; exact hdeg) hh hcan
      ((congrArg cubeSum hpe).trans hz') hacc (outc_hostShape tag Rp wDigest bOutRow w 1 (Or.inl rfl))
  · have hdl : dr.length = 15 := by
      rw [hdrLen]
      show (rcVerdict (shdP_outcPub Rp wDigest) w.v).llo + 2 + 1 = 15
      have h : (shdP_outcPub Rp wDigest).llo = 12 := (shdP_outcPub_logs Rp wDigest).1
      exact congrArg (· + 2 + 1) h
    obtain ⟨hdeg, hz, hh, hcan⟩ := outc_slot4_arith tag Rp hOut wDigest bOutRow w tb0 rnd hist halphaCan halphaNe dr
      hdl hdrCan df hdef
    have hD : slotD (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) 4 = 4 := by
      unfold slotD
      rw [outc_slotShape_at, show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 4 = (12, 1, 4) from
        shdP_outc_slotShape tag Rp wDigest bOutRow w.v 4]
    have hz' : cubeSum (slotPolyK (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) 4 df) = (dr.getD 14 Fp2.zero).toK shdP_U * outcPrivSum Rp w 3 := hz
    exact host_maskArith _ assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts 4 hist acc df c 3 (dr.getD 14 Fp2.zero)
      (outcPrivSum Rp w 3) rfl (by rw [hD]; norm_num) (by rw [hpe, hD]; exact hdeg) hh hcan
      ((congrArg cubeSum hpe).trans hz') hacc (outc_hostShape tag Rp wDigest bOutRow w 3 (Or.inr rfl))

include hOut in
/-- **Slots `5`, `6`, `7` (standalone)**: `SlotMaskArith` from the legacy facts. -/
theorem outc_sa_maskArith (hist : Hist) (hcs : ∀ c z, assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (halphaCan : hist.alpha.Canon)
    (halphaNe : ∀ z : ℕ, z < 256 →
      hist.alpha.toK shdP_U ≠ (z : shdP_K) + (hist.gamma.mulBase (Fp.new (UInt64.ofNat StageV.tagU8))).toK shdP_U)
    (s : ℕ) (hs : s = 5 ∨ s = 6 ∨ s = 7) (acc : Acc)
    (dr : List Fp2) (hdrLen : dr.length = (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).draws s)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).define s hist dr = .ok df) (c : Fp2) :
    SlotMaskArith (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm
      salts s hist acc df c := by
  have hsel : jOutcSel s = none := jOutcSel_ne0 s (by omega)
  rcases hs with rfl | rfl | rfl
  · have hdl : dr.length = 23 := by
      rw [hdrLen]
      show (rcVerdict (shdP_outcPub Rp wDigest) w.v).ldo + 10 + 1 = 23
      have h : (shdP_outcPub Rp wDigest).ldo = 12 := (shdP_outcPub_logs Rp wDigest).2.1
      exact congrArg (· + 10 + 1) h
    obtain ⟨hdeg, hz, hh, hcan⟩ := outc_slot5_arith tag Rp hOut wDigest bOutRow w tb0 rnd hist halphaCan halphaNe dr
      hdl hdrCan df hdef
    have hD : slotD (shdVo tag Rp wDigest bOutRow w.v).bp 5 = 5 := by
      unfold slotD
      rw [show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 5 = (12, 1, 5) from
        shdP_outc_slotShape tag Rp wDigest bOutRow w.v 5]
    exact standalone_maskArith _ (fun _ => 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts
      (outcCsL Rp w rnd hist.gamma hist.alpha) 5 hist acc df c hsel rfl (by rw [hD]; norm_num)
      (fun p _ z => hcs p.cm z) ⟨by rw [hD]; exact hdeg, hz, hh, hcan⟩
  · have hdl : dr.length = 15 := by
      rw [hdrLen]
      show (rcVerdict (shdP_outcPub Rp wDigest) w.v).ltab + 2 + 1 = 15
      have h : (shdP_outcPub Rp wDigest).ltab = 12 := (shdP_outcPub_logs Rp wDigest).2.2.1
      exact congrArg (· + 2 + 1) h
    obtain ⟨hdeg, hz, hh, hcan⟩ := outc_slot6_arith tag Rp wDigest bOutRow w tb0 rnd hist halphaCan halphaNe dr
      hdl hdrCan df hdef
    have hD : slotD (shdVo tag Rp wDigest bOutRow w.v).bp 6 = 3 := by
      unfold slotD
      rw [show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 6 = (12, 1, 3) from
        shdP_outc_slotShape tag Rp wDigest bOutRow w.v 6]
    exact standalone_maskArith _ (fun _ => 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts
      (outcCsL Rp w rnd hist.gamma hist.alpha) 6 hist acc df c hsel rfl (by rw [hD]; norm_num)
      (fun p _ z => hcs p.cm z) ⟨by rw [hD]; exact hdeg, hz, hh, hcan⟩
  · obtain ⟨hdeg, hz, hh, hcan⟩ := outc_slot7_arith tag Rp wDigest bOutRow w tb0 rnd hist.gamma hist.alpha df hdef
    have hD : slotD (shdVo tag Rp wDigest bOutRow w.v).bp 7 = 2 := by
      unfold slotD
      rw [show slotShape (shdVo tag Rp wDigest bOutRow w.v).bp 7 = (12, 1, 2) from
        shdP_outc_slotShape tag Rp wDigest bOutRow w.v 7]
    exact standalone_maskArith _ (fun _ => 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts
      (outcCsL Rp w rnd hist.gamma hist.alpha) 7 hist acc df c hsel rfl (by rw [hD]; norm_num)
      (fun p _ z => hcs p.cm z) ⟨by rw [hD]; exact hdeg, hz, hh, hcan⟩

end Legacy

/-! ## 4. Edges and the loop at the legacy instance -/

section Loop

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hOut : Rp.out.Valid) (wDigest : Dig) (bOutRow : ℕ)
  {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x) (rnd : OutcRand)
  (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (a : Fin 8 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)
  (H : HIn → Dig) (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)

/-- The accumulator invariant at the legacy instance's private sums and J's committed mask. -/
abbrev OutInv (s : ℕ) (acc : Acc) : Prop :=
  OutAccJ (outcPrivSum Rp w) (gJ (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) 8 a bRe bIm uRe uIm salts) s acc

theorem outc_shapeOk_at (s : ℕ) (hs : s < 8) : ShapeOk 8 (atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14) s := by
  refine ShapeOkJ.shapeOk_of 8 _ s hs ?_
  rw [outc_slotShape_at, shdP_outc_slotShape]
  interval_cases s <;> decide

include hOut in
/-- **`EdgeMaskArith` at OUT-C slots `1`-`7`**, at every cursor meeting the invariant. -/
theorem outc_edge_unsel (halphaCan : alpha.Canon)
    (halphaNe : ∀ z : ℕ, z < 256 →
      alpha.toK shdP_U ≠ (z : shdP_K) + (gamma.mulBase (Fp.new (UInt64.ofNat StageV.tagU8))).toK shdP_U)
    (hcs : ∀ hist c z, assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (s : ℕ) (hs1 : 1 ≤ s) (hs8 : s < 8) (before : SlotCursor)
    (hinv : OutInv tag Rp wDigest bOutRow w a bRe bIm uRe uIm salts s before.acc) :
    EdgeMaskArith H (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) jOutcSel assign prepared stage beta gamma
      alpha 8 a bRe bIm uRe uIm salts s before := by
  refine ⟨outc_shapeOk_at tag Rp wDigest bOutRow w s hs8, ?_⟩
  show match jOutcSel s with
    | none => _
    | some lane => _
  rw [jOutcSel_ne0 s (by omega)]
  intro df hdf
  have hl := chalVec_length H ((atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).draws s) before.tr
  have hcn := chalVec_canon H ((atLog (shdVo tag Rp wDigest bOutRow w.v).bp 14).draws s) before.tr
  have hcs' := hcs (histOf beta gamma alpha before.recs)
  have hcase : s = 1 ∨ s = 3 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hcase with h | h | h | h | h
  · exact (outc_priv_maskArith tag Rp hOut wDigest bOutRow w rnd assign _ _ a bRe bIm uRe uIm salts _ hcs' s
      (Or.inl h) _ _ df hdf _).1
  · exact (outc_priv_maskArith tag Rp hOut wDigest bOutRow w rnd assign _ _ a bRe bIm uRe uIm salts _ hcs' s
      (Or.inr h) _ _ df hdf _).1
  · subst h
    exact outc_host_maskArith tag Rp hOut wDigest bOutRow w rnd assign _ _ a bRe bIm uRe uIm salts _ hcs' halphaCan
      halphaNe 2 (Or.inl rfl) _ (hinv.2.2.1 (by norm_num)) _ hl hcn df hdf _
  · subst h
    exact outc_host_maskArith tag Rp hOut wDigest bOutRow w rnd assign _ _ a bRe bIm uRe uIm salts _ hcs' halphaCan
      halphaNe 4 (Or.inr rfl) _ (hinv.2.2.2 (by norm_num)) _ hl hcn df hdf _
  · exact outc_sa_maskArith tag Rp hOut wDigest bOutRow w rnd assign _ _ a bRe bIm uRe uIm salts _ hcs' halphaCan
      halphaNe s h _ _ hl hcn df hdf _

include hOut in
/-- **One loop step keeps the invariant.** -/
theorem outc_inv_step (hcs : ∀ hist c z, assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (hinv : OutInv tag Rp wDigest bOutRow w a bRe bIm uRe uIm salts s before.acc)
    (h : advance H (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) jOutcSel
      (loopD (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) jOutcSel assign prepared stage 8 a bRe bIm uRe uIm
        salts) prepared stage beta gamma alpha s before = .ok (sp, next)) :
    OutInv tag Rp wDigest bOutRow w a bRe bIm uRe uIm salts (s + 1) next.acc := by
  obtain ⟨pair, df, -, hdef, hc, hsc⟩ := advance_acc H (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) jOutcSel
    _ prepared stage beta gamma alpha s before next sp h
  exact outAccJ_step _ _ s before.acc next.acc _ _ hc hsc (fun hs => (outc_priv_maskArith tag Rp hOut wDigest bOutRow
    w rnd assign _ pair a bRe bIm uRe uIm salts _ (hcs _) s hs before.acc _ df hdef _).2) hinv

include hOut in
/-- **OUT-C's `LoopMaskArith`** at the legacy instance, from slot `0`'s edge. -/
theorem outc_loopMaskArith (halphaCan : alpha.Canon)
    (halphaNe : ∀ z : ℕ, z < 256 →
      alpha.toK shdP_U ≠ (z : shdP_K) + (gamma.mulBase (Fp.new (UInt64.ofNat StageV.tagU8))).toK shdP_U)
    (hcs : ∀ hist c z, assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (h0 : ∀ cur : SlotCursor, cur.pairs.agrees prepared →
      EdgeMaskArith H (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) jOutcSel assign prepared stage beta gamma
        alpha 8 a bRe bIm uRe uIm salts 0 cur)
    (before : SlotCursor) (hp : before.pairs.agrees prepared) (hc : before.pairs.next = before.census.length)
    (hacc : before.acc = {}) :
    LoopMaskArith H (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) jOutcSel assign prepared stage beta gamma
      alpha 8 a bRe bIm uRe uIm salts 8 0 before := by
  refine invLoopMaskArith H (shdVo tag Rp wDigest bOutRow w.v).bp (fun _ => 14) jOutcSel prepared stage beta gamma
    alpha assign 8 a bRe bIm uRe uIm salts
    (fun s cur => OutInv tag Rp wDigest bOutRow w a bRe bIm uRe uIm salts s cur.acc)
    (fun s b n sp _ hi hadv => outc_inv_step tag Rp hOut wDigest bOutRow w rnd assign a bRe bIm uRe uIm salts H
      prepared stage beta gamma alpha hcs s b n sp hi hadv) 8 0 before hp hc ?_ ?_
  · rw [hacc]
    exact outAccJ_zero _ _
  · intro i _ hi cur hcp _ hinv
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exact h0 cur hcp
    · exact outc_edge_unsel tag Rp hOut wDigest bOutRow w rnd assign a bRe bIm uRe uIm salts H prepared stage beta
        gamma alpha halphaCan halphaNe hcs i h (by omega) cur hinv

end Loop

/-! ## 5. At J -/

section J

variable (P : NativeWiring.ShieldInstance) (hOut : P.statement.out.Valid) (smp : NativeWiring.NativeSample)
  {x : shieldS0.Tok → ℕ} (w : OutcWitness P.statement x) (rnd : OutcRand) (hwv : w.v = P.verdict)
  (hA : smp.output.a = shdP_outcTA P.statement w rnd)
  (hH : ∀ ch, smp.output.h ch = shdP_outcTH P.statement w rnd (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero))
  (A : Fin 8 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- J's OUT-C verifier IS the legacy `shdVo` at the instance's verdict. -/
theorem outInstanceV_eq : outInstanceV P = shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict := rfl

include hA hH in
/-- **J's OUT-C reader is the legacy reader at the empty boundary table**, on every commitment. -/
theorem jOutAssign_agrees (hist : Hist) (c : Block.Cm) (z : Block.ZClaim) :
    jOutAssign P smp hist c z = outcCsL P.statement w rnd hist.gamma hist.alpha c z := by
  cases c with
  | a =>
    show ZK60.Exec.Link.claimSem shdP_U smp.output.a.rows.length 12 0
        (tabMat smp.output.a.rows.length 12 smp.output.a.rows) z =
      ZK60.Exec.Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_outcTA P.statement w rnd).rows) z
    rw [hA]
    exact IncSlotsJ.claimSem_rows 12 _ 76 (shdP_outcTA_rows_len P.statement w rnd) z
  | h =>
    show ZK60.Exec.Link.claimSem shdP_U (smp.output.h [hist.gamma, hist.alpha]).rows.length 12 0
        (tabMat (smp.output.h [hist.gamma, hist.alpha]).rows.length 12
          (smp.output.h [hist.gamma, hist.alpha]).rows) z =
      ZK60.Exec.Link.claimSem shdP_U 38 12 0
        (tabMat 38 12 (shdP_outcTH P.statement w rnd hist.gamma hist.alpha).rows) z
    rw [hH]
    exact IncSlotsJ.claimSem_rows 12 _ 38 (shdP_outcTH_rows_len P.statement w rnd _ _) z
  | inp => exact (outcCs_inp_tb0 _ _ z).symm
  | out => rfl

include hOut hwv hA hH in
/-- **OUT-C's `LoopMaskArith` on J's reader**, at draws off the `α` guard, from slot `0`'s edge. -/
theorem outc_loopMaskArith_J (ch : List Fp2) (hchCan : ∀ a ∈ ch, a.Canon) (hbad : outcAlphaBad ch = false)
    (h0 : ∀ cur : SlotCursor, cur.pairs.agrees smp.prepared →
      EdgeMaskArith P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel (jOutAssign P smp)
        smp.prepared .outC (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 A bRe bIm uRe uIm salts 0 cur)
    (before : SlotCursor) (hp : before.pairs.agrees smp.prepared) (hc : before.pairs.next = before.census.length)
    (hacc : before.acc = {}) :
    LoopMaskArith P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel (jOutAssign P smp)
      smp.prepared .outC (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 A bRe bIm uRe uIm salts 8 0 before := by
  have e : outInstanceV P = shdVo P.stageTag P.statement P.weightsDigest P.outRow w.v := by
    rw [hwv]
    rfl
  rw [e] at h0 ⊢
  exact outc_loopMaskArith P.stageTag P.statement hOut P.weightsDigest P.outRow w rnd (jOutAssign P smp) A bRe bIm
    uRe uIm salts P.H smp.prepared .outC _ _ _ (Fp2.canon_getD hchCan 1)
    (fun z hz => outcAlpha_ne_u8K ch hchCan hbad z hz) (jOutAssign_agrees P smp w rnd hA hH) h0 before hp hc hacc

include hOut hwv hA hH in
/-- **OUT-C's `LoopArithmetic` and `mTrue` conjuncts of `hOutDet`** at a head off the `α` guard, from slot `0`'s
edge. -/
theorem outc_cursor_arith_J (hm : smp.output.m = mkMTable 8 A bRe bIm uRe uIm salts) (head : EndpointSlotHead)
    (hchCan : ∀ a ∈ head.draws, a.Canon) (hbad : outcAlphaBad head.draws = false)
    (h0 : ∀ cur : SlotCursor, cur.pairs.agrees smp.prepared →
      EdgeMaskArith P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel (jOutAssign P smp)
        smp.prepared .outC (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1 (OutcV.bga head.draws).2.2 8 A bRe bIm
        uRe uIm salts 0 cur)
    (pairs : LivePairs) (census : Census) (hp : pairs.agrees smp.prepared) (hc : pairs.next = census.length) :
    LoopArithmetic P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot smp) smp.prepared .outC (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1
      (OutcV.bga head.draws).2.2 shdP_U 8 0 (slotStart head pairs census) ∧
    (∀ slots cur1, proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
        ((cfgAlgs P).outSlot smp) smp.prepared .outC (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1
        (OutcV.bga head.draws).2.2 8 0 (slotStart head pairs census) = .ok (slots, cur1) →
      ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
        (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 8)
            (mA shdP_U smp.output.m 8) j) := by
  have hL := outc_loopMaskArith_J P hOut smp w rnd hwv hA hH A bRe bIm uRe uIm salts head.draws hchCan hbad h0
    (slotStart head pairs census) hp hc rfl
  refine ⟨?_, fun slots cur1 h => outc_mTrue P smp A bRe bIm uRe uIm salts hm head pairs census _ _ _ hp hc hL slots
    cur1 h⟩
  rw [outSlot_eq_loopD P smp A bRe bIm uRe uIm salts hm]
  exact loopArith_of_mask P.H _ _ jOutcSel (jOutAssign P smp) smp.prepared .outC _ _ _ 8 A bRe bIm uRe uIm salts 8 0 _
    hL

end J

/-! ## Non-vacuity -/

/-- Witness: the two-slot accumulator with slot-`1` scalar `1` and challenge `0` meets `OutAccJ` at `X = 1`, `G = 0`;
failure control: the empty accumulator does not (lengths `0 ≠ 2`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Acc
  premises acc := acc = { cs := [Fp2.zero, Fp2.zero], scalars := [Fp2.zero, Fp2.one] }
  honestAccepts acc := OutAccJ (fun _ => 1) (fun _ => 0) 2 acc ∧ ¬ OutAccJ (fun _ => 1) (fun _ => 0) 2 {}

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨{ cs := [Fp2.zero, Fp2.zero], scalars := [Fp2.zero, Fp2.one] }, rfl, ⟨rfl, rfl, fun _ => ⟨by decide, ?_⟩,
    fun h => absurd h (by decide)⟩, fun h => absurd h.1 (by decide)⟩
  simp [Fp2.toK_one]

end ZK60.Lib.SegmentRun.JHonest.OutcSlotsJ
