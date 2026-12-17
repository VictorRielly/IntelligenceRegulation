/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 27: **OUT-C's W16R2 stage lemmas, generic in the
column extractor** (FINDING J7c-2 for OUT-C: at S OUT-C's openings are checked at rule `lrV2`, one salted query per
leaf, so v1's extraction reads no column at S's roots). Each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged; already-twinned names (`SWLam`, `SWBaseA`,
`SWBaseB`, `SWOpen`, `SWRun`, the earlier `SWOut*` files) are used in place of their originals.

Twins (sources `RunStgShieldLu`, `RunStgShieldInst`, `RunStgShieldOutCube`, `RunStgShieldOutDzc`): OUT-C's plane readers and LogUp predicate (`shdOutcLimbG`, `shdOutcMultG`, `shdOutcPlG`, **`shd_ΛOG`**), the window predicate **`sshΦOG`**, the cube readers `shdOutcAG`, `shdOutcDenG`, `ShdOutcSlotsTG`, and the define-zero-check pairs `stgΦB_sa_evalLG`, `outc_dzc_pairsG`.

No premise added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's salted extractor `SWExt.cxS` (`L = 2^20`, `6`
rows): an opened column is read, and a twin of this file reads S's extractor (honest); failure control: the empty log
opens no column, so the extractor is not constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBaseB
import ZK60Formal.RunStgShieldOutDzc
import ZK60Formal.RunStgShieldOutCube
import ZK60Formal.RunStgShieldInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA

open ZK60.ProtocolClassify
open scoped ENNReal
open Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.StageX
open ZK60.Exec.StageV (IncPub OutcPub incLay outcLay incA_TOK incA_MULT ocC_LIMB ocC_X ocC_MULT tagEmb tagU8)
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound
open ZK60.Exec.StageV (IncV OutcV incCtx)
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV (OutcPub outcLay ocC_LIMB ocC_X ocC_MULT ocH_LO ocH_D0 ocH_GU8 ocH_U tagU8)
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB

section Sec


/-- Concrete OUT-C plane readers on `A_out` (`rA = 76`, `ogStage`) at header index `iA`. -/
noncomputable def shdOutcLimbG {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (xE : ColEx Lq) (O : OutcPub) (iA : ℕ) (v : StgVw Lq) :
    (Fin 12 → Bool) → GF :=
  stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_LIMB) 12 v

noncomputable def shdOutcMultG {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (xE : ColEx Lq) (O : OutcPub) (iA : ℕ) (v : StgVw Lq) (j : Fin 256) : K :=
  algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA
    ((outcLay O 14).aOff ocC_MULT) 12 v (msbBits 12 j.val))

noncomputable def shdOutcPlG {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
    (U : K) (xE : ColEx Lq) (O : OutcPub) (iA : ℕ) (v : StgVw Lq)
    (p : Fin 12) : (Fin 12 → Bool) → GF :=
  stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff (ocC_X + p.val)) 12 v

/-- Concrete `ΛO` at `A_out` view position `iA` (verdict-independent). -/
noncomputable def shd_ΛOG {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}
    (U : K) (xE : ColEx Lq) (O : OutcPub) (iA : ℕ) :
    StgVw Lq → List (List UInt8 × K) → Prop :=
  stgLkOut (shdOutcLimbG U xE O iA) (shdOutcPlG U xE O iA) (shdOutcMultG U xE O iA)

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ} (xE : ColEx L)

/-- **THE REAL `ΦO`**: stage OUT-C's define polynomial over the view, at the schedule `Wout` reads (as `stgFstO`). -/
noncomputable def sshΦOG (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K :=
  stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
    (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO)

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **An `A_out` plane at `(aOff p, 12)` before the base projection**, at stage OUT-C's opening geometry. -/
noncomputable def shdOutcAG (U : K) (xE : ColEx Lq) (O : OutcPub) (rA iA p : ℕ) (w : StgVw Lq) :
    (Fin 12 → Bool) → K :=
  stgPlKG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff p) 12 w

end Sec

section Sec
variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}

/-- DZC's denominator of lookup `j` on the unprojected `A_out` planes (`dzcDen` at a cube point). -/
noncomputable def shdOutcDenG (U : K) (xE : ColEx Lq) (O : OutcPub) (rA iA : ℕ) (w : StgVw Lq)
    (α g : K) (j : Fin 12) (c : Fin 12 → Bool) : K :=
  α - ((((dLookCst j : ℤ) : K) + g) + shdOutcAG U xE O rA iA (ocC_X + (dLookPl j).val) w c * ((dLookCoef j : ℤ) : K))

/-- **The OUT-C byte slots' clause equations at every reading** (defined, not assumed), on the `A_out` planes and the
helpers `hd` at one view `w`: LZC's single relation, DZC's six pair relations, TAB's relation and its helper pad. -/
def ShdOutcSlotsTG (U : K) (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (xE : ColEx Lq) (O : OutcPub) (rA iA : ℕ)
    (w : StgVw Lq) (hd : OutCHelpers K 12 12 12 12) (G : QB Lq → Dig) (τ : List (TItem × Dig)) : Prop :=
  ∀ hdr core ch rs, StgRd key domain Lq Pof 2 hdrLen bgaOf G τ hdr core ch rs →
    ch.length = 2
    ∧ (∀ z, hd.1 z * ((ch.getD 1 Fp2.zero).toK U - (shdOutcAG U xE O rA iA ocC_LIMB w z
        + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF))) - 1 = 0)
    ∧ (∀ (k : Fin 6) (c : Fin 12 → Bool),
        hd.2.1 k c * shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx1 k) c
          * shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx2 k) c
        - (shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx1 k) c
          + shdOutcDenG U xE O rA iA w ((ch.getD 1 Fp2.zero).toK U)
            ((ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)) (pIdx2 k) c) = 0)
    ∧ (∀ c : Fin 12 → Bool, hd.2.2.1 c * ((ch.getD 1 Fp2.zero).toK U
          - (((msbIndex 12 c % 256 : ℕ) : K) + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF)))
        - shdOutcAG U xE O rA iA ocC_MULT w c = 0)
    ∧ (∀ c : Fin 12 → Bool, (1 - (if msbIndex 12 c < 256 then (1 : K) else 0)) * hd.2.2.1 c = 0)

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

open Classical in
/-- **A STANDALONE `stgΦB` AT ONE DRAW IS ITS TABLE SIDE'S CUBE SUM**, the tables read through the whole list
(the `eq` table first). -/
theorem stgΦB_sa_evalLG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc) (hIOd : StgCsIODeg U hbij P.endpointLogN pOk csIO)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k n e sdeg m : ℕ)
    (hhd : hd.length = k) (hmn : m ≤ n)
    (hkind : P.kind k = .standalone) (hsh : Block.slotShape P k = (n, e, sdeg))
    (restTabs : List Block.Tab) (poly : List Fp2 → Fp2) (y : Fin (P0.draws k) → K)
    (hdef : P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y)
      = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, poly, []⟩)
    (hok : ∀ t ∈ restTabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyK : (ℕ → K) → K)
    (hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (poly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDeg : ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyK (fun idx => g idx x))) :
    stgΦB U hbij P0 P (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd k (stgWords U hbij y)
      = if tabsFit n restTabs then
          cubeSum (fun x : Fin (stgN P0 k) → K => polyK (fun idx =>
            ((.eq ((stgWords U hbij y).take m) 0 :: restTabs).map (stgTabK U hbij P
              (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) n e x)).getD idx 0))
        else 0 := by
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  have htake : (hd ++ [stgWords U hbij y]).take k = hd := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hgetD : (hd ++ [stgWords U hbij y]).getD k [] = stgWords U hbij y := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hhd]
  have hdef' : P.define k ⟨bga.1, bga.2.1, bga.2.2, (hd ++ [stgWords U hbij y]).take k⟩
      ((hd ++ [stgWords U hbij y]).getD k [])
      = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, poly, []⟩ := by
    rw [htake, hgetD]; exact hdef
  have hok' : ∀ t ∈ (.eq ((stgWords U hbij y).take m) 0 :: restTabs), TabPrivOK pOk t := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · intro p hp; cases hp
    · exact hok t ht
  have hcan' : ∀ t ∈ (.eq ((stgWords U hbij y).take m) 0 :: restTabs), ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he; rcases List.mem_cons.mp ht with rfl | ht
    · cases he; exact fun a ha => stgWords_canon U hbij y a (List.mem_of_mem_take ha)
    · exact hcan t ht pt s he
  obtain ⟨heqSp, hdegSp⟩ := stgSpT_eval_and_degG U hbij hU xE P0 P hP
    lc h Q eC rA rH iA iH pOk csIO v hlc hIOd bga (hd ++ [stgWords U hbij y]) k n e sdeg hsh _ _ _ hdef' hok' hcan'
    polyK hpK hpDeg
  have hguard : IndDegLE (Block.slotShape P0 k).2.2 (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) k)
      ∧ ∀ hk ∈ ([] : List (ℕ × Fp2)), IndDegLE (Block.slotShape P0 hk.1).2.2
          (stgSpT U hbij P0 P cs bga (hd ++ [stgWords U hbij y]) hk.1) :=
    ⟨hdegSp, fun _ hm => absurd hm List.not_mem_nil⟩
  unfold stgΦB
  rw [hdef]
  dsimp only
  rw [ite_eq_left hguard, hkind]
  dsimp only
  rw [heqSp]
  have hfit_iff : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) ↔ tabsFit n restTabs := by
    constructor
    · exact fun hf t ht => hf t (List.mem_cons_of_mem _ ht)
    · intro hf t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · show 0 + ((stgWords U hbij y).take m).length ≤ n
        rw [List.length_take, stgWords_length]; omega
      · exact hf t ht
  by_cases hfit : tabsFit n restTabs
  · have hfit' : tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := hfit_iff.mpr hfit
    simp only [hfit, hfit', ↓reduceIte]
    rfl
  · have hfit' : ¬ tabsFit n (.eq ((stgWords U hbij y).take m) 0 :: restTabs) := fun hf => hfit (hfit_iff.mp hf)
    simp only [hfit, hfit', ↓reduceIte]
    unfold cubeSum; simp

/-- **OUTC-05 DZC'S PAIR RELATIONS AT EVERY CUBE POINT, from its define polynomial vanishing at every draw.** -/
theorem outc_dzc_pairsG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (hd : List (List Fp2)) (hhd : hd.length = 5)
    (hzero : ∀ y : Fin (P0.draws 5) → K, stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (OutcV.bga ch) hd 5 (stgWords U hbij y) = 0)
    (ld : ℕ) (hld0 : Vo.pub.ldo = ld) (c : Fin ld → Bool) (k : ℕ) (hk : k < 6) :
    dzcPairG U ((ch.getD 1 Fp2.zero).toK U) (((ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))).toK U)
      (fun idx => ((outcDzcRest Vo.pub Vo.geo).map
        (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) ld 1
          (fun i : Fin (stgN P0 5) => (bit (cptS ld c i) : K)))).getD (idx - 1) 0) k = 0 := by
  subst hld0
  revert c
  set O := Vo.pub with hO
  set G := Vo.geo with hG
  set ldo := O.ldo with hldo
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  intro c
  set alpha := ch.getD 1 Fp2.zero with halpha_def
  set gU8 := (ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8)) with hgU8_def
  set kNum := kI (2 * O.g0 * O.cn) with hkNum
  set kDv := kI (2 ^ O.tn) with hkDv
  set kDen := kI (2 ^ (O.tn + 1)) with hkDen
  have hdraws : P0.draws 5 = ldo + 11 := by rw [hP.1]; show ldo + 10 + 1 = ldo + 11; omega
  have hN : stgN P0 5 = ldo + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hgU8 : gU8.Canon := Fp2.canon_mulBase _ _
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hfit : tabsFit ldo (outcDzcRest O G) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · show (supp O.d (2 ^ ldo)).length = 2 ^ ldo
      simp [supp]
    · rcases List.mem_append.mp ht with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1; trivial
        · rcases List.mem_cons.mp ht2 with rfl | ht2
          · trivial
          · exact absurd ht2 List.not_mem_nil
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht3; trivial
  have hok : ∀ t ∈ outcDzcRest O G, TabPrivOK (fun _ => False) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_pub _ _
    · rcases List.mem_append.mp ht with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1
          exact tabPrivOK_a_rho _ _ _ _
        · rcases List.mem_cons.mp ht2 with rfl | ht2
          · exact tabPrivOK_a_fixed _ _ _ _ _
          · exact absurd ht2 List.not_mem_nil
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht3
        exact tabPrivOK_h_rho _ _ _ _ _
  have hcan : ∀ t ∈ outcDzcRest O G, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_append.mp ht with ht12 | ht3
    · rcases List.mem_append.mp ht12 with ht1 | ht2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1; cases he
      · rcases List.mem_cons.mp ht2 with rfl | ht2; · cases he
        exact absurd ht2 List.not_mem_nil
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht3; cases he
  -- the draw of a batching `m`
  let yOf : (ℕ → K) → Fin (P0.draws 5) → K := fun m i =>
    if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m (i.val - ldo)
  have hym : ∀ (m : ℕ → K) (j : ℕ) (hj : ldo + j < P0.draws 5), yOf m ⟨ldo + j, hj⟩ = m j := by
    intro m j hj
    simp [yOf]
  have hyb : ∀ (m : ℕ → K) a (ha : a < ldo), yOf m ⟨a, by omega⟩ = bit (c ⟨a, ha⟩) := by
    intro m a ha
    simp [yOf, ha]
  have hmu_lt : ∀ kk, kk < 10 → ldo + kk < P0.draws 5 := fun kk hkk => by omega
  have hzeta_lt : ldo + 10 < P0.draws 5 := by omega
  -- the table reader at `(c, 0)` through the whole list, at a draw `y`
  let gOf : (Fin (P0.draws 5) → K) → ℕ → K := fun y idx =>
    ((.eq ((stgWords U hbij y).take ldo) 0 :: outcDzcRest O G).map
      (stgTabK U hbij Vo.bp cs ldo 1 (fun i : Fin (stgN P0 5) => (bit (cptS ldo c i) : K)))).getD idx 0
  have hall : ∀ m : ℕ → K, (∀ j, j < 11 → m j ≠ 0) →
      dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (gOf (yOf m)) = 0 := by
    intro m hm
    have hZ : ∀ i ∈ Z_range (P0.draws 5) ldo 11, yOf m i ≠ 0 := by
      intro i hi
      simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnl : ¬ i.val < ldo := by omega
      show (if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m (i.val - ldo)) ≠ 0
      simp only [hnl, ↓reduceDIte]
      exact hm _ (by omega)
    have hdef := outcDefDZC_ok U hbij hU O G ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, hd⟩ hdraws
      (yOf m) hZ
    have hev := stgΦB_sa_evalLG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v hlc
      hIO_vac (OutcV.bga ch) hd 5 ldo 1 5 ldo hhd le_rfl rfl rfl (outcDzcRest O G)
      (dzcPoly (((stgWords U hbij (yOf m)).drop ldo).take 10) ((stgWords U hbij (yOf m)).getD (ldo + 10) Fp2.zero)
        alpha gU8 kNum kDv kDen) (yOf m) hdef hok hcan
      (fun g => g 0 * dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m g)
      (fun vals hv => by
        unfold dzcRestG dzcHsK dzcPairG
        unfold dzcPoly
        obtain ⟨hzc, hzeq⟩ := zfoldW_toK U hU vals ((stgWords U hbij (yOf m)).getD (ldo + 10) Fp2.zero)
        let muW := ((stgWords U hbij (yOf m)).drop ldo).take 10
        let denF := fun (l : ℕ × ℤ × ℤ) => denW vals alpha gU8 (2 + l.1) l.2.1 l.2.2
        obtain ⟨hhsc, hhseq⟩ := foldl_range_add_toK U
          (fun kk =>
            let d1 := denF (dzcLks.getD (2 * kk) (0, 0, 0))
            let d2 := denF (dzcLks.getD (2 * kk + 1) (0, 0, 0))
            (vg muW (3 + kk)).mul ((((vg vals (15 + kk)).mul d1).mul d2).sub (d1.add d2)))
          (fun _ => Fp2.canon_mul _ _) 6
        rw [Fp2.toK_mul U hU,
            Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hhsc,
            Fp2.toK_mul U hU,
            Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
            Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
            vg_drop_take_toK U hbij (yOf m) ldo 10 0 (by norm_num) (by omega), hym m 0,
            vg_drop_take_toK U hbij (yOf m) ldo 10 1 (by norm_num) (by omega), hym m 1,
            vg_drop_take_toK U hbij (yOf m) ldo 10 2 (by norm_num) (by omega), hym m 2,
            Fp2.toK_sub U _ _ (Fp2.canon_sub _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _)) (lbW_canon _ _),
            Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
            Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
            Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_add _ _) Fp2.canon_one,
            Fp2.toK_add U _ _ (lbW_canon _ _) (lbW_canon _ _), Fp2.toK_one, Fp2.toK_mul U hU,
            Fp2.toK_sub U _ _ (Fp2.canon_sub _ _ (Fp2.canon_add _ _) (vg_canon hv 3)) (mb_canon _ _),
            Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (vg_canon hv 3),
            Fp2.toK_add U _ _ (vg_canon hv 2) (kI_canon _), mb_toK,
            hhseq,
            Fp2.toK_mul U hU, vg_drop_take_toK U hbij (yOf m) ldo 10 9 (by norm_num) (by omega), hym m 9,
            Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
            hzeq, stgWords_getD_toK U hbij (yOf m) (ldo + 10) hzeta_lt, hym m 10,
            lbW_toK U vals 4, lbW_toK U vals 8]
        simp only [vg_toK_map]
        congr 2
        congr 1
        refine Finset.sum_congr rfl (fun kk hkk => ?_)
        have hk6 : kk < 6 := Finset.mem_range.mp hkk
        simp only [hk6, ↓reduceDIte]
        rw [Fp2.toK_mul U hU,
            vg_drop_take_toK U hbij (yOf m) ldo 10 (3 + kk) (by omega) (by omega), hym m (3 + kk),
            Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (Fp2.canon_add _ _),
            Fp2.toK_mul U hU, Fp2.toK_mul U hU,
            Fp2.toK_add U _ _ (denW_canon _ _ _ halpha _ _ _) (denW_canon _ _ _ halpha _ _ _),
            denW_toK U vals alpha gU8 halpha hgU8, denW_toK U vals alpha gU8 halpha hgU8, vg_toK_map])
      (fun g hg => by
        have hrh := indDegLE_lbK g hg 4
        have hsg := indDegLE_lbK g hg 8
        have hkd : IndDegLE 1 (fun x => g 14 x * kDen.toK U) := IndDegLE_mulc (hg 14) _
        have hc0 : IndDegLE 2 (fun x => (((g 2 x * kNum.toK U) + (g 14 x * kDv.toK U))
            - ((g 14 x * kDen.toK U) * g 5 x)) - lbK (fun idx => g idx x) 4) :=
          IndDegLE.sub (IndDegLE.sub
            (IndDegLE.mono (IndDegLE.add (IndDegLE_mulc (hg 2) _) (IndDegLE_mulc (hg 14) _)) (by norm_num))
            (IndDegLE.mul hkd (hg 5))) (IndDegLE.mono hrh (by norm_num))
        have hc1 : IndDegLE 2 (fun x => ((lbK (fun idx => g idx x) 8 + lbK (fun idx => g idx x) 4) + 1)
            - (g 14 x * kDen.toK U)) :=
          IndDegLE.mono (IndDegLE.sub (IndDegLE.add (IndDegLE.add hsg hrh) (IndDegLE.const 1)) hkd) (by norm_num)
        have hc2 : IndDegLE 2 (fun x => ((g 2 x + (kI 32768).toK U) - g 3 x) - (g 4 x * mbC 256)) :=
          IndDegLE.mono (IndDegLE.sub (IndDegLE.sub (IndDegLE.add (hg 2) (IndDegLE.const _)) (hg 3))
            (IndDegLE_mulc (hg 4) _)) (by norm_num)
        have hcl : IndDegLE 2 (fun x =>
            (((m 0 * ((((g 2 x * kNum.toK U) + (g 14 x * kDv.toK U)) - ((g 14 x * kDen.toK U) * g 5 x))
              - lbK (fun idx => g idx x) 4))
              + (m 1 * (((lbK (fun idx => g idx x) 8 + lbK (fun idx => g idx x) 4) + 1) - (g 14 x * kDen.toK U))))
              + (m 2 * (((g 2 x + (kI 32768).toK U) - g 3 x) - (g 4 x * mbC 256))))) :=
          IndDegLE.add (IndDegLE.add (IndDegLE.cmul _ hc0) (IndDegLE.cmul _ hc1)) (IndDegLE.cmul _ hc2)
        have hhs : IndDegLE 3 (fun x => dzcHsK U (alpha.toK U) (gU8.toK U) m (fun idx => g idx x)) := by
          unfold dzcHsK
          refine indDegLE_finset_sum (Finset.range 6) _ (fun kk hkk => ?_)
          have hk6 : kk < 6 := Finset.mem_range.mp hkk
          simp only [hk6, ↓reduceDIte]
          unfold dzcPairG
          have hd1 := indDegLE_denK U (alpha.toK U) (gU8.toK U) g hg
            (2 + (dzcLks.getD (2 * kk) (0, 0, 0)).1) (dzcLks.getD (2 * kk) (0, 0, 0)).2.1
            (dzcLks.getD (2 * kk) (0, 0, 0)).2.2
          have hd2 := indDegLE_denK U (alpha.toK U) (gU8.toK U) g hg
            (2 + (dzcLks.getD (2 * kk + 1) (0, 0, 0)).1) (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.1
            (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.2
          exact IndDegLE.cmul _ (IndDegLE.sub (IndDegLE.mul (IndDegLE.mul (hg (15 + kk)) hd1) hd2)
            (IndDegLE.mono (IndDegLE.add hd1 hd2) (by norm_num)))
        have hzf : IndDegLE 1 (fun x => ∑ r ∈ Finset.range 12, g (2 + r) x * (m 10) ^ r) :=
          indDegLE_finset_sum (Finset.range 12) _ (fun r _ => IndDegLE_mulc (hg (2 + r)) _)
        have hpad : IndDegLE 3 (fun x => m 9 * ((1 - g 1 x) * (∑ r ∈ Finset.range 12, g (2 + r) x * (m 10) ^ r))) :=
          IndDegLE.mono (IndDegLE.cmul _ (IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) hzf)) (by norm_num)
        have hall3 : IndDegLE 3 (fun x =>
            dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (fun idx => g idx x)) := by
          unfold dzcRestG
          exact IndDegLE.add (IndDegLE.add (IndDegLE.mul (hg 1) hcl) hhs) hpad
        exact IndDegLE.mono (IndDegLE.mul (hg 0) hall3) (by norm_num))
    rw [hzero (yOf m), ite_eq_left hfit] at hev
    have he0 : ∀ x : Fin (stgN P0 5) → K,
        ((.eq ((stgWords U hbij (yOf m)).take ldo) 0 :: outcDzcRest O G).map (stgTabK U hbij Vo.bp cs ldo 1 x)).getD 0 0
          = eqDrawK ldo ldo 1 (by omega) (yOf m) x :=
      fun x => stgTabK_eq_draw U hbij Vo.bp cs ldo ldo 1 (by omega) le_rfl (yOf m) x
    have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 5) → K => eqDrawK ldo ldo 1 (by omega) (yOf m) x
        * dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (fun idx =>
          ((.eq ((stgWords U hbij (yOf m)).take ldo) 0 :: outcDzcRest O G).map
            (stgTabK U hbij Vo.bp cs ldo 1 x)).getD idx 0)) := by
      refine hev.trans (congrArg cubeSum (funext fun x => ?_))
      rw [← he0 x]
    have hcube := cube_eqDraw_single (M := P0.draws 5) (N := stgN P0 5) ldo (by omega) hN (yOf m) c (hyb m)
      (fun x : Fin (stgN P0 5) → K =>
        dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (fun idx =>
          ((.eq ((stgWords U hbij (yOf m)).take ldo) 0 :: outcDzcRest O G).map
            (stgTabK U hbij Vo.bp cs ldo 1 x)).getD idx 0))
    rw [hcube] at hev'
    exact hev'.symm
  -- two batchings that differ only at `3 + k`
  let m1 : ℕ → K := fun _ => 1
  let m2 : ℕ → K := fun j => if j = 3 + k then 2 else 1
  have h2 : (2 : K) ≠ 0 := ZK60.Exec.two_ne_zero_K (K := K)
  have hm1 : ∀ j, j < 11 → m1 j ≠ 0 := fun _ _ => one_ne_zero
  have hm2 : ∀ j, j < 11 → m2 j ≠ 0 := by
    intro j _
    show (if j = 3 + k then (2 : K) else 1) ≠ 0
    split_ifs
    · exact h2
    · exact one_ne_zero
  have hW : gOf (yOf m2) = gOf (yOf m1) := by
    have e : (stgWords U hbij (yOf m2)).take ldo = (stgWords U hbij (yOf m1)).take ldo :=
      stgWords_take_congr U hbij (yOf m2) (yOf m1) ldo (fun i hi => by
        show (if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m2 (i.val - ldo))
          = (if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m1 (i.val - ldo))
        simp only [hi, ↓reduceDIte])
    funext idx
    show ((.eq ((stgWords U hbij (yOf m2)).take ldo) 0 :: outcDzcRest O G).map _).getD idx 0
      = ((.eq ((stgWords U hbij (yOf m1)).take ldo) 0 :: outcDzcRest O G).map _).getD idx 0
    rw [e]
  have e1 := hall m1 hm1
  have e2 := hall m2 hm2
  rw [hW] at e2
  have hp := dzcRestG_pair U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m1 m2 (gOf (yOf m1)) k hk
    (fun j hj => by
      show (if j = 3 + k then (2 : K) else 1) = 1
      exact ite_eq_right hj)
  rw [e1, e2, sub_zero] at hp
  have hm23 : m2 (3 + k) - m1 (3 + k) = 1 := by
    show (if 3 + k = 3 + k then (2 : K) else 1) - 1 = 1
    rw [ite_eq_left rfl]
    norm_num
  rw [hm23, one_mul] at hp
  have hcg : dzcPairG U (alpha.toK U) (gU8.toK U) (fun idx => ((outcDzcRest O G).map
        (stgTabK U hbij Vo.bp cs ldo 1 (fun i : Fin (stgN P0 5) => (bit (cptS ldo c i) : K)))).getD (idx - 1) 0) k
      = dzcPairG U (alpha.toK U) (gU8.toK U) (gOf (yOf m1)) k := by
    refine dzcPairG_congr U _ _ _ _ k (fun i hi => ?_)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rfl
  rw [hcg]
  exact hp.symm

end Sec

/-! ## Non-vacuity -/

/-- **Failure control at S's salted extractor**: the empty log opens no column of `6` rows. -/
theorem fx_nil_ne {L : ℕ} (tag : MTag) (h64 : 64 ≤ L) (c : ColR 6) (rb : Option (List UInt8)) :
    cxS tag L h64 1 6 [] rb 0 ≠ c.1 := by
  rw [cxS_nil]
  intro h
  have h6 := c.2
  rw [← h] at h6
  simp at h6

/-- Premises (failure control): at `L ≥ 2^20` S's salted extractor reads no column from the empty log. Honest: it reads
an opened column, and this file's twins read it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (c : ColR 6) (rb : Option (List UInt8)),
    cxS tag L h64 1 6 [] rb 0 ≠ c.1
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6),
      ℓ ≠ root →
        cxS tag L h64 1 6
          [((saltedMerkleEncB tag L 6 h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hr).nodeQ ℓ sib, root)]
          (some root.toList) 0 = c.1)
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub) (iA : ℕ) (v : StgVw L),
      shdOutcLimbG (1 : GF) (cxS tag L h64) O iA v
        = stgPlBG (1 : GF) (cxS tag L h64) ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_LIMB)
          12 v

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), ⟨le_rfl, fun tag h64 c rb => SWOutA.fx_nil_ne tag h64 c rb⟩,
    fun tag h64 hr s ℓ sib root c hne => cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne,
    fun _ _ _ _ _ => rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
