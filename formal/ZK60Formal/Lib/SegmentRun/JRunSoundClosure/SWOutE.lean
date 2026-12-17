/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 31: **OUT-C's W16R2 stage lemmas, generic in the
column extractor** (FINDING J7c-2 for OUT-C: at S OUT-C's openings are checked at rule `lrV2`, one salted query per
leaf, so v1's extraction reads no column at S's roots). Each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged; already-twinned names (`SWLam`, `SWBaseA`,
`SWBaseB`, `SWOpen`, `SWRun`, the earlier `SWOut*` files) are used in place of their originals.

Twins (sources `RunStgShieldOutTzc`, `RunStgShieldDg`, `RunStgShieldOutCube`, `RunStgShieldOutRd`, `RunStgShieldOutAtN`): `outc_ss_cubeG`, `outc_ss_liveG`, `outc_ss_spT_degG`, `outc_tzc_comboG`, `outc_identA1G`, `outc_tzc_valsG`, `stgPlB_slice1G`, `outc_tzcG`, `vwLoc_stgPlBG`, `shd_outc_bytes_rdG`, `vwLoc_sshΦO_anyG`, `stg_outc_def_zero_tauAG`, `shd_outc_zero_rdAG`, `shdOutcDen_eqG`, `shd_hLO_of_slotsTG`.

No premise added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's salted extractor `SWExt.cxS` (`L = 2^20`, `6`
rows): an opened column is read, and a twin of this file reads S's extractor (honest); failure control: the empty log
opens no column, so the extractor is not constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutD
import ZK60Formal.RunStgShieldOutTzc
import ZK60Formal.RunStgShieldOutRd
import ZK60Formal.RunStgShieldOutAtN
import ZK60Formal.RunStgShieldOutCube
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE

open ZK60.ProtocolClassify
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Out (OutCPublic)
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV (OutcPub outcLay ocC_LIMB ocC_X ocC_MULT ocH_LO ocH_D0 ocH_GU8 ocH_U tagU8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutD

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **SS'S CUBE SUM** over the twelve-bit cube (`ldo = 12`): `Σ_c supp_d(c)·x(c)·x(c)`. -/
theorem outc_ss_cubeG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (rA rH iA iH : ℕ) (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc) (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2))
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hlc : 0 < Vo.bp.logCols) :
    cubeSum (stgSpT U hbij P0 Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) bga hd 1)
      = ∑ c : Fin 12 → Bool, (if msbIndex 12 c < Vo.pub.d then (1 : K) else 0)
          * shdOutcAG U xE O rA iA ocC_X w c * shdOutcAG U xE O rA iA ocC_X w c := by
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have heq := (stgSpT_eval_and_degG U hbij hU xE P0 Vo.bp hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (fun _ => False) csIO w hlt hIO_vac bga hd 1 Vo.pub.ldo 1 4 rfl
    [.pub (supp Vo.pub.d (2 ^ Vo.pub.ldo)),
     .priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
       rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0),
       (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 1 + 0), 0⟩]
    ssPoly [] (outcDefSS_ok Vo.pub Vo.geo)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun g => (g 0 * g 1) * g 1)
    (fun vals _ => by unfold ssPoly; rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, vg_toK_map, vg_toK_map])
    (fun g hg => IndDegLE.mono (IndDegLE.mul (IndDegLE.mul (hg 0) (hg 1)) (hg 1)) (by norm_num))).1
  rw [heq]
  have hN : stgN P0 1 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.ldo + 1 = 13; omega
  have hfit : tabsFit Vo.pub.ldo
      [.pub (supp Vo.pub.d (2 ^ Vo.pub.ldo)),
       .priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
         rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0),
         (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 1 + 0), 0⟩] := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · show (supp Vo.pub.d (2 ^ Vo.pub.ldo)).length = 2 ^ Vo.pub.ldo
      simp [supp]
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    · exact absurd ht List.not_mem_nil
  simp only [hfit, ↓reduceIte]
  rw [hldo]
  have hsl : (supp Vo.pub.d (2 ^ 12)).length = 2 ^ 12 := by simp [supp]
  rw [cube_sel_split 12 hN _ (fun w' hw' => by
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [stgTabK_pub_ext1 U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12
      hN _ w' hw', zero_mul, zero_mul])]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
  rw [stgTabK_pub_cptS U hbij Vo.bp _ 12 c hN _ hsl, supp_getD_toK U _ _ _ (msbIndex_lt 12 c),
    outc_identAG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c ocC_X _ (by rw [← hldo]; rfl)]

/-- **SS's cube sum at the live channels**: `Σ_c supp_d(c)·x(c)² = Σ_i x_i²` (`x_i` the plane `X` at `msbBits 12 i`). -/
theorem outc_ss_liveG (O : OutcPub) (rA iA : ℕ) (w : StgVw Lq) {d : ℕ} (dd : ℕ) (hdd : dd = d) (hd4 : d ≤ 4096) :
    ∑ c : Fin 12 → Bool, (if msbIndex 12 c < dd then (1 : K) else 0)
        * shdOutcAG U xE O rA iA ocC_X w c * shdOutcAG U xE O rA iA ocC_X w c
      = algebraMap GF K (∑ i : Fin d,
          stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w
            (msbBits 12 i.val)
          * stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w
            (msbBits 12 i.val)) := by
  rw [hdd]
  have hinj : Function.Injective (fun i : Fin d => msbBits 12 i.val) := fun a a' h =>
    Fin.ext (msbBits12_eq_of a.val a'.val (by omega) (by omega) h)
  rw [cube_sum_of_pad (fun i : Fin d => msbBits 12 i.val) hinj
    (fun c => (if msbIndex 12 c < d then (1 : K) else 0)
      * shdOutcAG U xE O rA iA ocC_X w c * shdOutcAG U xE O rA iA ocC_X w c)
    (fun c hc => by
      rw [ite_eq_right (fun hlt => hc ⟨⟨msbIndex 12 c, hlt⟩, msbBits_msbIndex 12 c⟩), zero_mul, zero_mul]),
    map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi := i.isLt
  rw [msbIndex_msbBits 12 i.val (lt_of_lt_of_le (by omega : i.val < 4096) (by norm_num)), ite_eq_left hi, one_mul,
    shdOutcA_algG, map_mul]

end Sec

section Sec
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (xE : ColEx L)

omit [Fintype K] [DecidableEq K] in
theorem outc_ss_spT_degG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) :
    IndDegLE (Block.slotShape P0 1).2.2
      (stgSpT U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) bga hd 1) := by
  let O := Vo.pub; let G := Vo.geo; let L0 := outcLay O G.bLogN
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  exact (stgSpT_eval_and_degG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v
    hlc hIO_vac bga hd 1 O.ldo 1 4 rfl
    [.pub (supp O.d (2 ^ O.ldo)),
     .priv ⟨.a, [(L0.aOff ocC_X, Fp2.one)], L0.aLog.getD ocC_X 0,
       rhoC 0 (L0.aLog.getD ocC_X 0), L0.aMaskBase + 2 * (L0.prefixA 1 + 0), 0⟩]
    ssPoly [] (outcDefSS_ok O G)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun g => (g 0 * g 1) * g 1)
    (fun vals _ => by unfold ssPoly; rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, vg_toK_map, vg_toK_map])
    (fun g hg => IndDegLE.mono (IndDegLE.mul (IndDegLE.mul (hg 0) (hg 1)) (hg 1)) (by norm_num))).2

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **OUTC-02 TZC'S CLAUSES AT `To`'S ENTRY `0` AND ITS HOSTED SUM, from its define polynomial vanishing at every
draw.** -/
theorem outc_tzc_comboG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (ch : List Fp2) (hd : List (List Fp2)) (hhd : hd.length = 2)
    (hzero : ∀ y : Fin (P0.draws 2) → K, stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (OutcV.bga ch) hd 2 (stgWords U hbij y) = 0) :
    tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 2
      - tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1
      * tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1 = 0
    ∧ tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1
      - l3K (tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K))) 3 = 0
    ∧ ((tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1
      + tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1)
      - l3K (tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K))) 6)
      - l3K (tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K))) 9 = 0
    ∧ cubeSum (fun x : Fin (stgN P0 2) → K =>
        tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) x 0
          * ((tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) x 2
            + l3K (tzcR U hbij Vo (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) x) 6) - (kI Vo.pub.ceps).toK U))
      = cubeSum (stgSpT U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) (OutcV.bga ch) hd 1) := by
  set O := Vo.pub with hO
  set G := Vo.geo with hG
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  have hdraws : P0.draws 2 = 7 := by rw [hP.1]; rfl
  have hN : stgN P0 2 = OutcPub.toLog + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have hj1 : 1 < P0.draws 2 := by omega
  have hj2 : 2 < P0.draws 2 := by omega
  have hj3 : 3 < P0.draws 2 := by omega
  have hj4 : 4 < P0.draws 2 := by omega
  have hj5 : 5 < P0.draws 2 := by omega
  have hj6 : 6 < P0.draws 2 := by omega
  have hm : OutcPub.toLog ≤ P0.draws 2 := by show 1 ≤ P0.draws 2; omega
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hfit : tabsFit OutcPub.toLog (outcTzcRest O G) := by
    intro t ht
    unfold outcTzcRest at ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1
      rcases ht1 with rfl | rfl | rfl
      · show (supp 1 (2 ^ OutcPub.toLog)).length = 2 ^ OutcPub.toLog
        simp [supp]
      · trivial
      · trivial
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht2
      trivial
  have hok : ∀ t ∈ outcTzcRest O G, TabPrivOK (fun _ => False) t := by
    intro t ht
    unfold outcTzcRest at ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · rcases List.mem_cons.mp ht1 with rfl | ht1; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht1 with rfl | ht1; · exact tabPrivOK_a_rho _ _ _ _
      rcases List.mem_cons.mp ht1 with rfl | ht1; · exact tabPrivOK_a_rho _ _ _ _
      exact absurd ht1 List.not_mem_nil
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht2
      exact tabPrivOK_a_rho _ _ _ _
  have hcan : ∀ t ∈ outcTzcRest O G, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    unfold outcTzcRest at ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · rcases List.mem_cons.mp ht1 with rfl | ht1; · cases he
      rcases List.mem_cons.mp ht1 with rfl | ht1; · cases he
      rcases List.mem_cons.mp ht1 with rfl | ht1; · cases he
      exact absurd ht1 List.not_mem_nil
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht2; cases he
  set Css : K := cubeSum (stgSpT U hbij P0 Vo.bp cs (OutcV.bga ch) hd 1) with hCss
  set Hs : K := cubeSum (fun x : Fin (stgN P0 2) → K =>
    tzcR U hbij Vo cs x 0 * ((tzcR U hbij Vo cs x 2 + l3K (tzcR U hbij Vo cs x) 6) - (kI O.ceps).toK U)) with hHs
  have hcl := tzc_combo5 (ZK60.Exec.two_ne_zero_K (K := K))
    (tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 2
      - tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1
      * tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1)
    (tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1
      - l3K (tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K))) 3)
    (((tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1
      + tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1)
      - l3K (tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K))) 6)
      - l3K (tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K))) 9)
    ((1 - tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 0)
      * (tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1
        + 1 * tzcR U hbij Vo cs (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 2))
    (Hs - Css) ?_
  · exact ⟨hcl.1, hcl.2.1, hcl.2.2.1, sub_eq_zero.mp hcl.2.2.2⟩
  intro μ0 μ1 μ2 μ3 ν h0 h1 h2 h3 h4
  let y : Fin (P0.draws 2) → K := fun i =>
    if i.val = 1 then μ0 else if i.val = 2 then μ1 else if i.val = 3 then μ2 else if i.val = 4 then μ3
    else if i.val = 5 then ν else if i.val = 6 then 1 else 0
  have hy1 : y ⟨1, hj1⟩ = μ0 := by simp [y]
  have hy2 : y ⟨2, hj2⟩ = μ1 := by simp [y]
  have hy3 : y ⟨3, hj3⟩ = μ2 := by simp [y]
  have hy4 : y ⟨4, hj4⟩ = μ3 := by simp [y]
  have hy5 : y ⟨5, hj5⟩ = ν := by simp [y]
  have hy6 : y ⟨6, hj6⟩ = 1 := by simp [y]
  have hyb : ∀ a (ha : a < OutcPub.toLog), y ⟨a, by omega⟩ = bit ((fun _ : Fin OutcPub.toLog => false) ⟨a, ha⟩) := by
    intro a ha
    have ha0 : a = 0 := by
      have e : OutcPub.toLog = 1 := rfl
      omega
    subst ha0
    simp [y, bit]
  have hZ : ∀ i ∈ Z_range (P0.draws 2) 1 6, y i ≠ 0 := by
    intro i hi
    simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hv : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases hv with hv | hv | hv | hv | hv | hv <;> simp [y, hv, h0, h1, h2, h3, h4]
  have hdef := outcDefTZC_ok U hbij hU O G hdraws y hZ
  have hev := stgΦB_host_evalG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v hlc hIO_vac
    (OutcV.bga ch) hd 2 1 5 OutcPub.toLog 1 3 OutcPub.toLog hhd (by norm_num) hj5 hm le_rfl rfl rfl
    (outc_ss_spT_degG U hbij xE hU P0 Vo hP lc h Q eC rA rH iA iH csIO v hlc (OutcV.bga ch) hd)
    (outcTzcRest O G)
    (tzcPoly (((stgWords U hbij y).drop 1).take 4) ((stgWords U hbij y).getD 5 Fp2.zero)
      ((stgWords U hbij y).getD 6 Fp2.zero) (kI O.ceps)) y
    hdef hok hcan
    (fun g =>
      let dl := l3K g 4
      let a1 := l3K g 7
      let a2 := l3K g 10
      let pad := (1 - g 1) * (g 2 + y ⟨6, hj6⟩ * g 3)
      let zc := (((y ⟨1, hj1⟩ * (g 3 - g 2 * g 2)) + (y ⟨2, hj2⟩ * (g 2 - dl)))
        + (y ⟨3, hj3⟩ * (((g 2 + g 2) - a1) - a2))) + (y ⟨4, hj4⟩ * pad)
      (g 0 * zc) + ((y ⟨5, hj5⟩ * g 1) * ((g 3 + a1) - (kI O.ceps).toK U)))
    (fun vals hv => by
      unfold tzcPoly
      rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU,
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y 1 4 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y 1 4 1 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y 1 4 2 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y 1 4 3 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ (vg_canon hv 2) (l3W_canon _ _),
          Fp2.toK_sub U _ _ (Fp2.canon_sub _ _ (Fp2.canon_add _ _) (l3W_canon _ _)) (l3W_canon _ _),
          Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (l3W_canon _ _),
          Fp2.toK_add U _ _ (vg_canon hv 2) (vg_canon hv 2),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 2) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (kI_canon _),
          Fp2.toK_add U _ _ (vg_canon hv 3) (l3W_canon _ _),
          stgWords_getD_toK U hbij y 5 hj5, stgWords_getD_toK U hbij y 6 hj6,
          l3W_toK U vals hv 4, l3W_toK U vals hv 7, l3W_toK U vals hv 10]
      simp only [vg_toK_map])
    (fun g hg => by
      have hdl := indDegLE_l3K g hg 4
      have ha1 := indDegLE_l3K g hg 7
      have ha2 := indDegLE_l3K g hg 10
      have hc0 : IndDegLE 2 (fun x => g 3 x - g 2 x * g 2 x) :=
        IndDegLE.sub (IndDegLE.mono (hg 3) (by norm_num)) (IndDegLE.mul (hg 2) (hg 2))
      have hc1 : IndDegLE 2 (fun x => g 2 x - l3K (fun idx => g idx x) 4) :=
        IndDegLE.mono (IndDegLE.sub (hg 2) hdl) (by norm_num)
      have hc2 : IndDegLE 2 (fun x => ((g 2 x + g 2 x) - l3K (fun idx => g idx x) 7) - l3K (fun idx => g idx x) 10) :=
        IndDegLE.mono (IndDegLE.sub (IndDegLE.sub (IndDegLE.add (hg 2) (hg 2)) ha1) ha2) (by norm_num)
      have hpad : IndDegLE 2 (fun x => (1 - g 1 x) * (g 2 x + y ⟨6, hj6⟩ * g 3 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1))
          (IndDegLE.add (hg 2) (IndDegLE.cmul _ (hg 3)))
      have hzc : IndDegLE 2 (fun x =>
          (((y ⟨1, hj1⟩ * (g 3 x - g 2 x * g 2 x)) + (y ⟨2, hj2⟩ * (g 2 x - l3K (fun idx => g idx x) 4)))
            + (y ⟨3, hj3⟩ * (((g 2 x + g 2 x) - l3K (fun idx => g idx x) 7) - l3K (fun idx => g idx x) 10)))
            + (y ⟨4, hj4⟩ * ((1 - g 1 x) * (g 2 x + y ⟨6, hj6⟩ * g 3 x)))) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.add (IndDegLE.cmul _ hc0) (IndDegLE.cmul _ hc1)) (IndDegLE.cmul _ hc2))
          (IndDegLE.cmul _ hpad)
      have hhost : IndDegLE 2 (fun x => (y ⟨5, hj5⟩ * g 1 x) * ((g 3 x + l3K (fun idx => g idx x) 7) - (kI O.ceps).toK U)) :=
        IndDegLE.mul (IndDegLE.cmul _ (hg 1)) (IndDegLE.sub (IndDegLE.add (hg 3) ha1) (IndDegLE.const _))
      exact IndDegLE.add (IndDegLE.mul (hg 0) hzc) (IndDegLE.mono hhost (by norm_num)))
  rw [hzero y, ite_eq_left hfit] at hev
  -- the table side: `eq · zc` plus `ν · host`
  set Fz : (Fin (stgN P0 2) → K) → K := fun x =>
    (((y ⟨1, hj1⟩ * (tzcR U hbij Vo cs x 2 - tzcR U hbij Vo cs x 1 * tzcR U hbij Vo cs x 1))
      + (y ⟨2, hj2⟩ * (tzcR U hbij Vo cs x 1 - l3K (tzcR U hbij Vo cs x) 3)))
      + (y ⟨3, hj3⟩ * (((tzcR U hbij Vo cs x 1 + tzcR U hbij Vo cs x 1) - l3K (tzcR U hbij Vo cs x) 6)
        - l3K (tzcR U hbij Vo cs x) 9)))
      + (y ⟨4, hj4⟩ * ((1 - tzcR U hbij Vo cs x 0) * (tzcR U hbij Vo cs x 1 + y ⟨6, hj6⟩ * tzcR U hbij Vo cs x 2)))
    with hFz
  have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 2) → K =>
      eqDrawK OutcPub.toLog OutcPub.toLog 1 hm y x * Fz x
        + (y ⟨5, hj5⟩ * tzcR U hbij Vo cs x 0)
          * ((tzcR U hbij Vo cs x 2 + l3K (tzcR U hbij Vo cs x) 6) - (kI O.ceps).toK U))
      - y ⟨5, hj5⟩ * Css := hev
  have hsplit : cubeSum (fun x : Fin (stgN P0 2) → K =>
      eqDrawK OutcPub.toLog OutcPub.toLog 1 hm y x * Fz x
        + (y ⟨5, hj5⟩ * tzcR U hbij Vo cs x 0)
          * ((tzcR U hbij Vo cs x 2 + l3K (tzcR U hbij Vo cs x) 6) - (kI O.ceps).toK U))
      = cubeSum (fun x : Fin (stgN P0 2) → K => eqDrawK OutcPub.toLog OutcPub.toLog 1 hm y x * Fz x)
        + y ⟨5, hj5⟩ * Hs := by
    rw [hHs]
    unfold cubeSum
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hcube := cube_eqDraw_single (M := P0.draws 2) (N := stgN P0 2) OutcPub.toLog hm hN y (fun _ => false) hyb Fz
  rw [hsplit, hcube, hFz] at hev'
  dsimp only at hev'
  rw [hy1, hy2, hy3, hy4, hy5, hy6] at hev'
  linear_combination (-1 : K) * hev'

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **A one-bit `A_out` table at `(z, 0)` is the plane at `z`.** -/
theorem outc_identA1G (hU : U ^ 2 = algebraMap GF K 7) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq) (hlc : 0 < Vo.bp.logCols)
    {N : ℕ} (hN : N = OutcPub.toLog + 1) (z : Fin OutcPub.toLog → Bool) (off mr : ℕ) :
    stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) OutcPub.toLog 1
        (fun i : Fin N => (bit (cptS OutcPub.toLog z i) : K))
        (.priv ⟨.a, [(off, Fp2.one)], OutcPub.toLog, rhoC 0 OutcPub.toLog, mr, 0⟩)
      = algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA off OutcPub.toLog w z) := by
  refine (stgTabK_priv_cptS U hbij hU Vo.bp _ rA ogStage.lc ogStage.Q
    (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA w) (by decide) OutcPub.toLog z hN _
    (by intro _; rfl) (List.cons_ne_nil _ _) (by show 0 < 1; omega) (by simp [rhoC]) (by exact hlc)
    (by intro c' hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
  rw [privZ_eq_planeZ U _ _ _ _ OutcPub.toLog z (by omega) _ [(off, Fp2.one)] .a rfl rfl rfl]
  exact stgPlKG_eq_alg U xE _ _ _ _ _ _ _ _ ogStage_lc_le ogStage_h_le ogStage_radius w z

/-- **TZC'S TABLES AT `(z, 0)`**: `u0`, the planes `D` and `Dsq`, and the nine limb slices. -/
theorem outc_tzc_valsG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hlc : 0 < Vo.bp.logCols)
    {N : ℕ} (hN : N = OutcPub.toLog + 1) (z : Fin OutcPub.toLog → Bool) :
    tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
        (fun i : Fin N => (bit (cptS OutcPub.toLog z i) : K)) 0
      = (if msbIndex OutcPub.toLog z < 1 then 1 else 0)
    ∧ tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
        (fun i : Fin N => (bit (cptS OutcPub.toLog z i) : K)) 1
      = algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_D)
          OutcPub.toLog w z)
    ∧ tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
        (fun i : Fin N => (bit (cptS OutcPub.toLog z i) : K)) 2
      = algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_DSQ)
          OutcPub.toLog w z)
    ∧ ∀ p, p < 9 → tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
        (fun i : Fin N => (bit (cptS OutcPub.toLog z i) : K)) (3 + p)
      = algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA
          ((outcLay O 14).aOff ocC_LIMB + 2 * p) OutcPub.toLog w z) := by
  have hl := outcTzcRest_length Vo.pub Vo.geo
  have hs : outcLay Vo.pub Vo.geo.bLogN = outcLay O 14 := by rw [hGb, hOL]
  refine ⟨?_, ?_, ?_, fun p hp => ?_⟩
  · unfold tzcR
    rw [getD_map_lt _ _ 0 (by omega) (.pub [])]
    show stgTabK U hbij Vo.bp _ OutcPub.toLog 1 _ (.pub (supp 1 (2 ^ OutcPub.toLog))) = _
    rw [stgTabK_pub_cptS U hbij Vo.bp _ OutcPub.toLog z hN _ (by simp [supp]),
      supp_getD_toK U _ _ _ (msbIndex_lt OutcPub.toLog z)]
  · obtain ⟨mr, hmr⟩ := outcTzcRest_D Vo.pub Vo.geo
    unfold tzcR
    rw [getD_map_lt _ _ 1 (by omega) (.pub []), hmr,
      outc_identA1G U hbij xE hU Vo rA rH iA iH csIO w hlc hN z _ mr, hs]
  · obtain ⟨mr, hmr⟩ := outcTzcRest_Dsq Vo.pub Vo.geo
    unfold tzcR
    rw [getD_map_lt _ _ 2 (by omega) (.pub []), hmr,
      outc_identA1G U hbij xE hU Vo rA rH iA iH csIO w hlc hN z _ mr, hs]
  · obtain ⟨mr, hmr⟩ := outcTzcRest_sl Vo.pub Vo.geo p hp
    unfold tzcR
    rw [getD_map_lt _ _ (3 + p) (by omega) (.pub []), hmr,
      outc_identA1G U hbij xE hU Vo rA rH iA iH csIO w hlc hN z _ mr, hs]

/-- **A one-bit slice of a twelve-bit plane at a row-aligned offset reads the plane's entry `2s + z`.** -/
theorem stgPlB_slice1G (rows i off s : ℕ) (w : StgVw Lq) (z : Fin OutcPub.toLog → Bool) (hal : off % 4096 = 0)
    (hs : 2 * s + 2 ≤ 4096) :
    stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rows i (off + 2 * s) OutcPub.toLog w z
      = stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rows i off 12 w
          (msbBits 12 (2 * s + msbIndex OutcPub.toLog z)) := by
  have e4 : (2 : ℕ) ^ ogStage.lc = 4096 := by show 2 ^ 12 = 4096; norm_num
  have e2 : (2 : ℕ) ^ OutcPub.toLog = 2 := rfl
  have hz : msbIndex OutcPub.toLog z < 2 := lt_of_lt_of_eq (msbIndex_lt OutcPub.toLog z) e2
  have hm : msbIndex 12 (msbBits 12 (2 * s + msbIndex OutcPub.toLog z)) = 2 * s + msbIndex OutcPub.toLog z :=
    msbIndex_msbBits 12 _ (lt_of_lt_of_le (by omega : 2 * s + msbIndex OutcPub.toLog z < 4096) (by norm_num))
  unfold stgPlBG
  rw [Exec.Block.Join.W16.Look.planeZ_one U ogStage.lc _ _ _ .a (off + 2 * s) OutcPub.toLog [] 0 0
      (by rw [e4, e2]; omega) z,
    Exec.Block.Join.W16.Look.planeZ_one U ogStage.lc _ _ _ .a off 12 [] 0 0
      (by rw [e4, show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega) _, hm]
  have h1 : (off + 2 * s) / 2 ^ ogStage.lc = off / 2 ^ ogStage.lc := by rw [e4]; omega
  have h2 : (off + 2 * s) % 2 ^ ogStage.lc + msbIndex OutcPub.toLog z
      = off % 2 ^ ogStage.lc + (2 * s + msbIndex OutcPub.toLog z) := by rw [e4]; omega
  rw [h1, h2]

/-- **OUTC-02 TZC'S FOUR FACTS IN THE BASE FIELD**, from its define polynomial vanishing at every draw. -/
theorem outc_tzcG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc) (hd : List (List Fp2)) (hhd : hd.length = 2)
    (hzero : ∀ y : Fin (P0.draws 2) → K, stgΦB U hbij P0 Vo.bp
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (OutcV.bga ch) hd 2 (stgWords U hbij y) = 0)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hlc : 0 < Vo.bp.logCols) (hOlt : O.lt = 12)
    {d : ℕ} (P : OutCPublic d) (hceps : Vo.pub.ceps = P.ceps) (hca : 1 ≤ P.ceps) (hcb : P.ceps ≤ 2 ^ 40)
    (hdd : Vo.pub.d = d) (hd4 : d ≤ 4096) :
    let D := stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_D) OutcPub.toLog w
      (fun _ => false)
    let Dsq := stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_DSQ)
      OutcPub.toLog w (fun _ => false)
    let lb : ℕ → Fin 3 → GF := fun k j => stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA
      ((outcLay O 14).aOff ocC_LIMB) 12 w
      (msbBits 12 (2 * (3 * k + j.val) + msbIndex OutcPub.toLog (fun _ => false)))
    let x : Fin d → GF := fun i => stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA
      ((outcLay O 14).aOff ocC_X) 12 w (msbBits 12 i.val)
    Dsq - D * D = 0 ∧ D - l3 (lb 0) = 0 ∧ 2 * D - l3 (lb 1) - l3 (lb 2) = 0
      ∧ Dsq + l3 (lb 1) - (P.ceps : GF) = ∑ i, x i * x i := by
  intro D Dsq lb x
  obtain ⟨cA, cB, cC, cH⟩ := outc_tzc_comboG U hbij hU xE P0 Vo hP ogStage.lc ogStage.h ogStage.Q ogStage.e
    rA rH iA iH csIO w hlt ch hd hhd hzero
  have hN : stgN P0 2 = OutcPub.toLog + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  obtain ⟨-, v1, v2, vs⟩ := outc_tzc_valsG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN (fun _ => false)
  have v1' : tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 1 = algebraMap GF K D := v1
  have v2' : tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) 2 = algebraMap GF K Dsq := v2
  have hlive : (∑ c : Fin 12 → Bool, (if msbIndex 12 c < Vo.pub.d then (1 : K) else 0)
      * shdOutcAG U xE O rA iA ocC_X w c * shdOutcAG U xE O rA iA ocC_X w c)
      = algebraMap GF K (∑ i, x i * x i) := outc_ss_liveG U xE O rA iA w Vo.pub.d hdd hd4
  rw [outc_tzc_hs U hbij Vo _ hN _
      (fun z => (outc_tzc_valsG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN z).1),
    outc_ss_cubeG U hbij xE hU O P0 Vo hP rA rH iA iH csIO w hlt (OutcV.bga ch) hd hGb hOL hldo hlc,
    hlive] at cH
  -- the limb slices
  have hal : (outcLay O 14).aOff ocC_LIMB % 4096 = 0 := by
    show (((outcLay O 14).aRowsL.take ocC_LIMB).sum * 2 ^ O.lt) % 4096 = 0
    rw [hOlt, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    exact Nat.mul_mod_left _ _
  have sl : ∀ (k : ℕ) (j : Fin 3), k < 3 →
      tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
        (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K)) (3 + (3 * k + j.val))
        = algebraMap GF K (lb k j) := by
    intro k j hk
    have hj := j.isLt
    rw [vs (3 * k + j.val) (by omega), stgPlB_slice1G U xE rA iA _ (3 * k + j.val) w _ hal (by omega)]
  have s30 := sl 0 0 (by norm_num)
  have s31 := sl 0 1 (by norm_num)
  have s32 := sl 0 2 (by norm_num)
  have s60 := sl 1 0 (by norm_num)
  have s61 := sl 1 1 (by norm_num)
  have s62 := sl 1 2 (by norm_num)
  have s90 := sl 2 0 (by norm_num)
  have s91 := sl 2 1 (by norm_num)
  have s92 := sl 2 2 (by norm_num)
  have m256 : (mbC 256 : K) = algebraMap GF K ((2 : GF) ^ 8) := by
    rw [mbC_nat 256 (by norm_num)]; norm_num
  have m65536 : (mbC 65536 : K) = algebraMap GF K ((2 : GF) ^ 16) := by
    rw [mbC_nat 65536 (by norm_num)]; norm_num
  have l3e : ∀ k, k < 3 → l3K (tzcR U hbij Vo (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (fun i : Fin (stgN P0 2) => (bit (cptS OutcPub.toLog (fun _ => false) i) : K))) (3 + 3 * k)
      = algebraMap GF K (l3 (lb k)) := by
    intro k hk
    have e0 := sl k 0 hk
    have e1 := sl k 1 hk
    have e2 := sl k 2 hk
    unfold l3K l3
    rw [show 3 + 3 * k = 3 + (3 * k + (0 : Fin 3).val) from rfl, e0,
      show 3 + (3 * k + (0 : Fin 3).val) + 1 = 3 + (3 * k + (1 : Fin 3).val) from rfl, e1,
      show 3 + (3 * k + (0 : Fin 3).val) + 2 = 3 + (3 * k + (2 : Fin 3).val) from rfl, e2, m256, m65536]
    simp only [map_add, map_mul]
    ring
  have L0 := l3e 0 (by norm_num)
  have L1 := l3e 1 (by norm_num)
  have L2 := l3e 2 (by norm_num)
  rw [show 3 + 3 * 0 = 3 from rfl] at L0
  rw [show 3 + 3 * 1 = 6 from rfl] at L1
  rw [show 3 + 3 * 2 = 9 from rfl] at L2
  rw [L0, v1'] at cB
  rw [L1, L2, v1'] at cC
  rw [v1', v2'] at cA
  rw [L1, v2', hceps, kI_int_toK U P.ceps (by linarith) (by linarith), ← map_intCast (algebraMap GF K)] at cH
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (algebraMap GF K).injective
    rw [map_zero, map_sub, map_mul]
    exact cA
  · apply (algebraMap GF K).injective
    rw [map_zero, map_sub]
    exact cB
  · apply (algebraMap GF K).injective
    rw [map_zero, map_sub, map_sub, map_mul, map_ofNat]
    linear_combination cC
  · apply (algebraMap GF K).injective
    rw [map_sub, map_add]
    exact cH

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
variable (U : K) (xE : ColEx Lq)

/-- A projected stage plane reads the view below `n > i`. -/
theorem vwLoc_stgPlBG (lc h Q e rows i off log n : ℕ) (hi : i < n) :
    VwLoc n (fun v : StgVw Lq => stgPlBG U xE lc h Q e rows i off log v) := by
  intro v v' h1 h2
  have hx := stgIOXG_loc (K := K) xE lc h Q e rows i n hi v v' h1 h2
  funext b
  show stgPlBG U xE lc h Q e rows i off log v b = stgPlBG U xE lc h Q e rows i off log v' b
  unfold stgPlBG
  rw [hx]

end Sec

section Sec
variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)

/-- **Item 6: the LogUp state alive at the head gives `AllBytes` at `τ`'s view.** -/
theorem shd_outc_bytes_rdG (key : Option Dig) (domain : List UInt8) (absOf : QB Lq → Option (List UInt8))
    (O : OutcPub) (hdrLen e : ℕ) (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq Pof 2 hdrLen bgaOf G τ hdr core ch rs)
    (hlk : (stgLkSqV 2 hdrLen e absOf (shd_ΛOG U xE O hdrLen)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) []) :
    AllBytes (shdOutcLimbG U xE O hdrLen (stgVw absOf lg τ))
      (fun kc : Fin 6 × (Fin 12 → Bool) => dLookB (shdOutcPlG U xE O hdrLen (stgVw absOf lg τ)) (pIdx1 kc.1) kc.2)
      (fun kc : Fin 6 × (Fin 12 → Bool) => dLookB (shdOutcPlG U xE O hdrLen (stgVw absOf lg τ)) (pIdx2 kc.1) kc.2) := by
  obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 2 hdrLen bgaOf G τ hdr core ch rs hrd
  have hloc : ∀ off, stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 hdrLen off 12
      (stgVw absOf lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 hdrLen off 12 (stgVw absOf lg τ) := by
    intro off
    rw [← h1]
    exact vw_take absOf lg (hdrLen + 4) (hdrLen + 4) le_rfl _
      (vwLoc_stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 hdrLen off 12 (hdrLen + 4) (by omega)) τ
  have eL : shdOutcLimbG U xE O hdrLen
      (stgVw absOf lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = shdOutcLimbG U xE O hdrLen (stgVw absOf lg τ) := hloc _
  have eP : shdOutcPlG U xE O hdrLen
      (stgVw absOf lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = shdOutcPlG U xE O hdrLen (stgVw absOf lg τ) := by
    funext p
    exact hloc _
  have h := (stgLkOut_nil (shdOutcLimbG U xE O hdrLen) (shdOutcPlG U xE O hdrLen)
    (shdOutcMultG U xE O hdrLen) _).mp hlk
  rw [eL, eP] at h
  exact h

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **`sshΦOG` reads the view below `hdrLen + 9`, for every verdict window `n0`** (the window reads byte `6` only). -/
theorem vwLoc_sshΦO_anyG (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (k : ℕ) (hh : List Fp2 × List (List Fp2)) (y : Fin (P0.draws k) → K) :
    VwLoc (hdrLen + (7 + 2)) (fun v => sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO v k hh y) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl
    v v' h1 h2
  have hw : (vdWout F (v.2.take n0)).bp = (vdWout F (v'.2.take n0)).bp :=
    congrFun (vwLoc_vdWout (L := Lq) F n0 (hdrLen + (7 + 2)) (by omega) v v' h1 h2) hh.1
  show stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v k hh y
    = stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v' k hh y
  unfold stgΦR
  beta_reduce
  rw [hc, hw]

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ}

/-- **A drawing slot's define polynomial vanishes at every draw at `τ`'s view, from its alive state at the reading.** -/
theorem stg_outc_def_zero_tauAG (key : Option Dig) (domain : List UInt8) (absOf : QB Lq → Option (List UInt8))
    (xE : ColEx Lq) (P0 : Block.BlockParams) (F : ℕ → OutcV) (b n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (k : ℕ) (hk : k ∈ stgDrawing P0)
    (hal : (stgDefSqV P0 2 hdrLen absOf (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (F b).bp core 2 ++ Block.fullOps (F b).bp 0 (core.slots.take k))) []) :
    ∀ y, sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO (stgVw absOf lg τ) k
        (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
  intro y
  have hslen : core.slots.length = (F b).bp.geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← hP.2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  have hz := stg_def_zero_of_alive key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga absOf
    (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO G lg τ hdr core ch rs hrd hP hgeom hgt k hkl.le
    hal y
  obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
  obtain ⟨h1, -⟩ := stg_rd_def key domain (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs hrd hgt k q hq
  have hmv := vw_take absOf lg (hdrLen + (7 + 2)) (stgDefPos (F b).bp 2 hdrLen k) (by unfold stgDefPos; omega) _
    (vwLoc_sshΦO_anyG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO hIOl k
      (ch, (rs.take k).map Block.SlotRec.draws) y) τ
  rw [← hmv, h1]
  exact hz

/-- **The same on the schedule `F b`, in `stgΦB` form.** -/
theorem shd_outc_zero_rdAG (key : Option Dig) (domain : List UInt8) (absOf : QB Lq → Option (List UInt8))
    (xE : ColEx Lq) (P0 : Block.BlockParams) (F : ℕ → OutcV) (b n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hW : vdWout F (τ.take n0) = F b) (k : ℕ) (hk : k ∈ stgDrawing P0)
    (hal : (stgDefSqV P0 2 hdrLen absOf (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (F b).bp core 2 ++ Block.fullOps (F b).bp 0 (core.slots.take k))) []) :
    ∀ y : Fin (P0.draws k) → K, stgΦB U hbij P0 (F b).bp
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO (stgVw absOf lg τ))
      (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := by
  intro y
  have hz0 := stg_outc_def_zero_tauAG U hbij key domain absOf xE P0 F b n0 hdrLen lc h Q e rA rH csIO hIOl G lg τ
    hdr core ch rs hrd hP hgt hgeom k hk hal y
  have h' : stgΦB U hbij P0 (vdWout F (τ.take n0)).bp
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO (stgVw absOf lg τ))
      (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := hz0
  rw [hW] at h'
  exact h'

end Sec

section Sec
variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}
variable (U : K) (xE : ColEx Lq)

omit [DecidableEq K] in
/-- A lookup's denominator on the unprojected planes is the byte LogUp's. -/
theorem shdOutcDen_eqG (O : OutcPub) (iA : ℕ) (w : StgVw Lq) (α g : K) (j : Fin 12) (c : Fin 12 → Bool) :
    shdOutcDenG U xE O 76 iA w α g j c
      = α - (algebraMap GF K (dLookB (shdOutcPlG U xE O iA w) j c) + g) := by
  unfold shdOutcDenG dLookB
  rw [shdOutcA_algG]
  simp only [map_add, map_mul, map_intCast]
  unfold shdOutcPlG
  ring

/-- **The OUT-C slot facts at `τ`'s view and the two sum facts at the readings give `hLO_stg`'s conclusion**
(`StgLkAtV … shd_ΛOG …`), the `A_out` root sitting below the head (`iA < hdrLen + 4`). -/
theorem shd_hLO_of_slotsTG (O : OutcPub) (iA hdrLen : ℕ) (hA : iA < hdrLen + 4) (rH iH : ℕ)
    (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB Lq → Option (List UInt8))
    (G : QB Lq → Dig) (Lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ShdOutcSlotsTG U key domain Pof hdrLen bgaOf xE O 76 iA (stgVw absOf Lg τ)
      (shdOutcHdG U xE O rH iH (stgVw absOf Lg τ)) G τ)
    (hsum : ∀ hdr core ch rs, StgRd key domain Lq Pof 2 hdrLen bgaOf G τ hdr core ch rs →
      OutCSum (shdOutcHdG U xE O rH iH (stgVw absOf Lg τ))
      ∧ ∑ j, (shdOutcHdG U xE O rH iH (stgVw absOf Lg τ)).2.2.2 j = 0) :
    StgLkAtV U key domain Pof 2 hdrLen bgaOf absOf (shd_ΛOG U xE O iA) G Lg τ := by
  refine stgLkAtV_of_luOut U key domain Pof hdrLen bgaOf absOf _ _ _ G Lg τ ?_
  intro hdr core ch rs hrd
  obtain ⟨hl, hL, hP, hT, hTp⟩ := h hdr core ch rs hrd
  obtain ⟨hS, hZ⟩ := hsum hdr core ch rs hrd
  refine ⟨hl, ?_⟩
  -- the data at the head's view is the data at `τ`'s view
  obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 2 hdrLen bgaOf G τ hdr core ch rs hrd
  have hloc : ∀ off, stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA off 12
      (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA off 12 (stgVw absOf Lg τ) := by
    intro off
    rw [← h1]
    exact vw_take absOf Lg (hdrLen + 4) (hdrLen + 4) le_rfl _
      (vwLoc_stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA off 12 (hdrLen + 4) hA) τ
  have eL : shdOutcLimbG U xE O iA
      (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = shdOutcLimbG U xE O iA (stgVw absOf Lg τ) := hloc _
  have eP : shdOutcPlG U xE O iA
      (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = shdOutcPlG U xE O iA (stgVw absOf Lg τ) := by
    funext p
    exact hloc _
  have eM : shdOutcMultG U xE O iA
      (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)))
      = shdOutcMultG U xE O iA (stgVw absOf Lg τ) := by
    funext j
    unfold shdOutcMultG
    rw [hloc]
  show ∃ H, ByteLogUp (algebraMap GF K) (shdOutcLimbG U xE O iA _)
    (fun kc : Fin 6 × (Fin 12 → Bool) => dLookB (shdOutcPlG U xE O iA _) (pIdx1 kc.1) kc.2)
    (fun kc : Fin 6 × (Fin 12 → Bool) => dLookB (shdOutcPlG U xE O iA _) (pIdx2 kc.1) kc.2)
    (shdOutcMultG U xE O iA _) (fun g => g * algebraMap GF K (tagU8 : GF))
    ((ch.getD 0 Fp2.zero).toK U, (ch.getD 1 Fp2.zero).toK U) H
  rw [eL, eP, eM]
  set w := stgVw absOf Lg τ with hw
  set hd := shdOutcHdG U xE O rH iH w with hhd
  set γ := (ch.getD 0 Fp2.zero).toK U with hγ
  set α := (ch.getD 1 Fp2.zero).toK U with hα
  refine ⟨_, outc_byteLogUp_of (algebraMap GF K) (shdOutcLimbG U xE O iA w) (shdOutcPlG U xE O iA w)
    (shdOutcMultG U xE O iA w) (fun g => g * algebraMap GF K (tagU8 : GF)) (γ, α) hd
    (fun z => ?_) (fun k c => ?_) (fun j => ?_) (fun c hc => ?_) hZ hS⟩
  · -- LZC's single relation
    have e := hL z
    rw [shdOutcA_algG] at e
    show hd.1 z * (α - (algebraMap GF K (shdOutcLimbG U xE O iA w z) + γ * algebraMap GF K (tagU8 : GF))) = 1
    exact sub_eq_zero.mp e
  · -- DZC's pair relations
    have e := hP k c
    rw [shdOutcDen_eqG, shdOutcDen_eqG] at e
    show hd.2.1 k c * ((α - (algebraMap GF K (dLookB (shdOutcPlG U xE O iA w) (pIdx1 k) c)
        + γ * algebraMap GF K (tagU8 : GF))) * (α - (algebraMap GF K (dLookB (shdOutcPlG U xE O iA w) (pIdx2 k) c)
        + γ * algebraMap GF K (tagU8 : GF))))
      = (α - (algebraMap GF K (dLookB (shdOutcPlG U xE O iA w) (pIdx1 k) c) + γ * algebraMap GF K (tagU8 : GF)))
        + (α - (algebraMap GF K (dLookB (shdOutcPlG U xE O iA w) (pIdx2 k) c) + γ * algebraMap GF K (tagU8 : GF)))
    linear_combination e
  · -- TAB's relation at a live row
    have hj : j.val < 256 := j.isLt
    have e := hT (msbBits 12 j.val)
    rw [msbIndex_msbBits 12 j.val (by omega), Nat.mod_eq_of_lt hj, shdOutcA_algG] at e
    show hd.2.2.1 (msbBits 12 j.val) * (α - ((j.val : K) + γ * algebraMap GF K (tagU8 : GF)))
      = algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA
          ((outcLay O 14).aOff ocC_MULT) 12 w (msbBits 12 j.val))
    exact sub_eq_zero.mp e
  · -- TAB's pad: off the live rows the helper is zero
    have hge : ¬ msbIndex 12 c < 256 := by
      intro hlt
      exact hc ⟨⟨msbIndex 12 c, hlt⟩, msbBits_msbIndex 12 c⟩
    have e := hTp c
    rw [ite_eq_right hge, sub_zero, one_mul] at e
    exact e

end Sec

/-! ## Non-vacuity -/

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
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (lc h Q e rows i off log : ℕ),
      VwLoc (i + 1) (fun v : StgVw L => stgPlBG (1 : GF) (cxS tag L h64) lc h Q e rows i off log v)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), ⟨le_rfl, fun tag h64 c rb => SWOutA.fx_nil_ne tag h64 c rb⟩,
    fun tag h64 hr s ℓ sib root c hne => cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne,
    fun tag h64 lc h Q e rows i off log => vwLoc_stgPlBG (1 : GF) (cxS tag (2 ^ 20) h64) lc h Q e rows i off log (i + 1) (Nat.lt_succ_self i)⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE
