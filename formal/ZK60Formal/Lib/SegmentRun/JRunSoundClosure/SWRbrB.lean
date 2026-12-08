/-
Profile J v2 (D109), the S bundle's stage windows, part 4: **OUT-C's define draws at the salted extractor are
round-by-round sound** (`ssh_outc_rbrG`, the twin of W16R2's `RunStgShieldDg.ssh_outc_rbr` with `sshΦO … tag h64`
replaced by `sshΦOG … xE` at ANY column extractor), with the twins of the LZC, DZC and range slot bridges
`outc_slot4_offZero`, `outc_slot5_offZero`, `outc_slot6_offZero`; the IO, TZC slots and the generic bridges are
`SWRbrA`'s. At S (`xE := cxS …`) it is the `hR` of `WinSOk.wOutSdS_ok`.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): OUT-C's escape counts `sshDgO` are
`2, 1, 2, 1, 2, 12, 2, 1` on the eight slots, all `≤ 12` (the window's `emax`); failure control: the DZC count `12`
exceeds `11`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRbrA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrB

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA (stgTabK_indDegG tabsK_getD_indDegG stgSpT_eval_and_degG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA (sshΦOG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB (outc_pd_spT_degG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE (outc_ss_spT_degG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrA

section OutcRbrG

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (xE : ColEx L)

omit [Fintype K] [DecidableEq K] in
theorem outc_slot4_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (hd : List (List Fp2)) (hhd : hd.length = 4) :
    ∃ Pp : (Fin (P0.draws 4) → K) → K,
      IndDegLE 1 Pp ∧ OffZero (Z_range (P0.draws 4) Vo.pub.llo 3)
        (fun y => stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          (OutcV.bga ch) hd 4 (stgWords U hbij y)) Pp := by
  let O := Vo.pub; let G := Vo.geo; let L0 := outcLay O G.bLogN
  let llo := O.llo
  let loN := 2 ^ llo
  let bga := OutcV.bga ch
  let alpha := ch.getD 1 Fp2.zero
  let gU8 := (ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))
  let kc := (kI O.verdict).add (kI O.c)
  have hdraws : P0.draws 4 = llo + 3 := by rw [hP.1]; show llo + 2 + 1 = llo + 3; omega
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hgU8 : gU8.Canon := Fp2.canon_mulBase _ _
  have hkc : kc.Canon := Fp2.canon_add _ _
  have hj0 : llo < P0.draws 4 := by omega
  have hj1 : llo + 1 < P0.draws 4 := by omega
  have hj2 : llo + 2 < P0.draws 4 := by omega
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  refine offZero_host_drawG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v
    hlc hIO_vac bga hd 4 3 (llo + 2) llo 1 4 llo 1 hhd (by norm_num) hj2 le_rfl (by omega) le_rfl rfl rfl
    (outc_pd_spT_degG U hbij xE hU P0 Vo hP lc h Q eC rA rH iA iH csIO v hlc bga hd)
    (Z_range (P0.draws 4) llo 3)
    [.pub (liveTab loN OutcPub.lamBase O.limbs),
     .pub (gTab loN OutcPub.lamBase O.limbs O.verdict),
     .pub (supp 1 loN),
     .priv ⟨.a, [(L0.aOff ocC_LIMB, Fp2.one)], L0.aLog.getD ocC_LIMB 0,
       rhoC 0 (L0.aLog.getD ocC_LIMB 0), L0.aMaskBase + 2 * (L0.prefixA 4 + 0), 0⟩,
     .priv ⟨.h, [((L0.hOff ocH_LO).1, Fp2.one), ((L0.hOff ocH_LO).2, Block.fp2U)],
       L0.hLog.getD ocH_LO 0, rhoC 0 (L0.hLog.getD ocH_LO 0), L0.hMaskBase + 2 * (L0.prefixH 4 + 0), 0⟩]
    (fun y =>
      let dr := stgWords U hbij y
      lzcPoly ((dr.drop llo).take 2) (dr.getD (llo + 2) Fp2.zero) alpha gU8 kc)
    (fun y hZ => outcDefLZC_ok U hbij hU O G ⟨bga.1, bga.2.1, bga.2.2, hd⟩ hdraws y hZ)
    (fun y hZ => outcDefLZC_err U hbij hU O G ⟨bga.1, bga.2.1, bga.2.2, hd⟩ y hZ)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun y g =>
      let helperK := 0 + 1 * ((g 5 * denK U (alpha.toK U) (gU8.toK U) g 4 1 0) - 1)
      let padK := (1 - g 1) * g 4
      let hostK := (g 2 * g 4) + (g 3 * kc.toK U)
      (g 0 * ((y ⟨llo, hj0⟩ * helperK) + (y ⟨llo + 1, hj1⟩ * padK))) + (y ⟨llo + 2, hj2⟩ * hostK))
    (fun y _ vals hv => by
      unfold lzcPoly
      rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y llo 2 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y llo 2 1 (by norm_num) (by omega),
          Fp2.toK_add U _ _ Fp2.canon_zero (Fp2.canon_mul _ _), Fp2.toK_zero,
          Fp2.toK_mul U hU, Fp2.toK_one,
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) Fp2.canon_one, Fp2.toK_one,
          Fp2.toK_mul U hU, denW_toK U vals alpha gU8 halpha hgU8 4 1 0,
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_mul U hU, stgWords_getD_toK U hbij y (llo + 2) hj2,
          Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU]
      simp only [vg_toK_map, Nat.add_zero])
    (fun y _ g hg => by
      have hh : IndDegLE 2 (fun x => (0 : K) + 1 * ((g 5 x * denK U (alpha.toK U) (gU8.toK U) (fun idx => g idx x) 4 1 0) - 1)) :=
        IndDegLE.add (IndDegLE.const 0)
          (IndDegLE.cmul 1 (IndDegLE.sub (IndDegLE.mul (hg 5) (indDegLE_denK U _ _ g hg 4 1 0)) (IndDegLE.const 1)))
      have hp : IndDegLE 2 (fun x => (1 - g 1 x) * g 4 x) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) (hg 4)
      have hho : IndDegLE 2 (fun x => (g 2 x * g 4 x) + (g 3 x * kc.toK U)) :=
        IndDegLE.add (IndDegLE.mul (hg 2) (hg 4)) (IndDegLE.mono (IndDegLE_mulc (hg 3) _) (by norm_num))
      exact IndDegLE.mono (IndDegLE.add
        (IndDegLE.mul (hg 0) (IndDegLE.add (IndDegLE.cmul _ hh) (IndDegLE.cmul _ hp)))
        (IndDegLE.mono (IndDegLE.cmul _ hho) (by norm_num))) (by norm_num))
    (fun x rt => by
      dsimp only [denK]
      refine IndDegLE.add ?_ (IndDegLE_mulc (indDegLE_coord ⟨llo + 2, hj2⟩) _)
      refine indDegLE_eq_mul_upper llo llo 1 1 le_rfl (by omega) x _ ?_ (fun i hi y t => ?_)
      · exact IndDegLE.add (IndDegLE_mulc (indDegLE_coord ⟨llo, hj0⟩) _)
          (IndDegLE_mulc (indDegLE_coord ⟨llo + 1, hj1⟩) _)
      · rw [update_lt_get y t i llo llo hi le_rfl hj0,
            update_lt_get y t i llo (llo + 1) hi (by omega) hj1])

omit [Fintype K] [DecidableEq K] in
theorem outc_slot5_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (hd : List (List Fp2)) (hhd : hd.length = 5) :
    ∃ Pp : (Fin (P0.draws 5) → K) → K,
      IndDegLE 11 Pp ∧ OffZero (Z_range (P0.draws 5) Vo.pub.ldo 11)
        (fun y => stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          (OutcV.bga ch) hd 5 (stgWords U hbij y)) Pp := by
  let O := Vo.pub; let G := Vo.geo; let L0 := outcLay O G.bLogN
  let ldo := O.ldo
  let bga := OutcV.bga ch
  let alpha := ch.getD 1 Fp2.zero
  let gU8 := (ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))
  let kNum := kI (2 * O.g0 * O.cn)
  let kDv := kI (2 ^ O.tn)
  let kDen := kI (2 ^ (O.tn + 1))
  have hdraws : P0.draws 5 = ldo + 11 := by rw [hP.1]; show ldo + 10 + 1 = ldo + 11; omega
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hgU8 : gU8.Canon := Fp2.canon_mulBase _ _
  have hmu_lt : ∀ kk, kk < 10 → ldo + kk < P0.draws 5 := fun kk hkk => by omega
  have hzeta_lt : ldo + 10 < P0.draws 5 := by omega
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  refine offZero_standalone_drawG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v
    hlc hIO_vac bga hd 5 ldo 1 5 ldo 11 hhd (by omega) le_rfl rfl rfl (Z_range (P0.draws 5) ldo 11)
    (.pub (supp O.d (2 ^ ldo)) :: (
      ((List.range' ocC_X (ocC_MULT - ocC_X)).zipIdx 0).map (fun p =>
        Block.Tab.priv ⟨.a, [(L0.aOff p.1, Fp2.one)], L0.aLog.getD p.1 0,
          rhoC 0 (L0.aLog.getD p.1 0), L0.aMaskBase + 2 * (L0.prefixA 5 + p.2), 0⟩)
      ++ [.priv ⟨.a, [(L0.aOff ocC_D, Fp2.one)], L0.aLog.getD ocC_D 0,
          fixedC (List.replicate OutcPub.toLog Fp2.zero),
          L0.aMaskBase + 2 * (L0.prefixA 5 + (0 + (List.range' ocC_X (ocC_MULT - ocC_X)).length)), 0⟩]
      ++ ((List.range 6).zipIdx 0).map (fun p =>
        let pl := ocH_D0 + p.1
        Block.Tab.priv ⟨.h, [((L0.hOff pl).1, Fp2.one), ((L0.hOff pl).2, Block.fp2U)],
          L0.hLog.getD pl 0, rhoC 0 (L0.hLog.getD pl 0),
          L0.hMaskBase + 2 * (L0.prefixH 5 + p.2), 0⟩)))
    (fun y =>
      let dr := stgWords U hbij y
      dzcPoly ((dr.drop ldo).take 10) (dr.getD (ldo + 10) Fp2.zero) alpha gU8 kNum kDv kDen)
    (fun y hZ => by
      dsimp only
      exact outcDefDZC_ok U hbij hU O G ⟨bga.1, bga.2.1, bga.2.2, hd⟩ hdraws y hZ)
    (fun y hZ => outcDefDZC_err U hbij hU O G ⟨bga.1, bga.2.1, bga.2.2, hd⟩ y hZ)
    (fun t ht => by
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
          exact tabPrivOK_h_rho _ _ _ _ _)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_append.mp ht with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1; cases he
        · rcases List.mem_cons.mp ht2 with rfl | ht2; · cases he
          exact absurd ht2 List.not_mem_nil
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht3; cases he)
    (fun y g =>
      let rh := lbK g 4
      let sg := lbK g 8
      let kd := g 14 * kDen.toK U
      let c0 := (((g 2 * kNum.toK U) + (g 14 * kDv.toK U)) - (kd * g 5)) - rh
      let c1 := ((sg + rh) + 1) - kd
      let c2 := ((g 2 + (kI 32768).toK U) - g 3) - (g 4 * mbC 256)
      let clauses := (((y ⟨ldo + 0, hmu_lt 0 (by norm_num)⟩ * c0)
        + (y ⟨ldo + 1, hmu_lt 1 (by norm_num)⟩ * c1))
        + (y ⟨ldo + 2, hmu_lt 2 (by norm_num)⟩ * c2))
      let denAt := fun (l : ℕ × ℤ × ℤ) => denK U (alpha.toK U) (gU8.toK U) g (2 + l.1) l.2.1 l.2.2
      let hsK := ∑ kk ∈ Finset.range 6,
        if hkk : kk < 6 then
          let d1 := denAt (dzcLks.getD (2 * kk) (0, 0, 0))
          let d2 := denAt (dzcLks.getD (2 * kk + 1) (0, 0, 0))
          y ⟨ldo + (3 + kk), hmu_lt (3 + kk) (by omega)⟩ * (((g (15 + kk) * d1) * d2) - (d1 + d2))
        else 0
      let padK := (1 - g 1) * (∑ r ∈ Finset.range 12, g (2 + r) * (y ⟨ldo + 10, hzeta_lt⟩) ^ r)
      g 0 * (((g 1 * clauses) + hsK) + (y ⟨ldo + 9, hmu_lt 9 (by norm_num)⟩ * padK)))
    (fun y _ vals hv => by
      unfold dzcPoly
      obtain ⟨hzc, hzeq⟩ := zfoldW_toK U hU vals ((stgWords U hbij y).getD (ldo + 10) Fp2.zero)
      let muW := ((stgWords U hbij y).drop ldo).take 10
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
          vg_drop_take_toK U hbij y ldo 10 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y ldo 10 1 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y ldo 10 2 (by norm_num) (by omega),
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
          Fp2.toK_mul U hU, vg_drop_take_toK U hbij y ldo 10 9 (by norm_num) (by omega),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          hzeq, stgWords_getD_toK U hbij y (ldo + 10) hzeta_lt,
          lbW_toK U vals 4, lbW_toK U vals 8]
      simp only [vg_toK_map]
      congr 2
      congr 1
      refine Finset.sum_congr rfl (fun kk hkk => ?_)
      have hk6 : kk < 6 := Finset.mem_range.mp hkk
      simp only [hk6, ↓reduceDIte]
      rw [Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y ldo 10 (3 + kk) (by omega) (by omega),
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (Fp2.canon_add _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          Fp2.toK_add U _ _ (denW_canon _ _ _ halpha _ _ _) (denW_canon _ _ _ halpha _ _ _),
          denW_toK U vals alpha gU8 halpha hgU8, denW_toK U vals alpha gU8 halpha hgU8, vg_toK_map])
    (fun y _ g hg => by
      have hrh := indDegLE_lbK g hg 4
      have hsg := indDegLE_lbK g hg 8
      have hkd : IndDegLE 1 (fun x => g 14 x * kDen.toK U) := IndDegLE_mulc (hg 14) _
      have hc0 : IndDegLE 2 (fun x => (((g 2 x * kNum.toK U) + (g 14 x * kDv.toK U)) - ((g 14 x * kDen.toK U) * g 5 x)) - lbK (fun idx => g idx x) 4) :=
        IndDegLE.sub (IndDegLE.sub
          (IndDegLE.mono (IndDegLE.add (IndDegLE_mulc (hg 2) _) (IndDegLE_mulc (hg 14) _)) (by norm_num))
          (IndDegLE.mul hkd (hg 5))) (IndDegLE.mono hrh (by norm_num))
      have hc1 : IndDegLE 2 (fun x => ((lbK (fun idx => g idx x) 8 + lbK (fun idx => g idx x) 4) + 1) - (g 14 x * kDen.toK U)) :=
        IndDegLE.mono (IndDegLE.sub (IndDegLE.add (IndDegLE.add hsg hrh) (IndDegLE.const 1)) hkd) (by norm_num)
      have hc2 : IndDegLE 2 (fun x => ((g 2 x + (kI 32768).toK U) - g 3 x) - (g 4 x * mbC 256)) :=
        IndDegLE.mono (IndDegLE.sub (IndDegLE.sub (IndDegLE.add (hg 2) (IndDegLE.const _)) (hg 3)) (IndDegLE_mulc (hg 4) _)) (by norm_num)
      have hcl : IndDegLE 2 (fun x =>
          (((y ⟨ldo + 0, hmu_lt 0 (by norm_num)⟩ * ((((g 2 x * kNum.toK U) + (g 14 x * kDv.toK U)) - ((g 14 x * kDen.toK U) * g 5 x)) - lbK (fun idx => g idx x) 4))
            + (y ⟨ldo + 1, hmu_lt 1 (by norm_num)⟩ * (((lbK (fun idx => g idx x) 8 + lbK (fun idx => g idx x) 4) + 1) - (g 14 x * kDen.toK U))))
            + (y ⟨ldo + 2, hmu_lt 2 (by norm_num)⟩ * (((g 2 x + (kI 32768).toK U) - g 3 x) - (g 4 x * mbC 256))))) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.cmul _ hc0) (IndDegLE.cmul _ hc1)) (IndDegLE.cmul _ hc2)
      have hhs : IndDegLE 3 (fun x => ∑ kk ∈ Finset.range 6,
          if hkk : kk < 6 then
            let d1 := denK U (alpha.toK U) (gU8.toK U) (fun idx => g idx x) (2 + (dzcLks.getD (2 * kk) (0, 0, 0)).1)
              (dzcLks.getD (2 * kk) (0, 0, 0)).2.1 (dzcLks.getD (2 * kk) (0, 0, 0)).2.2
            let d2 := denK U (alpha.toK U) (gU8.toK U) (fun idx => g idx x) (2 + (dzcLks.getD (2 * kk + 1) (0, 0, 0)).1)
              (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.1 (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.2
            y ⟨ldo + (3 + kk), hmu_lt (3 + kk) (by omega)⟩ * (((g (15 + kk) x * d1) * d2) - (d1 + d2))
          else 0) := by
        refine indDegLE_finset_sum (Finset.range 6) _ (fun kk hkk => ?_)
        have hk6 : kk < 6 := Finset.mem_range.mp hkk
        simp only [hk6, ↓reduceDIte]
        have hd1 := indDegLE_denK U (alpha.toK U) (gU8.toK U) g hg
          (2 + (dzcLks.getD (2 * kk) (0, 0, 0)).1) (dzcLks.getD (2 * kk) (0, 0, 0)).2.1 (dzcLks.getD (2 * kk) (0, 0, 0)).2.2
        have hd2 := indDegLE_denK U (alpha.toK U) (gU8.toK U) g hg
          (2 + (dzcLks.getD (2 * kk + 1) (0, 0, 0)).1) (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.1 (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.2
        exact IndDegLE.cmul _ (IndDegLE.sub (IndDegLE.mul (IndDegLE.mul (hg (15 + kk)) hd1) hd2)
          (IndDegLE.mono (IndDegLE.add hd1 hd2) (by norm_num)))
      have hzf : IndDegLE 1 (fun x => ∑ r ∈ Finset.range 12, g (2 + r) x * (y ⟨ldo + 10, hzeta_lt⟩) ^ r) :=
        indDegLE_finset_sum (Finset.range 12) _ (fun r _ => IndDegLE_mulc (hg (2 + r)) _)
      have hpad : IndDegLE 3 (fun x => y ⟨ldo + 9, hmu_lt 9 (by norm_num)⟩ * ((1 - g 1 x) * (∑ r ∈ Finset.range 12, g (2 + r) x * (y ⟨ldo + 10, hzeta_lt⟩) ^ r))) :=
        IndDegLE.mono (IndDegLE.cmul _ (IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) hzf)) (by norm_num)
      have hall : IndDegLE 3 (fun x => ((g 1 x *
          (((y ⟨ldo + 0, hmu_lt 0 (by norm_num)⟩ * ((((g 2 x * kNum.toK U) + (g 14 x * kDv.toK U)) - ((g 14 x * kDen.toK U) * g 5 x)) - lbK (fun idx => g idx x) 4))
            + (y ⟨ldo + 1, hmu_lt 1 (by norm_num)⟩ * (((lbK (fun idx => g idx x) 8 + lbK (fun idx => g idx x) 4) + 1) - (g 14 x * kDen.toK U))))
            + (y ⟨ldo + 2, hmu_lt 2 (by norm_num)⟩ * (((g 2 x + (kI 32768).toK U) - g 3 x) - (g 4 x * mbC 256)))))
          + _) + _) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.mul (hg 1) hcl) hhs) hpad
      exact IndDegLE.mono (IndDegLE.mul (hg 0) hall) (by norm_num))
    (fun x rt => by
      let grt : ℕ → K := fun idx => match idx with | 0 => 0 | j + 1 => rt j
      have hg_ge1 : ∀ (a : K) (idx : ℕ), 1 ≤ idx →
          (match idx with | 0 => a | j + 1 => rt j) = grt idx := by
        intro a idx h1
        cases idx with
        | zero => omega
        | succ j => rfl
      have hlb4 : ∀ a : K, lbK (fun idx => match idx with | 0 => a | j + 1 => rt j) 4 = lbK grt 4 := by
        intro a; unfold lbK; refine Finset.sum_congr rfl (fun kk _ => ?_)
        dsimp only; rw [hg_ge1 a (2 + (4 + kk)) (by omega)]
      have hlb8 : ∀ a : K, lbK (fun idx => match idx with | 0 => a | j + 1 => rt j) 8 = lbK grt 8 := by
        intro a; unfold lbK; refine Finset.sum_congr rfl (fun kk _ => ?_)
        dsimp only; rw [hg_ge1 a (2 + (8 + kk)) (by omega)]
      have hden : ∀ (a : K) (l : ℕ × ℤ × ℤ),
          denK U (alpha.toK U) (gU8.toK U) (fun idx => match idx with | 0 => a | j + 1 => rt j) (2 + l.1) l.2.1 l.2.2
            = denK U (alpha.toK U) (gU8.toK U) grt (2 + l.1) l.2.1 l.2.2 := by
        intro a l; unfold denK; dsimp only; rw [hg_ge1 a (2 + l.1) (by omega)]
      let c0r : K := (((rt 1 * kNum.toK U) + (rt 13 * kDv.toK U)) - ((rt 13 * kDen.toK U) * rt 4)) - lbK grt 4
      let c1r : K := ((lbK grt 8 + lbK grt 4) + 1) - (rt 13 * kDen.toK U)
      let c2r : K := ((rt 1 + (kI 32768).toK U) - rt 2) - (rt 3 * mbC 256)
      let denAtr := fun (l : ℕ × ℤ × ℤ) => denK U (alpha.toK U) (gU8.toK U) grt (2 + l.1) l.2.1 l.2.2
      let Fr : (Fin (P0.draws 5) → K) → K := fun y =>
        ((rt 0 * (((y ⟨ldo + 0, hmu_lt 0 (by norm_num)⟩ * c0r)
          + (y ⟨ldo + 1, hmu_lt 1 (by norm_num)⟩ * c1r))
          + (y ⟨ldo + 2, hmu_lt 2 (by norm_num)⟩ * c2r)))
        + (∑ kk ∈ Finset.range 6,
            if hkk : kk < 6 then
              let d1 := denAtr (dzcLks.getD (2 * kk) (0, 0, 0))
              let d2 := denAtr (dzcLks.getD (2 * kk + 1) (0, 0, 0))
              y ⟨ldo + (3 + kk), hmu_lt (3 + kk) (by omega)⟩ * (((grt (15 + kk) * d1) * d2) - (d1 + d2))
            else 0))
        + (y ⟨ldo + 9, hmu_lt 9 (by norm_num)⟩ *
            ((1 - rt 0) * (∑ r ∈ Finset.range 12, grt (2 + r) * (y ⟨ldo + 10, hzeta_lt⟩) ^ r)))
      suffices hdegFr : IndDegLE 11 (fun y => eqDrawK ldo ldo 1 (by omega) y x * Fr y) by
        have heq_f : (fun y : Fin (P0.draws 5) → K =>
            (fun y g =>
              let rh := lbK g 4
              let sg := lbK g 8
              let kd := g 14 * kDen.toK U
              let c0 := (((g 2 * kNum.toK U) + (g 14 * kDv.toK U)) - (kd * g 5)) - rh
              let c1 := ((sg + rh) + 1) - kd
              let c2 := ((g 2 + (kI 32768).toK U) - g 3) - (g 4 * mbC 256)
              let clauses := (((y ⟨ldo + 0, hmu_lt 0 (by norm_num)⟩ * c0)
                + (y ⟨ldo + 1, hmu_lt 1 (by norm_num)⟩ * c1))
                + (y ⟨ldo + 2, hmu_lt 2 (by norm_num)⟩ * c2))
              let denAt := fun (l : ℕ × ℤ × ℤ) => denK U (alpha.toK U) (gU8.toK U) g (2 + l.1) l.2.1 l.2.2
              let hsK := ∑ kk ∈ Finset.range 6,
                if hkk : kk < 6 then
                  let d1 := denAt (dzcLks.getD (2 * kk) (0, 0, 0))
                  let d2 := denAt (dzcLks.getD (2 * kk + 1) (0, 0, 0))
                  y ⟨ldo + (3 + kk), hmu_lt (3 + kk) (by omega)⟩ * (((g (15 + kk) * d1) * d2) - (d1 + d2))
                else 0
              let padK := (1 - g 1) * (∑ r ∈ Finset.range 12, g (2 + r) * (y ⟨ldo + 10, hzeta_lt⟩) ^ r)
              g 0 * (((g 1 * clauses) + hsK) + (y ⟨ldo + 9, hmu_lt 9 (by norm_num)⟩ * padK)))
            y (fun idx => match idx with | 0 => eqDrawK ldo ldo 1 (by omega) y x | j + 1 => rt j))
          = (fun y => eqDrawK ldo ldo 1 (by omega) y x * Fr y) := by
          funext y
          dsimp only
          refine congrArg (HMul.hMul (eqDrawK ldo ldo 1 (by omega) y x)) ?_
          unfold Fr c0r c1r c2r denAtr
          rw [hlb4, hlb8]
          refine congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd rfl ?_) ?_
          · refine Finset.sum_congr rfl (fun kk hkk => ?_)
            have hk6 : kk < 6 := Finset.mem_range.mp hkk
            simp only [hk6, ↓reduceDIte]
            rw [hg_ge1 _ (15 + kk) (by omega),
                hden _ (dzcLks.getD (2 * kk) (0, 0, 0)),
                hden _ (dzcLks.getD (2 * kk + 1) (0, 0, 0))]
          · refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) ?_)
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [hg_ge1 _ (2 + r) (by omega)]
        exact heq_f.symm ▸ hdegFr
      refine indDegLE_eq_mul_upper ldo ldo 1 11 (by norm_num) (by omega) x Fr ?_ (fun i hi y t => ?_)
      · refine IndDegLE.add (IndDegLE.add ?_ ?_) ?_
        · exact IndDegLE.cmul (rt 0) (IndDegLE.add (IndDegLE.add
            (IndDegLE.mono (d := 1) (d' := 11) (IndDegLE_mulc (indDegLE_coord _) c0r) (by norm_num))
            (IndDegLE.mono (d := 1) (d' := 11) (IndDegLE_mulc (indDegLE_coord _) c1r) (by norm_num)))
            (IndDegLE.mono (d := 1) (d' := 11) (IndDegLE_mulc (indDegLE_coord _) c2r) (by norm_num)))
        · refine indDegLE_finset_sum (Finset.range 6) _ (fun kk hkk => ?_)
          have hk6 : kk < 6 := Finset.mem_range.mp hkk
          simp only [hk6, ↓reduceDIte]
          exact IndDegLE.mono (d := 1) (d' := 11) (IndDegLE_mulc (indDegLE_coord _) _) (by norm_num)
        · refine indDegLE_mul_disjoint
            (fun y => y ⟨ldo + 9, hmu_lt 9 (by norm_num)⟩)
            (fun y => (1 - rt 0) * ∑ r ∈ Finset.range 12, grt (2 + r) * (y ⟨ldo + 10, hzeta_lt⟩) ^ r)
            (IndDegLE.mono (d := 1) (d' := 11) (indDegLE_coord _) (by norm_num))
            (IndDegLE.cmul (1 - rt 0) (indDegLE_zfold ⟨ldo + 10, hzeta_lt⟩ (fun r => grt (2 + r))))
            (fun i => ?_)
          by_cases hi9 : i = ⟨ldo + 9, hmu_lt 9 (by norm_num)⟩
          · subst hi9
            refine Or.inr ((Block.constAt_const _ (1 - rt 0)).mul
              (constAt_zfold_ne _ _ (fun he => by have := congrArg Fin.val he; dsimp only at this; omega) _))
          · exact Or.inl (constAt_coord_ne i _ hi9)
      · unfold Fr
        have hu0 := update_lt_get y t i ldo (ldo + 0) hi (by omega) (hmu_lt 0 (by norm_num))
        have hu1 := update_lt_get y t i ldo (ldo + 1) hi (by omega) (hmu_lt 1 (by norm_num))
        have hu2 := update_lt_get y t i ldo (ldo + 2) hi (by omega) (hmu_lt 2 (by norm_num))
        have hu9 := update_lt_get y t i ldo (ldo + 9) hi (by omega) (hmu_lt 9 (by norm_num))
        have hu10 := update_lt_get y t i ldo (ldo + 10) hi (by omega) hzeta_lt
        rw [hu0, hu1, hu2, hu9, hu10]
        congr 2
        refine Finset.sum_congr rfl (fun kk hkk => ?_)
        have hk6 : kk < 6 := Finset.mem_range.mp hkk
        simp only [hk6, ↓reduceDIte]
        have hukk := update_lt_get y t i ldo (ldo + (3 + kk)) hi (by omega) (hmu_lt (3 + kk) (by omega))
        rw [hukk])

omit [Fintype K] [DecidableEq K] in
theorem outc_slot6_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (hd : List (List Fp2)) (hhd : hd.length = 6) :
    ∃ Pp : (Fin (P0.draws 6) → K) → K,
      IndDegLE 1 Pp ∧ OffZero (Z_range (P0.draws 6) Vo.pub.ltab 3)
        (fun y => stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          (OutcV.bga ch) hd 6 (stgWords U hbij y)) Pp := by
  let O := Vo.pub; let G := Vo.geo; let L0 := outcLay O G.bLogN
  let ltab := O.ltab
  let bga := OutcV.bga ch
  let alpha := ch.getD 1 Fp2.zero
  let gU8 := (ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8))
  have hdraws : P0.draws 6 = ltab + 3 := by rw [hP.1]; show ltab + 2 + 1 = ltab + 3; omega
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hj0 : ltab < P0.draws 6 := by omega
  have hj1 : ltab + 1 < P0.draws 6 := by omega
  have hj2 : ltab + 2 < P0.draws 6 := by omega
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  refine offZero_standalone_drawG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v
    hlc hIO_vac bga hd 6 ltab 1 3 ltab 1 hhd (by omega) le_rfl rfl rfl (Z_range (P0.draws 6) ltab 3)
    [.pub (supp OutcPub.u8Len (2 ^ ltab)),
     .pub (tvTab (2 ^ ltab) gU8),
     .priv ⟨.a, [(L0.aOff ocC_MULT, Fp2.one)], L0.aLog.getD ocC_MULT 0,
       rhoC 0 (L0.aLog.getD ocC_MULT 0), L0.aMaskBase + 2 * (L0.prefixA 6 + 0), 0⟩,
     .priv ⟨.h, [((L0.hOff ocH_GU8).1, Fp2.one), ((L0.hOff ocH_GU8).2, Block.fp2U)],
       L0.hLog.getD ocH_GU8 0, rhoC 0 (L0.hLog.getD ocH_GU8 0), L0.hMaskBase + 2 * (L0.prefixH 6 + 0), 0⟩]
    (fun y =>
      let dr := stgWords U hbij y
      tabPoly ((dr.drop ltab).take 2) (dr.getD (ltab + 2) Fp2.zero) alpha)
    (fun y hZ => outcDefTAB_ok U hbij hU O G ⟨bga.1, bga.2.1, bga.2.2, hd⟩ hdraws y hZ)
    (fun y hZ => outcDefTAB_err U hbij hU O G ⟨bga.1, bga.2.1, bga.2.2, hd⟩ y hZ)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun y g =>
      g 0 * ((y ⟨ltab, hj0⟩ * (g 4 * (alpha.toK U - g 2) - g 3))
        + (y ⟨ltab + 1, hj1⟩ * ((1 - g 1) * (g 3 + y ⟨ltab + 2, hj2⟩ * g 4)))))
    (fun y _ vals hv => by
      unfold tabPoly
      rw [Fp2.toK_mul U hU, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y ltab 2 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y ltab 2 1 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (vg_canon hv 3),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ halpha (vg_canon hv 2),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          stgWords_getD_toK U hbij y (ltab + 2) hj2]
      simp only [vg_toK_map]
      rfl)
    (fun y _ g hg => by
      have hrel : IndDegLE 2 (fun x => g 4 x * (alpha.toK U - g 2 x) - g 3 x) :=
        IndDegLE.sub (IndDegLE.mul (hg 4) (IndDegLE.sub (IndDegLE.const _) (hg 2)))
          (IndDegLE.mono (hg 3) (by norm_num))
      have hpad : IndDegLE 2 (fun x => (1 - g 1 x) * (g 3 x + y ⟨ltab + 2, hj2⟩ * g 4 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1))
          (IndDegLE.add (hg 3) (IndDegLE.cmul _ (hg 4)))
      exact IndDegLE.mul (hg 0) (IndDegLE.add (IndDegLE.cmul _ hrel) (IndDegLE.cmul _ hpad)))
    (fun x rt => by
      dsimp only
      refine indDegLE_eq_mul_upper ltab ltab 1 1 le_rfl (by omega) x _ ?_ (fun i hi y t => ?_)
      · exact IndDegLE.add (IndDegLE_mulc (indDegLE_coord ⟨ltab, hj0⟩) _)
          (indDegLE_mu_pad ⟨ltab + 1, hj1⟩ ⟨ltab + 2, hj2⟩
            (fun he => by have := congrArg Fin.val he; dsimp only at this; omega) _ _ _)
      · rw [update_lt_get y t i ltab ltab hi le_rfl hj0,
            update_lt_get y t i ltab (ltab + 1) hi (by omega) hj1,
            update_lt_get y t i ltab (ltab + 2) hi (by omega) hj2])

/-- **ROUND-BY-ROUND SOUNDNESS FOR ALL STAGE OUT-C DEFINE DRAWS (`sshΦOG` at `sshDgO`)**. -/
theorem ssh_outc_rbrG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (absOf : QB L → Option (List UInt8))
    (hPout : ∀ b, StgSame P0 (F b).bp)
    (hlc : ∀ b, (F b).pub.lt ≤ lc)
    (hIO : ∀ b, StgCsIODeg U hbij (F b).geo.bLogN (OutcPrivIO (F b).pub) csIO) :
    ∀ k, (stgDefSqV P0 2 hdrLen absOf (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO k).Rbr := by
  intro k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · -- k = 0: OUTC-00 IO-in
    exact ssh_rbrO_canonG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO absOf sshDgO 0 1 ∅ rfl
      (fun v hh _ _ hk => outc_slot0_offZeroG U hbij xE hU P0 (vdWout F (v.2.take n0)) (hPout _)
        lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO v (hlc _) (hIO _) (OutcV.bga hh.1) hh.2 hk)
  · -- k = 1: OUTC-01 SS (0 draws)
    intro _ _ τ _ hτ
    have hn : (stgDefSqV P0 2 hdrLen absOf (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO (0 + 1)).n = 0 := by
      show P0.draws 1 = 0; rw [(hPout 0).1]; rfl
    rw [hn] at hτ; exact absurd hτ (Nat.not_lt_zero _)
  · -- k = 2: OUTC-02 TZC (hosts SS)
    exact ssh_rbrO_canonG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO absOf sshDgO 2 1
      (Z_range (P0.draws 2) 1 6) rfl
      (fun v hh _ _ hk => outc_slot2_offZeroG U hbij xE hU P0 (vdWout F (v.2.take n0)) (hPout _)
        lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO v (hlc _) (OutcV.bga hh.1) hh.2 hk)
  · -- k = 3: OUTC-03 PD (0 draws)
    intro _ _ τ _ hτ
    have hn : (stgDefSqV P0 2 hdrLen absOf (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO (0 + 1 + 1 + 1)).n = 0 := by
      show P0.draws 3 = 0; rw [(hPout 0).1]; rfl
    rw [hn] at hτ; exact absurd hτ (Nat.not_lt_zero _)
  · -- k = 4: OUTC-04 LZC (hosts PD)
    exact ssh_rbrO_canonG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO absOf sshDgO 4 1
      (Z_range (P0.draws 4) (vdWout F ([] : List (TItem × Dig))).pub.llo 3) rfl
      (fun v hh hcan _ hk => by
        let Vo := vdWout F (v.2.take n0)
        have hllo : Vo.pub.llo = (vdWout F ([] : List (TItem × Dig))).pub.llo := by
          have e1 : P0.draws 4 = Vo.pub.llo + 2 + 1 := (hPout _).1 ▸ rfl
          have e2 : P0.draws 4 = (vdWout F ([] : List (TItem × Dig))).pub.llo + 2 + 1 := (hPout _).1 ▸ rfl
          omega
        rw [← hllo]
        exact outc_slot4_offZeroG U hbij xE hU P0 Vo (hPout _) lc h Q e rA rH
          hdrLen (hdrLen + 4 + 2) csIO v (hlc _) hh.1 hcan hh.2 hk)
  · -- k = 5: OUTC-05 DZC (degree 11)
    exact ssh_rbrO_canonG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO absOf sshDgO 5 11
      (Z_range (P0.draws 5) (vdWout F ([] : List (TItem × Dig))).pub.ldo 11) rfl
      (fun v hh hcan _ hk => by
        let Vo := vdWout F (v.2.take n0)
        have hldo : Vo.pub.ldo = (vdWout F ([] : List (TItem × Dig))).pub.ldo := by
          have e1 : P0.draws 5 = Vo.pub.ldo + 10 + 1 := (hPout _).1 ▸ rfl
          have e2 : P0.draws 5 = (vdWout F ([] : List (TItem × Dig))).pub.ldo + 10 + 1 := (hPout _).1 ▸ rfl
          omega
        rw [← hldo]
        exact outc_slot5_offZeroG U hbij xE hU P0 Vo (hPout _) lc h Q e rA rH
          hdrLen (hdrLen + 4 + 2) csIO v (hlc _) hh.1 hcan hh.2 hk)
  · -- k = 6: OUTC-06 TAB
    exact ssh_rbrO_canonG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO absOf sshDgO 6 1
      (Z_range (P0.draws 6) (vdWout F ([] : List (TItem × Dig))).pub.ltab 3) rfl
      (fun v hh hcan _ hk => by
        let Vo := vdWout F (v.2.take n0)
        have hltab : Vo.pub.ltab = (vdWout F ([] : List (TItem × Dig))).pub.ltab := by
          have e1 : P0.draws 6 = Vo.pub.ltab + 2 + 1 := (hPout _).1 ▸ rfl
          have e2 : P0.draws 6 = (vdWout F ([] : List (TItem × Dig))).pub.ltab + 2 + 1 := (hPout _).1 ▸ rfl
          omega
        rw [← hltab]
        exact outc_slot6_offZeroG U hbij xE hU P0 Vo (hPout _) lc h Q e rA rH
          hdrLen (hdrLen + 4 + 2) csIO v (hlc _) hh.1 hcan hh.2 hk)
  · -- k ≥ 7: OUTC-07 ZS and out-of-range (0 draws)
    intro _ _ τ _ hτ
    have hn : (stgDefSqV P0 2 hdrLen absOf
        (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO (k + 1 + 1 + 1 + 1 + 1 + 1 + 1)).n = 0 := by
      show P0.draws (k + 7) = 0; rw [(hPout 0).1]; rfl
    rw [hn] at hτ; exact absurd hτ (Nat.not_lt_zero _)

end OutcRbrG

/-! ## Non-vacuity -/

/-- Premises: OUT-C's eight escape counts, all `≤ 12`. Honest: `[2, 1, 2, 1, 2, 12, 2, 1]`; failure control: the DZC
count is not `≤ 11`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises l := l = (List.range 8).map sshDgO ∧ ∀ d ∈ l, d ≤ 12
  honestAccepts l := l = [2, 1, 2, 1, 2, 12, 2, 1] ∧ ¬ (sshDgO 5 ≤ 11)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([2, 1, 2, 1, 2, 12, 2, 1] : List ℕ), ⟨by decide, by decide⟩, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrB
