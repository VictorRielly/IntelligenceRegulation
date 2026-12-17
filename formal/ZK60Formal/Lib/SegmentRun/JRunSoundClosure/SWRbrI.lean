/-
Profile J v2 (D109), the S bundle's stage windows, part 5: **IN-C's define draws at the salted extractor are
round-by-round sound** (`ssh_inc_rbrCG`, the twin of W16R2's `RunStgShieldDg.ssh_inc_rbrC` with `sshΦIC … tag h64`
replaced by `SWExt.sshΦICG … xE` at ANY column extractor), with the twins of `RunStgShieldToK.offZero_standalone_drawC`,
`ssh_rbrIC_canon` and the IN-C slot bridges `inc_slot0_offZero`, `inc_slot1_offZero`, `inc_slot2_offZero` (the proofs
read the extracted matrix only through `claimSem`, as v1's do). At S (`xE := cxS …`) it is the `hR` of IN-C's
slots/define window.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): IN-C's escape counts `sshDgI` on the
first four slots are `2, 2, 2, 1`, all `≤ 4` (the window's `emax`); failure control: `2` is not `≤ 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRbrA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBaseB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrI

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB

section ToKG

variable {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

open Classical in
/-- **`OffZero` for a standalone slot under `stgΦBC`** (finding L63-5: slot `k` read at `StageV.atLog P (elog k)`). -/
theorem offZero_standalone_drawCG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 P : Block.BlockParams) (elog : ℕ → ℕ) (hP : StgSame P0 P)
    (lc h Q eC rA rH iA iH : ℕ) (pOk : Block.Priv → Prop)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : P.logCols ≤ lc)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (k n e sdeg m d : ℕ)
    (hIOd : StgCsIODeg U hbij (elog k) pOk csIO)
    (hhd : hd.length = k) (hm : m ≤ P0.draws k) (hmn : m ≤ n)
    (hkind : P.kind k = .standalone) (hsh : Block.slotShape P k = (n, e, sdeg))
    (Z : Finset (Fin (P0.draws k)))
    (restTabs : List Block.Tab) (polyOf : (Fin (P0.draws k) → K) → List Fp2 → Fp2)
    (hdef_ok : ∀ y, (∀ i ∈ Z, y i ≠ 0) →
      P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y)
        = .ok ⟨.eq ((stgWords U hbij y).take m) 0 :: restTabs, polyOf y, []⟩)
    (hdef_err : ∀ y, (∃ i ∈ Z, y i = 0) →
      ∃ msg, P.define k ⟨bga.1, bga.2.1, bga.2.2, hd⟩ (stgWords U hbij y) = .error msg)
    (hok : ∀ t ∈ restTabs, TabPrivOK pOk t)
    (hcan : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon)
    (polyYK : (Fin (P0.draws k) → K) → (ℕ → K) → K)
    (hpK : ∀ y, (∀ i ∈ Z, y i ≠ 0) → ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (polyOf y vals).toK U = polyYK y (fun idx => (vals.map (Fp2.toK U)).getD idx 0))
    (hpDegX : ∀ y, (∀ i ∈ Z, y i ≠ 0) → ∀ g : ℕ → (Fin (stgN P0 k) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE sdeg (fun x => polyYK y (fun idx => g idx x)))
    (hpDegY : ∀ (x : Fin (stgN P0 k) → K) (rt : ℕ → K),
      IndDegLE d (fun y => polyYK y (fun idx => match idx with
        | 0 => eqDrawK m n e hm y x
        | j + 1 => rt j))) :
    let cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v
    ∃ Pp : (Fin (P0.draws k) → K) → K,
      IndDegLE d Pp ∧ OffZero Z (fun y => stgΦBC U hbij P0 P elog cs bga hd k (stgWords U hbij y)) Pp := by
  intro cs
  obtain ⟨Pp, hPdeg, ho⟩ := offZero_standalone_drawG U hbij hU xE P0 (StageV.atLog P (elog k)) hP
    lc h Q eC rA rH iA iH pOk csIO v hlc hIOd bga hd k n e sdeg m d hhd hm hmn hkind hsh Z restTabs polyOf
    hdef_ok hdef_err hok hcan polyYK hpK hpDegX hpDegY
  refine ⟨Pp, hPdeg, fun y => ?_⟩
  have heq : stgΦBC U hbij P0 P elog cs bga hd k (stgWords U hbij y)
      = stgΦB U hbij P0 (StageV.atLog P (elog k)) cs bga hd k (stgWords U hbij y) := by
    by_cases hZ : ∀ i ∈ Z, y i ≠ 0
    · have hd1 := hdef_ok y hZ
      unfold stgΦBC stgΦB
      rw [hd1]
      dsimp only
      have hsp : stgSpTC U hbij P0 P elog cs bga (hd ++ [stgWords U hbij y]) k
          = stgSpT U hbij P0 (StageV.atLog P (elog k)) cs bga (hd ++ [stgWords U hbij y]) k := rfl
      rw [hkind]
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, hsp]
    · have hZ' : ∃ i ∈ Z, y i = 0 := by
        simp only [not_forall, not_not] at hZ
        obtain ⟨i, hi, hy⟩ := hZ
        exact ⟨i, hi, hy⟩
      obtain ⟨msg, hmsg⟩ := hdef_err y hZ'
      unfold stgΦBC stgΦB
      rw [hmsg]
  dsimp only
  rw [heq]
  exact ho y

end ToKG

section IncRbrG

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (xE : ColEx L)

theorem ssh_rbrIC_canonG (P0 : Block.BlockParams) (Vi : StageV.IncV) (n0 hdrLen m lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (absOf : QB L → Option (List UInt8)) (dg : ℕ → ℕ) (k d : ℕ)
    (Z : Finset (Fin (P0.draws k))) (hdg : dg k = d + 1)
    (hoff : ∀ v hh, (∀ a ∈ hh.1, a.Canon) → hh.1.length = m → hh.2.length = k →
      ∃ Pp : (Fin (P0.draws k) → K) → K, IndDegLE d Pp
        ∧ OffZero Z (sshΦICG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO v k hh) Pp) :
    (stgDefSqV P0 m hdrLen absOf (sshΦICG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO) dg k).Rbr :=
  stgDefSqV_rbrZ_canon P0 m hdrLen absOf _ dg k d Z hdg hoff

omit [Fintype K] [DecidableEq K] in
theorem inc_slot0_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vi.pub.lt ≤ lc) (hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) csIO)
    (hd : List (List Fp2)) (hhd : hd.length = 0) :
    ∃ Pp : (Fin (P0.draws 0) → K) → K,
      IndDegLE 1 Pp ∧ OffZero ∅ (fun y => stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch))
        (incElog Vi.pub Vi.geo.bLogN) (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
        (Fp2.zero, Fp2.zero, Fp2.zero) hd 0 (stgWords U hbij y)) Pp := by
  let I := Vi.pub
  let G := Vi.geo
  let L0 := incLay I G.bLogN
  let lw := clog2 I.inEpWords
  have hdraws : P0.draws 0 = lw := by rw [hP.1]; rfl
  refine offZero_standalone_drawCG U hbij hU xE P0 (Vi.bp (incCtx I ch)) (incElog I G.bLogN) hP
    lc h Q eC rA rH iA iH (IncPrivIO0 I) csIO v hlc (Fp2.zero, Fp2.zero, Fp2.zero) hd
    0 lw 1 3 lw 1 hIO0 hhd (by omega) le_rfl rfl rfl ∅
    [.pub (supp I.tokens I.inEpWords),
     .priv ⟨.a, [(L0.aOff incA_TOK, Fp2.one)], L0.aLog.getD incA_TOK 0,
       fixedC (List.replicate (I.tiLog - lw) Fp2.zero) ++ rhoC 0 lw,
       L0.aMaskBase + 2 * (L0.prefixA 0 + 0), 0⟩,
     .priv ⟨.inp, [(0, Fp2.one)], lw, rhoC 0 lw, G.epDataRows, 0⟩]
    (fun _ vals => (vg vals 0).mul ((vg vals 3).sub ((vg vals 1).mul (vg vals 2))))
    (fun y _ => incDefIO_ok I G (stgWords U hbij y))
    (fun _ ⟨_, hi, _⟩ => by simp at hi)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact tabPrivOK_pub _ _
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact tabPrivOK_inc_io0 I _
          · exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun _ g => g 0 * (g 3 - g 1 * g 2))
    (fun _ _ vals hv => by
      rw [Fp2.toK_mul U hU, Fp2.toK_sub U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, vg_toK_map, vg_toK_map, vg_toK_map, vg_toK_map])
    (fun _ _ g hg => by
      have hsub : IndDegLE 2 (fun x => g 3 x - g 1 x * g 2 x) :=
        IndDegLE.sub (IndDegLE.mono (hg 3) (by norm_num)) (IndDegLE.mul (hg 1) (hg 2))
      simpa using IndDegLE.mul (hg 0) hsub)
    (fun x rt => IndDegLE_mulc (indDegLE_eqDrawK lw lw 1 (by omega) x) (rt 2 - rt 0 * rt 1))

omit [Fintype K] [DecidableEq K] in
theorem inc_slot1_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vi.pub.lt ≤ lc) (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (hd : List (List Fp2)) (hhd : hd.length = 1) :
    ∃ Pp : (Fin (P0.draws 1) → K) → K,
      IndDegLE 1 Pp ∧ OffZero (Z_range (P0.draws 1) Vi.pub.tiLog 5)
        (fun y => stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch))
          (incElog Vi.pub Vi.geo.bLogN) (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          (Fp2.zero, Fp2.zero, Fp2.zero) hd 1 (stgWords U hbij y)) Pp := by
  let I := Vi.pub
  let G := Vi.geo
  let cx := incCtx I ch
  let L0 := incLay I G.bLogN
  let tl := I.tiLog
  let sn := 2 ^ tl
  let b2 := cx.beta.mul cx.beta
  have hdraws : P0.draws 1 = tl + 5 := by rw [hP.1]; show tl + 4 + 1 = tl + 5; omega
  have hbeta : cx.beta.Canon := Fp2.canon_getD hch 0
  have halpha : cx.alpha.Canon := Fp2.canon_getD hch 2
  have hgemb : cx.gEmb.Canon := Fp2.canon_mulBase _ _
  have hremb : ∀ a ∈ cx.rEmb, a.Canon := fun a ha => hch a (List.mem_of_mem_drop ha)
  have hj0 : tl < P0.draws 1 := by omega
  have hj1 : tl + 1 < P0.draws 1 := by omega
  have hj2 : tl + 2 < P0.draws 1 := by omega
  have hj3 : tl + 3 < P0.draws 1 := by omega
  have hj4 : tl + 4 < P0.draws 1 := by omega
  refine offZero_standalone_drawCG U hbij hU xE P0 (Vi.bp cx) (incElog I G.bLogN) hP
    lc h Q eC rA rH iA iH (IncPrivIO1 I) csIO v hlc (Fp2.zero, Fp2.zero, Fp2.zero) hd
    1 tl 1 4 tl 1 hIO1 hhd (by omega) le_rfl rfl rfl (Z_range (P0.draws 1) tl 5)
    [.pub (supp I.tokens sn),
     .pub (supp 1 sn),
     .pub ((List.range sn).map (fun t => if I.isTemplate t then Fp2.one else Fp2.zero)),
     .pub ((List.range sn).map (fun t => kI (I.kappa t))),
     .pub ((List.range sn).map (fun t => if I.ctlQ t then b2 else Fp2.zero)),
     .priv ⟨.a, [(L0.aOff incA_TOK, Fp2.one)], L0.aLog.getD incA_TOK 0,
       rhoC 0 (L0.aLog.getD incA_TOK 0), L0.aMaskBase + 2 * (L0.prefixA 1 + 0), 0⟩,
     .priv ⟨.h, [((L0.hOff incH_Q).1, Fp2.one), ((L0.hOff incH_Q).2, Block.fp2U)],
       L0.hLog.getD incH_Q 0, rhoC 0 (L0.hLog.getD incH_Q 0), L0.hMaskBase + 2 * (L0.prefixH 1 + 0), 0⟩,
     .priv ⟨.out, [(0, Fp2.one)], I.bInLog, rhoC (tl - I.tBits) tl ++ fixedC cx.rEmb, G.bInRow, 0⟩]
    (fun y vals =>
      let dr := stgWords U hbij y
      let mu := (dr.drop tl).take 4
      let zeta := (((dr.drop (tl + 4)).take 1).getD 0 Fp2.zero)
      let q := (((vg vals 6).add (cx.beta.mul (vg vals 8))).add (vg vals 5)).add cx.gEmb
      let logup := ((vg vals 7).mul (cx.alpha.sub q)).sub (vg vals 1)
      let bosC := (vg vals 2).mul ((vg vals 6).sub (kI I.bos))
      let tmpl := (vg vals 3).mul ((vg vals 6).sub (vg vals 4))
      let pad := (Fp2.one.sub (vg vals 1)).mul ((vg vals 6).add (zeta.mul (vg vals 7)))
      (vg vals 0).mul (((((vg mu 0).mul logup).add ((vg mu 1).mul bosC)).add ((vg mu 2).mul tmpl)).add
        ((vg mu 3).mul pad)))
    (fun y hZ => incDefQZC_ok U hbij hU I G cx hdraws y hZ)
    (fun y hZ => incDefQZC_err U hbij hU I G cx y hZ)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_inc_io1 I _ _ _ _ hremb
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun y g =>
      let qK := ((g 6 + cx.beta.toK U * g 8) + g 5) + cx.gEmb.toK U
      let logupK := g 7 * (cx.alpha.toK U - qK) - g 1
      let bosK := g 2 * (g 6 - (kI I.bos).toK U)
      let tmplK := g 3 * (g 6 - g 4)
      let padK := (1 - g 1) * (g 6 + y ⟨tl + 4, hj4⟩ * g 7)
      g 0 * ((((y ⟨tl, hj0⟩ * logupK) + (y ⟨tl + 1, hj1⟩ * bosK)) + (y ⟨tl + 2, hj2⟩ * tmplK))
        + (y ⟨tl + 3, hj3⟩ * padK)))
    (fun y _ vals hv => by
      have hz_eq : ((((stgWords U hbij y).drop (tl + 4)).take 1).getD 0 Fp2.zero).toK U = y ⟨tl + 4, hj4⟩ := by
        rw [getD_take_lt _ 1 0 (by norm_num), getD_drop]
        exact stgWords_getD_toK U hbij y (tl + 4) hj4
      dsimp only
      rw [Fp2.toK_mul U hU,
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
          Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y tl 4 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y tl 4 1 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y tl 4 2 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y tl 4 3 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (vg_canon hv 1),
          Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ halpha (Fp2.canon_add _ _),
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) hgemb,
          Fp2.toK_add U _ _ (Fp2.canon_add _ _) (vg_canon hv 5),
          Fp2.toK_add U _ _ (vg_canon hv 6) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU,
          Fp2.toK_sub U _ _ (vg_canon hv 6) (kI_canon _),
          Fp2.toK_sub U _ _ (vg_canon hv 6) (vg_canon hv 4),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 6) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
          hz_eq]
      simp only [vg_toK_map]
      rfl)
    (fun y _ g hg => by
      have hq : IndDegLE 1 (fun x => ((g 6 x + cx.beta.toK U * g 8 x) + g 5 x) + cx.gEmb.toK U) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.add (hg 6) (IndDegLE.cmul _ (hg 8))) (hg 5)) (IndDegLE.const _)
      have hl : IndDegLE 2 (fun x => g 7 x * (cx.alpha.toK U - (((g 6 x + cx.beta.toK U * g 8 x) + g 5 x) + cx.gEmb.toK U)) - g 1 x) :=
        IndDegLE.sub (IndDegLE.mul (hg 7) (IndDegLE.sub (IndDegLE.const _) hq)) (IndDegLE.mono (hg 1) (by norm_num))
      have hb : IndDegLE 2 (fun x => g 2 x * (g 6 x - (kI I.bos).toK U)) :=
        IndDegLE.mul (hg 2) (IndDegLE.sub (hg 6) (IndDegLE.const _))
      have htm : IndDegLE 2 (fun x => g 3 x * (g 6 x - g 4 x)) :=
        IndDegLE.mul (hg 3) (IndDegLE.sub (hg 6) (hg 4))
      have hpd : IndDegLE 2 (fun x => (1 - g 1 x) * (g 6 x + y ⟨tl + 4, hj4⟩ * g 7 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1))
          (IndDegLE.add (hg 6) (IndDegLE.cmul _ (hg 7)))
      have hsum : IndDegLE 2 (fun x =>
          (((y ⟨tl, hj0⟩ * (g 7 x * (cx.alpha.toK U - (((g 6 x + cx.beta.toK U * g 8 x) + g 5 x) + cx.gEmb.toK U)) - g 1 x))
            + (y ⟨tl + 1, hj1⟩ * (g 2 x * (g 6 x - (kI I.bos).toK U))))
            + (y ⟨tl + 2, hj2⟩ * (g 3 x * (g 6 x - g 4 x))))
            + (y ⟨tl + 3, hj3⟩ * ((1 - g 1 x) * (g 6 x + y ⟨tl + 4, hj4⟩ * g 7 x)))) :=
        IndDegLE.add (IndDegLE.add (IndDegLE.add (IndDegLE.cmul _ hl) (IndDegLE.cmul _ hb)) (IndDegLE.cmul _ htm))
          (IndDegLE.cmul _ hpd)
      exact IndDegLE.mono (IndDegLE.mul (hg 0) hsum) (by norm_num))
    (fun x rt => by
      dsimp only
      refine indDegLE_eq_mul_upper tl tl 1 1 le_rfl (by omega) x _ ?_ (fun i hi y t => ?_)
      · refine IndDegLE.add (IndDegLE.add (IndDegLE.add
            (IndDegLE_mulc (indDegLE_coord ⟨tl, hj0⟩) _)
            (IndDegLE_mulc (indDegLE_coord ⟨tl + 1, hj1⟩) _))
            (IndDegLE_mulc (indDegLE_coord ⟨tl + 2, hj2⟩) _))
          (indDegLE_mu_pad ⟨tl + 3, hj3⟩ ⟨tl + 4, hj4⟩
            (fun he => by have := congrArg Fin.val he; dsimp only at this; omega) _ _ _)
      · rw [update_lt_get y t i tl tl hi le_rfl hj0,
            update_lt_get y t i tl (tl + 1) hi (by omega) hj1,
            update_lt_get y t i tl (tl + 2) hi (by omega) hj2,
            update_lt_get y t i tl (tl + 3) hi (by omega) hj3,
            update_lt_get y t i tl (tl + 4) hi (by omega) hj4])

omit [Fintype K] [DecidableEq K] in
theorem inc_slot2_offZeroG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vi : IncV) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vi.pub.lt ≤ lc) (hd : List (List Fp2)) (hhd : hd.length = 2) :
    ∃ Pp : (Fin (P0.draws 2) → K) → K,
      IndDegLE 1 Pp ∧ OffZero (Z_range (P0.draws 2) Vi.pub.vocLog 3)
        (fun y => stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch))
          (incElog Vi.pub Vi.geo.bLogN) (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          (Fp2.zero, Fp2.zero, Fp2.zero) hd 2 (stgWords U hbij y)) Pp := by
  let I := Vi.pub
  let G := Vi.geo
  let cx := incCtx I ch
  let L0 := incLay I G.bLogN
  let lv := I.vocLog
  have hdraws : P0.draws 2 = lv + 3 := by rw [hP.1]; show lv + 2 + 1 = lv + 3; omega
  have halpha : cx.alpha.Canon := Fp2.canon_getD hch 2
  have hj0 : lv < P0.draws 2 := by omega
  have hj1 : lv + 1 < P0.draws 2 := by omega
  have hj2 : lv + 2 < P0.draws 2 := by omega
  have hIO_vac : StgCsIODeg U hbij (incElog I G.bLogN 2) (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  refine offZero_standalone_drawCG U hbij hU xE P0 (Vi.bp cx) (incElog I G.bLogN) hP
    lc h Q eC rA rH iA iH (fun _ => False) csIO v hlc (Fp2.zero, Fp2.zero, Fp2.zero) hd
    2 lv 1 4 lv 1 hIO_vac hhd (by omega) le_rfl rfl rfl (Z_range (P0.draws 2) lv 3)
    [.pub (supp I.v (2 ^ lv)),
     .pub cx.tauTab,
     .priv ⟨.a, [(L0.aOff incA_MULT, Fp2.one)], L0.aLog.getD incA_MULT 0,
       rhoC 0 (L0.aLog.getD incA_MULT 0), L0.aMaskBase + 2 * (L0.prefixA 2 + 0), 0⟩,
     .priv ⟨.h, [((L0.hOff incH_TAB).1, Fp2.one), ((L0.hOff incH_TAB).2, Block.fp2U)],
       L0.hLog.getD incH_TAB 0, rhoC 0 (L0.hLog.getD incH_TAB 0), L0.hMaskBase + 2 * (L0.prefixH 2 + 0), 0⟩]
    (fun y vals =>
      let dr := stgWords U hbij y
      let mu := (dr.drop lv).take 2
      let zeta := (((dr.drop (lv + 2)).take 1).getD 0 Fp2.zero)
      let rel := ((vg vals 4).mul (cx.alpha.sub (vg vals 2))).sub (vg vals 3)
      let pad := (Fp2.one.sub (vg vals 1)).mul ((vg vals 3).add (zeta.mul (vg vals 4)))
      (vg vals 0).mul (((vg mu 0).mul rel).add ((vg mu 1).mul pad)))
    (fun y hZ => incDefTZC_ok U hbij hU I G cx hdraws y hZ)
    (fun y hZ => incDefTZC_err U hbij hU I G cx y hZ)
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
      g 0 * ((y ⟨lv, hj0⟩ * (g 4 * (cx.alpha.toK U - g 2) - g 3))
        + (y ⟨lv + 1, hj1⟩ * ((1 - g 1) * (g 3 + y ⟨lv + 2, hj2⟩ * g 4)))))
    (fun y _ vals hv => by
      have hz_eq : ((((stgWords U hbij y).drop (lv + 2)).take 1).getD 0 Fp2.zero).toK U = y ⟨lv + 2, hj2⟩ := by
        rw [getD_take_lt _ 1 0 (by norm_num), getD_drop]
        exact stgWords_getD_toK U hbij y (lv + 2) hj2
      dsimp only
      rw [Fp2.toK_mul U hU, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y lv 2 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y lv 2 1 (by norm_num) (by omega),
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (vg_canon hv 3),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ halpha (vg_canon hv 2),
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_add U _ _ (vg_canon hv 3) (Fp2.canon_mul _ _), Fp2.toK_mul U hU, hz_eq]
      simp only [vg_toK_map]
      rfl)
    (fun y _ g hg => by
      have hrel : IndDegLE 2 (fun x => g 4 x * (cx.alpha.toK U - g 2 x) - g 3 x) :=
        IndDegLE.sub (IndDegLE.mul (hg 4) (IndDegLE.sub (IndDegLE.const _) (hg 2)))
          (IndDegLE.mono (hg 3) (by norm_num))
      have hpad : IndDegLE 2 (fun x => (1 - g 1 x) * (g 3 x + y ⟨lv + 2, hj2⟩ * g 4 x)) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1))
          (IndDegLE.add (hg 3) (IndDegLE.cmul _ (hg 4)))
      exact IndDegLE.mono
        (IndDegLE.mul (hg 0) (IndDegLE.add (IndDegLE.cmul _ hrel) (IndDegLE.cmul _ hpad))) (by norm_num))
    (fun x rt => by
      dsimp only
      refine indDegLE_eq_mul_upper lv lv 1 1 le_rfl (by omega) x _ ?_ (fun i hi y t => ?_)
      · exact IndDegLE.add (IndDegLE_mulc (indDegLE_coord ⟨lv, hj0⟩) _)
          (indDegLE_mu_pad ⟨lv + 1, hj1⟩ ⟨lv + 2, hj2⟩
            (fun he => by have := congrArg Fin.val he; dsimp only at this; omega) _ _ _)
      · rw [update_lt_get y t i lv lv hi le_rfl hj0,
            update_lt_get y t i lv (lv + 1) hi (by omega) hj1,
            update_lt_get y t i lv (lv + 2) hi (by omega) hj2])

/-- **ROUND-BY-ROUND SOUNDNESS FOR ALL STAGE IN-C DEFINE DRAWS (`sshΦICG` at `sshDgI`)**. -/
theorem ssh_inc_rbrCG (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen m lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (absOf : QB L → Option (List UInt8))
    (hPin : ∀ cx, StgSame P0 (Vi.bp cx))
    (hlc : Vi.pub.lt ≤ lc)
    (hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) csIO)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO) :
    ∀ k, (stgDefSqV P0 m hdrLen absOf (sshΦICG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO) sshDgI k).Rbr := by
  intro k
  rcases k with _ | _ | _ | k
  · exact ssh_rbrIC_canonG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO absOf sshDgI 0 1 ∅ rfl
      (fun v hh _ _ hk => inc_slot0_offZeroG U hbij xE hU P0 Vi hh.1 (hPin _) lc h Q e rA rH
        hdrLen (hdrLen + 4 + m) csIO v hlc hIO0 hh.2 hk)
  · exact ssh_rbrIC_canonG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO absOf sshDgI 1 1
      (Z_range (P0.draws 1) Vi.pub.tiLog 5) rfl
      (fun v hh hcan _ hk => inc_slot1_offZeroG U hbij xE hU P0 Vi hh.1 hcan (hPin _) lc h Q e rA rH
        hdrLen (hdrLen + 4 + m) csIO v hlc hIO1 hh.2 hk)
  · exact ssh_rbrIC_canonG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO absOf sshDgI 2 1
      (Z_range (P0.draws 2) Vi.pub.vocLog 3) rfl
      (fun v hh hcan _ hk => inc_slot2_offZeroG U hbij xE hU P0 Vi hh.1 hcan (hPin _) lc h Q e rA rH
        hdrLen (hdrLen + 4 + m) csIO v hlc hh.2 hk)
  · intro _ _ τ _ hτ
    have hn : (stgDefSqV P0 m hdrLen absOf
        (sshΦICG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO) sshDgI (k + 1 + 1 + 1)).n = 0 := by
      show P0.draws (k + 3) = 0
      rw [(hPin (incCtx Vi.pub [])).1]; rfl
    rw [hn] at hτ
    exact absurd hτ (Nat.not_lt_zero _)

end IncRbrG

/-! ## Non-vacuity -/

/-- Premises: IN-C's escape counts on the first four slots, all `≤ 4`. Honest: the deployed list; failure control:
slot `0`'s count is not `≤ 2`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises l := l = (List.range 4).map sshDgI ∧ ∀ d ∈ l, d ≤ 4
  honestAccepts l := l.length = 4 ∧ ¬ (sshDgI 0 ≤ 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((List.range 4).map sshDgI : List ℕ), ⟨rfl, by decide⟩, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrI
