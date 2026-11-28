/-
D63 Item 6 (W16R2 Shieldstral `export_u1`), Wave 1B (OUT-C half): **boundary matrix decoder `bxUxVW16` and the stage
OUT-C W16R2 boundary-coupled algebraic soundness adapter**.

In W16R2 Shieldstral (`export_u1`), stage OUT-C (`A_out`, `H_out`, `M_out`, `shd_ΛO`) stays at `ogStage = (14, 12, 256,
6016, 64)`, while boundary commitments `B_0..B_26` move from R13's `(h=16, lc=14, Q=256, e=24448)` to W16R2's
`(h=15, lc=14, Q=280, e=8052)`. All pure OUT-C algebra (`OutCube`, `OutZero`, `OutZS`, `OutAt`, `OutAtN`, `OutDzc*`,
`OutLzc*`, `OutMargin`, `OutTzc`, `OutEval`, `OutTie`, `OutRd.shd_outc_zero_rdA`, `OutRd.shd_outc_bytes_rd`) is reused
verbatim; this file supplies only the W16R2 boundary-coupled twins:

* `bxUxVW16`, `vwLoc_bxUxVW16` (twins of `bxUxV`, `vwLoc_bxUxV` at `(h=15, lc=14, Q=280, e=8052)`);
* `outc_identIn_w16`, `outc_io0_val_w16`, `outc_io0_eq_w16` (twins of `RunStgShieldOutIO` at `Q = 280`, `bxUxVW16`);
* `shdOutcDataW16`, `shd_outC_of_parts_w16` (twins of `RunStgShieldOutLay` with `bout` at `Q = 280`, `bxUxVW16`);
* `shd_outc_sat_rd_w16`, `shd_outc_doomAt_w16` (twins of `RunStgShieldOutSat` and `RunStgShieldOutDoomC`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunStgShieldOutSat

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.ProtocolClassify

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Out (OutCPublic OutCSat sigOf)

/-! ## 1. W16R2 boundary matrix decoder over the view -/

section MatW16

variable {K : Type} [Field K] [Algebra GF K] (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **A W16R2 (`export_u1`) boundary closing opening's matrix over the view**: the cut-level matrix at the root the
header absorbs at `ipos`, decoded at W16R2's boundary code (`encGL 14 15 280`, radius `8052`). -/
noncomputable def bxUxVW16 (R ipos : ℕ) (v : StgVw L) : Fin R → Fin (2 ^ 14 + 280) → K :=
  decodeRows (encGL (K := K) 14 15 280) 8052 (UxC tag L h64 15 R (v.1 ipos) (Block.absAt v.2 ipos))

/-- `bxUxVW16` reads the view below `n` when `ipos < n`. -/
theorem vwLoc_bxUxVW16 (R ipos n : ℕ) (hn : ipos < n) : VwLoc n (bxUxVW16 (K := K) tag L h64 R ipos) := by
  intro v v' h1 h2
  unfold bxUxVW16
  rw [h1 ipos hn, ssh_absAt_eq v.2 v'.2 n ipos hn h2]

end MatW16

/-! ## 2. Stage OUT-C IO-in (`OUTC-00`) at W16R2 boundary geometry -/

section OutIOW16

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **The `In` table at `(c, 0)` is `B_out`'s W16R2 plane reader at `msbBits 7 r ++ c`.** -/
theorem outc_identIn_w16 (hU : U ^ 2 = algebraMap GF K 7) (P : Block.BlockParams) (hep : 0 < P.endpointLogN)
    (rA rH iA iH rX ipos : ℕ) (XO : StgVw Lq → Fin 0 → Fin (2 ^ 0 + 0) → K) (w : StgVw Lq)
    {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (r mr : ℕ) :
    stgTabK U hbij P (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1
        (fun i : Fin N => (bit (cptS 12 c i) : K))
        (.priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits r 7 ++ rhoC 0 12, mr, 0⟩)
      = Block.Join.planeZ U 14 rX 280 (bxUxVW16 tag Lq h64 rX ipos w) ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩
          (Fin.append (msbBits 7 r) c) := by
  have hNlt : 12 < N := by omega
  refine (stgTabK_priv_cptS U hbij hU P _ rX 14 280 (bxUxVW16 tag Lq h64 rX ipos w) (by norm_num) 12 c hN _
    (by intro _; rfl) (List.cons_ne_nil _ _) (by norm_num) (by simp [fixedBits, rhoC]) (by exact hep)
    (by
      intro c' hc w' hw'
      rcases List.mem_append.mp hc with hc1 | hc2
      · unfold fixedBits at hc1
        obtain ⟨b, _, hcb⟩ := List.mem_map.mp hc1
        rw [hw'] at hcb
        injection hcb with hcb
        rw [← hcb]
        split_ifs
        · exact Fp2.canon_one
        · exact Fp2.canon_zero
      · simp [rhoC] at hc2
        obtain ⟨_, _, rfl⟩ := hc2
        cases hw')).trans ?_
  rw [privZ_mleF U P 14 rX 280 _ (by norm_num) _ (List.cons_ne_nil _ _) (by norm_num)]
  have hz : (fun a : Fin 19 => Block.ptK U (Block.xrK 12 (fun i : Fin N => (bit (cptS 12 c i) : K)))
        (fixedBits r 7 ++ rhoC 0 12) a.val)
      = fun a => (bit (Fin.append (msbBits 7 r) c a) : K) := by
    funext a
    exact ptK_fixedBits_rho U hNlt r c a
  show mleAt _ (fun a : Fin 19 => _) = _
  rw [hz, mleAt_bit]
  unfold Block.Join.planeZ Block.Join.privZ
  rfl

/-- **OUTC-00'S DEFINE POLYNOMIAL AT THE BITS OF `c`** (W16R2 boundary): the `A_out` plane `X` at `c` minus `B_out`'s
verdict row at `c`. -/
theorem outc_io0_val_w16 (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (rA rH iA iH rX ipos : ℕ)
    (XO : StgVw Lq → Fin 0 → Fin (2 ^ 0 + 0) → K) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc)
    (hIO : StgCsIODeg U hbij Vo.bp.endpointLogN (OutcPrivIO Vo.pub)
      (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO))
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hlc : 0 < Vo.bp.logCols) (c : Fin 12 → Bool) :
    stgΦB U hbij P0 Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) (OutcV.bga ch) [] 0
        (stgWords U hbij (fun a : Fin (P0.draws 0) => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0))
      = shdOutcA U tag h64 O rA iA ocC_X w c
        - Block.Join.planeZ U 14 rX 280 (bxUxVW16 tag Lq h64 rX ipos w) ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩
          (Fin.append (msbBits 7 Vo.pub.verdictRow) c) := by
  set y : Fin (P0.draws 0) → K := fun a => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0 with hy
  have hdraws : P0.draws 0 = 12 := by rw [hP.1]; exact hdB
  have hN : stgN P0 0 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.dBits + 1 = 13; omega
  have hsh : Block.slotShape Vo.bp 0 = (12, 1, 2) := by
    rw [show Block.slotShape Vo.bp 0 = (Vo.pub.dBits, 1, 2) from rfl, hdB]
  let restTabs : List Block.Tab :=
    [.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
        fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 0 + 0), 0⟩,
     .priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits Vo.pub.verdictRow 7 ++ rhoC 0 12, Vo.geo.bOutRow, 0⟩]
  have hdef : Vo.bp.define 0 ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, []⟩ (stgWords U hbij y)
      = .ok ⟨.eq ((stgWords U hbij y).take 12) 0 :: restTabs, ioPoly, []⟩ := by
    have h := outcDefIO_ok Vo.pub Vo.geo (stgWords U hbij y)
    rw [hdB, hlift, htB, hbo] at h
    exact h
  have hok : ∀ t ∈ restTabs, TabPrivOK (OutcPrivIO Vo.pub) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht
    · have e := tabPrivOK_outc_io0 Vo.pub Vo.geo.bOutRow
      rw [hbo, htB, hdB] at e
      exact e
    · exact absurd ht List.not_mem_nil
  have hcanT : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  let polyK : (ℕ → K) → K := fun g => g 0 * (g 1 - g 2)
  have hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (ioPoly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0) := by
    intro vals hv
    show ((vg vals 0).mul ((vg vals 1).sub (vg vals 2))).toK U = _
    rw [Fp2.toK_mul U hU, Fp2.toK_sub U _ _ (vg_canon hv 1) (vg_canon hv 2), vg_toK_map, vg_toK_map, vg_toK_map]
  have hpDeg : ∀ g : ℕ → (Fin (stgN P0 0) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE 2 (fun x => polyK (fun idx => g idx x)) := by
    intro g hg
    exact IndDegLE.mul (hg 0) (IndDegLE.sub (hg 1) (hg 2))
  have hfit : tabsFit 12 restTabs := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    · exact absurd ht List.not_mem_nil
  have hev := stgΦB_sa_eval U hbij hU tag h64 P0 Vo.bp hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (OutcPrivIO Vo.pub) (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w hlt hIO (OutcV.bga ch) [] 0 12 1
    2 12 rfl (by omega) le_rfl rfl hsh restTabs ioPoly y hdef hok hcanT polyK hpK hpDeg
  rw [hev, ite_eq_left hfit]
  have hcube := cube_eqDraw_single (M := P0.draws 0) (N := stgN P0 0) 12 (by omega) hN y c
    (fun a ha => by
      show (if h : a < 12 then (bit (c ⟨a, h⟩) : K) else 0) = _
      rw [dite_eq_left ha])
    (fun x : Fin (stgN P0 0) → K =>
      (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1 x)).getD 0 0
      - (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1 x)).getD 1 0)
  have hcs' : cubeSum (fun x : Fin (stgN P0 0) → K => polyK (fun idx => match idx with
      | 0 => eqDrawK 12 12 1 (by omega) y x
      | j + 1 => (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
          (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1 x)).getD j 0))
      = cubeSum (fun x : Fin (stgN P0 0) → K => eqDrawK 12 12 1 (by omega) y x *
          ((restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
            (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1 x)).getD 0 0
          - (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
            (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1 x)).getD 1 0)) := rfl
  rw [hcs', hcube]
  show stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
      (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1
      (fun i : Fin (stgN P0 0) => (bit (cptS 12 c i) : K))
      (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
        fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 0 + 0), 0⟩)
    - stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
      (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) 12 1
      (fun i : Fin (stgN P0 0) => (bit (cptS 12 c i) : K))
      (.priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits Vo.pub.verdictRow 7 ++ rhoC 0 12, Vo.geo.bOutRow, 0⟩) = _
  rw [outc_identAx U hbij tag h64 hU O Vo rA rH iA iH
      (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w hGb hOL hldo hlc hN c _,
    outc_identIn_w16 U hbij tag h64 hU Vo.bp (by show 0 < Vo.geo.bLogN; omega) rA rH iA iH rX ipos XO w hN c _ _]

/-- **OUTC-00 AT EVERY POINT** (W16R2 boundary): its define polynomial vanishing at every draw gives `x(c) = B_out(row, c)`
in `K`, and in the base field `stgPlB … ocC_X … c = piB (B_out(row, c))`. -/
theorem outc_io0_eq_w16 (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (rA rH iA iH rX ipos : ℕ)
    (XO : StgVw Lq → Fin 0 → Fin (2 ^ 0 + 0) → K) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc)
    (hIO : StgCsIODeg U hbij Vo.bp.endpointLogN (OutcPrivIO Vo.pub)
      (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO))
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hlc : 0 < Vo.bp.logCols)
    (hzero : ∀ y : Fin (P0.draws 0) → K, stgΦB U hbij P0 Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e
      rA rH iA iH (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w) (OutcV.bga ch) [] 0
      (stgWords U hbij y) = 0)
    (c : Fin 12 → Bool) :
    algebraMap GF K (stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w c)
        = Block.Join.planeZ U 14 rX 280 (bxUxVW16 tag Lq h64 rX ipos w) ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩
          (Fin.append (msbBits 7 Vo.pub.verdictRow) c)
      ∧ stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w c
        = Exec.Block.Join.W16.piB K (Block.Join.planeZ U 14 rX 280 (bxUxVW16 tag Lq h64 rX ipos w)
          ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ (Fin.append (msbBits 7 Vo.pub.verdictRow) c)) := by
  have h := hzero (fun a : Fin (P0.draws 0) => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0)
  rw [outc_io0_val_w16 U hbij tag h64 hU O P0 Vo hP ch rA rH iA iH rX ipos XO w hlt hIO hGb hOL hldo hdB hlift htB hbo
    hlc c, shdOutcA_alg] at h
  have e := sub_eq_zero.mp h
  refine ⟨e, ?_⟩
  rw [← e, Exec.Block.Join.W16.piB_alg]

end OutIOW16

/-! ## 3. Stage OUT-C committed data and `OutCSat` at W16R2 boundary geometry -/

section OutLayW16

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **Stage OUT-C's committed data at a view (W16R2 boundary)**: the `A_out` planes at header index `iA` and `B_out`'s
verdict row decoded at W16R2 (`Q = 280`, `bxUxVW16`). -/
noncomputable def shdOutcDataW16 (O : OutcPub) (iA rX ipos row : ℕ) (w : StgVw Lq) : OutCData 1 12 12 12 12 where
  D := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_D) 1 w
  Dsq := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_DSQ) 1 w
  limb := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_LIMB) 12 w
  pl := fun p => stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff (ocC_X + p.val)) 12 w
  mult := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_MULT) 12 w
  bout := fun c => Exec.Block.Join.W16.piB K (Exec.Block.Join.planeZ U 14 rX 280 (bxUxVW16 tag Lq h64 rX ipos w)
    ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ (Fin.append (msbBits 7 row) c))

/-- **`OutCSat` from the slot facts** (W16R2 boundary). -/
theorem shd_outC_of_parts_w16 (O : OutcPub) (iA rX ipos row : ℕ) (w : StgVw Lq) {d : ℕ} (P : OutCPublic d) (b : ℕ)
    (hd : d ≤ 4096) (hlim : 32 + P.limbs ≤ 4096)
    (hio : ∀ c, (shdOutcDataW16 U tag h64 O iA rX ipos row w).pl 0 c
      = (shdOutcDataW16 U tag h64 O iA rX ipos row w).bout c)
    (htzc : let Dt := shdOutcDataW16 U tag h64 O iA rX ipos row w
      let L := shdOutcLay (algebraMap GF K) P b hd hlim
      Dt.Dsq L.z0 - Dt.D L.z0 * Dt.D L.z0 = 0 ∧
      Dt.D L.z0 - l3 (tzcLimbs (algebraMap GF K) P b Dt L 0) = 0 ∧
      2 * Dt.D L.z0 - l3 (tzcLimbs (algebraMap GF K) P b Dt L 1) - l3 (tzcLimbs (algebraMap GF K) P b Dt L 2) = 0 ∧
      Dt.Dsq L.z0 + l3 (tzcLimbs (algebraMap GF K) P b Dt L 1) - (P.ceps : GF)
        = ∑ i, liveW (algebraMap GF K) P b Dt L 0 i * liveW (algebraMap GF K) P b Dt L 0 i)
    (hdz : ∀ (i : Fin d) (j : Fin 3), dzcCB P (shdOutcDataW16 U tag h64 O iA rX ipos row w)
      ((shdOutcDataW16 U tag h64 O iA rX ipos row w).D (fun _ => false)) j (msbBits 12 i.val) = 0)
    (hmar : sigOf b * limbSum (fun j : Fin P.limbs =>
        (shdOutcDataW16 U tag h64 O iA rX ipos row w).limb (msbBits 12 (32 + j.val))) + ((b : GF) + (P.c : GF))
      = ∑ i : Fin d, (shdOutcDataW16 U tag h64 O iA rX ipos row w).pl 3 (msbBits 12 i.val) * (P.wΔ i : GF))
    (hB : AllBytes (shdOutcDataW16 U tag h64 O iA rX ipos row w).limb (outcP1 (shdOutcDataW16 U tag h64 O iA rX ipos row w))
      (outcP2 (shdOutcDataW16 U tag h64 O iA rX ipos row w))) :
    OutCSat P (fun i => (shdOutcDataW16 U tag h64 O iA rX ipos row w).bout (msbBits 12 i.val)) b := by
  obtain ⟨t1, t2, t3, t4⟩ := htzc
  exact outC_of_facts (algebraMap GF K) P b (shdOutcDataW16 U tag h64 O iA rX ipos row w)
    (shdOutcLay (algebraMap GF K) P b hd hlim) hB
    ⟨fun c => hio c, t1, t2, t3, t4, fun i j => hdz i j, hmar⟩

end OutLayW16

/-! ## 4. `OutCSat` and doom at a non-doomed OUT-C reading (W16R2 boundary) -/

section OutSatW16

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {Lq : ℕ}

/-- **`OutCSat` AT A NON-DOOMED OUT-C READING** (W16R2 boundary), at `τ`'s view, on `B_out`'s verdict row. -/
theorem shd_outc_sat_rd_w16 (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (tag : MTag) (h64 : 64 ≤ Lq) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rH e rX ipos : ℕ) (XO : StgVw Lq → Fin 0 → Fin (2 ^ 0 + 0) → K)
    (hIOl : VwLoc (hdrLen + (7 + 2)) (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO))
    (hIO : StgCsIODeg U hbij (F b).bp.endpointLogN (OutcPrivIO (F b).pub)
      (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12)
    {d : ℕ} (P : OutCPublic d) (hPv : P.Valid) (hb : b ≤ 1) (hverd : (F b).pub.verdict = b)
    (hcc : (F b).pub.c = P.c) (hlim : (F b).pub.limbs = P.limbs) (hdd : (F b).pub.d = d) (hd4 : d ≤ 4096)
    (hwl : d ≤ (F b).pub.wDelta.length) (hwD : ∀ i : Fin d, (F b).pub.wDelta.getD i.val 0 = P.wΔ i)
    (hg0 : P.g0 = (F b).pub.g0) (hcn : P.cn = (F b).pub.cn) (htn : P.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = P.ceps)
    (hal : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrLen absOf
      (sshΦO U hbij tag h64 P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
        (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO)) sshDgO k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (F b).bp core 2 ++ Block.fullOps (F b).bp 0 (core.slots.take k))) [])
    (hlk : (stgLkSqV 2 hdrLen e absOf (shd_ΛO U tag h64 O hdrLen)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (F b).bp core)) []) :
    OutCSat P (fun i => (shdOutcDataW16 U tag h64 O hdrLen rX ipos (F b).pub.verdictRow (stgVw absOf lg τ)).bout
      (msbBits 12 i.val)) b := by
  obtain ⟨hch, -⟩ := stg_rd_chal key domain _ 2 hdrLen _ G τ hdr core ch rs hrd
  have hslen : core.slots.length = (F b).bp.geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 2 hdrLen _ G τ hdr core ch rs hrd hgt hgeom acc t' hacc).1
  have hrs7 : 7 ≤ rs.length := by rw [hrsl, hslen, ← hP.2]; exact hsl
  have hmem : ∀ k, k < 7 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hd0 : 0 < P0.draws 0 := by rw [hP.1]; show 0 < (F b).pub.dBits; omega
  have hd2 : 0 < P0.draws 2 := by
    have h7 : P0.draws 2 = 7 := by rw [hP.1]; rfl
    omega
  have hd4' : 0 < P0.draws 4 := by rw [hP.1]; show 0 < (F b).pub.llo + 2 + 1; omega
  have hd5 : 0 < P0.draws 5 := by rw [hP.1]; show 0 < (F b).pub.ldo + 10 + 1; omega
  have hlen : ∀ k, k ≤ 7 → ((rs.take k).map Block.SlotRec.draws).length = k := fun k hk => by
    rw [List.length_map, List.length_take]; omega
  set w := stgVw absOf lg τ with hw
  have hzk : ∀ k, k ∈ stgDrawing P0 → ∀ y : Fin (P0.draws k) → K,
      stgΦB U hbij P0 (F b).bp
        (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2)
          (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO) w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := fun k hk =>
    shd_outc_zero_rdA U hbij key domain absOf tag h64 P0 F b n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
      _ hIOl G lg τ hdr core ch rs hrd hP hgt hgeom hW k hk (hal k hk)
  have hlim7 := outc_limbs_le7 P hPv
  have hkN := outc_kN_bd P hPv
  -- OUTC-00
  have hio : ∀ c, (shdOutcDataW16 U tag h64 O hdrLen rX ipos (F b).pub.verdictRow w).pl 0 c
      = (shdOutcDataW16 U tag h64 O hdrLen rX ipos (F b).pub.verdictRow w).bout c := fun c =>
    (outc_io0_eq_w16 U hbij tag h64 hU O P0 (F b) hP ch 76 rH hdrLen (hdrLen + 4 + 2) rX ipos XO w hlt hIO hGb hOL hldo
      hdB hlift htB hbo hlc (hzk 0 (hmem 0 (by norm_num) hd0)) c).2
  -- OUTC-02 TZC
  obtain ⟨t1, t2, t3, t4⟩ := outc_tzc U hbij tag h64 hU O P0 (F b) hP ch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
    ((rs.take 2).map Block.SlotRec.draws) (hlen 2 (by norm_num)) (hzk 2 (hmem 2 (by norm_num) hd2)) hGb hOL hldo hlc
    hOlt P hceps hPv.cepsa hPv.cepsb hdd hd4
  -- OUTC-05 DZC
  have hdz : ∀ (i : Fin d) (j : Fin 3), dzcCB P (shdOutcDataW16 U tag h64 O hdrLen rX ipos (F b).pub.verdictRow w)
      ((shdOutcDataW16 U tag h64 O hdrLen rX ipos (F b).pub.verdictRow w).D (fun _ => false)) j (msbBits 12 i.val) = 0 :=
    fun i j => outc_dzc_cb U hbij tag h64 hU O P0 (F b) hP ch hch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
      ((rs.take 5).map Block.SlotRec.draws) (hlen 5 (by norm_num)) (hzk 5 (hmem 5 (by norm_num) hd5)) hGb hOL hldo hlc
      P hg0 hcn htn hkN hPv.tn _ (fun _ _ => rfl) _ rfl (msbBits 12 i.val)
      (by rw [msbIndex_msbBits 12 i.val (lt_of_lt_of_le (by omega : i.val < 4096) (by norm_num)), hdd]; exact i.isLt) j
  -- OUTC-04 LZC: the margin
  have hmar := outc_margin U hbij tag h64 hU O P0 (F b) hP ch hch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
    ((rs.take 4).map Block.SlotRec.draws) (hlen 4 (by norm_num)) (hzk 4 (hmem 4 (by norm_num) hd4')) hGb hOL hllo hldo
    hdB hlift hdPad hlc P b hb hverd hcc hPv.c hlim hlim7 hdd hd4 hwl hwD hPv.w
  -- the bytes
  have hB := shd_outc_bytes_rd U tag h64 key domain absOf O hdrLen e (fun _ => (F b).bp) OutcV.bga G lg τ hdr core ch
    rs hrd hlk
  exact shd_outC_of_parts_w16 U tag h64 O hdrLen rX ipos (F b).pub.verdictRow w P b hd4 (by omega) hio
    ⟨t1, t2, t3, t4⟩ hdz hmar hB

/-- **`hdoutC`'S DOOM FROM A FAILING `OutCSat`** (W16R2 boundary): if `X` is `B_out`'s verdict row at `τ`'s view at
every OUT-C reading and `OutCSat P X b` fails, every OUT-C reading has a doomed entrant. -/
theorem shd_outc_doomAt_w16 (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (tag : MTag) (h64 : 64 ≤ Lq) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rA rH e rX ipos : ℕ) (XO : StgVw Lq → Fin 0 → Fin (2 ^ 0 + 0) → K)
    (hIOl : VwLoc (hdrLen + (7 + 2)) (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO))
    (hIO : StgCsIODeg U hbij (F b).bp.endpointLogN (OutcPrivIO (F b).pub)
      (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO))
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12)
    {d : ℕ} (P : OutCPublic d) (hPv : P.Valid) (hb : b ≤ 1) (hverd : (F b).pub.verdict = b)
    (hcc : (F b).pub.c = P.c) (hlim : (F b).pub.limbs = P.limbs) (hdd : (F b).pub.d = d) (hd4 : d ≤ 4096)
    (hwl : d ≤ (F b).pub.wDelta.length) (hwD : ∀ i : Fin d, (F b).pub.wDelta.getD i.val 0 = P.wΔ i)
    (hg0 : P.g0 = (F b).pub.g0) (hcn : P.cn = (F b).pub.cn) (htn : P.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = P.ceps)
    (X : Fin d → GF) (hnot : ¬ OutCSat P X b)
    (htie : ∀ hdr core ch rs, StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs →
      X = fun i => (shdOutcDataW16 U tag h64 O hdrLen rX ipos (F b).pub.verdictRow (stgVw absOf lg τ)).bout
        (msbBits 12 i.val)) :
    StgDoomAtV U key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga hostOf absOf Fst
      (sshΦO U hbij tag h64 P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (stgCsIOm U rX 14 280 0 0 0 (bxUxVW16 tag Lq h64 rX ipos) XO))
      sshDgO e (shd_ΛO U tag h64 O hdrLen) G lg τ := by
  subst hrA
  intro hdr core ch rs hrd
  by_contra hcon
  rcases not_or.mp hcon with ⟨h1, h23⟩
  rcases not_or.mp h23 with ⟨h2, -⟩
  simp only [not_exists, not_and, not_not] at h1
  rw [not_not] at h2
  apply hnot
  rw [htie hdr core ch rs hrd]
  exact shd_outc_sat_rd_w16 U hbij hU key domain absOf tag h64 O P0 F b n0 hdrLen rH e rX ipos XO hIOl hIO G lg τ hdr
    core ch rs hrd hP hgt hgeom hsl hW hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt P hPv hb hverd hcc hlim
    hdd hd4 hwl hwD hg0 hcn htn hceps h1 h2

end OutSatW16

end ZK60.ProtocolClassify
