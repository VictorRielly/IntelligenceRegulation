/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 3: **`hrec0` on gated runs**:
block `k`'s record in the recording pass is the terminal part's record whenever the rung gate holds.

* **`pass_blkO`**: `RunPassJ.pass_blk` with its first disjunct strengthened: block `k`'s record is `[]` only where
  block `k`'s `JOut` is the default `o0` (the IN prefix failed, the segment is missing or the frame did not decode);
* **`pass_blkG`**: under the rung gate `RungGJ.GateR` at a lower bound `0 < lo k` and a default output without
  operations (`o0.1.1 = []`), the `[]` branch is excluded: block `k` decoded a frame `fr`, its `JOut` is
  `((opsK ++ jStageOps k _, fr.2), fr.1)`, its record is the terminal part's at `tM` (the form of `BatTwW`'s `hrec0`),
  `tM` is faithful in the pass and the terminal part's queries are in the pass's log.

The gate is the gate of the `.first` window's heads (`BatHdS.hdwF` is `rungHdG`, `[]` off the gate), so this is the
form in which `hrec0` is needed. Named premises: `hIn` (IN-C's cap, as in `pass_blk`), the gate, `0 < lo k`,
`o0.1.1 = []`; none carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a default output without operations fails every positive lower bound
(`fx_lo`), while an output with one operation meets lower bound `1` (`fx_ok`); failure control: at lower bound `0` the
default output meets the bound (`fx_zero`), so `0 < lo k` is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungGJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPb

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre tailOC outOC outOC_run_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spLoopF spLoopF_run outOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN jcNewOC jcNewOC_run ncCore)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps ncJP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj prj_log prj_run wBind wLift wRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub sub_refl sub_trans sub_ret sub_bind_l sub_bind_r sub_bindS
  sub_wBind_l sub_wBind_r spLoopT_log loop_log_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPassJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR)

section Pass

variable {L : ℕ} {Bytes InSeg Oo SrcC FP : Type} (G : QB L → Dig) (domain : List UInt8) (key : Option Dig)
  (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
  (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
  (o0 : JOut) (nb : ℕ) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)

/-- The recording pass (`pass_blk`'s). -/
local notation "Pv" => vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
  (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs

/-- **`pass_blk` WITH THE `[]` BRANCH AT THE DEFAULT OUTPUT** (module header). -/
theorem pass_blkO (hIn : ∀ a r s, (jBindOps a r ++ inOps s).length ≤ 2 + inLen) (k : ℕ) (hk : k < nb)
    (hNB : ∀ j < k, NBo J mS nB j (((Pv).run G).1.1.1.getD j o0) (((Pv).run G).1.2.1.getD j []))
    (hpk : (jcPreOps J mS k ((((Pv).run G).1.1.1.getD k o0).2, (((Pv).run G).1.1.1.getD k o0).1.2)).length
      ≤ nB k) :
    (((Pv).run G).2.getD k [] = [] ∧ ((Pv).run G).1.1.1.getD k o0 = o0)
      ∨ ∃ (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
        ((Pv).run G).1.1.1.getD k o0 = ((opsK ++ jStageOps k (bdig0 k), fr.2), fr.1)
        ∧ ((Pv).run G).1.2.1.getD k []
          = opsK ++ (jStageOps k (bdig0 k) ++ (jcPreOps J mS k fr
              ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termOCT k fr sc tM).run G).1))
        ∧ ((Pv).run G).2.getD k [] = ((termOCT k fr sc tM).run G).2
        ∧ Fa G domain key (Pv) (tM, opsK ++ (jStageOps k (bdig0 k) ++ jcPreOps J mS k fr))
        ∧ Sub G (termOCT k fr sc tM) (Pv) := by
  set P := vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
    (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs with hP
  have eP : P = inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs
      (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
      (fun t0 x => (spLoopT decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).bind
        (outOCT posC decOutC (st0 t0) segs nb)) :=
    rfl
  rcases inPre_fa G domain key hdr inOps inLen stmtD0 st0 posC decInC segs
      (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
      (fun t0 x => (spLoopT decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).bind
        (outOCT posC decOutC (st0 t0) segs nb)) hIn
    with h0 | ⟨t0, x, hv, hsub, hfa⟩
  · left
    rw [eP, h0]
    constructor <;> simp [List.getD_eq_getElem?_getD, hk]
  rw [← eP] at hv hsub hfa
  obtain ⟨o1, o2, o3⟩ := out_lists G posC decFC J mS bdig0 nB srcOC termOCT o0 nb decOutC segs (st0 t0) x k hk
  rw [hv] at hNB hpk
  rw [hv]
  set yk := (jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x k).run G with hyk
  have hLn : Sub G (jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x nb) P := by
    refine sub_trans G ?_ hsub
    refine sub_trans G ?_ (sub_bind_l G _ _)
    intro q hq
    rw [spLoopT_log]
    exact hq
  obtain ⟨sfx, hsfx⟩ := loop_log_pfx G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs x k nb hk
  have hLk : Sub G (jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x k) P := by
    intro q hq
    refine hLn q ?_
    rw [← hsfx]
    exact List.mem_append_left _ (List.mem_append_left _ hq)
  have hRk : Sub G (recOC decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk) P := by
    intro q hq
    refine hLn q ?_
    rw [← hsfx]
    exact List.mem_append_left _ (List.mem_append_right _ hq)
  have hNj : ∀ j < k, NBj G decFC posC (st0 t0) J mS bdig0 nB srcOC termOCT segs j
      ((jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x j).run G) := by
    intro j hj raw d h1 hd
    have hjn : j < nb := lt_trans hj hk
    obtain ⟨p1, p2, -⟩ := out_lists G posC decFC J mS bdig0 nB srcOC termOCT o0 nb decOutC segs (st0 t0) x j hjn
    have h := hNB j hj
    rw [p1, p2, tail_dec G decFC posC (st0 t0) bdig0 o0 segs j _ raw d h1 hd,
      loop_dec G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs x j raw d h1 hd] at h
    rcases h with h | ⟨h2, h3⟩
    · exact absurd h (by simp [jStageOps])
    · refine ⟨h2, ?_⟩
      dsimp only at h3
      simp only [List.length_append, jStageOps_length, Prod.mk.eta] at h3
      omega
  have hFk := loop_fa G domain key decFC posC (st0 t0) J mS bdig0 nB srcOC termOCT segs P x hfa k hLk hNj
  rcases h1 : segs[k + 1]? with _ | raw
  · left
    refine ⟨?_, ?_⟩
    · rw [o3]
      exact rec_nil G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk (Or.inl h1)
    · rw [o1]
      unfold tailOC
      rw [h1]
      rfl
  rcases hd : (decFC k raw (st0 t0) ((posC yk.1).run G)).run G with _ | d
  · left
    refine ⟨?_, ?_⟩
    · rw [o3]
      exact rec_nil G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk (Or.inr ⟨raw, h1, hd⟩)
    · rw [o1]
      unfold tailOC
      rw [h1]
      simp only [OC.run_bind]
      rw [hd]
      rfl
  right
  obtain ⟨r1, r2⟩ := rec_dec G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk raw d h1 hd
  have hBk : Sub G (jcBlkOCT J mS bdig0 nB srcOC termOCT k d.1 yk.1) P := sub_trans G r2 hRk
  have hpk' : (jcPreOps J mS k d.1).length ≤ nB k := by
    rw [o1, tail_dec G decFC posC (st0 t0) bdig0 o0 segs k yk raw d h1 hd] at hpk
    exact hpk
  obtain ⟨sc, tM, f1, f2, f3, f4, -⟩ := blk_fa G domain key J mS bdig0 nB srcOC termOCT P k d.1 yk hFk hBk hpk'
  refine ⟨d.1, sc, tM, yk.2, ?_, ?_, ?_, f1, f4⟩
  · rw [o1, tail_dec G decFC posC (st0 t0) bdig0 o0 segs k yk raw d h1 hd]
  · rw [o2, loop_dec G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs x k raw d h1 hd, ← hyk]
    dsimp only
    rw [f2]
  · rw [o3, r1, f3]

/-- **`hrec0` ON GATED RUNS** (module header): under the rung gate at `0 < lo k` and `o0.1.1 = []`, block `k`
decoded a frame and its record is the terminal part's. -/
theorem pass_blkG (hIn : ∀ a r s, (jBindOps a r ++ inOps s).length ≤ 2 + inLen) (k : ℕ) (hk : k < nb)
    (R : List UInt8 → Bool) (kR : Option Dig) (lo hi : ℕ → ℕ) (hlo : 0 < lo k) (h0 : o0.1.1 = [])
    (hg : GateR (L := L) R kR J nB lo hi o0 k
      ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
        (jcBlkOCT J (fun _ => 23) bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G)) :
    ∃ (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
      ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
        (jcBlkOCT J (fun _ => 23) bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G).1.1.1.getD k o0
        = ((opsK ++ jStageOps k (bdig0 k), fr.2), fr.1)
      ∧ ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
          (jcBlkOCT J (fun _ => 23) bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k (bdig0 k) ++ (jcPreOps J (fun _ => 23) k fr
            ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termOCT k fr sc tM).run G).1))
      ∧ ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
          (jcBlkOCT J (fun _ => 23) bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G).2.getD k []
        = ((termOCT k fr sc tM).run G).2
      ∧ Fa G domain key (vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
          (jcBlkOCT J (fun _ => 23) bdig0 nB srcOC termOCT) o0 nb decOutC segs)
          (tM, opsK ++ (jStageOps k (bdig0 k) ++ jcPreOps J (fun _ => 23) k fr))
      ∧ Sub G (termOCT k fr sc tM) (vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
          (jcBlkOCT J (fun _ => 23) bdig0 nB srcOC termOCT) o0 nb decOutC segs) := by
  obtain ⟨hl, hNB, hpk, -, -⟩ := hg
  rcases pass_blkO G domain key hdr inOps inLen stmtD0 st0 posC decInC decFC J (fun _ => 23) bdig0 nB srcOC termOCT
      o0 nb decOutC segs hIn k hk hNB hpk with ⟨-, hj⟩ | h
  · rw [hj, h0] at hl
    simp at hl
    omega
  · exact h

end Pass

/-! ## Non-vacuity -/

section NonVac

/-- The lower-bound conjunct of the gate at a `JOut`. -/
def LoOK (lo : ℕ) (jo : JOut) : Prop := lo ≤ jo.1.1.length

/-- **Witness**: a `JOut` with one operation meets lower bound `1`. -/
theorem fx_ok : LoOK 1 (([Op.squeeze], none), ncCore) := by
  show 1 ≤ [Op.squeeze].length
  decide

/-- The default output without operations fails every positive lower bound. -/
theorem fx_lo (lo : ℕ) (h : 0 < lo) : ¬ LoOK lo (([], none), ncCore) := by
  intro h'
  have : lo ≤ 0 := h'
  omega

/-- **Failure control**: at lower bound `0` the default output meets the bound (`0 < lo k` is load-bearing). -/
theorem fx_zero : LoOK 0 (([], none), ncCore) := Nat.zero_le _

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises lo := 0 < lo
  honestAccepts lo := LoOK 1 (([Op.squeeze], none), ncCore) ∧ ¬ LoOK lo (([], none), ncCore)
    ∧ LoOK 0 (([], none), ncCore)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), Nat.one_pos, fx_ok, fx_lo 1 Nat.one_pos, fx_zero⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPb
