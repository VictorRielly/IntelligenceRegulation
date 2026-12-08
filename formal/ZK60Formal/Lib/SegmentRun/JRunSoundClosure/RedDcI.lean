/-
Profile J v2 (D109), the reduction lane, NoTraceC part 12: **`hdecI` at S** (the IN-C decoder's triple carrying the
fit of IN-C's operations on the segment it returns) and **NoTraceC at S** (`NoTrB.noTrace_PreOCS_B` at the final
instance's replay `SBX.PreOCS Lq cfg (KcS.kcS Lq cfg (XsS Lq cfg) (RpS ..) (BpS ..))`, every premise discharged or
public).

`OpOK` asks two things of an absorb: it fits, and its label is not a trailing bind label (`NoTrG.BadL`, 33 or 27
bytes). On a decoded segment the fit is `RDPb.inS_fit`. The labels of IN-C's operations (`VInJ.inOpsJ`: J's frame, the
stage head, the slots, `M`'s opening and the three openings) are the fixed `pb-…`, `sc-round`, `mask-…`, `pcs-…`
labels, none 27 or 33 bytes long, whatever the segment.

* `LabOK`, `labOK_abs`, `labOK_sq`, `labOK_rep`, `labOK_stps`, `labOK_fullOps`, **`labOK_inOps`** (no absorb label of
  IN-C's operations is `BadL`, on every segment);
* at S: **`hdecIS`** (`noTrace_PreOCS_B`'s `hdecI`: `NoTrD.hdecNT` with `RDPb.inS_fit`, `NoTrP.hbindS` and
  `labOK_inOps`), `hLJS`, **`noTraceC_S`** (NoTraceC at S).

Premises of `noTraceC_S`, all public: `Lq < 2^64`, `2^20 ≤ Lq`, the run domain pin `cfg.domain = jRunDomainBytes` and
the header pin `JHdrPinS cfg.hw` (both met by the deployed fixture, `SWTr.fx_hsS`, `FarDepSJ.farFactsS_pin`'s users).
No premise carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the `pcs-vec` absorb meets `LabOK`; failure control: an absorb labelled
`joint-classifier-final-part-count` does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDPb
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedDcI

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Exec.Link (Stp stpsOps stpsOps_append mStps mPre pcsStps pcsPre vecStps stpsOps_opsStps)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS hs_of_domS hL_of_domS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcS RpS BpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 noCollB traceBindAbs traceFirstFromSq)

/-! ## 1. IN-C's labels -/

section Lab

/-- An operation whose label (if it is an absorb) is not a trailing bind label. -/
def LabOK (op : Op) : Prop := ∀ l x, op = Op.absorb l x → ¬ BadL l

theorem labOK_abs (l x : List UInt8) (h : l.length ≠ 27 ∧ l.length ≠ 33) : LabOK (.absorb l x) := by
  intro l' x' he hb
  cases he
  rcases NoTrP.badL_len hb with h1 | h1 <;> omega

theorem labOK_sq : LabOK .squeeze := fun _ _ h => by cases h

theorem labOK_rep (n : ℕ) : ∀ op ∈ List.replicate n Op.squeeze, LabOK op := fun op hop => by
  rw [List.eq_of_mem_replicate hop]
  exact labOK_sq

theorem labOK_stps (ss : List Stp) (h : ∀ s ∈ ss, ∀ l x, s = Stp.ab l x → l.length ≠ 27 ∧ l.length ≠ 33) :
    ∀ op ∈ stpsOps ss, LabOK op := by
  intro op hop
  simp only [stpsOps, List.mem_flatMap] at hop
  obtain ⟨s, hs, hop⟩ := hop
  cases s with
  | ab l x =>
    simp only [Stp.ops, List.mem_singleton] at hop
    subst hop
    exact labOK_abs l x (h _ hs l x rfl)
  | sq n => exact labOK_rep n op hop

theorem labOK_mStps (S : ℕ) (mo : Block.MaskOpening) : ∀ op ∈ stpsOps (mStps S mo), LabOK op := by
  refine labOK_stps _ fun s hs l x he => ?_
  simp only [mStps, mPre, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with (rfl | rfl | rfl | rfl) | rfl <;> cases he <;> decide +kernel

theorem labOK_pcsStps (w m : ℕ) (o : Block.OpeningZk) : ∀ op ∈ stpsOps (pcsStps w m o), LabOK op := by
  refine labOK_stps _ fun s hs l x he => ?_
  simp only [pcsStps, pcsPre, vecStps, List.mem_append, List.mem_cons, List.mem_map, List.mem_nil_iff,
    or_false] at hs
  rcases hs with (rfl | ⟨v, -, rfl⟩ | rfl) | rfl <;> cases he <;> decide +kernel

theorem labOK_slotPre (P : BlockParams) (j : ℕ) (sp : SlotProof) : ∀ op ∈ slotPreOps P j sp, LabOK op := by
  intro op hop
  simp only [slotPreOps, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with h | rfl | rfl | rfl
  · exact labOK_rep _ op h
  · exact labOK_abs _ _ (by decide +kernel)
  · exact labOK_sq
  · exact labOK_abs _ _ (by decide +kernel)

theorem labOK_scOps (rounds : List (List Fp2)) : ∀ op ∈ scOps rounds, LabOK op := by
  intro op hop
  simp only [scOps, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hop
  obtain ⟨s, -, rfl | rfl⟩ := hop
  · exact labOK_abs _ _ (by decide +kernel)
  · exact labOK_sq

theorem labOK_fullOps (P : BlockParams) : ∀ (j : ℕ) (sps : List SlotProof), ∀ op ∈ fullOps P j sps, LabOK op
  | _, [] => fun op hop => by simp [fullOps] at hop
  | j, sp :: sps => by
    intro op hop
    simp only [fullOps, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((h | h) | rfl) | h
    · exact labOK_slotPre P j sp op h
    · exact labOK_scOps _ op h
    · exact labOK_abs _ _ (by decide +kernel)
    · exact labOK_fullOps P (j + 1) sps op h

theorem labOK_rootA (P : BlockParams) (core : Core) : ∀ op ∈ rootOpsA P core, LabOK op := by
  intro op hop
  simp only [rootOpsA, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;> exact labOK_abs _ _ (by decide +kernel)

theorem labOK_rootH (P : BlockParams) (core : Core) : ∀ op ∈ rootOpsH P core, LabOK op := by
  intro op hop
  simp only [rootOpsH, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> exact labOK_abs _ _ (by decide +kernel)

/-- **NO ABSORB LABEL OF IN-C'S OPERATIONS IS A TRAILING BIND LABEL**, on every segment. -/
theorem labOK_inOps (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (seg : JInSeg Vi p) :
    ∀ op ∈ inOpsJ Vi p cx0 seg, LabOK op := by
  intro op hop
  unfold inOpsJ at hop
  rw [rtPartStps_ops] at hop
  simp only [stpsOps_append, List.mem_append] at hop
  rcases hop with h | h | h | h | h
  · simp only [jIncData, jIncFrameOps, StageFS.stageRootOps, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at h
    rcases h with (rfl | rfl) | (h | h | h) | h
    · exact labOK_abs _ _ (by decide +kernel)
    · exact labOK_abs _ _ (by decide +kernel)
    · exact labOK_rootA _ _ op h
    · exact labOK_rep _ op h
    · exact labOK_rootH _ _ op h
    · exact labOK_fullOps _ 0 _ op h
  · exact labOK_mStps _ _ op h
  · exact labOK_pcsStps _ _ _ op h
  · exact labOK_pcsStps _ _ _ op h
  · exact labOK_pcsStps _ _ _ op h

end Lab

/-! ## 2. `hdecI` and NoTraceC at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **`hdecI` AT S** (`NoTrB.noTrace_PreOCS_B`'s input): S's IN-C decoder keeps every frame at `NTq`, and on the
segment it returns the bind's and IN-C's operations meet `OpOK`. -/
theorem hdecIS (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) :
    ∀ s F, AppM F → ∀ raw st p, TrpN kJ F (decOS Lq cfg s raw st p) (fun lg od => F lg ∧ ∀ d, od = some d →
      ∀ sd r, ∀ op ∈ jBindOps sd r ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 d.1, OpOK Lq op) := by
  intro s F hF raw st p G pre hp
  obtain ⟨h1, h2⟩ := NoTrD.hdecNT Lq cfg kJ s F hF raw st p G pre hp
  refine ⟨h1, h2, fun d hd sd r op hop => ?_⟩
  rcases List.mem_append.mp hop with h | h
  · exact NoTrP.hbindS hL20 sd r op h
  · exact ⟨RDPb.inS_fit Lq cfg hL20 G s raw st p d hd op h, labOK_inOps _ _ _ d.1 op h⟩

/-- The joint opening's start message fits at `2^20 ≤ Lq`. -/
theorem hLJS (hL20 : 2 ^ 20 ≤ Lq) : (startMsg (ascii jointOpening)).length ≤ Lq :=
  le_trans (by decide +kernel) hL20

/-- **NOTRACEC AT S** (`hPre_no_trace` at the final instance's replay, `kJ = cfg.P₀.jointKey`): every fresh query of the
replay traces to no joint bind segment and to no joint first-rung data. Inputs: `Lq < 2^64`, `2^20 ≤ Lq`, the run
domain pin and the header pin (all public). -/
theorem noTraceC_S (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq)
    (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) (hp : JHdrPinS cfg.hw) :
    ∀ o G t (ht : t < ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2.length)
      (P : List (QB Lq × Dig)),
      noCollB (P ++ ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2.take t)
        = true →
      ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2[t].1 ∉
        (P ++ ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2.take t).map
          Prod.fst →
      traceBindAbs (forestJ1 (L := Lq) cfg.P₀.jointKey (hLJS Lq hL20))
        (P ++ ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2.take t)
        ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2[t].1 = none ∧
      traceFirstFromSq cfg.P₀.jointKey (forestJ1 (L := Lq) cfg.P₀.jointKey (hLJS Lq hL20))
        (P ++ ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2.take t)
        ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).runLog G).2[t].1 = none :=
  NoTrB.noTrace_PreOCS_B Lq cfg cfg.P₀.jointKey hL64 (by omega) (hLJS Lq hL20) (XsS Lq cfg) (RpS Lq hL20 cfg)
    (BpS Lq cfg) (hs_of_domS hdom) (hL_of_domS hdom hL20) (NoTrP.hkeyNT cfg) (NoTrP.hhdrS cfg.hw hp hL20)
    (fun s F hF raw st p => hdecIS Lq cfg hL20 _ s F hF raw st p) (fun s => RedTwS.ntxBS Lq cfg hL64 hL20 s)

end AtS

/-! ## 3. Non-vacuity -/

section NonVac

theorem fx_lab : LabOK (.absorb labPcsVec []) := labOK_abs _ _ (by decide +kernel)

theorem fx_lab_fail : ¬ LabOK (.absorb (ascii "joint-classifier-final-part-count") []) :=
  fun h => h _ _ rfl (Or.inl rfl)

/-- Honest: the `pcs-vec` absorb meets `LabOK`; control: an absorb with a trailing bind label does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := LabOK (.absorb labPcsVec []) ∧ ¬ LabOK (.absorb (ascii "joint-classifier-final-part-count") [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_lab, fx_lab_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedDcI
