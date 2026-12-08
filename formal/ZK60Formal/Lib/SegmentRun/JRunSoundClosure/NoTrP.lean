/-
Profile J v2 (D109), the reduction lane, NoTraceC part 4 (the first discharges at S): **`NoTrS.noTrace_PreOCS`'s
public inputs and three of the hashing steps' triples at S's objects**.

* `badL_len` (a trailing bind label has `27` or `33` bytes), **`opOK_abs`** (an absorb whose label has neither length
  and whose message fits `Lq` meets `NoTrG.OpOK`);
* **`hkeyNT`** (`hkey`: S's run key `some jV2StageTranscript` is not the joint key `jJointOpeningTranscript`, from the
  pinned v2 keys `JDeployedConfigS.hkeys`), `jointKeyS` (S's joint key is statement-free);
* **`hhdrS`** (`hhdr`: the eight header absorbs fit `Lq ≥ 2^20` at the exported header words `FarDepSJ.JHdrPinS`, no
  label a trailing bind label), **`hbindS`** (`bind_root`'s two absorbs), `hstageS` (a block's two stage absorbs);
* `hsrcS` (a source shape's six absorbs), `jcSqOC_trp` (one squeeze by query);
* at `XsS.XsS Lq cfg s`: **`xsS_pos`** (`NoTrK.NTX.pos`), **`xsS_bindRoot`**, **`xsS_absorbStage`**,
  **`xsS_absorbA`**, **`xsS_absorbH`**, **`xsS_absorbM`**, **`xsS_challenges`** (seven of `NTX`'s fourteen fields),
  from `NoTrG.posOC_trp`, `NoTrG.jOpsOC_trp` and `jcSqOC_trp`.

No premise carries a conclusion (`hL20`, `hL64`, the header pin are public facts). No probability bound; the constant
is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the `bind_root` absorbs at the zero digests meet `OpOK` at `Lq = 2^20`;
failure control: an absorb labelled `joint-classifier-term-point` does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.XsS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrP

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTranscript jJointOpeningTranscript)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS JHdrPinS hdrLensS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG

/-! ## 1. Operations -/

section Ops

theorem badL_len {l : List UInt8} (h : BadL l) : l.length = 33 ∨ l.length = 27 := by
  rcases h with rfl | rfl
  · left; decide +kernel
  · right; decide +kernel

/-- **An absorb whose label is not `27` or `33` bytes and whose message fits meets `OpOK`.** -/
theorem opOK_abs {Lq : ℕ} (l x : List UInt8) (hl : l.length ≠ 27 ∧ l.length ≠ 33)
    (hfit : 48 + l.length + x.length ≤ Lq) : OpOK Lq (Op.absorb l x) := by
  refine ⟨hfit, fun l' x' h hb => ?_⟩
  cases h
  rcases badL_len hb with h1 | h1 <;> omega

theorem digLenN (d : Dig) : d.toList.length = 32 := d.2

/-- **`bind_root`'s two absorbs meet `OpOK`** at `Lq ≥ 2^20`. -/
theorem hbindS {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (sd r : Dig) : ∀ op ∈ jBindOps sd r, OpOK Lq op := by
  intro op hop
  simp only [jBindOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · exact opOK_abs _ _ (by decide) (by rw [digLenN]; simp only [labJStmt, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide) (by rw [digLenN]; simp only [labJRoot, List.length_cons, List.length_nil]; omega)

/-- **A block's two stage absorbs meet `OpOK`** at `Lq ≥ 2^20`. -/
theorem hstageS {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (k : ℕ) (d : Dig) : ∀ op ∈ jStageOps k d, OpOK Lq op := by
  intro op hop
  simp only [jStageOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · exact opOK_abs _ _ (by decide)
      (by simp only [ZK60.ProtocolClassify.labRunStage, length_le64, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide)
      (by rw [digLenN]; simp only [ZK60.ProtocolClassify.labRunBlock, List.length_cons, List.length_nil]; omega)

/-- **The eight header absorbs meet `OpOK`** at the exported header words and `Lq ≥ 2^20`. -/
theorem hhdrS {Hdr : Type} {Lq : ℕ} (hw : Hdr → ClsHdrW) (hp : JHdrPinS hw) (hL20 : 2 ^ 20 ≤ Lq) :
    ∀ s : ClsStmt Hdr, ∀ op ∈ clsHdrOf hw s, OpOK Lq op := by
  intro s op hop
  obtain ⟨h1, h2, h3⟩ := hp s.hdr
  obtain ⟨l1, l2, l3⟩ := hdrLensS
  simp only [clsHdrOf, clsHdrOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact opOK_abs _ _ (by decide) (by rw [h1, l1]; simp only [abLabShape, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide)
      (by rw [abExpMsg_length]; simp only [abLabExp, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide) (by rw [digLenN]; simp only [abLabPub, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide) (by rw [h2, l2]; simp only [abLabPar, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide) (by rw [digLenN]; simp only [abLabCal, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide) (by rw [digLenN]; simp only [abLabSch, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide) (by simp only [abLabVer, List.length_cons, List.length_nil]; omega)
  · exact opOK_abs _ _ (by decide) (by rw [h3, l3]; simp only [abLabChk, List.length_cons, List.length_nil]; omega)


/-- **A source shape's six absorbs meet `OpOK`** at `Lq ≥ 2^20` (labels `A` / `H`, then the five shape words). -/
theorem hsrcS {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (lab : List UInt8) (hlab : lab.length = 1) (root : Dig)
    (sh : SrcShape) : ∀ op ∈ srcOps lab root sh, OpOK Lq op := by
  intro op hop
  simp only [srcOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · exact opOK_abs _ _ (by rw [hlab]; decide) (by rw [digLenN, hlab]; omega)
  all_goals
    refine opOK_abs _ _ (by decide) ?_
    simp only [labRows, labLogCols, labDataRows, labCodeLog, labPads, length_le64, List.length_cons,
      List.length_nil]
    omega

/-- **One squeeze by query keeps `TrOK`** on the transcript it returns. -/
theorem jcSqOC_trp {Lq : ℕ} (h47 : 47 ≤ Lq) {kJ : Dig} {F : Lg Lq → Prop} (hF : AppM F) (t : Tr) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) (ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcSqOC t)
      (fun lg r => F lg ∧ TrOK kJ lg r.2) := by
  have hfit : (squeezeMsg t.state t.counter).length ≤ Lq := by rw [sqMsg_len]; exact h47
  unfold ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcSqOC
  rw [dif_pos hfit]
  refine trpN_ask _ _ (fun lg h => ntq_sq lg t h47 hfit h.2) fun o => trpN_ret _ ?_
  rintro lg ⟨lg0, ⟨hF0, ht0⟩, rfl⟩
  exact ⟨hF _ _ hF0, ht0.1, _, List.mem_append_right _ (List.mem_singleton_self _), rfl,
    shapeOK_sq t.key t.state t.counter h47 hfit⟩

end Ops

/-! ## 2. Keys and the first hashing steps at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's joint key is statement-free. -/
theorem jointKeyS (s : ClsStmt Hdr) : (cfg.pubAt s).jointKey = cfg.P₀.jointKey := rfl

/-- **`hkey` AT S**: the run key is not the joint key (the pinned v2 keys). -/
theorem hkeyNT : ∀ k, cfg.key = some k → k ≠ cfg.P₀.jointKey := by
  intro k hk
  rw [cfg.hkeys.key] at hk
  rw [cfg.hkeys.jointKey]
  cases hk
  decide

theorem xsS_pos (h47 : 47 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ t, (∀ lg, F lg → TrOK kJ lg t) →
      TrpN kJ F ((XsS Lq cfg s).pos t) (fun lg _ => F lg) :=
  fun _ hF t ht => posOC_trp h47 hF t ht

theorem xsS_bindRoot (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ b r t,
      TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).bindRoot b r t) (fun lg t' => F lg ∧ TrOK kJ lg t') :=
  fun _ hF _ r t => trpN_mono (jOpsOC_trp hL64 (by omega) hF _ t (hbindS hL20 _ r)) (fun _ h => h)
    (fun _ _ h => ⟨h.1, h.2.1⟩)

theorem xsS_absorbStage (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k t,
      TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).absorbStage k t) (fun lg t' => F lg ∧ TrOK kJ lg t') :=
  fun _ hF k t => trpN_mono (jOpsOC_trp hL64 (by omega) hF _ t (hstageS hL20 k _)) (fun _ h => h)
    (fun _ _ h => ⟨h.1, h.2.1⟩)


theorem xsS_absorbA (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k fr t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).absorbA k fr t)
      (fun lg o => F lg ∧ ∀ t', o = some t' → TrOK kJ lg t') :=
  fun _ hF _ fr t => trpN_bind (jOpsOC_trp hL64 (by omega) hF _ t (hsrcS hL20 labA rfl fr.1.aRoot _)) fun t' =>
    trpN_ret _ (fun _ h => ⟨h.1, fun t'' ht => by cases ht; exact h.2.1⟩)

theorem xsS_absorbH (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k fr t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).absorbH k fr t)
      (fun lg o => F lg ∧ ∀ t', o = some t' → TrOK kJ lg t') :=
  fun _ hF _ fr t => trpN_bind (jOpsOC_trp hL64 (by omega) hF _ t (hsrcS hL20 labH rfl fr.1.hRoot _)) fun t' =>
    trpN_ret _ (fun _ h => ⟨h.1, fun t'' ht => by cases ht; exact h.2.1⟩)

theorem xsS_absorbM (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ fr t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).absorbM fr t)
      (fun lg t' => F lg ∧ TrOK kJ lg t') :=
  fun _ hF fr t => trpN_mono (jOpsOC_trp hL64 (by omega) hF _ t (fun op hop => by
      simp only [List.mem_singleton] at hop
      subst hop
      exact opOK_abs _ _ (by decide) (by rw [digLenN]; simp only [labM, List.length_cons, List.length_nil]; omega)))
    (fun _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)

theorem xsS_challenges (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).challenges t)
      (fun lg y => F lg ∧ TrOK kJ lg y.1) := by
  intro F hF t
  show TrpN kJ _ (ZK60.Lib.SegmentRun.JPrivacy.QLVComp.chalOC t) _
  unfold ZK60.Lib.SegmentRun.JPrivacy.QLVComp.chalOC
  exact trpN_bind (jcSqOC_trp (by omega) hF t) fun s1 => trpN_bind (jcSqOC_trp (by omega) hF s1.2) fun s2 =>
    trpN_bind (jcSqOC_trp (by omega) hF s2.2) fun s3 => trpN_ret _ (fun _ h => h)

end AtS

/-! ## 3. Non-vacuity -/

section NonVac

/-- Honest: `bind_root`'s absorbs at the zero digests meet `OpOK` at `Lq = 2^20`; control: an absorb labelled
`joint-classifier-term-point` (a trailing bind label) does not meet `OpOK`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 2 ^ 20 ≤ Lq
  honestAccepts Lq := (∀ op ∈ jBindOps zeroDig zeroDig, OpOK Lq op)
    ∧ ¬ OpOK Lq (Op.absorb (ascii "joint-classifier-term-point") [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), le_refl _, hbindS (le_refl _) zeroDig zeroDig, fun h => h.2 _ _ rfl (Or.inr rfl)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrP
