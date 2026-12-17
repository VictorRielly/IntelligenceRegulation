/-
Profile J v2 (D109), the reduction lane, item 5 (the final deployed theorem at SU), part 3: **S's families at the
prover's own statement, the acceptance link, the far case at the prover, and the fold**.

* `sES`, `sRS`, `sBS`, `sIS`, `sBTS`, `sJTS`: S's verifier families at a statement `s` (`iEH (entryAt …)`,
  `FamLJ.iRL lrV2`, `iB`, `iI`, `FamLJ.iBTL lrV2`, `FamLJ.iJTL lrV2` at `cfg.pubAt s`); **`aF f P`**: a
  statement-indexed family read at the statement the prover `P` outputs at each oracle.
* **`aRunAccS`**: S's verifier accepting the prover's output is J's `RunAcc` at the families read at the prover's
  statement (`aProj s0 A`), the run frames being the prover's frames (`FamLJ.verifyReceiptHR_adaptL` at each oracle).
* **`FarFactsS`**: the premises of `FarAdSJ.jfa_far_adaptS` at S's statement-indexed families as one structure. Every
  field is a fact of S's public verifier code or a public parameter (the field, the IN-C contract, the record
  facts `JRt`, the decoder's and position reader's query bounds, the canonicity of the IN-C decoder, `KeySep`, and the
  count `1 + 8 + nP + nD + 2 + |IN-C| ≤ 15,719`); no field states a probability bound. At v1 the same facts are
  discharged by `FarDepJ` (the S instance is the reduction lane's next item).
* **`farSU_le`**: `Pr[SU verifies ∧ ¬ CloseInJS at the prover's statement and own log] ≤ jfxEpsFarD (q + 15,719)` for
  every `q`-query prover, `q < 2^100`.
* **`foldSU`**: `εJB 3909225842 q + 3·q·2^-128 + jfxEpsFarD (q + 15,719) ≤ q·2^-100 + 2^-95` (units
  `q·43,433,391 + 7,163,982,166`, under `q·2^28 + 2^33`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `q = 2^70` the folded units are below `q·2^28 + 2^33`; failure
control `fx_fold_over`: with the old far charge (four times `65,543` per query of the deployed replay) the constant
passes `2^33`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BundleSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTTS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarAdSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSUX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV OutcV StageGeom IncCtx incHeadDraws StageSeg incCtx)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (verifyReceiptHR)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU (jDeployedShieldProtocolSU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL verifyReceiptHR_adaptL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (stmtFrames aProj aProj_run aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ (jfxEpsFarD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepJ (jfxEpsFarD_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarAdSJ (jfa_far_adaptS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (εJB totCB totCB_NC)
open ZK60.HonestShield (KeySep)
open ZK60.Circuit (gP GF)

/-! ## 1. S's families at the prover's statement -/

section Fams

variable {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  {Vi : IncV} {prt : RtPart}

/-- S's entry family at a statement. -/
noncomputable def sES (s : ClsStmt Hdr) : (QB Lq → Dig) → Entry (SigJ PB Vi prt) :=
  iEH (Vi := Vi) (p := prt) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)

/-- S's run record at a statement (the IN-C contract `Ics s`). -/
noncomputable def sRS (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)
    (s : ClsStmt Hdr) : (QB Lq → Dig) → RunSteps (SigJ PB Vi prt) :=
  iRL lrV2 (cfg.pubAt s) (Ics s)

/-- S's block record at a statement. -/
noncomputable def sBS (s : ClsStmt Hdr) : (QB Lq → Dig) → BlockSteps (SigJ PB Vi prt) := iB (Vi := Vi) (p := prt) (cfg.pubAt s)

/-- S's stage record at a statement. -/
noncomputable def sIS (s : ClsStmt Hdr) : (QB Lq → Dig) → StageSteps (SigJ PB Vi prt) := iI (Vi := Vi) (p := prt) (cfg.pubAt s)

/-- S's block tower at a statement. -/
noncomputable def sBTS (s : ClsStmt Hdr) : (QB Lq → Dig) → ZK60.B6b.BlockTowerIface (SigJ PB Vi prt).TS (SigJ PB Vi prt).CS
    (SigJ PB Vi prt).Dig (SigJ PB Vi prt).SrcClaims (SigJ PB Vi prt).TowerProof :=
  iBTL (Vi := Vi) (p := prt) lrV2 (cfg.pubAt s)

/-- S's joint tower at a statement. -/
noncomputable def sJTS (s : ClsStmt Hdr) : (QB Lq → Dig) → ZK60.B6b.TowerIface (SigJ PB Vi prt).TS (SigJ PB Vi prt).CS
    (SigJ PB Vi prt).Dig (SigJ PB Vi prt).WideClaims (SigJ PB Vi prt).JointProof :=
  iJTL (Vi := Vi) (p := prt) lrV2 (cfg.pubAt s)

end Fams

/-- **A statement-indexed family read at the prover's statement** at each oracle. -/
def aF {Hdr : Type} {T : Type*} {Lq : ℕ} (f : ClsStmt Hdr → (QB Lq → Dig) → T)
    (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) : (QB Lq → Dig) → T :=
  fun G => f (P.run G).1 G

/-- The prover's frames. -/
def aSg {Hdr : Type} {Lq : ℕ} (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) : (QB Lq → Dig) → JFrames :=
  fun G => (P.run G).2

/-! ## 2. The acceptance link and the far case at the prover -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  {Vi : IncV} {prt : RtPart}
  (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)

/-- **On an accepted transcript the statement is `some s`, the receipt `.ok fs`, and S's receipt verifier accepts
`fs` at `s`**; the projected prover outputs `(s, fs)`. -/
theorem acc_split (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (G : QB Lq → Dig)
    (h : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
      (A.runLog G).1.1 (A.runLog G).1.2 = true) :
    ∃ s fs, (A.runLog G).1.1 = some s ∧ (aProj s0 A).run G = (s, fs)
      ∧ verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs
        = some () := by
  rw [OC.runLog_fst] at h ⊢
  have hp := aProj_run s0 A G
  rcases hA : A.run G with ⟨st, rc⟩
  rw [hA] at h hp
  rcases st with _ | s
  · have hf : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () none rc
        = false := by cases rc <;> rfl
    rw [hf] at h
    exact absurd h Bool.false_ne_true
  rcases rc with _ | fs
  · have hf : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s)
        (.error ()) = false := rfl
    rw [hf] at h
    exact absurd h Bool.false_ne_true
  have hv : (verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)
      fs).isSome = true := h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hv
  cases u
  exact ⟨s, fs, rfl, hp, hu⟩

/-- **S ACCEPTING IS `RunAcc` AT THE PROVER'S STATEMENT**: at the families `aF … (aProj s0 A)` and the prover's
frames. -/
theorem aRunAccS (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (G : QB Lq → Dig)
    (h : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
      (A.runLog G).1.1 (A.runLog G).1.2 = true) :
    RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
      (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      blocks (aSg (aProj s0 A)) G := by
  obtain ⟨s, fs, -, hp, hu⟩ := acc_split Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB s0 A G h
  have key := verifyReceiptHR_adaptL lrV2 (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) (Ics s)
    (fun _ => fs) G hu
  unfold ZK60.J.Run.RunAcc at key ⊢
  simp only [aF, aSg, sES, sRS, sBS, sIS, sBTS, sJTS]
  rw [hp]
  exact key

/-- **The far case's premises at S's families** (`FarAdSJ.jfa_far_adaptS`'s, at `sES`, `sRS Ics`, `sIS`): facts of
S's public verifier code and public parameters. No field states a probability bound. -/
structure FarFactsS (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq) :
    Type 1 where
  K : Type
  [fldK : Field K]
  [finK : Fintype K]
  [decK : DecidableEq K]
  [algK : Algebra GF K]
  U : K
  hU : U ^ 2 = algebraMap GF K 7
  hK : Fintype.card K = gP ^ 2
  hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)
  hL64 : Lq < 2 ^ 64
  Gs : StageGeom
  I0 : RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => Gs) prt
  cx0 : IncCtx
  hRr : I0.pX.rows = 6
  hIX : RkPcsAtL U cfg.P₀.stageTag lrV2 ogEp I0.pX
  hnC : I0.nIn + 6 ≤ 2 ^ 61
  Rt : ∀ s, JRt cfg.key cfg.domain Lq (sES (Vi := Vi) (prt := prt) cfg s) (sRS cfg Ics s)
    (sIS (Vi := Vi) (prt := prt) cfg s)
  hhdr : ∀ s, (Rt s).hdr = clsHdrOf cfg.hw s
  sd : ClsStmt Hdr → Dig → Dig
  hsd : ∀ s G, (Rt s).stmtD G = sd s
  hinC : ∀ s (G : QB Lq → Dig) seg t t' recs pend br, (sIS (Vi := Vi) (prt := prt) cfg s G).inC seg t = some (t', recs, pend, br) →
    jIncVerify (liftH G) Vi s.inRoot seg.1 t = .ok ((recs, pend), t')
  posO : Tr → OC (QB Lq) Dig Dig
  nP : ℕ
  hPB : ∀ t, (posO t).Bounded nP
  hpos : ∀ s G t, (sRS cfg Ics s G).pos t = (posO t).run G
  decO : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (JInSeg Vi prt × Dig × Dig))
  nD : ℕ
  hDB : ∀ s r b x, (decO s r b x).Bounded nD
  hdi : ∀ s G r b x, (sRS cfg Ics s G).decodeIn r b x = (decO s r b x).run G
  hst : ∀ s G, (sRS cfg Ics s G).state = Tr.state
  hcan : ∀ s G r b x y, (sRS cfg Ics s G).decodeIn r b x = some y →
    Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z
  hsqs : ∀ n ∈ (jIncPart prt).sqs, 0 < n ∧ n ≤ 2 ^ 61
  hsq : (jIncPart prt).sq < 2 ^ 64
  hlen : 10 + (jIncPart prt).len ≤ 2 ^ 21
  hsep : KeySep cfg.P₀.stageTag cfg.key
  hcount : 1 + (8 + (nP + (nD + (2 + (jIncPart prt).len)))) ≤ 15719

attribute [instance] FarFactsS.fldK FarFactsS.finK FarFactsS.decK FarFactsS.algK

/-- **THE FAR CASE AT THE PROVER**: S accepting while IN-C's input is not close at the prover's statement and own log
has probability at most `jfxEpsFarD (q + 15,719)`. -/
theorem farSU_le (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (ff : FarFactsS Lq R cfg Ics hs hL) (s0 : ClsStmt Hdr)
    (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (q : ℕ) (hA : A.Bounded q)
    (hq : q < 2 ^ 100) :
    prH (fun G =>
        (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
            cfg.key cfg.domain hs hL (((A.runLog G).1.1).getD s0) (A.runLog G).2)
      ≤ jfxEpsFarD (q + 15719) := by
  have hfar := jfa_far_adaptS ff.U ff.hU ff.hK ff.hbij cfg.key cfg.domain hs hL hL20 ff.hL64 cfg.P₀.stageTag
    (le64_of_le20S hL20) Vi ff.Gs prt ff.I0 ff.cx0 ff.hRr ff.hIX (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
    ff.hnC cfg.hw (sES (Vi := Vi) (prt := prt) cfg) (sRS cfg Ics) (sIS (Vi := Vi) (prt := prt) cfg) ff.Rt ff.hhdr
    ff.sd ff.hsd ff.hinC ff.posO ff.nP ff.hPB ff.hpos ff.decO ff.nD ff.hDB ff.hdi ff.hst ff.hcan ff.hsqs ff.hsq
    ff.hlen ff.hsep (by omega) (B := aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
    (BT := aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
    (JT := aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (l := blocks)
    (aProj s0 A) q (aProj_bounded s0 hA) (q + 15719) (by have := ff.hcount; omega) (by omega)
  refine le_trans (prH_mono (fun G hG => ?_)) hfar
  obtain ⟨hv, hcl⟩ := hG
  obtain ⟨s, fs, hst, hp, -⟩ := acc_split Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB s0 A G hv
  refine ⟨aRunAccS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB Ics s0 A G hv, fun hc => hcl ?_⟩
  have hlog : ((aProj s0 A).runLog G).2 = (A.runLog G).2 :=
    ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF.runLog_bindRet G A (stmtFrames s0)
  rw [hst, Option.getD_some, ← hlog]
  rw [hp] at hc
  exact hc

end AtS

/-! ## 3. The fold -/

/-- **THE FOLD AT D105'S FORM**: the run term `εJB 3909225842 q`, the range term `3·q` units and the far term
`jfxEpsFarD (q + 15,719)` together are at most `q·2^-100 + 2^-95`. -/
theorem foldSU (q : ℕ) :
    εJB 3909225842 q + ((3 * q : ℕ) : ℝ≥0∞) * uJ + jfxEpsFarD (q + 15719)
      ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  have h1 : εJB 3909225842 q + ((3 * q : ℕ) : ℝ≥0∞) * uJ + jfxEpsFarD (q + 15719)
      = (((q * (totQ + 3 + 8220) + (totCB 3909225842 + 129218400) : ℕ) : ℝ≥0∞)) * uJ := by
    unfold εJB
    rw [jfxEpsFarD_J]
    push_cast
    ring
  have h2 : (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95
      = (((q * 2 ^ 28 + 2 ^ 33 : ℕ) : ℝ≥0∞)) * uJ := by
    rw [← u28, ← u33]
    push_cast
    ring
  rw [h1, h2]
  refine mul_le_mul_left (Nat.cast_le.mpr ?_) uJ
  rw [totQ_eq, totCB_NC]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num)

/-! ## Non-vacuity -/

/-- The component's non-vacuity: at `q = 2^70` the folded units, `q·(totQ + 3 + 8,220) + totCB + 129,218,400`, are
below `q·2^28 + 2^33`, and the old range `q + 1 ≤ 2^64` fails there. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 2 ^ 70
  honestAccepts q := ¬ (q + 1 ≤ 2 ^ 64)
    ∧ q * (totQ + 3 + 8220) + (totCB 3909225842 + 129218400) < q * 2 ^ 28 + 2 ^ 33

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 70 : ℕ), rfl, by decide, by rw [totQ_eq, totCB_NC]; norm_num⟩

/-- **Failure control**: with the old far charge (`4·65,543` units per query of the `15,720`-query replay) the
constant is over `2^33`. -/
theorem fx_fold_over : ¬ (totCB 3909225842 + 15720 * (4 * 65543) ≤ 2 ^ 33) := by
  rw [totCB_NC]; norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ
