/-
Route (b1), D110: the tagged `TOC` twin (`topT`) of the entire deployed v2 honest prover (`QLTop.pOC`).

* `publishT`, `toOC_publishT`, `rlog_publishT`;
* `pTraceT` (irreducible wrapper around `B1Drive.traceT`, matching `QLTop.pTraceOC`);
* `tailContT`, `tailDT`, `topTailT`, **`topT`**;
* **`toOC_topT`**: `toOC (topT ...) = QLTop.pOC ...` (no premise);
* **`topT_run`**: `(topT ...).run G = (QLTop.pOC ...).run G` (no premise).

Fixture: `publishT` on `Trace.done ()` under an accepting zero-fresh check returns `.ok []` with `rlog = []`; failure
control: `publishT` on `Trace.refused ()` returns `.error ()` with `rlog = []`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Verify
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTop

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TopT

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incShape tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (clsStartOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (publishOC pPlaneOC pTraceOC pTraceOC_eq instS pbOf sampleD pubS tailCont
  tailDOC topTailOC pOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Drive (TraceI traceT fgt_traceT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Verify (bind0 toOC_bind0 rlog_bind0 verifyT toOC_verifyT rlog_verifyT)

/-! ## 1. Release and irreducible trace wrapper -/

section Publish

variable {L : ℕ} {Owner : Type}

/-- Zero-fresh-query release twin (`QLTop.publishOC`). -/
def publishT (chkT : List (List UInt8) → TOC (QB L) Dig (Option Unit)) (tr : Trace Owner (List UInt8)) :
    TOC (QB L) Dig (Except Unit (List (List UInt8))) :=
  match tr.publicView with
  | .error e => ret (.error e)
  | .ok frames => bind0 (chkT frames) fun o => ret (match o with | some () => .ok frames | none => .error ())

theorem toOC_publishT (chkT : List (List UInt8) → TOC (QB L) Dig (Option Unit))
    (chkOC : List (List UInt8) → OC (QB L) Dig (Option Unit)) (hc : ∀ fr, toOC (chkT fr) = chkOC fr)
    (tr : Trace Owner (List UInt8)) : toOC (publishT chkT tr) = publishOC chkOC tr := by
  unfold publishT publishOC
  cases tr.publicView with
  | error e => rfl
  | ok frames => rw [toOC_bind0, hc frames]; rfl

theorem rlog_publishT (G : QB L → Dig) (chkT : List (List UInt8) → TOC (QB L) Dig (Option Unit))
    (hc : ∀ fr, rlog G (chkT fr) = []) (tr : Trace Owner (List UInt8)) : rlog G (publishT chkT tr) = [] := by
  unfold publishT
  cases tr.publicView with
  | error e => rfl
  | ok frames => exact rlog_bind0 G _ _ (hc frames) (fun _ => rfl)

/-- Irreducible wrapper around `B1Drive.traceT` matching `QLTop.pTraceOC`. -/
@[irreducible] noncomputable def pTraceT {lr : LeafRule} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (lr' q elr eq lrO qO cL offTok : ℕ)
    (s : NativeSample) (statementStart : Tr) (c : ℕ) :
    TOC (QB L) Dig (Option (Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame × TraceI)) :=
  traceT lo U hbij C bad lvTok lr' q elr eq lrO qO cL offTok s statementStart c

theorem pTraceT_eq {lr : LeafRule} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (lr' q elr eq lrO qO cL offTok : ℕ)
    (s : NativeSample) (statementStart : Tr) (c : ℕ) :
    pTraceT lo U hbij C bad lvTok lr' q elr eq lrO qO cL offTok s statementStart c =
      traceT lo U hbij C bad lvTok lr' q elr eq lrO qO cL offTok s statementStart c := by
  unfold pTraceT; rfl

theorem fgt_pTraceT {lr : LeafRule} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (lr' q elr eq lrO qO cL offTok : ℕ)
    (s : NativeSample) (statementStart : Tr) (c : ℕ) :
    fgt (Option.map Prod.fst) (pTraceT lo U hbij C bad lvTok lr' q elr eq lrO qO cL offTok s statementStart c) =
      pTraceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart := by
  rw [pTraceT_eq, pTraceOC_eq]
  exact fgt_traceT lo U hbij C bad lvTok lr' q elr eq lrO qO cL offTok s statementStart c

/-- Zero-fresh-query tail continuation twin (`QLTop.tailCont`). -/
def tailContT {γ : Type} (chkT : TraceI → List (List UInt8) → TOC (QB L) Dig (Option Unit)) (stOut : γ)
    (o : Option (Trace Owner JRunInterface.Frame × TraceI)) : TOC (QB L) Dig (γ × Except Unit JFrames) :=
  match o with
  | none => ret (stOut, .error ())
  | some (tr, trI) => bind0 (publishT (chkT trI) tr) fun r => ret (stOut, r)

theorem toOC_tailContT {γ : Type} (chkT : TraceI → List (List UInt8) → TOC (QB L) Dig (Option Unit))
    (chkOC : List (List UInt8) → OC (QB L) Dig (Option Unit)) (hc : ∀ trI fr, toOC (chkT trI fr) = chkOC fr)
    (stOut : γ) (o : Option (Trace Owner JRunInterface.Frame × TraceI)) :
    toOC (tailContT chkT stOut o) = tailCont chkOC stOut (o.map Prod.fst) := by
  cases o with
  | none => rfl
  | some p =>
      unfold tailContT tailCont
      rw [toOC_bind0, toOC_publishT _ _ (hc p.2)]
      rfl

theorem rlog_tailContT {γ : Type} (G : QB L → Dig) (chkT : TraceI → List (List UInt8) → TOC (QB L) Dig (Option Unit))
    (hc : ∀ trI fr, rlog G (chkT trI fr) = []) (stOut : γ)
    (o : Option (Trace Owner JRunInterface.Frame × TraceI)) :
    rlog G (tailContT chkT stOut o) = [] := by
  cases o with
  | none => rfl
  | some p => exact rlog_bind0 G _ _ (rlog_publishT G _ (hc p.2) p.1) (fun _ => rfl)

end Publish

/-! ## 2. The deployed prover's tagged twin (`topT`) -/

section Top

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Tagged twin of `QLTop.tailDOC`. -/
@[irreducible] noncomputable def tailDT (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (d : ShieldSample.Draws) (lv : List (Array Dig)) (t : Tr) (c : ℕ) :
    TOC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  bindC (pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg s)) (shieldBad (instS cfg s))
      lv 2 256 3 256 2 256 1 0 (sampleD R hR hWeights hIn hOut cfg tok s hv d) t c) c fun o _ =>
    tailContT (fun trI => verifyT (lrV2OC (L := Lq)) (pubS R cfg s t) (pbOf lrV2 (instS cfg s))
      (instS cfg s).stageTag 2 256 3 256 (instS cfg s).stageTag 2 256 (instS cfg s).stageTag
      1 (incShape (shieldConfigR lrV2 (instS cfg s))).depth (tokShape (shieldConfigR lrV2 (instS cfg s))).depth
      (outShape (shieldConfigR lrV2 (instS cfg s))).depth 0 lv trI) (some s) o

theorem toOC_tailDT (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr) (hv : classifySpecP R tok = some s.verdict)
    (d : ShieldSample.Draws) (lv : List (Array Dig)) (t : Tr) (c : ℕ) :
    toOC (tailDT Lq R hR hWeights hIn hOut cfg tok s hv d lv t c) =
      tailDOC Lq R hR hWeights hIn hOut cfg tok s hv d lv t := by
  unfold tailDT tailDOC
  rw [toOC_bindC_eq (G := fun o => tailCont (QLVerify.verifyOC (lrV2OC (L := Lq)) (pubS R cfg s t)
      (pbOf lrV2 (instS cfg s)) (instS cfg s).stageTag 2 256 3 256 (instS cfg s).stageTag 2 256
      (instS cfg s).stageTag) (some s) (o.map Prod.fst)) _ c _
    (fun o _ => toOC_tailContT _ _ (fun trI fr => toOC_verifyT (lrV2OC (L := Lq)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      trI fr) (some s) o)]
  have hf := fgt_pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg s)) (shieldBad (instS cfg s))
    lv 2 256 3 256 2 256 1 0 (sampleD R hR hWeights hIn hOut cfg tok s hv d) t c
  rw [← hf]
  unfold fgt
  rw [b1_oc_bind_assoc]
  rfl

/-- Tagged twin of `QLTop.topTailOC`. -/
@[irreducible] noncomputable def topTailT (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (cs : JFullSaltedCoins rJ tJ rB tB) (lv : List (Array Dig))
    (t : Tr) (c : ℕ) : TOC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  tailDT Lq R hR hWeights hIn hOut cfg tok s hv (jInstallFullSaltedDrawsS dBase cs) lv t c

theorem toOC_topTailT (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr) (hv : classifySpecP R tok = some s.verdict)
    (cs : JFullSaltedCoins rJ tJ rB tB) (lv : List (Array Dig)) (t : Tr) (c : ℕ) :
    toOC (topTailT Lq R hR hWeights hIn hOut cfg dBase tok s hv cs lv t c) =
      topTailOC Lq R hR hWeights hIn hOut cfg dBase tok s hv cs lv t := by
  unfold topTailT topTailOC
  exact toOC_tailDT Lq R hR hWeights hIn hOut cfg tok s hv (jInstallFullSaltedDrawsS dBase cs) lv t c

/-- **The deployed v2 prover's tagged twin (`QLTop.pOC`).** -/
@[irreducible] noncomputable def topT (_W : Unit) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    TOC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  match hv : classifySpecP R tok with
  | none => ret (none, .error ())
  | some v =>
      bindC (ofOC (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
          (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1))) 0 fun lv c1 =>
      bindC (ofOC (clsStartOC cfg.domain cfg.key cfg.hw (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr))) c1
        fun t c2 =>
      topTailT Lq R hR hWeights hIn hOut cfg dBase tok ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ hv cs lv t c2

/-- **`topT` forgets to `QLTop.pOC`, with no premise.** -/
theorem toOC_topT (W : Unit) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    toOC (topT Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs) =
      pOC Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs := by
  unfold topT pOC
  split <;> split
  · rfl
  · rename_i h1 _ h2; rw [h1] at h2; cases h2
  · rename_i _ h1 h2; rw [h1] at h2; cases h2
  · rename_i v1 h1 v2 h2
    have hv : v1 = v2 := Option.some.inj (h1.symm.trans h2)
    subst hv
    rw [toOC_bindC_eq (G := fun lv =>
        (clsStartOC cfg.domain cfg.key cfg.hw (⟨cfg.hdr, (readRoot lv).getD zeroDig, v1⟩ : ClsStmt Hdr)).bind fun t =>
          topTailOC Lq R hR hWeights hIn hOut cfg dBase tok ⟨cfg.hdr, (readRoot lv).getD zeroDig, v1⟩ h2 cs lv t)
      _ 0 _ (fun lv c1 => by
        rw [toOC_bindC_eq (G := fun t =>
            topTailOC Lq R hR hWeights hIn hOut cfg dBase tok ⟨cfg.hdr, (readRoot lv).getD zeroDig, v1⟩ h2 cs lv t)
          _ c1 _ (fun t c2 => toOC_topTailT Lq R hR hWeights hIn hOut cfg dBase tok _ h1 cs lv t c2),
          toOC_ofOC]), toOC_ofOC]

/-- **`topT` runs identically to `QLTop.pOC` on every oracle, with no premise.** -/
theorem topT_run (G : QB Lq → Dig) (W : Unit) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (topT Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs).run G =
      (pOC Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs).run G := by
  rw [← toOC_run, toOC_topT]

end Top

/-! ## 3. Non-vacuity: completed trace release + refused trace control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Trace Unit (List UInt8)
  premises tr := tr = Trace.done ()
  honestAccepts tr := ∀ G : QB 64 → Dig,
    (publishT (L := 64) (fun _ => ret (some ())) tr).run G = .ok [] ∧
    rlog G (publishT (L := 64) (fun _ => ret (some ())) tr) = [] ∧
    (publishT (L := 64) (fun _ => ret (some ())) (Trace.refused () : Trace Unit (List UInt8))).run G = .error () ∧
    rlog G (publishT (L := 64) (fun _ => ret (some ())) (Trace.refused () : Trace Unit (List UInt8))) = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨Trace.done (), rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TopT
