/-
The shared query-log model of the honest prover, part 44: the deployed v2 prover by queries (`pOC`, `hrun`, `hbd`).

* `publishOC` (`publish` by queries, at a check computation), `publishOC_run`, `publishOC_bounded`;
* the abstract bridges: `instS` (the instance at a statement, with the configuration's own oracle field),
  **`instAt_eq`** (`cfg.instAt h s = {instS cfg s with H := h}`), **`shieldConfigR_withH`**,
  **`shieldPublicR_vInst`**, **`topEpTable_hdr`**, **`tokShape_shieldConfigR`**, **`stageTag_shieldConfigR`**,
  **`fromAdmissible_token`**, **`jInstallFullSaltedDrawsS_token`**;
* `pPlaneOC` / `pPlaneOC_eq` (`= QLTokTree.planeTreeOC`) and `pTraceOC` / `pTraceOC_eq` (`= QLTrace.traceOC`),
  irreducible wrappers preventing `OC.Bounded` from unfolding `2^11` leaves or `PreparedPairSource.filled`;
* `verify_shield_run`, `stepRun_aux`, `stepBounded_aux`;
* **`pOC`**: classify, the input plane's leaves and levels (`pPlaneOC` = `QLTokTree.planeTreeOC`, committed once), the
  start transcript (`QLStart.clsStartOC`), the trace (`pTraceOC` = `QLTrace.traceOC`, passing the stored plane levels as
  `lvTok`), the receipt verifier (`QLVerify.verifyOC`) and the release;
* **`pOC_run`**: `(pOC … W x c).run G = (jDeployedShieldProtocolS …).prove G W x c` (the premise `hrun`);
* `tailB`, `topTailOC_bounded`, **`pOC_bounded_of`**: the query budget `hbd`, from a closed per-branch bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the release of a refused trace asks no query and refuses (the failure
control), and an accepting check on a completed trace releases the frames.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVerifyC
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTrace
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLJInst

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLTop

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.HonestShield (shdP_epTable)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData Layout)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (fromAdmissible)
open private publish from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 jPkR maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR shieldPublicR verifyReceiptR verifiedPublicViewR
  LocalReadyR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (receiptFromAdmissibleRC shieldReceiptRC shieldTraceRC shieldBad
  shieldPlanRC planRC traceRC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jDeployedShieldProtocolS honestRootS le64_of_le20S
  shdP_hrS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLTokTree (planeTreeOC planeTreeOC_root planeTree_tokTable planeTreeOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (clsStartOC clsStartOC_run clsStartOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLTrace (traceOC traceOC_run traceOC_bounded startB)
open ZK60.Lib.SegmentRun.JPrivacy.QLDriveB (driveJB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (verifyOC verifyOC_run vInst)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerifyC (verifyOC_bounded vCosts)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (acceptB)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (shieldConfigR_hM jPkR_maskVerify)
open ZK60.Lib.SegmentRun.JPrivacy.QLJInst (jHMi jHPi jHEi jHMo jHPo jRows jPinned)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jP0CheckOpenInCARows jP0CheckOpenInCHRows jInputEpCommitmentRows
  jP0CheckOpenOutCARows jP0CheckOpenOutCHRows)

/-! ## 1. The release by queries -/

section Publish

variable {L : ℕ} {Owner : Type}

/-- **`publish` by queries**, at a check computation. -/
def publishOC (chk : List (List UInt8) → OC (QB L) Dig (Option Unit)) (tr : Trace Owner (List UInt8)) :
    OC (QB L) Dig (Except Unit (List (List UInt8))) :=
  match tr.publicView with
  | .error e => .ret (.error e)
  | .ok frames => (chk frames).bind fun o => .ret (match o with
      | some () => .ok frames
      | none => .error ())

theorem publishOC_run (G : QB L → Dig) (chk : List (List UInt8) → OC (QB L) Dig (Option Unit))
    (f : List (List UInt8) → Option Unit) (hf : ∀ fr, (chk fr).run G = f fr) (tr : Trace Owner (List UInt8)) :
    (publishOC chk tr).run G = publish f tr := by
  unfold publishOC publish
  cases tr.publicView with
  | error e => rfl
  | ok frames =>
    simp only [OC.run_bind, hf, OC.run]
    show _ = (match f frames with
      | some () => Except.ok frames
      | none => Except.error ())
    cases f frames <;> rfl

theorem publishOC_bounded (chk : List (List UInt8) → OC (QB L) Dig (Option Unit)) (n : ℕ)
    (hc : ∀ fr, (chk fr).Bounded n) (tr : Trace Owner (List UInt8)) : (publishOC chk tr).Bounded (n + 0) := by
  unfold publishOC
  cases tr.publicView with
  | error e => trivial
  | ok frames => exact OC.Bounded.bind (hc frames) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Publish

/-! ## 2. Irreducible wrappers for `planeTreeOC` and `traceOC` -/

section Wrappers

/-- Irreducible wrapper around `QLTokTree.planeTreeOC` (keeps `2^depth` leaves sealed from `OC.Bounded`). -/
@[irreducible] noncomputable def pPlaneOC {V' St' Salt : Type} (C : PlaneCommit V' St' Salt) (L : ℕ)
    (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L) (v : V') (r : Salt) : OC (QB L) Dig (List (Array Dig)) :=
  planeTreeOC C L h64 hrS v r

theorem pPlaneOC_eq {V' St' Salt : Type} (C : PlaneCommit V' St' Salt) (L : ℕ)
    (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L) (v : V') (r : Salt) :
    pPlaneOC C L h64 hrS v r = planeTreeOC C L h64 hrS v r := by
  unfold pPlaneOC
  rfl

theorem pPlaneOC_bounded_at {V' St' Salt : Type} (C : PlaneCommit V' St' Salt) (L : ℕ)
    (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L) (v : V') (r : Salt) (d : ℕ) (hd : C.depth = d) :
    (pPlaneOC C L h64 hrS v r).Bounded (2 ^ d + 2 ^ d) :=
  (pPlaneOC_eq C L h64 hrS v r).symm ▸ (hd ▸ planeTreeOC_bounded C L h64 hrS v r)

/-- Irreducible wrapper around `QLTrace.traceOC` (keeps `PreparedPairSource.filled` sealed from `whnf`). -/
@[irreducible] noncomputable def pTraceOC {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (lr' q elr eq lrO qO : ℕ)
    (s : NativeSample) (statementStart : Tr) :
    OC (QB L) Dig (Option (Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame)) :=
  traceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart

theorem pTraceOC_eq {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (lr' q elr eq lrO qO : ℕ)
    (s : NativeSample) (statementStart : Tr) :
    pTraceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart
      = traceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart := by
  unfold pTraceOC
  rfl

theorem pTraceOC_run {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lr' q elr eq lrO qO : ℕ)
    (hMb : ∀ k, (C.middle k).maskVerify = maskFieldR lr C.stageTag 23)
    (hMi : C.input.maskVerify = maskFieldR lr C.stageTag 4)
    (hPi : ∀ H cm root cl o t, C.input.pcsVerify H cm root cl o t = pcsAtR lr C.stageTag C.input.lay.logN lr' q H root
      (match cm with | .a => C.input.lay.aRows | _ => C.input.lay.hRows) cl o t)
    (hEi : ∀ H root cl o t, C.input.epVerify H root cl o t
      = pcsAtR lr C.stageTag C.input.pub.epLogN elr eq H root C.input.geo.epRows cl o t)
    (hMo : C.output.maskVerify = maskFieldR lr C.stageTag 8)
    (hPo : ∀ H cm root cl o t, C.output.pcsVerify H cm root cl o t = pcsAtR lr C.stageTag C.output.lay.logN lrO qO H
      root (match cm with | .a => C.output.lay.aRows | _ => C.output.lay.hRows) cl o t)
    {Θ : Type} (Lr : ∀ c, LocalReadyR lr Θ (planRC lr { C with H := liftH G } U hbij bad) c)
    (s : NativeSample) (lvTok : List (Array Dig))
    (hTok : lvTok = (tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G) (statementStart : Tr) :
    (pTraceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart).run G
      = traceRC lr { C with H := liftH G } U hbij bad Lr s statementStart :=
  (congrArg (OC.run G) (pTraceOC_eq lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart)).trans
    (traceOC_run lo U hbij G C bad lr' q elr eq lrO qO hMb hMi hPi hEi hMo hPo Lr s lvTok hTok statementStart)

theorem pTraceOC_bounded {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (lr' q elr eq lrO qO : ℕ)
    (s : NativeSample) (iA iH iT oA oH : ℕ)
    (hiA : s.input.a.rows.length ≤ iA) (hiH : ∀ ch, (s.input.h ch).rows.length ≤ iH)
    (hiT : s.token.rows.length ≤ iT) (hoA : s.output.a.rows.length ≤ oA) (hoH : ∀ ch, (s.output.h ch).rows.length ≤ oH)
    (statementStart : Tr) :
    (pTraceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart).Bounded
      (startB lo.bd C + (driveJB lo.bd C iA iH iT oA oH lr' q elr eq lrO qO + 0)) :=
  (pTraceOC_eq lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart).symm ▸
    traceOC_bounded lo U hbij C bad lvTok lr' q elr eq lrO qO s iA iH iT oA oH hiA hiH hiT hoA hoH statementStart

end Wrappers

/-! ## 3. Abstract bridges and opaque combinators -/

section Bridge

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The instance at statement `s`, with the configuration's own oracle field (never read by the computation). -/
abbrev instS (s : ClsStmt Hdr) : ShieldInstance := { cfg.P₀ with verdict := s.verdict, tokenRoot := s.inRoot }

theorem instAt_eq (h : HIn → Dig) (s : ClsStmt Hdr) : cfg.instAt h s = { instS cfg s with H := h } := rfl

theorem shieldConfigR_withH (lr : LeafRule) (P : ShieldInstance) (h : HIn → Dig) :
    shieldConfigR lr { P with H := h } = { shieldConfigR lr P with H := h } := by
  cases P
  rfl

/-- The block parameters of an instance (oracle-free). -/
noncomputable def pbOf (lr : LeafRule) (P : ShieldInstance) : ℕ → Block.BlockParams :=
  fun k => jPkR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k

theorem shieldPublicR_vInst (lr : LeafRule) {L : ℕ} (G : QB L → Dig) (P : ShieldInstance) (Rd : PublicRunData PB) :
    shieldPublicR lr { P with H := liftH G } Rd = vInst lr G (shieldPublicR lr P Rd) (pbOf lr P) := by
  cases P
  rfl

/-- The token table does not read the header type. -/
theorem topEpTable_hdr (tag : MTag) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    shdP_epTable (Hdr := Hdr) tag x r = shdP_epTable (Hdr := Unit) tag x r := rfl

/-- The token shape depth of a deployed configuration is `11` (abstract `P`). -/
theorem tokShape_shieldConfigR (lr : LeafRule) (P : ShieldInstance) :
    (tokShape (shieldConfigR lr P)).depth = 11 := rfl

/-- The stage tag of a deployed configuration is `P.stageTag` (abstract `P`). -/
theorem stageTag_shieldConfigR (lr : LeafRule) (P : ShieldInstance) :
    (shieldConfigR lr P).stageTag = P.stageTag := rfl

/-- The token table of an honest sample is `shdP_epTable` at `d.token` (abstract `P`). -/
theorem fromAdmissible_token (P : ShieldInstance)
    (hR : ShieldU1Run P.statement) (hW : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) :
    (fromAdmissible P hR hW hIn hOut tok hv d).token = shdP_epTable (Hdr := Unit) P.stageTag tok d.token := rfl

/-- The v2 coin installer installs `jTeCoinsToEpx cs.1.1.1.1` as the token salt. -/
theorem jInstallFullSaltedDrawsS_token (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jInstallFullSaltedDrawsS d cs).token = jTeCoinsToEpx cs.1.1.1.1 := rfl

end Bridge

/-- **The receipt verifier by queries at a deployed instance** (abstract `P`: the stage and block checks are the
rule's by `QLJInst`). -/
theorem verify_shield_run {PB : Type} {L : ℕ} (G : QB L → Dig) (P : ShieldInstance) (Rd : PublicRunData PB)
    (frames : List (List UInt8)) :
    (verifyOC (lrV2OC (L := L)) (shieldPublicR lrV2 P Rd) (pbOf lrV2 P) P.stageTag 2 256 3 256 P.stageTag 2 256
      P.stageTag frames).run G
      = verifyReceiptR lrV2 (liftH G) (vInst lrV2 G (shieldPublicR lrV2 P Rd) (pbOf lrV2 P)) frames := by
  have hMi : (shieldPublicR lrV2 P Rd).input.maskVerify = maskFieldR lrV2 P.stageTag 4 := jHMi lrV2 P
  have hPi := jHPi lrV2 P
  have hEi := jHEi lrV2 P
  have hMo : (shieldPublicR lrV2 P Rd).output.maskVerify = maskFieldR lrV2 P.stageTag 8 := jHMo lrV2 P
  have hPo := jHPo lrV2 P
  exact verifyOC_run (lrV2OC (L := L)) G (shieldPublicR lrV2 P Rd) (pbOf lrV2 P) P.stageTag 2 256 3 256 P.stageTag
    2 256 P.stageTag hMi hPi hEi hMo hPo
    (fun k => jPkR_maskVerify lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k) frames

/-- The release match on an optional trace: refuse on `none`, otherwise publish via `f`. -/
def topOptView {Owner : Type} (f : List (List UInt8) → Option Unit)
    (o : Option (Trace Owner JRunInterface.Frame)) : Except Unit JFrames :=
  match o with
  | none => .error ()
  | some tr => publish f tr

/-- The tail's release continuation after the trace: refuse on `none`, otherwise verify and publish. -/
def tailCont {L : ℕ} {Owner γ : Type} (chk : List (List UInt8) → OC (QB L) Dig (Option Unit)) (stOut : γ)
    (o : Option (Trace Owner JRunInterface.Frame)) : OC (QB L) Dig (γ × Except Unit JFrames) :=
  match o with
  | none => .ret (stOut, .error ())
  | some tr => (publishOC chk tr).bind fun r => .ret (stOut, r)

/-- **Opaque tail-step run combinator**: keeps the trace computation `T` abstract. -/
private theorem stepRun_aux {Owner γ : Type} {L : ℕ} (G : QB L → Dig)
    (T : OC (QB L) Dig (Option (Trace Owner JRunInterface.Frame)))
    (chk : List (List UInt8) → OC (QB L) Dig (Option Unit))
    (f : List (List UInt8) → Option Unit) (hf : ∀ fr, (chk fr).run G = f fr) (stOut : γ) :
    (T.bind (tailCont chk stOut)).run G = (stOut, topOptView f (T.run G)) := by
  rw [OC.run_bind]
  cases T.run G with
  | none => rfl
  | some tr =>
    dsimp only [tailCont, topOptView]
    rw [OC.run_bind, publishOC_run G chk f hf tr]
    rfl

theorem shieldTraceRC_withH {Θ : Type} (P : ShieldInstance) (h : HIn → Dig)
    (Lr : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 { P with H := h }) c) (smp : NativeSample) (t : Tr) :
    shieldTraceRC lrV2 { P with H := h } Lr smp t
      = traceRC lrV2 { shieldConfigR lrV2 P with H := h } shdP_U shdP_hbij (shieldBad P) Lr smp t := by
  cases P
  rfl

/-- **Abstract tail run**: keeps the `ShieldInstance`, `PublicRunData`, sample and transcript free. -/
private theorem tailAbs_run {PB Θ γ : Type} {L : ℕ} (G : QB L → Dig) (P : ShieldInstance) (Rd : PublicRunData PB)
    (Lr : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 { P with H := liftH G }) c)
    (smp : NativeSample) (lv : List (Array Dig))
    (hTok : lv = (tableTreeOC (lrV2OC (L := L)) (shieldConfigR lrV2 P).stageTag
      (tokShape (shieldConfigR lrV2 P)).depth smp.token).run G)
    (t : Tr) (stOut : γ) :
    ((pTraceOC (lrV2OC (L := L)) shdP_U shdP_hbij (shieldConfigR lrV2 P) (shieldBad P) lv
        2 256 3 256 2 256 smp t).bind
      (tailCont (verifyOC (lrV2OC (L := L)) (shieldPublicR lrV2 P Rd) (pbOf lrV2 P)
        P.stageTag 2 256 3 256 P.stageTag 2 256 P.stageTag) stOut)).run G
      = (stOut, topOptView (verifyReceiptR lrV2 (liftH G) (shieldPublicR lrV2 { P with H := liftH G } Rd))
          (shieldTraceRC lrV2 { P with H := liftH G } Lr smp t)) := by
  have hTr : (pTraceOC (lrV2OC (L := L)) shdP_U shdP_hbij (shieldConfigR lrV2 P) (shieldBad P) lv
        2 256 3 256 2 256 smp t).run G
      = shieldTraceRC lrV2 { P with H := liftH G } Lr smp t := by
    rw [shieldTraceRC_withH]
    exact pTraceOC_run (lrV2OC (L := L)) shdP_U shdP_hbij G (shieldConfigR lrV2 P) (shieldBad P)
      2 256 3 256 2 256 (shieldConfigR_hM lrV2 P) (jHMi lrV2 P) (jHPi lrV2 P) (jHEi lrV2 P)
      (jHMo lrV2 P) (jHPo lrV2 P) (by cases P; exact Lr) smp lv hTok t
  have hVer : ∀ fr, (verifyOC (lrV2OC (L := L)) (shieldPublicR lrV2 P Rd) (pbOf lrV2 P) P.stageTag 2 256 3 256
      P.stageTag 2 256 P.stageTag fr).run G
      = verifyReceiptR lrV2 (liftH G) (shieldPublicR lrV2 { P with H := liftH G } Rd) fr := fun fr => by
    rw [shieldPublicR_vInst]
    exact verify_shield_run G P Rd fr
  rw [stepRun_aux G _ _ _ hVer stOut, hTr]

/-- **Opaque tail-step budget combinator**: keeps `T` abstract. -/
private theorem stepBounded_aux {Owner γ : Type} {L : ℕ}
    (T : OC (QB L) Dig (Option (Trace Owner JRunInterface.Frame))) (bT : ℕ) (hT : T.Bounded bT)
    (chk : List (List UInt8) → OC (QB L) Dig (Option Unit)) (bC : ℕ) (hC : ∀ fr, (chk fr).Bounded bC)
    (stOut : γ) (b : ℕ) (hb : bT + (bC + 0 + 0) = b) :
    (T.bind (tailCont chk stOut)).Bounded b := by
  rw [← hb]
  refine OC.Bounded.bind hT fun o => ?_
  rcases o with _ | tr
  · exact ret_bounded (I := QB L) (O := Dig) _ _
  · exact OC.Bounded.bind (publishOC_bounded chk bC hC tr) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **Opaque match budget**. -/
private theorem matchOpt_bounded {L : ℕ} {α : Type} (o : Option ℕ) (f0 : OC (QB L) Dig α)
    (f1 : (v : ℕ) → o = some v → OC (QB L) Dig α) (n : ℕ) (h0 : f0.Bounded n) (h1 : ∀ v hv, (f1 v hv).Bounded n) :
    (match hv : o with | none => f0 | some v => f1 v hv).Bounded n := by
  cases o with
  | none => exact h0
  | some v => exact h1 v rfl

/-- **Opaque 3-stage bind budget**. -/
private theorem bind3_bounded {L : ℕ} {α β γ : Type} (P1 : OC (QB L) Dig α) (q1 : ℕ) (h1 : P1.Bounded q1)
    (P2 : α → OC (QB L) Dig β) (q2 : ℕ) (h2 : ∀ a, (P2 a).Bounded q2)
    (P3 : α → β → OC (QB L) Dig γ) (q3 : ℕ) (h3 : ∀ a b, (P3 a b).Bounded q3)
    (n : ℕ) (hn : q1 + (q2 + q3) ≤ n) :
    (P1.bind fun a => (P2 a).bind fun b => P3 a b).Bounded n :=
  (OC.Bounded.bind h1 fun a => OC.Bounded.bind (h2 a) fun b => h3 a b).mono hn

/-! ## 4. The prover by queries -/

section Prover

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The honest sample at statement `s` and abstract draws `d` (keeps `jInstallFullSaltedDrawsS` opaque). -/
noncomputable def sampleD (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr) (hv : classifySpecP R tok = some s.verdict)
    (d : ShieldSample.Draws) : NativeSample :=
  have hStmt : (instS cfg s).statement = R := cfg.hStmt₀
  fromAdmissible (instS cfg s) (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn)
    (hStmt.symm ▸ hOut) tok (by rw [hStmt]; exact hv) d

/-- The oracle-free public instance at statement `s` and start transcript `t`. -/
noncomputable def pubS (s : ClsStmt Hdr) (t : Tr) : PublicInstance PB :=
  shieldPublicR lrV2 (instS cfg s) { cfg.R₀ with entry := { cfg.baseEntry with transcript := some t } }

/-- **The prover's tail by queries** at statement `s`, draws `d`, stored token levels `lv` and start transcript `t`. -/
@[irreducible] noncomputable def tailDOC (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (d : ShieldSample.Draws) (lv : List (Array Dig)) (t : Tr) :
    OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  (pTraceOC (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg s)) (shieldBad (instS cfg s))
      lv 2 256 3 256 2 256 (sampleD R hR hWeights hIn hOut cfg tok s hv d) t).bind
    (tailCont (verifyOC (lrV2OC (L := Lq)) (pubS R cfg s t) (pbOf lrV2 (instS cfg s))
      (instS cfg s).stageTag 2 256 3 256 (instS cfg s).stageTag 2 256 (instS cfg s).stageTag) (some s))

/-- **The prover's tail by queries** at v2 coins `cs`. -/
@[irreducible] noncomputable def topTailOC (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (cs : JFullSaltedCoins rJ tJ rB tB) (lv : List (Array Dig)) (t : Tr) :
    OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  tailDOC Lq R hR hWeights hIn hOut cfg tok s hv (jInstallFullSaltedDrawsS dBase cs) lv t

/-- **The deployed v2 prover by queries** (`pOC`). -/
@[irreducible] noncomputable def pOC (_W : Unit) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  match hv : classifySpecP R tok with
  | none => .ret (none, .error ())
  | some v =>
    (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
        (jTeCoinsToEpx cs.1.1.1.1)).bind fun lv =>
      (clsStartOC cfg.domain cfg.key cfg.hw (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr)).bind fun t =>
        topTailOC Lq R hR hWeights hIn hOut cfg dBase tok ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ hv cs lv t

/-- The sample does not read the oracle field. -/
theorem fromAdm_withH (P : ShieldInstance) (h : HIn → Dig)
    (hR1 : ShieldU1Run P.statement) (hW1 : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn1 : P.statement.inp.Valid)
    (hOut1 : P.statement.out.Valid)
    (hR2 : ShieldU1Run P.statement) (hW2 : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn2 : P.statement.inp.Valid)
    (hOut2 : P.statement.out.Valid) (tok : shieldS0.Tok → ℕ)
    (hv1 : classifySpecP P.statement tok = some P.verdict) (hv2 : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) :
    fromAdmissible { P with H := h } hR1 hW1 hIn1 hOut1 tok hv1 d = fromAdmissible P hR2 hW2 hIn2 hOut2 tok hv2 d := by
  cases P
  rfl

theorem smpD_eq (h : HIn → Dig) (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (d : ShieldSample.Draws)
    (p1 : ShieldU1Run (cfg.instAt h s).statement) (p2 : ∀ b ∈ (cfg.instAt h s).statement.blks, b.pub.Valid)
    (p3 : (cfg.instAt h s).statement.inp.Valid) (p4 : (cfg.instAt h s).statement.out.Valid)
    (p5 : classifySpecP (cfg.instAt h s).statement tok = some (cfg.instAt h s).verdict) :
    fromAdmissible (cfg.instAt h s) p1 p2 p3 p4 tok p5 d
      = sampleD R hR hWeights hIn hOut cfg tok s hv d :=
  fromAdm_withH (instS cfg s) h p1 p2 p3 p4 (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) tok p5
    (by rw [show (instS cfg s).statement = R from cfg.hStmt₀]; exact hv) d

theorem shieldReceiptRC_some (P : ShieldInstance) (Rd : PublicRunData PB)
    (Lr : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 P) c) (smp : NativeSample) (t : Tr)
    (hT : Rd.entry.transcript = some t) :
    shieldReceiptRC lrV2 P Rd Lr smp
      = topOptView (verifyReceiptR lrV2 P.H (shieldPublicR lrV2 P Rd)) (shieldTraceRC lrV2 P Lr smp t) := by
  unfold shieldReceiptRC
  rw [hT]
  dsimp only
  cases shieldTraceRC lrV2 P Lr smp t <;> rfl

theorem rcptD_eq (h : HIn → Dig) (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (d : ShieldSample.Draws) :
    receiptFromAdmissibleRC lrV2 (cfg.instAt h s) (cfg.runDataAt h s)
          (cfg.localReadyAt h s) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn)
          (cfg.hStmt₀.symm ▸ hOut) tok (by rw [show (cfg.instAt h s).statement = R from cfg.hStmt₀]; exact hv) d
      = topOptView (verifyReceiptR lrV2 h (shieldPublicR lrV2 (cfg.instAt h s) (cfg.runDataAt h s)))
          (shieldTraceRC lrV2 (cfg.instAt h s) (cfg.localReadyAt h s)
            (sampleD R hR hWeights hIn hOut cfg tok s hv d) (clsStart cfg.domain cfg.key cfg.hw h s)) :=
  (congrArg (shieldReceiptRC lrV2 (cfg.instAt h s) (cfg.runDataAt h s) (cfg.localReadyAt h s))
    (smpD_eq R hR hWeights hIn hOut cfg h tok s hv d _ _ _ _ _)).trans
    (shieldReceiptRC_some (cfg.instAt h s) (cfg.runDataAt h s) (cfg.localReadyAt h s) _ _ rfl)

/-- **The tail runs as the deployed release** over abstract draws `d`. -/
theorem tailDOC_run (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (d : ShieldSample.Draws) (lv : List (Array Dig))
    (hlv : lv = (planeTreeOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
      d.token).run G) :
    (tailDOC Lq R hR hWeights hIn hOut cfg tok s hv d lv (clsStart cfg.domain cfg.key cfg.hw (liftH G) s)).run G
      = (some s, receiptFromAdmissibleRC lrV2 (cfg.instAt (liftH G) s) (cfg.runDataAt (liftH G) s)
          (cfg.localReadyAt (liftH G) s) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn)
          (cfg.hStmt₀.symm ▸ hOut) tok (by rw [show (cfg.instAt (liftH G) s).statement = R from cfg.hStmt₀]; exact hv) d) := by
  have hTok : lv = (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg s)).stageTag
      (tokShape (shieldConfigR lrV2 (instS cfg s))).depth
      (sampleD R hR hWeights hIn hOut cfg tok s hv d).token).run G := by
    rw [stageTag_shieldConfigR, tokShape_shieldConfigR, sampleD, fromAdmissible_token, hlv, planeTree_tokTable,
      topEpTable_hdr]
  rw [rcptD_eq]
  unfold tailDOC pubS
  exact tailAbs_run G (instS cfg s)
    { cfg.R₀ with entry := { cfg.baseEntry with transcript := some (clsStart cfg.domain cfg.key cfg.hw (liftH G) s) } }
    (cfg.localReadyAt (liftH G) s) (sampleD R hR hWeights hIn hOut cfg tok s hv d) lv hTok
    (clsStart cfg.domain cfg.key cfg.hw (liftH G) s) (some s)

/-- **The tail runs as the deployed release** at the statement `s` and v2 coins `cs`. -/
theorem topTailOC_run (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (cs : JFullSaltedCoins rJ tJ rB tB) (lv : List (Array Dig))
    (hlv : lv = (planeTreeOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
      (jTeCoinsToEpx cs.1.1.1.1)).run G) :
    (topTailOC Lq R hR hWeights hIn hOut cfg dBase tok s hv cs lv (clsStart cfg.domain cfg.key cfg.hw (liftH G) s)).run G
      = (some s, receiptFromAdmissibleRC lrV2 (cfg.instAt (liftH G) s) (cfg.runDataAt (liftH G) s)
          (cfg.localReadyAt (liftH G) s) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn)
          (cfg.hStmt₀.symm ▸ hOut) tok (by rw [show (cfg.instAt (liftH G) s).statement = R from cfg.hStmt₀]; exact hv)
          (jInstallFullSaltedDrawsS dBase cs)) := by
  unfold topTailOC
  exact tailDOC_run Lq hL20 R hR hWeights hIn hOut cfg G tok s hv (jInstallFullSaltedDrawsS dBase cs) lv
    (by rw [jInstallFullSaltedDrawsS_token]; exact hlv)

private theorem proveSome_congr (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (cs : JFullSaltedCoins rJ tJ rB tB) (r1 r2 : Dig) (hr : r1 = r2) :
    let s1 : ClsStmt Hdr := ⟨cfg.hdr, r1, v⟩
    let s2 : ClsStmt Hdr := ⟨cfg.hdr, r2, v⟩
    (some s1, receiptFromAdmissibleRC lrV2 (cfg.instAt (liftH G) s1) (cfg.runDataAt (liftH G) s1)
        (cfg.localReadyAt (liftH G) s1) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn)
        (cfg.hStmt₀.symm ▸ hOut) tok (by rw [show (cfg.instAt (liftH G) s1).statement = R from cfg.hStmt₀]; exact hv)
        (jInstallFullSaltedDrawsS dBase cs))
      = (some s2, receiptFromAdmissibleRC lrV2 (cfg.instAt (liftH G) s2) (cfg.runDataAt (liftH G) s2)
        (cfg.localReadyAt (liftH G) s2) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn)
        (cfg.hStmt₀.symm ▸ hOut) tok (by rw [show (cfg.instAt (liftH G) s2).statement = R from cfg.hStmt₀]; exact hv)
        (jInstallFullSaltedDrawsS dBase cs)) := by
  subst hr
  rfl

/-- **`hrun`: the prover by queries runs as the deployed v2 prover.** -/
theorem pOC_run (W : Unit) (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (pOC Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs).run G
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G W tok cs := by
  unfold pOC jDeployedShieldProtocolS
  dsimp only
  split <;> split
  · rfl
  · rename_i h1 _ h2
    rw [h1] at h2
    cases h2
  · rename_i _ h1 h2
    rw [h1] at h2
    cases h2
  · rename_i v1 h1 v2 h2
    have hv : v1 = v2 := Option.some.inj (h1.symm.trans h2)
    subst hv
    rw [OC.run_bind, OC.run_bind, clsStartOC_run, pPlaneOC_eq]
    set lv := (planeTreeOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
      tok (jTeCoinsToEpx cs.1.1.1.1)).run G with hlv
    have hrt : (readRoot lv).getD zeroDig
        = honestRootS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
            (shdP_hr cfg.P₀.stageTag hL20) (shdP_hrS cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1) :=
      planeTreeOC_root (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
        (shdP_hr cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1)
    have htail := topTailOC_run Lq hL20 R hR hWeights hIn hOut cfg dBase G tok
      ⟨cfg.hdr, (readRoot lv).getD zeroDig, v1⟩ h1 cs lv hlv
    exact htail.trans (proveSome_congr Lq R hR hWeights hIn hOut cfg dBase G tok v1 h1 cs _ _ hrt)

/-- **The tail's budget** at statement `s` and start transcript `t`: the trace (start and driver at J's exported row
counts) and the receipt verifier. -/
noncomputable def tailB (s : ClsStmt Hdr) (t : Tr) : ℕ :=
  (startB 1 (shieldConfigR lrV2 (instS cfg s)) + (driveJB 1 (shieldConfigR lrV2 (instS cfg s)) 41 76 6 76 38 2 256 3 256 2 256
    + 0)) + (acceptB (vCosts 1 (pubS R cfg s t) (pbOf lrV2 (instS cfg s)) 2 256 3 256 2 256) + 0 + 0)

theorem tailDOC_bounded (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr) (hv : classifySpecP R tok = some s.verdict)
    (d : ShieldSample.Draws) (lv : List (Array Dig)) (t : Tr) :
    (tailDOC Lq R hR hWeights hIn hOut cfg tok s hv d lv t).Bounded (tailB R cfg s t) := by
  have hr :
      (sampleD R hR hWeights hIn hOut cfg tok s hv d).input.a.rows.length ≤ jP0CheckOpenInCARows
        ∧ (∀ ch, ((sampleD R hR hWeights hIn hOut cfg tok s hv d).input.h ch).rows.length ≤ jP0CheckOpenInCHRows)
        ∧ (sampleD R hR hWeights hIn hOut cfg tok s hv d).token.rows.length ≤ jInputEpCommitmentRows
        ∧ (sampleD R hR hWeights hIn hOut cfg tok s hv d).output.a.rows.length ≤ jP0CheckOpenOutCARows
        ∧ ∀ ch, ((sampleD R hR hWeights hIn hOut cfg tok s hv d).output.h ch).rows.length ≤ jP0CheckOpenOutCHRows := by
    unfold sampleD
    exact jRows (instS cfg s) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights)
      (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) tok
      (by rw [show (instS cfg s).statement = R from cfg.hStmt₀]; exact hv) d
  have hT := pTraceOC_bounded (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg s))
    (shieldBad (instS cfg s)) lv 2 256 3 256 2 256 (sampleD R hR hWeights hIn hOut cfg tok s hv d)
    jP0CheckOpenInCARows jP0CheckOpenInCHRows jInputEpCommitmentRows jP0CheckOpenOutCARows jP0CheckOpenOutCHRows
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2 t
  have hC : ∀ fr, (verifyOC (lrV2OC (L := Lq)) (pubS R cfg s t) (pbOf lrV2 (instS cfg s)) (instS cfg s).stageTag
      2 256 3 256 (instS cfg s).stageTag 2 256 (instS cfg s).stageTag fr).Bounded
      (acceptB (vCosts (lrV2OC (L := Lq)).bd (pubS R cfg s t) (pbOf lrV2 (instS cfg s)) 2 256 3 256 2 256)) :=
    fun fr => verifyOC_bounded (lrV2OC (L := Lq)) _ _ _ 2 256 3 256 _ 2 256 _ fr
  have hbd : (lrV2OC (L := Lq)).bd = 1 := rfl
  obtain ⟨_, _, htr, hia, hih, hoa, hoh⟩ := jPinned
  have hEq : (startB (lrV2OC (L := Lq)).bd (shieldConfigR lrV2 (instS cfg s))
      + (driveJB (lrV2OC (L := Lq)).bd (shieldConfigR lrV2 (instS cfg s)) jP0CheckOpenInCARows jP0CheckOpenInCHRows
        jInputEpCommitmentRows jP0CheckOpenOutCARows jP0CheckOpenOutCHRows 2 256 3 256 2 256 + 0))
      + (acceptB (vCosts (lrV2OC (L := Lq)).bd (pubS R cfg s t) (pbOf lrV2 (instS cfg s)) 2 256 3 256 2 256) + 0 + 0)
      = tailB R cfg s t := by
    rw [hbd, htr, hia, hih, hoa, hoh]
    rfl
  unfold tailDOC
  exact stepBounded_aux _ _ hT _ _ hC (some s) (tailB R cfg s t) hEq

theorem topTailOC_bounded (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr) (hv : classifySpecP R tok = some s.verdict)
    (cs : JFullSaltedCoins rJ tJ rB tB) (lv : List (Array Dig)) (t : Tr) :
    (topTailOC Lq R hR hWeights hIn hOut cfg dBase tok s hv cs lv t).Bounded (tailB R cfg s t) := by
  unfold topTailOC
  exact tailDOC_bounded Lq R hR hWeights hIn hOut cfg tok s hv (jInstallFullSaltedDrawsS dBase cs) lv t

/-- **`hbd` from a closed bound on the tail**: the prover by queries asks at most `n` queries when every statement and
start transcript's tail budget fits `n` after the plane (`2^11 + 2^11`) and the start (`1 + 8`). -/
theorem pOC_bounded_of (n : ℕ) (hn : ∀ (s : ClsStmt Hdr) (t : Tr), (2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailB R cfg s t) ≤ n)
    (W : Unit) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (pOC Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs).Bounded n := by
  unfold pOC
  exact matchOpt_bounded (classifySpecP R tok) (.ret (none, .error ()))
    (fun v hv =>
      (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
          (jTeCoinsToEpx cs.1.1.1.1)).bind fun lv =>
        (clsStartOC cfg.domain cfg.key cfg.hw (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr)).bind fun t =>
          topTailOC Lq R hR hWeights hIn hOut cfg dBase tok ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ hv cs lv t)
    n trivial fun v hv =>
    bind3_bounded
      (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
        tok (jTeCoinsToEpx cs.1.1.1.1)) (2 ^ 11 + 2 ^ 11)
      (pPlaneOC_bounded_at (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
        (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1) 11 (QLStart.shdP_cin_depth cfg.P₀.stageTag))
      (fun lv => clsStartOC cfg.domain cfg.key cfg.hw ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩) (1 + 8)
      (fun lv => clsStartOC_bounded cfg.domain cfg.key cfg.hw ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩)
      (fun lv t => topTailOC Lq R hR hWeights hIn hOut cfg dBase tok ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ hv cs lv t)
      (n - (2 ^ 11 + 2 ^ 11) - (1 + 8))
      (fun lv t => (topTailOC_bounded Lq R hR hWeights hIn hOut cfg dBase tok
        ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ hv cs lv t).mono
        (by have := hn ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ t; omega))
      n (by have := hn ⟨cfg.hdr, zeroDig, v⟩ (clsStart cfg.domain cfg.key cfg.hw (fun _ => zeroDig) ⟨cfg.hdr, zeroDig, v⟩); omega)

end Prover

/-! ## 5. Non-vacuity -/

section NonVac

/-- **Failure control**: releasing a refused trace asks no query and returns `.error ()`. -/
theorem ncPublish_refused (G : QB 64 → Dig) :
    (publishOC (L := 64) (fun _ => .ret (some ())) (Trace.refused () : Trace Unit (List UInt8))).Bounded 0
      ∧ (publishOC (L := 64) (fun _ => .ret (some ())) (Trace.refused () : Trace Unit (List UInt8))).run G
          = .error () :=
  ⟨trivial, rfl⟩

/-- **Fixture**: releasing a completed trace under an accepting check returns `.ok []`. -/
theorem ncPublish_done (G : QB 64 → Dig) :
    (publishOC (L := 64) (fun _ => .ret (some ())) (Trace.done () : Trace Unit (List UInt8))).run G = .ok [] := rfl

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Trace Unit (List UInt8)
  premises tr := tr = Trace.done ()
  honestAccepts tr := ∀ (G : QB 64 → Dig),
    (publishOC (L := 64) (fun _ => .ret (some ())) tr).run G = .ok []
      ∧ (publishOC (L := 64) (fun _ => .ret (some ())) (Trace.refused () : Trace Unit (List UInt8))).Bounded 0
      ∧ (publishOC (L := 64) (fun _ => .ret (some ())) (Trace.refused () : Trace Unit (List UInt8))).run G = .error ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨Trace.done (), rfl, fun G => ⟨ncPublish_done G, ncPublish_refused G⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLTop
