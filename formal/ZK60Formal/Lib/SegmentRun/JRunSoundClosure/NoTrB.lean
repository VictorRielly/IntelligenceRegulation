/-
Profile J v2 (D109), the reduction lane, NoTraceC part 9: **the components' triples with the tower restricted to the
source claims the block step actually passes**, and NoTraceC's assembly over them.

`NoTrW.NTXG`'s (and `NoTrK.NTX`'s) `tower` field quantifies over EVERY source-claim triple `sc`. That is unsatisfiable
at S: with `va` and `vh` both too long for `L`, the bind's two value absorbs ask nothing and leave the run transcript at
`zeroDig`, and its draws then squeeze from a state that, at an oracle never answering `zeroDig`, is the answer of no
logged query (`NTq` fails). The block step (`QLVAcc.blockStepOC`) only passes `sc` with
`B.sourceClaims k ac hc = some sc`, and at S that pins the value counts (`siteClaims` checks each claim list's count;
`QLVerifyC.vSourceClaims_len`). So the tower field is restricted to those `sc`:

* **`NTXB N Iv X B`** (`NTXG` with `tower` over `B.sourceClaims k ac hc = some sc` only), `ntxB_of_ntxG`;
* **`blockStepOC_trpB`**, **`kcTailOC_trpB`** (the proofs of `NoTrW.blockStepOC_trpG` / `kcTailOC_trpG`, the tower
  step reading the source-claims equation);
* **`inPreD_trpND`**: `NoTrK.inPreD_trpN` with `hin` read off the DECODER. `NoTrS`'s `hin` quantifies over every
  `JInSeg`, and `JIncShaped` pins the core's shape and the closing opening's group count but not its vectors' lengths,
  which IN-C's operations absorb: so that `hin` is unsatisfiable at S too. Here the decoder's triple carries the fact on
  the segment it returns (at S, `RDPb.inS_fit`'s decoded-segment fit);
* at S: `kcS_trpB`, **`PreOCS_trpB`**, **`noTrace_PreOCS_B`** (`NoTrS.noTrace_PreOCS` with `hX : ∀ s, NTXB (NTq kJ)
  (TrOK kJ) (Xs s) (Bp s)` and `hdecI` in place of `hin`, `hdec`).

No premise carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `NoTrW`'s fixture (a fresh transcript meets the triple at the
logged-query predicate from a log holding its start query) and its failure control (not from the empty log).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC PureR PureB ofoldM blockStepOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcS kcTailOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 noCollB traceBindAbs traceFirstFromSq)

/-! ## 1. The restricted components' triples -/

section Comp

variable {L : ℕ} {S : Sig}

/-- **`NoTrW.NTXG` with the tower restricted to the source claims `B.sourceClaims` returns.** -/
structure NTXB (N : Lg L → QB L → Prop) (Iv : Lg L → S.TS → Prop) (X : StepsOC S (QB L) Dig) (B : PureB S) :
    Prop where
  pos : ∀ F, AppM F → ∀ t, (∀ lg, F lg → Iv lg t) → TrpG N F (X.pos t) (fun lg _ => F lg)
  bindRoot : ∀ F, AppM F → ∀ b r t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.bindRoot b r t) (fun lg t' => F lg ∧ Iv lg t')
  decodeFrame : ∀ F, AppM F → ∀ k b d s, TrpG N F (X.decodeFrame k b d s) (fun lg _ => F lg)
  absorbStage : ∀ F, AppM F → ∀ k t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbStage k t) (fun lg t' => F lg ∧ Iv lg t')
  decodeOut : ∀ F, AppM F → ∀ b d s, TrpG N F (X.decodeOut b d s) (fun lg _ => F lg)
  absorbA : ∀ F, AppM F → ∀ k fr t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbA k fr t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  absorbM : ∀ F, AppM F → ∀ fr t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbM fr t) (fun lg t' => F lg ∧ Iv lg t')
  challenges : ∀ F, AppM F → ∀ t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.challenges t) (fun lg y => F lg ∧ Iv lg y.1)
  absorbH : ∀ F, AppM F → ∀ k fr t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbH k fr t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  slots : ∀ F, AppM F → ∀ k blk fr ch t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.slots k blk fr ch t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)
  maskVerify : ∀ F, AppM F → ∀ k fr acc t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.maskVerify k fr acc t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  tower : ∀ F, AppM F → ∀ k ac hc sc, B.sourceClaims k ac hc = some sc → ∀ a h pf t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.tower a h sc pf t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  inC : ∀ F, AppM F → ∀ s t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.inC s t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)
  outC : ∀ F, AppM F → ∀ s t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.outC s t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)

variable {N : Lg L → QB L → Prop} {Iv : Lg L → S.TS → Prop} {X : StepsOC S (QB L) Dig}

/-- The unrestricted triples give the restricted ones. -/
theorem ntxB_of_ntxG (B : PureB S) (h : NTXG N Iv X) : NTXB N Iv X B :=
  ⟨h.pos, h.bindRoot, h.decodeFrame, h.absorbStage, h.decodeOut, h.absorbA, h.absorbM, h.challenges, h.absorbH,
    h.slots, h.maskVerify, fun F hF _ _ _ sc _ a h' pf t => h.tower F hF a h' sc pf t, h.inC, h.outC⟩

variable (R : PureR S) (B : PureB S)

/-- **A block of the loop by queries keeps the frame and `Iv` on the loop's transcript** (at `N`, restricted
tower). -/
theorem blockStepOC_trpB (hX : NTXB N Iv X B) (hIv : ∀ lg l' t, Iv lg t → Iv (lg ++ l') t) (F : Lg L → Prop)
    (hF : AppM F) (segs : List S.Bytes) (binding : S.Dig) (st : S.TS × Census) (k : ℕ) :
    TrpG N (fun lg => F lg ∧ Iv lg st.1) (blockStepOC R B X segs binding st k)
      (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1) := by
  obtain ⟨tr, c⟩ := st
  have hFI : AppM (fun lg => F lg ∧ Iv lg tr) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' tr h.2⟩
  unfold blockStepOC
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun blk _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun raw _ => ?_
  refine trpG_bind (hX.pos _ hFI tr (fun lg h => h.2)) fun p => ?_
  refine trpG_obind (hX.decodeFrame _ hFI k raw binding p) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩)
    fun x => ?_
  obtain ⟨fr, fin⟩ := x
  dsimp only
  refine trpG_bind (hX.absorbStage F hF k tr) fun tr1 => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind (hX.absorbA F hF k fr tr1) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr2 => ?_
  refine trpG_bind (trpG_mono (hX.absorbM F hF fr tr2) (fun lg h => ⟨h.1, h.2 tr2 rfl⟩) (fun _ _ h => h))
    fun tr3 => ?_
  refine trpG_bind (hX.challenges F hF tr3) fun y => ?_
  obtain ⟨tr4, ch⟩ := y
  dsimp only
  refine trpG_obind (hX.absorbH F hF k fr tr4) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr5 => ?_
  refine trpG_obind (trpG_mono (hX.slots F hF k blk fr ch tr5) (fun lg h => ⟨h.1, h.2 tr5 rfl⟩)
    (fun _ _ h => h)) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun z => ?_
  obtain ⟨tr6, recs, acc⟩ := z
  dsimp only
  have hz : ∀ lg, (F lg ∧ ∀ v, some (tr6, recs, acc) = some v → Iv lg v.1) → F lg ∧ Iv lg tr6 :=
    fun lg h => ⟨h.1, h.2 _ rfl⟩
  refine trpG_mono ?_ hz (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun c1 _ => ?_
  refine trpG_obind (hX.maskVerify F hF k fr acc tr6) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr7 => ?_
  have hm : ∀ lg, (F lg ∧ ∀ t', some tr7 = some t' → Iv lg t') → F lg ∧ Iv lg tr7 := fun lg h => ⟨h.1, h.2 _ rfl⟩
  refine trpG_mono ?_ hm (fun _ _ h => h)
  generalize B.finishClaims k acc = fcl
  obtain ⟨ac, hc, ic, oc⟩ := fcl
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun proof _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun sc hsc => ?_
  refine trpG_obind (hX.tower F hF k _ _ sc hsc _ _ proof tr7) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩)
    fun tr8 => ?_
  have hFI8 : AppM (fun lg => F lg ∧ Iv lg tr8) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' tr8 h.2⟩
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg tr8) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_bind (hX.pos _ hFI8 tr8 (fun lg h => h.2)) fun p' => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2⟩)

/-- **THE VERIFIER'S TAIL BY QUERIES** keeps every frame from a transcript meeting `Iv` (at `N`, restricted tower). -/
theorem kcTailOC_trpB (hX : NTXB N Iv X B) (hIv : ∀ lg l' t, Iv lg t → Iv (lg ++ l') t) (F : Lg L → Prop)
    (hF : AppM F) (segs : List S.Bytes) (tr0 : S.TS) (d : S.InSeg × S.Dig × S.Dig) :
    TrpG N (fun lg => F lg ∧ Iv lg tr0) (kcTailOC R B X segs tr0 d) (fun lg _ => F lg) := by
  unfold kcTailOC
  refine trpG_bind (hX.bindRoot F hF _ _ tr0) fun tb => ?_
  refine trpG_obind (hX.inC F hF d.1 tb) (fun lg h => h.1) fun y => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg y.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun c _ => ?_
  refine trpG_obind (ofoldM_trpG (blockStepOC R B X segs (R.state tr0)) F (fun lg st => F lg ∧ Iv lg st.1)
    (fun _ _ h => h.1) (fun st k => trpG_mono (blockStepOC_trpB R B hX hIv F hF segs (R.state tr0) st k)
      (fun _ h => h) (fun lg o h => ⟨h.1, fun v hv => ⟨h.1, h.2 v hv⟩⟩)) (y.1, c) (List.range blocks))
    (fun lg h => h.1) fun z => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg z.1) ?_ (fun lg h => h.2 _ rfl) (fun _ _ h => h)
  have hFI : AppM (fun lg => F lg ∧ Iv lg z.1) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' z.1 h.2⟩
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun rawO _ => ?_
  refine trpG_bind (hX.pos _ hFI z.1 (fun lg h => h.2)) fun p => ?_
  refine trpG_obind (hX.decodeOut _ hFI rawO _ p) (fun lg h => h.1) fun w => ?_
  refine trpG_obind (hX.outC F hF w.1 z.1) (fun lg h => h.1) fun u => ?_
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun c' _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun cf _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun wc _ => ?_
  exact trpG_ret _ (fun lg h => h.1)

end Comp

/-! ## 2. The replay's prefix with the IN-C operations' fit read off the decoder -/

section Pre

variable {L : ℕ} {kJ : Dig} {Bytes InSeg : Type}

/-- **THE PREFIX `SBX.inPreD`, IN-C's operations fitting only on DECODED segments**: `NoTrK.inPreD_trpN` with `hin`
and `hdec` replaced by one decoder triple whose post-condition gives the bind and IN-C operations `OpOK` on the
segment it returns. -/
theorem inPreD_trpND {β : Type} (hL64 : L < 2 ^ 64) (h47 : 47 ≤ L) (F : Lg L → Prop) (hF : AppM F)
    (domain : List UInt8) (key : Option Dig) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hkey : ∀ k, key = some k → k ≠ kJ)
    (hdr : List Op) (hhdr : ∀ op ∈ hdr, OpOK L op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig)
    (hpos : ∀ F', AppM F' → ∀ t, (∀ lg, F' lg → TrOK kJ lg t) → TrpN kJ F' (posC t) (fun lg _ => F' lg))
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdecI : ∀ F', AppM F' → ∀ raw s p, TrpN kJ F' (decInC raw s p)
      (fun lg od => F' lg ∧ ∀ d, od = some d → ∀ s' r, ∀ op ∈ jBindOps (stmtD0 s') r ++ inOps d.1, OpOK L op))
    (segs : List Bytes) (dflt : β) (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β)
    (hcont : ∀ t0 d x, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t0 ∧ TrOK kJ lg x.1) (cont t0 d x)
      (fun lg _ => F lg)) :
    TrpN kJ F (inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont) (fun lg _ => F lg) := by
  unfold inPreD
  refine trpN_bind (jcNewOC_trp hF domain key hs hL hkey) fun tn => ?_
  refine trpN_bind (trpN_mono (jOpsOC_trp hL64 h47 hF hdr tn hhdr) (fun lg h => ⟨h.1, h.2.1⟩)
    (fun _ _ h => h)) fun t0 => ?_
  have hF0 : AppM (fun lg => F lg ∧ TrOK kJ lg t0) := fun lg l' h => ⟨hF lg l' h.1, trOK_mono h.2 l'⟩
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg t0) ?_ (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  split
  · exact trpN_ret _ (fun lg h => h.1)
  · rename_i raw0 _
    refine trpN_bind (hpos _ hF0 t0 (fun lg h => h.2)) fun p0 => ?_
    refine trpN_bind (hdecI _ hF0 raw0 (st0 t0) p0) fun od => ?_
    cases od with
    | none => exact trpN_ret _ (fun lg h => h.1.1)
    | some d =>
      by_cases hin : ∀ op ∈ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1, OpOK L op
      · refine trpN_bind (trpN_mono (jcOpsN_trp (kJ := kJ) hL64 h47 hF0 (2 + inLen) _ t0 hin)
          (fun lg h => ⟨h.1, h.1.2⟩) (fun _ _ h => h)) fun t1 => ?_
        exact trpN_mono (hcont t0 d (t1, _)) (fun lg h => ⟨h.1.1, h.1.2, h.2.1⟩) (fun _ _ h => h)
      · exact fun _ pre hp => absurd (hp.2 d rfl _ _) hin

end Pre

/-! ## 3. NoTraceC's assembly at S over the restricted triples -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  (kJ : Dig)

/-- **The continuation `kcS` keeps every frame** from a header transcript meeting `TrOK` (restricted tower). -/
theorem kcS_trpB (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))
    (hX : ∀ s, NTXB (NTq kJ) (TrOK kJ) (Xs s) (Bp s)) (F : Lg Lq → Prop) (hF : AppM F) (b : ClsStmt Hdr × JFrames)
    (t0 : Tr) (d : JInSeg (viDS cfg) (pDS cfg) × Dig × Dig) (x : Tr × List Op) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t0) (kcS Lq cfg Xs Rp Bp b t0 d x) (fun lg _ => F lg) := by
  unfold kcS
  exact trpN_bind ((trpN_iff kJ _ _ _).mpr
    (kcTailOC_trpB (Rp b.1) (Bp b.1) (hX b.1) (fun lg l' t h => trOK_mono h l') F hF b.2 t0 d))
    fun o => trpN_ret _ (fun _ h => h)

/-- **THE WHOLE REPLAY `PreOCS (kcS ..)` KEEPS EVERY FRAME** (restricted tower), its queries meeting `NTq`. -/
theorem PreOCS_trpB (hL64 : Lq < 2 ^ 64) (h47 : 47 ≤ Lq)
    (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hkey : ∀ k, cfg.key = some k → k ≠ kJ)
    (hhdr : ∀ s : ClsStmt Hdr, ∀ op ∈ clsHdrOf cfg.hw s, OpOK Lq op)
    (hdecI : ∀ s F, AppM F → ∀ raw st p, TrpN kJ F (decOS Lq cfg s raw st p) (fun lg od => F lg ∧ ∀ d, od = some d →
      ∀ sd r, ∀ op ∈ jBindOps sd r ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 d.1, OpOK Lq op))
    (hX : ∀ s, NTXB (NTq kJ) (TrOK kJ) (Xs s) (Bp s)) (b : ClsStmt Hdr × JFrames) :
    TrpN kJ (fun _ => True) (PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) b) (fun _ _ => True) := by
  unfold PreOCS
  refine inPreD_trpND hL64 h47 (fun _ => True) (fun _ _ h => h) cfg.domain cfg.key hs hL hkey _ (hhdr b.1) _ _
    _ _ posOC (fun F' hF' t ht => posOC_trp h47 hF' t ht) (decOS Lq cfg b.1)
    (fun F' hF' raw st p => trpN_mono (hdecI b.1 F' hF' raw st p) (fun _ h => h)
      (fun lg od h => ⟨h.1, fun d hd s' r => h.2 d hd _ r⟩)) b.2 none _ ?_
  intro t0 d x
  refine trpN_bind (trpN_mono (kcS_trpB Lq cfg kJ Xs Rp Bp hX (fun _ => True) (fun _ _ h => h) b t0 d x)
    (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)) fun z => trpN_ret _ (fun _ h => h)

/-- **`hPre_no_trace` AT THE FINAL INSTANCE'S REPLAY** over the restricted triples (`NoTrS.noTrace_PreOCS` with
`hX` at `NTXB`). -/
theorem noTrace_PreOCS_B (hL64 : Lq < 2 ^ 64) (h47 : 47 ≤ Lq) (hLJ : (startMsg (ascii jointOpening)).length ≤ Lq)
    (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hkey : ∀ k, cfg.key = some k → k ≠ kJ)
    (hhdr : ∀ s : ClsStmt Hdr, ∀ op ∈ clsHdrOf cfg.hw s, OpOK Lq op)
    (hdecI : ∀ s F, AppM F → ∀ raw st p, TrpN kJ F (decOS Lq cfg s raw st p) (fun lg od => F lg ∧ ∀ d, od = some d →
      ∀ sd r, ∀ op ∈ jBindOps sd r ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 d.1, OpOK Lq op))
    (hX : ∀ s, NTXB (NTq kJ) (TrOK kJ) (Xs s) (Bp s)) :
    ∀ o G t (ht : t < ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.length) (P : List (QB Lq × Dig)),
      noCollB (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t) = true →
      ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2[t].1 ∉
        (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := Lq) kJ hLJ) (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t)
        ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2[t].1 = none ∧
      traceFirstFromSq kJ (forestJ1 (L := Lq) kJ hLJ)
        (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t)
        ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2[t].1 = none :=
  NoTrK.noTrace_inPreD hLJ (PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp))
    (fun o => PreOCS_trpB Lq cfg kJ hL64 h47 Xs Rp Bp hs hL hkey hhdr hdecI hX o)

end AtS

/-! ## 4. Non-vacuity -/

section NonVac

/-- Honest: a fresh transcript meets the triple at the logged-query predicate from a log holding its start query;
control: not from the empty log (`NoTrW`'s fixture, restated for this module). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := TrpG NLog (fun lg => fxStN ∈ lg.map Prod.fst) fxWS (fun _ _ => True) ∧
    ¬ TrpG NLog (fun lg => lg = []) fxWS (fun _ _ => True)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_trpG, fx_trpG_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrB
