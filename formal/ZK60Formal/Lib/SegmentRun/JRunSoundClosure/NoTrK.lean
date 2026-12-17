/-
Profile J v2 (D109), the reduction lane, NoTraceC part 2 (generic composition): **the census replay's no-trace
condition from its components' triples**.

* `trpN_obind`, `trpN_obind_ret`, `trpN_bind_ret` (the optional binds and the query-free steps);
* **`NTX kJ Iv X`**: the components `X : QLVAcc.StepsOC` keep a transcript invariant `Iv` (append-monotone in the
  log) and every append-monotone frame, their queries meeting `NoTrG.NTq`; the decoders keep every frame;
* `ofoldM_trpN`, **`blockStepOC_trpN`** (a block of the loop), **`kcTailOC_trpN`** (the verifier's tail by queries
  from the decoded IN-C segment, `KcS.kcTailOC`, from a transcript meeting `Iv`);
* **`inPreD_trpN`** (`SBX.inPreD`: the fresh transcript, the header, the position tag, the IN-C decoder, the bind
  and IN-C operations, then any continuation whose triple holds from transcripts meeting `NoTrG.TrOK`);
* **`noTrace_inPreD`**: a replay `inPreD …` (every segment list) meets `CenFirstASG.hFirstJ_ASG`'s `hPre_no_trace`.

No premise carries a conclusion: every hypothesis is a component's triple (a fact of its queries and its output
transcript) or an operation fact (`NoTrG.OpOK`). No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the fresh transcript of a non-linking domain followed by one squeeze
meets the triple from the empty log (`fx_trp`, through `NoTrG.jcNewOC_trp` and `NoTrG.jOpsOC_trp`); failure control:
the same squeeze from a transcript whose state is the answer of no logged query does not meet `NTq` (`fx_trp_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KcS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrK

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcTailOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC PureR PureB ofoldM blockStepOC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 noCollB traceBindAbs traceFirstFromSq)

/-! ## 1. Optional binds -/

section Bind

variable {L : ℕ} {kJ : Dig}

theorem trpN_obind {α β : Type} {Pre : Lg L → Prop} {Mid : Lg L → Option α → Prop} {Post : Lg L → Option β → Prop}
    {A : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)} (hA : TrpN kJ Pre A Mid)
    (hn : ∀ lg, Mid lg none → Post lg none) (hk : ∀ a, TrpN kJ (fun lg => Mid lg (some a)) (k a) Post) :
    TrpN kJ Pre (obind A k) Post := by
  unfold obind
  refine trpN_bind hA fun o => ?_
  cases o with
  | none => exact trpN_ret none hn
  | some a => exact hk a

theorem trpN_obind_ret {α β : Type} {Pre : Lg L → Prop} {Post : Lg L → Option β → Prop} (x : Option α)
    (k : α → OC (QB L) Dig (Option β)) (hn : ∀ lg, Pre lg → Post lg none)
    (hk : ∀ a, x = some a → TrpN kJ Pre (k a) Post) : TrpN kJ Pre (obind (.ret x) k) Post := by
  cases x with
  | none => exact trpN_ret none hn
  | some a => exact hk a rfl

theorem trpN_bind_ret {α β : Type} {Pre : Lg L → Prop} {Post : Lg L → β → Prop} (a : α)
    (f : α → OC (QB L) Dig β) (h : TrpN kJ Pre (f a) Post) : TrpN kJ Pre ((OC.ret a).bind f) Post := h

end Bind

/-! ## 2. The components' triples -/

section Comp

variable {L : ℕ} {S : Sig}

/-- **THE COMPONENTS' TRIPLES**: at every append-monotone frame `F`, each transcript component keeps `Iv` on its
output transcript, the decoders and the position tag keep the frame, and every query meets `NTq`. -/
structure NTX (kJ : Dig) (Iv : Lg L → S.TS → Prop) (X : StepsOC S (QB L) Dig) : Prop where
  pos : ∀ F, AppM F → ∀ t, (∀ lg, F lg → Iv lg t) → TrpN kJ F (X.pos t) (fun lg _ => F lg)
  bindRoot : ∀ F, AppM F → ∀ b r t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.bindRoot b r t) (fun lg t' => F lg ∧ Iv lg t')
  decodeFrame : ∀ F, AppM F → ∀ k b d s, TrpN kJ F (X.decodeFrame k b d s) (fun lg _ => F lg)
  absorbStage : ∀ F, AppM F → ∀ k t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.absorbStage k t) (fun lg t' => F lg ∧ Iv lg t')
  decodeOut : ∀ F, AppM F → ∀ b d s, TrpN kJ F (X.decodeOut b d s) (fun lg _ => F lg)
  absorbA : ∀ F, AppM F → ∀ k fr t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.absorbA k fr t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  absorbM : ∀ F, AppM F → ∀ fr t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.absorbM fr t) (fun lg t' => F lg ∧ Iv lg t')
  challenges : ∀ F, AppM F → ∀ t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.challenges t) (fun lg y => F lg ∧ Iv lg y.1)
  absorbH : ∀ F, AppM F → ∀ k fr t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.absorbH k fr t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  slots : ∀ F, AppM F → ∀ k blk fr ch t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.slots k blk fr ch t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)
  maskVerify : ∀ F, AppM F → ∀ k fr acc t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.maskVerify k fr acc t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  tower : ∀ F, AppM F → ∀ a h sc pf t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.tower a h sc pf t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  inC : ∀ F, AppM F → ∀ s t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.inC s t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)
  outC : ∀ F, AppM F → ∀ s t,
    TrpN kJ (fun lg => F lg ∧ Iv lg t) (X.outC s t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)

variable {kJ : Dig} {Iv : Lg L → S.TS → Prop} {X : StepsOC S (QB L) Dig}

theorem ofoldM_trpN {α β : Type} (f : β → α → OC (QB L) Dig (Option β)) (F : Lg L → Prop) (Inv : Lg L → β → Prop)
    (hInv : ∀ lg b, Inv lg b → F lg)
    (hf : ∀ b a, TrpN kJ (fun lg => Inv lg b) (f b a) (fun lg o => F lg ∧ ∀ b', o = some b' → Inv lg b')) :
    ∀ (b : β) (l : List α),
      TrpN kJ (fun lg => Inv lg b) (ofoldM f b l) (fun lg o => F lg ∧ ∀ b', o = some b' → Inv lg b')
  | b, [] => trpN_ret (some b) (fun lg h => ⟨hInv lg b h, fun b' hb => by cases hb; exact h⟩)
  | b, a :: l => by
    refine trpN_obind (hf b a) (fun lg h => ⟨h.1, fun _ hb => by cases hb⟩) fun b' => ?_
    refine trpN_mono (ofoldM_trpN f F Inv hInv hf b' l) ?_ (fun _ _ h => h)
    intro lg h
    exact h.2 b' rfl

variable (R : PureR S) (B : PureB S)

/-- **A block of the loop by queries keeps the frame and `Iv` on the loop's transcript.** -/
theorem blockStepOC_trpN (hX : NTX kJ Iv X) (hIv : ∀ lg l' t, Iv lg t → Iv (lg ++ l') t) (F : Lg L → Prop)
    (hF : AppM F) (segs : List S.Bytes) (binding : S.Dig) (st : S.TS × Census) (k : ℕ) :
    TrpN kJ (fun lg => F lg ∧ Iv lg st.1) (blockStepOC R B X segs binding st k)
      (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1) := by
  obtain ⟨tr, c⟩ := st
  have hFI : AppM (fun lg => F lg ∧ Iv lg tr) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' tr h.2⟩
  unfold blockStepOC
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun blk _ => ?_
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun raw _ => ?_
  refine trpN_bind (hX.pos _ hFI tr (fun lg h => h.2)) fun p => ?_
  refine trpN_obind (hX.decodeFrame _ hFI k raw binding p) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩)
    fun x => ?_
  obtain ⟨fr, fin⟩ := x
  dsimp only
  refine trpN_bind (hX.absorbStage F hF k tr) fun tr1 => ?_
  have hFI1 : AppM (fun lg => F lg ∧ Iv lg tr1) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' tr1 h.2⟩
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpN_obind (hX.absorbA F hF k fr tr1) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr2 => ?_
  refine trpN_bind (trpN_mono (hX.absorbM F hF fr tr2) (fun lg h => ⟨h.1, h.2 tr2 rfl⟩) (fun _ _ h => h))
    fun tr3 => ?_
  refine trpN_bind (hX.challenges F hF tr3) fun y => ?_
  obtain ⟨tr4, ch⟩ := y
  dsimp only
  refine trpN_obind (hX.absorbH F hF k fr tr4) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr5 => ?_
  refine trpN_obind (trpN_mono (hX.slots F hF k blk fr ch tr5) (fun lg h => ⟨h.1, h.2 tr5 rfl⟩)
    (fun _ _ h => h)) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun z => ?_
  obtain ⟨tr6, recs, acc⟩ := z
  dsimp only
  have hz : ∀ lg, (F lg ∧ ∀ v, some (tr6, recs, acc) = some v → Iv lg v.1) → F lg ∧ Iv lg tr6 :=
    fun lg h => ⟨h.1, h.2 _ rfl⟩
  refine trpN_mono ?_ hz (fun _ _ h => h)
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun c1 _ => ?_
  refine trpN_obind (hX.maskVerify F hF k fr acc tr6) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr7 => ?_
  have hm : ∀ lg, (F lg ∧ ∀ t', some tr7 = some t' → Iv lg t') → F lg ∧ Iv lg tr7 := fun lg h => ⟨h.1, h.2 _ rfl⟩
  refine trpN_mono ?_ hm (fun _ _ h => h)
  generalize B.finishClaims k acc = fcl
  obtain ⟨ac, hc, ic, oc⟩ := fcl
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun proof _ => ?_
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun sc _ => ?_
  refine trpN_obind (hX.tower F hF _ _ sc proof tr7) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr8 => ?_
  have hFI8 : AppM (fun lg => F lg ∧ Iv lg tr8) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' tr8 h.2⟩
  refine trpN_mono (Pre := fun lg => F lg ∧ Iv lg tr8) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpN_bind (hX.pos _ hFI8 tr8 (fun lg h => h.2)) fun p' => ?_
  refine trpN_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  exact trpN_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2⟩)

/-- **THE VERIFIER'S TAIL BY QUERIES** (`KcS.kcTailOC`) keeps every frame from a transcript meeting `Iv`, its queries
meeting `NTq`. -/
theorem kcTailOC_trpN (hX : NTX kJ Iv X) (hIv : ∀ lg l' t, Iv lg t → Iv (lg ++ l') t) (F : Lg L → Prop)
    (hF : AppM F) (segs : List S.Bytes) (tr0 : S.TS) (d : S.InSeg × S.Dig × S.Dig) :
    TrpN kJ (fun lg => F lg ∧ Iv lg tr0) (kcTailOC R B X segs tr0 d) (fun lg _ => F lg) := by
  unfold kcTailOC
  refine trpN_bind (hX.bindRoot F hF _ _ tr0) fun tb => ?_
  refine trpN_obind (hX.inC F hF d.1 tb) (fun lg h => h.1) fun y => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ Iv lg y.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpN_obind_ret _ _ (fun lg h => h.1) fun c _ => ?_
  refine trpN_obind (ofoldM_trpN (blockStepOC R B X segs (R.state tr0)) F (fun lg st => F lg ∧ Iv lg st.1)
    (fun _ _ h => h.1) (fun st k => trpN_mono (blockStepOC_trpN R B hX hIv F hF segs (R.state tr0) st k)
      (fun _ h => h) (fun lg o h => ⟨h.1, fun v hv => ⟨h.1, h.2 v hv⟩⟩)) (y.1, c) (List.range blocks))
    (fun lg h => h.1) fun z => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ Iv lg z.1) ?_ (fun lg h => h.2 _ rfl) (fun _ _ h => h)
  have hFI : AppM (fun lg => F lg ∧ Iv lg z.1) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' z.1 h.2⟩
  refine trpN_obind_ret _ _ (fun lg h => h.1) fun rawO _ => ?_
  refine trpN_bind (hX.pos _ hFI z.1 (fun lg h => h.2)) fun p => ?_
  refine trpN_obind (hX.decodeOut _ hFI rawO _ p) (fun lg h => h.1) fun w => ?_
  refine trpN_obind (hX.outC F hF w.1 z.1) (fun lg h => h.1) fun u => ?_
  refine trpN_obind_ret _ _ (fun lg h => h.1) fun c' _ => ?_
  refine trpN_obind_ret _ _ (fun lg h => h.1) fun cf _ => ?_
  refine trpN_obind_ret _ _ (fun lg h => h.1) fun wc _ => ?_
  exact trpN_ret _ (fun lg h => h.1)

end Comp

/-! ## 3. The replay's prefix -/

section Pre

variable {L : ℕ} {kJ : Dig} {Bytes InSeg : Type}

/-- **THE PREFIX `SBX.inPreD`** keeps every frame, its queries meeting `NTq`: the fresh transcript (a domain that
decodes as no link, the key not the joint key), the header and the bind and IN-C operations (`OpOK`), the position tag
(its triple from a transcript meeting `TrOK`), the IN-C decoder (keeping every frame) and the continuation (its triple
from the header transcript and the transcript after IN-C, both meeting `TrOK`). -/
theorem inPreD_trpN {β : Type} (hL64 : L < 2 ^ 64) (h47 : 47 ≤ L) (F : Lg L → Prop) (hF : AppM F)
    (domain : List UInt8) (key : Option Dig) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hkey : ∀ k, key = some k → k ≠ kJ)
    (hdr : List Op) (hhdr : ∀ op ∈ hdr, OpOK L op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (hin : ∀ s r seg, ∀ op ∈ jBindOps (stmtD0 s) r ++ inOps seg, OpOK L op)
    (posC : Tr → OC (QB L) Dig Dig)
    (hpos : ∀ F', AppM F' → ∀ t, (∀ lg, F' lg → TrOK kJ lg t) → TrpN kJ F' (posC t) (fun lg _ => F' lg))
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdec : ∀ F', AppM F' → ∀ raw s p, TrpN kJ F' (decInC raw s p) (fun lg _ => F' lg))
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
    refine trpN_bind (hdec _ hF0 raw0 (st0 t0) p0) fun od => ?_
    cases od with
    | none => exact trpN_ret _ (fun lg h => h.1)
    | some d =>
      refine trpN_bind (trpN_mono (jcOpsN_trp (kJ := kJ) hL64 h47 hF0 (2 + inLen) _ t0 (hin _ _ _))
        (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h)) fun t1 => ?_
      exact trpN_mono (hcont t0 d (t1, _)) (fun lg h => ⟨h.1.1, h.1.2, h.2.1⟩) (fun _ _ h => h)

/-- **`hPre_no_trace` FOR EVERY `inPreD` REPLAY** whose components meet `inPreD_trpN`'s inputs (at the trivial frame),
for every argument `o` of the replay. -/
theorem noTrace_inPreD {γ β : Type} (hLJ : (startMsg (ascii jointOpening)).length ≤ L) (M : γ → OC (QB L) Dig β)
    (hM : ∀ o, TrpN kJ (fun _ => True) (M o) (fun _ _ => True)) :
    ∀ o G t (ht : t < ((M o).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((M o).runLog G).2.take t) = true →
      ((M o).runLog G).2[t].1 ∉ (P ++ ((M o).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) kJ hLJ) (P ++ ((M o).runLog G).2.take t) ((M o).runLog G).2[t].1
        = none ∧
      traceFirstFromSq kJ (forestJ1 (L := L) kJ hLJ) (P ++ ((M o).runLog G).2.take t)
        ((M o).runLog G).2[t].1 = none :=
  noTrace_of_ntAfter kJ hLJ M (fun o G => (hM o G [] trivial).1)

end Pre

/-! ## 4. Non-vacuity -/

section NonVac

/-- The fixture: the fresh transcript of the empty domain (key `none`), then one squeeze, at `L = 64`. -/
def fxNS : OC (QB 64) Dig Tr := (jcNewOC [] none).bind fun t => jOpsOC t [Op.squeeze]

theorem fx_trp (kJ : Dig) : TrpN kJ (fun _ => True) fxNS (fun lg t => TrOK kJ lg t) := by
  have hs : decodeLink (startMsg []) = none := by decide +kernel
  refine trpN_bind (jcNewOC_trp (fun _ _ h => h) [] none hs (by decide) (fun k hk => by cases hk)) fun t => ?_
  refine trpN_mono (jOpsOC_trp (kJ := kJ) (by norm_num) (by norm_num) (F := fun _ => True) (fun _ _ h => h)
    [Op.squeeze] t ?_) (fun lg h => ⟨h.1, h.2.1⟩) (fun lg t' h => h.2.1)
  intro op hop
  simp only [List.mem_singleton] at hop
  subst hop
  exact ⟨by simp [Op.len], fun l x h => by cases h⟩

/-- Honest: the fixture's log meets `NTAfter` from the empty log at every oracle; control: the fixture's squeeze shape
from a state that is the answer of no logged query fails `NTq` (`NoTrG.fx_ntq_fail`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := True
  honestAccepts kJ := (∀ G : QB 64 → Dig, NTAfter kJ [] (fxNS.runLog G).2) ∧ ¬ NTq kJ [] fxSqN

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, trivial, fun G => (fx_trp zeroDig G [] trivial).1, fx_ntq_fail zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrK
