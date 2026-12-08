/-
Profile J v2 (D109), the reduction lane, NoTraceC part 8: **the openings and the stage verifiers IN-C and OUT-C at
any per-query predicate**, with the fits they need, and NTX's `inC` / `outC` fields at S.

Every absorb of the openings is checked before it is asked: the group vectors pass `groupCheck` (each `n + q`
entries, all of them since their count is checked against the groups and `rhos` returns one combination per group)
before `absorb_vecs`, and the proximity vector's length is checked before its absorb. So the fits are the openings'
public geometry, `56 + 16·(2^logN + q) ≤ L`. The opening checks (`checkOpeningOC`, `checkTokenEpOC`) ask squeezes only,
on a copy of the transcript the verifier then drops.

* `trpG_ebind`, `trpG_ebindR`, `trpG_false`;
* `groupDrawsOC_trpG`, `gdFoldOC_trpG`, `openChOC_trpG`, `checkOpeningOC_trpG`, `checkTokenEpOC_trpG`;
* `rhosOC_trpG` (one combination per group), `groupCheck_len`, `foldAb_trpG`, **`pcsVerifyOC_trpG`**,
  **`pcsAtOC_trpG`**, `preW_trpG`;
* `rootAbsOps_ok`, `incHeadOps_ok`, `outcHeadOps_ok`;
* **`incVerifyOC_trpG`**, `outcSlotsOC_trpG`, **`outcVerifyOC_trpG`**;
* at S: `slFit_inS`, `slFit_outS`, **`xsS_inCG`**, **`xsS_outCG`**, **`xsS_inC`**, **`xsS_outC`** (NTX's `inC` and
  `outC` fields at `XsS`, 13 of 14).

No premise carries a conclusion: the fits are facts of S's public geometry (`2^20 ≤ Lq`). No probability bound; the
constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `groupCheck` accepts one group vector of `n + q = 1` entries and
`groupCheck_len` gives its length; failure control: a vector of `2` entries is refused (the length check is
load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedSl
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedSt

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotsLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (groupDrawsOC gdFoldOC openingChallengesOC checkOpeningOC colsCheckOC
  pcsVerifyOC pcsAtOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (rhosOC absorbVecsOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind ocFoldl)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (checkTokenEpOC rootAbsOps incHeadOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcHeadOps outcFrameOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (incVerifyOC outcSlotsOC outcVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrM (MerkOK jcSqOC_trpG jcChVecOC_trpG jcAbOC_trpG jcChIdxOC_trpG
  maskFieldOC_trpG merkOK_ntq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RedSl (SlFit SOkG jcStSlotsLoopOC_trpG slFit_out)

/-! ## 1. `Except` binds -/

section Calc

variable {L : ℕ} {N : Lg L → QB L → Prop}

theorem trpG_ebind {ε α β : Type} {Pre : Lg L → Prop} {M : Lg L → Except ε α → Prop}
    {Post : Lg L → Except ε β → Prop} {A : OC (QB L) Dig (Except ε α)} {k : α → OC (QB L) Dig (Except ε β)}
    (hA : TrpG N Pre A M) (herr : ∀ lg x, M lg (.error x) → Post lg (.error x))
    (hk : ∀ a, TrpG N (fun lg => M lg (.ok a)) (k a) Post) : TrpG N Pre (ebind A k) Post := by
  unfold ebind
  refine trpG_bind hA fun e => ?_
  cases e with
  | error x => exact trpG_ret _ (fun lg h => herr lg x h)
  | ok a => exact hk a

theorem trpG_ebindR {ε α β : Type} {Pre : Lg L → Prop} {Post : Lg L → Except ε β → Prop} (x : Except ε α)
    {k : α → OC (QB L) Dig (Except ε β)} (herr : ∀ lg e, Pre lg → Post lg (.error e))
    (hk : ∀ a, x = .ok a → TrpG N Pre (k a) Post) : TrpG N Pre (ebind (.ret x) k) Post := by
  unfold ebind
  cases x with
  | error e => exact trpG_bind_ret _ _ (trpG_ret _ (fun lg h => herr lg e h))
  | ok a => exact trpG_bind_ret _ _ (hk a rfl)

theorem trpG_false {α : Type} {Pre : Lg L → Prop} {Post : Lg L → α → Prop} {x : OC (QB L) Dig α}
    (h : ∀ lg, ¬ Pre lg) : TrpG N Pre x Post := fun _ pre hp => absurd hp (h pre)

end Calc

/-! ## 2. The openings -/

/-- An accepted `Except _ Tr` value meets `TI`. -/
def EOkG {L : ℕ} {ε : Type} (TI : Lg L → Tr → Prop) (lg : Lg L) (e : Except ε Tr) : Prop := ∀ t', e = .ok t' → TI lg t'

/-- An accepted stage verifier's output transcript meets `TI`. -/
def VOkG {L : ℕ} {β : Type} (TI : Lg L → Tr → Prop) (lg : Lg L) (e : Except String (β × Tr)) : Prop :=
  ∀ v, e = .ok v → TI lg v.2

theorem groupCheck_len (n q : ℕ) : ∀ (g : ℕ) (cws : List (List Fp2)) (ws : List Fp2) (vs : List (List Fp2)),
    groupCheck n q g cws ws vs = none → vs.length ≤ cws.length → vs.length ≤ ws.length →
      ∀ v ∈ vs, v.length = n + q
  | _, _, _, [], _, _, _, v, hv => absurd hv List.not_mem_nil
  | _, [], _, _ :: _, _, h1, _, _, _ => by simp at h1
  | _, _ :: _, [], _ :: _, _, _, h2, _, _ => by simp at h2
  | g, cw :: cws, w :: ws, v0 :: vs, h, h1, h2, v, hv => by
    rw [groupCheck] at h
    by_cases ha : v0.length ≠ n + q
    · rw [if_pos ha] at h
      cases h
    rw [if_neg ha] at h
    by_cases hb : dotF (v0.take n) cw ≠ w
    · rw [if_pos hb] at h
      cases h
    rw [if_neg hb] at h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact not_not.mp ha
    · simp only [List.length_cons] at h1 h2
      exact groupCheck_len n q (g + 1) cws ws vs h (by omega) (by omega) v hv

section Open

variable {L : ℕ} {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop}
  (hS : TrStep N TI (OpOK L)) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F)
include hS h47 hF

theorem groupDrawsOC_trpG : ∀ (n : ℕ) (t : Tr),
    TrpG N (fun lg => F lg ∧ TI lg t) (groupDrawsOC (L := L) n t) (fun lg e => F lg ∧ EOkG TI lg e)
  | 0, t => trpG_ret _ (fun lg h => ⟨h.1, fun t' he => by cases he; exact h.2⟩)
  | n + 1, t => by
    rw [groupDrawsOC]
    refine trpG_bind (jcSqOC_trpG hS h47 hF t) fun r => ?_
    split
    · exact trpG_ret _ (fun lg h => ⟨h.1, fun t' he => by cases he⟩)
    · exact groupDrawsOC_trpG n r.2

theorem gdFoldOC_trpG : ∀ (cs : List ℕ) (t : Tr),
    TrpG N (fun lg => F lg ∧ TI lg t) (gdFoldOC (L := L) cs t) (fun lg e => F lg ∧ EOkG TI lg e)
  | [], t => trpG_ret _ (fun lg h => ⟨h.1, fun t' he => by cases he; exact h.2⟩)
  | c :: cs, t => by
    rw [gdFoldOC]
    exact trpG_ebind (groupDrawsOC_trpG hS h47 hF c t) (fun lg x h => ⟨h.1, fun t' he => by cases he⟩)
      fun t' => trpG_mono (gdFoldOC_trpG cs t') (fun lg h => ⟨h.1, h.2 t' rfl⟩) (fun _ _ h => h)

theorem openChOC_trpG (counts : List ℕ) (rows prox : ℕ) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (openingChallengesOC (L := L) counts rows prox t) (fun lg _ => F lg) := by
  unfold openingChallengesOC
  refine trpG_ebind (gdFoldOC_trpG hS h47 hF counts t) (fun lg x h => h.1) fun t1 => ?_
  refine trpG_bind (trpG_mono (jcChVecOC_trpG hS h47 hF rows t1) (fun lg h => ⟨h.1, h.2 t1 rfl⟩)
    (fun _ _ h => h)) fun rho => trpG_ret _ (fun lg h => h.1)

theorem checkOpeningOC_trpG (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (checkOpeningOC (L := L) g logN claims t) (fun lg _ => F lg) := by
  unfold checkOpeningOC
  refine trpG_ebindR _ (fun lg e h => h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => h.1) fun _ _ => ?_
  split_ifs
  · exact trpG_ret _ (fun lg h => h.1)
  · exact openChOC_trpG hS h47 hF _ _ _ t

theorem checkTokenEpOC_trpG (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (checkTokenEpOC (L := L) cl data n t) (fun lg _ => F lg) := by
  unfold checkTokenEpOC
  split
  · split
    · split_ifs
      · exact openChOC_trpG hS h47 hF _ _ _ t
      · exact trpG_ret _ (fun lg h => h.1)
    · exact trpG_ret _ (fun lg h => h.1)
  · exact trpG_ret _ (fun lg h => h.1)

theorem rhosOC_trpG (rows : ℕ) : ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr),
    TrpG N (fun lg => F lg ∧ TI lg t) (rhosOC (L := L) rows gs t)
      (fun lg r => F lg ∧ TI lg r.2.2 ∧ r.2.1.length = gs.length)
  | [], t => by
    rw [rhosOC]
    exact trpG_bind (jcChVecOC_trpG hS h47 hF rows t) fun r => trpG_ret _ (fun lg h => ⟨h.1, h.2, rfl⟩)
  | g :: gs, t => by
    rw [rhosOC]
    refine trpG_bind (jcChVecOC_trpG hS h47 hF _ t) fun l => ?_
    refine trpG_bind (rhosOC_trpG rows gs l.2) fun rest => trpG_ret _ ?_
    intro lg h
    exact ⟨h.1, h.2.1, by simp only [List.length_cons, h.2.2]⟩

theorem foldAb_trpG (lab : List UInt8) : ∀ (vs : List (List Fp2)) (t : Tr),
    (∀ v ∈ vs, OpOK L (.absorb lab (v.flatMap Fp2.toBytes))) →
      TrpG N (fun lg => F lg ∧ TI lg t) (ocFoldl (fun t v => jcAbOC (L := L) t lab (v.flatMap Fp2.toBytes)) t vs)
        (fun lg t' => F lg ∧ TI lg t')
  | [], t, _ => trpG_ret _ (fun _ h => h)
  | v :: vs, t, hv => by
    rw [ocFoldl]
    exact trpG_bind (jcAbOC_trpG hS h47 hF t _ _ (hv v List.mem_cons_self)) fun t1 =>
      foldAb_trpG lab vs t1 (fun w hw => hv w (List.mem_cons_of_mem _ hw))

/-- **THE PCS OPENING AT `N`** (S's leaf), from the opening's vector fit. -/
theorem pcsVerifyOC_trpG (tag : MTag) (hM : MerkOK N tag) (prm : PcsPrm) (hfit : 56 + 16 * (prm.n + prm.qPad) ≤ L)
    (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cm : ℕ) (claims : List Exec.ZClaim)
    (op : Exec.OpeningZk) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (pcsVerifyOC (lrV2OC (L := L)) tag prm pt ev root rows cm claims op t)
      (fun lg e => F lg ∧ EOkG TI lg e) := by
  have herr : ∀ (x : PcsErr) lg, F lg ∧ TI lg t → F lg ∧ EOkG TI lg (.error x) :=
    fun x lg h => ⟨h.1, fun _ he => by cases he⟩
  unfold pcsVerifyOC
  split
  · exact trpG_ret _ (fun lg h => herr _ lg h)
  split
  · exact trpG_ret _ (fun lg h => herr _ lg h)
  split
  · exact trpG_ret _ (fun lg h => herr _ lg h)
  split
  · exact trpG_ret _ (fun lg h => herr _ lg h)
  rename_i hng
  refine trpG_bind (rhosOC_trpG hS h47 hF rows _ t) fun r => ?_
  by_cases hr : r.2.1.length = (groupZclaims claims rows prm.logCols).length
  swap
  · exact trpG_false (fun lg h => hr h.2.2)
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg r.2.2) ?_ (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  split
  · exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
  rename_i hgc
  have hng' : op.groupVecs.length = (groupZclaims claims rows prm.logCols).length := not_not.mp hng
  have hvl : ∀ v ∈ op.groupVecs, v.length = prm.n + prm.qPad :=
    groupCheck_len prm.n prm.qPad 0 _ _ _ hgc (by rw [List.length_map]; omega) (by omega)
  refine trpG_bind (foldAb_trpG hS h47 hF pcsVecLabel op.groupVecs r.2.2 (fun v hv => NoTrP.opOK_abs _ _ (by decide)
    (by rw [ZK60.Exec.Link.flatMap_toBytes_len, hvl v hv]; have : pcsVecLabel.length = 7 := rfl; omega)))
    fun t1 => ?_
  split
  · exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
  rename_i hpl
  have hp : op.proxVec.length = prm.n + prm.qPad := not_not.mp hpl
  refine trpG_bind (jcAbOC_trpG hS h47 hF t1 _ _ (NoTrP.opOK_abs _ _ (by decide)
    (by rw [ZK60.Exec.Link.flatMap_toBytes_len, hp]; have : pcsProxLabel.length = 8 := rfl; omega)))
    fun t2 => ?_
  refine trpG_bind (jcChIdxOC_trpG hS h47 hF t2 _ _) fun ci => ?_
  rcases ci with _ | ⟨idx, t3⟩
  · exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t3) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  dsimp only
  split_ifs
  · exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
  · have hFI : AppM (fun lg => F lg ∧ TI lg t3) := fun lg l' h => ⟨hF lg l' h.1, hS.mono lg l' t3 h.2⟩
    refine trpG_bind (trpG_allQ (Qp := NoTrM.MQ tag) (fun lg q hq => hM lg q hq) hFI _
      (RedKW.colsCheckOC_mq tag _ _ _ _ _ _)) fun e => trpG_ret _ ?_
    intro lg h
    refine ⟨h.1, fun t' he => ?_⟩
    rcases e with _ | e
    · simp only [Except.ok.injEq] at he
      subst he
      exact h.2
    · cases he

theorem pcsAtOC_trpG (tag : MTag) (hM : MerkOK N tag) (logN lr' q : ℕ) (hfit : 56 + 16 * (2 ^ logN + q) ≤ L)
    (root : Dig) (rows : ℕ) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (pcsAtOC (lrV2OC (L := L)) tag logN lr' q root rows cl o t)
      (fun lg e => F lg ∧ EOkG TI lg e) := by
  unfold pcsAtOC
  refine trpG_bind (pcsVerifyOC_trpG hS h47 hF tag hM ⟨logN, 2 ^ lr', q, q⟩ hfit _ _ root rows _ _ _ t) fun e =>
    trpG_ret _ ?_
  intro lg h
  exact ⟨h.1, fun t' he => h.2 t' ((mapErr_ok _ e t').mp he)⟩

end Open

section Pre

variable {L : ℕ} {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop}

theorem preW_trpG {Pre : Lg L → Prop} {F : Lg L → Prop} {x : OC (QB L) Dig (Except String Tr)} (pre : String)
    (hx : TrpG N Pre x (fun lg e => F lg ∧ EOkG TI lg e)) :
    TrpG N Pre (x.bind fun e => .ret (withPre pre e)) (fun lg e => F lg ∧ EOkG TI lg e) :=
  trpG_bind hx fun e => trpG_ret _ (fun lg h => ⟨h.1, fun t' he => h.2 t' ((withPre_ok pre e t').mp he)⟩)

end Pre

/-! ## 3. The heads' operations -/

section Ops

variable {L : ℕ}

/-- A short absorb meets `OpOK` at `2^20 ≤ L`. -/
theorem absOK (hL20 : 2 ^ 20 ≤ L) (l x : List UInt8) (hl : l.length ≠ 27 ∧ l.length ≠ 33)
    (hx : l.length + x.length ≤ 1000) : OpOK L (.absorb l x) :=
  NoTrP.opOK_abs l x hl (by omega)

theorem rootAbsOps_ok (hL20 : 2 ^ 20 ≤ L) (label : List UInt8) (root : Dig) (rows logCols : ℕ)
    (hl : label.length = 1) : ∀ op ∈ rootAbsOps label root rows logCols, OpOK L op := by
  intro op hop
  simp only [rootAbsOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact absOK hL20 _ _ (by omega) (by rw [NoTrP.digLenN]; omega)
  · exact absOK hL20 _ _ (by decide) (by rw [le64_length]; decide)
  · exact absOK hL20 _ _ (by decide) (by rw [le64_length]; decide)

theorem labM_ok (hL20 : 2 ^ 20 ≤ L) (mr : Dig) : OpOK L (.absorb labM mr.toList) :=
  absOK hL20 _ _ (by decide) (by rw [NoTrP.digLenN]; decide)

theorem incHeadOps_ok (hL20 : 2 ^ 20 ≤ L) (V : IncV) (ar mr : Dig) : ∀ op ∈ incHeadOps V ar mr, OpOK L op := by
  intro op hop
  simp only [incHeadOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with h1 | h2 | rfl
  · simp only [jIncFrameOps, List.mem_cons, List.mem_nil_iff, or_false] at h1
    rcases h1 with rfl | rfl
    · exact absOK hL20 _ _ (by decide) (by rw [le64_length]; decide)
    · exact absOK hL20 _ _ (by decide) (by rw [NoTrP.digLenN]; decide)
  · exact rootAbsOps_ok hL20 _ _ _ _ rfl op h2
  · exact labM_ok hL20 mr

theorem outcHeadOps_ok (hL20 : 2 ^ 20 ≤ L) (V : OutcV) (ar mr : Dig) : ∀ op ∈ outcHeadOps V ar mr, OpOK L op := by
  intro op hop
  simp only [outcHeadOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with h1 | h2 | rfl
  · simp only [outcFrameOps, List.mem_cons, List.mem_nil_iff, or_false] at h1
    rcases h1 with rfl | rfl
    · exact absOK hL20 _ _ (by decide) (by rw [le64_length]; decide)
    · exact absOK hL20 _ _ (by decide) (by rw [NoTrP.digLenN]; decide)
  · exact rootAbsOps_ok hL20 _ _ _ _ rfl op h2
  · exact labM_ok hL20 mr

end Ops

/-! ## 4. The stage verifiers -/

section Stage

variable {L : ℕ} {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop}
  (hS : TrStep N TI (OpOK L)) (hL20 : 2 ^ 20 ≤ L) {F : Lg L → Prop} (hF : AppM F)
include hS hL20 hF

theorem appM_TI (t : Tr) : AppM (fun lg => F lg ∧ TI lg t) := fun lg l' h => ⟨hF lg l' h.1, hS.mono lg l' t h.2⟩

/-- **STAGE IN-C AT `N`** (S's leaf), from its slot fits and its three openings' vector fits. -/
theorem incVerifyOC_trpG (V : IncV) (tag : MTag) (hM : MerkOK N tag) (lr' q elr eq : ℕ) (epRoot : Dig)
    (hsl : ∀ cx s, SlFit L (StageV.atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)) s)
    (hA : 56 + 16 * (2 ^ V.lay.logN + q) ≤ L) (hE : 56 + 16 * (2 ^ V.pub.epLogN + eq) ≤ L) (seg : StageSeg)
    (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (incVerifyOC (lrV2OC (L := L)) V tag lr' q elr eq epRoot seg t)
      (fun lg e => F lg ∧ VOkG TI lg e) := by
  have h47 : 47 ≤ L := by omega
  have herr : ∀ lg x, F lg → F lg ∧ VOkG (β := List (Lane × TermClaim) × List Block.ZClaim) TI lg (.error x) :=
    fun lg x h => ⟨h, fun v hv => by cases hv⟩
  unfold incVerifyOC
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_bind (jOpsOC_trpG hS h47 hF _ t (incHeadOps_ok hL20 V _ _)) fun t1 => ?_
  refine trpG_bind (trpG_mono (jcChVecOC_trpG hS h47 hF _ t1) (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    fun p => ?_
  refine trpG_bind (jOpsOC_trpG hS h47 hF _ p.2 (rootAbsOps_ok hL20 _ _ _ _ rfl)) fun tH => ?_
  refine trpG_ebind (trpG_mono (jcStSlotsLoopOC_trpG hS h47 (by omega) hF _ _ (hsl _) _ _ _ _ [] 0 _ {} [] tH)
    (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)) (fun lg x h => herr lg x h.1) fun r => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg r.2.2.2) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebind (preW_trpG _ (maskFieldOC_trpG hS h47 hL20 tag hM hF _ _ _ _ r.2.2.2))
    (fun lg x h => herr lg x h.1) fun t5 => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t5) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  have hF5 := appM_TI hS hL20 hF t5
  refine trpG_ebind (trpG_mono (checkOpeningOC_trpG hS h47 hF5 _ _ _ t5) (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h))
    (fun lg x h => herr lg x h.1) fun _ => ?_
  refine trpG_ebind (preW_trpG _ (pcsAtOC_trpG hS h47 hF tag hM _ _ _ hA _ _ _ _ t5))
    (fun lg x h => herr lg x h.1) fun t6 => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t6) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  have hF6 := appM_TI hS hL20 hF t6
  refine trpG_ebind (trpG_mono (checkOpeningOC_trpG hS h47 hF6 _ _ _ t6) (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h))
    (fun lg x h => herr lg x h.1) fun _ => ?_
  refine trpG_ebind (preW_trpG _ (pcsAtOC_trpG hS h47 hF tag hM _ _ _ hA _ _ _ _ t6))
    (fun lg x h => herr lg x h.1) fun t7 => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t7) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  have hF7 := appM_TI hS hL20 hF t7
  refine trpG_ebind (trpG_mono (checkTokenEpOC_trpG hS h47 hF7 _ _ _ t7) (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h))
    (fun lg x h => herr lg x h.1) fun _ => ?_
  refine trpG_ebind (preW_trpG _ (pcsAtOC_trpG hS h47 hF tag hM _ _ _ hE _ _ _ _ t7))
    (fun lg x h => herr lg x h.1) fun t8 => ?_
  exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2 _ rfl⟩)

theorem outcSlotsOC_trpG (V : OutcV) (hsl : ∀ s, SlFit L (StageV.atLog V.bp V.bp.endpointLogN) s) (core : Core)
    (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (outcSlotsOC (L := L) V core t)
      (fun lg x => F lg ∧ ∀ v, x = .ok v → TI lg v.2.2.2.2) := by
  have h47 : 47 ≤ L := by omega
  unfold outcSlotsOC
  refine trpG_bind (jOpsOC_trpG hS h47 hF _ t (outcHeadOps_ok hL20 V _ _)) fun t1 => ?_
  refine trpG_bind (trpG_mono (jcChVecOC_trpG hS h47 hF _ t1) (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    fun p => ?_
  refine trpG_bind (jOpsOC_trpG hS h47 hF _ p.2 (rootAbsOps_ok hL20 _ _ _ _ rfl)) fun tH => ?_
  refine trpG_bind (trpG_mono (jcStSlotsLoopOC_trpG hS h47 (by omega) hF V.bp (fun _ => V.bp.endpointLogN) hsl _ _ _ _
    [] 0 _ {} [] tH) (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)) fun x => trpG_ret _ ?_
  intro lg h
  refine ⟨h.1, fun v hv => ?_⟩
  rcases x with e | r
  · cases hv
  · cases hv
    exact h.2 r rfl

/-- **STAGE OUT-C AT `N`** (S's leaf), from its slot fits and its two openings' vector fits. -/
theorem outcVerifyOC_trpG (V : OutcV) (tag : MTag) (hM : MerkOK N tag) (lr' q : ℕ)
    (hsl : ∀ s, SlFit L (StageV.atLog V.bp V.bp.endpointLogN) s) (hA : 56 + 16 * (2 ^ V.lay.logN + q) ≤ L)
    (seg : StageSeg) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (outcVerifyOC (lrV2OC (L := L)) V tag lr' q seg t)
      (fun lg e => F lg ∧ VOkG TI lg e) := by
  have h47 : 47 ≤ L := by omega
  have herr : ∀ lg x, F lg → F lg ∧ VOkG (β := List (Lane × TermClaim) × List Block.ZClaim) TI lg (.error x) :=
    fun lg x h => ⟨h, fun v hv => by cases hv⟩
  have hSl := outcSlotsOC_trpG hS hL20 hF V hsl seg.core t
  unfold outcVerifyOC
  generalize ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoA V = gA
  generalize ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoH V = gH
  generalize V.lay = ly at hA
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebind hSl (fun lg x h => herr lg x h.1) fun r => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg r.2.2.2.2) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  refine trpG_ebind (preW_trpG _ (maskFieldOC_trpG hS h47 hL20 tag hM hF _ _ _ _ r.2.2.2.2))
    (fun lg x h => herr lg x h.1) fun t5 => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t5) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_ebindR _ (fun lg e h => herr lg e h.1) fun _ _ => ?_
  have hF5 := appM_TI hS hL20 hF t5
  refine trpG_ebind (trpG_mono (checkOpeningOC_trpG hS h47 hF5 _ _ _ t5) (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h))
    (fun lg x h => herr lg x h.1) fun _ => ?_
  refine trpG_ebind (preW_trpG _ (pcsAtOC_trpG hS h47 hF tag hM _ _ _ hA _ _ _ _ t5))
    (fun lg x h => herr lg x h.1) fun t6 => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t6) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  have hF6 := appM_TI hS hL20 hF t6
  refine trpG_ebind (trpG_mono (checkOpeningOC_trpG hS h47 hF6 _ _ _ t6) (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h))
    (fun lg x h => herr lg x h.1) fun _ => ?_
  refine trpG_ebind (preW_trpG _ (pcsAtOC_trpG hS h47 hF tag hM _ _ _ hA _ _ _ _ t6))
    (fun lg x h => herr lg x h.1) fun t7 => ?_
  exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2 _ rfl⟩)

end Stage

/-! ## 5. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **IN-C's slots fit at S**, at every head context and slot. -/
theorem slFit_inS (hL20 : 2 ^ 20 ≤ Lq) (s0 : ClsStmt Hdr) (cx : IncCtx) (s : ℕ) :
    SlFit Lq (StageV.atLog ((viDS cfg).bp cx) (incElog (viDS cfg).pub (viDS cfg).geo.bLogN s)) s := by
  have I := icsDS hL20 cfg s0
  show SlFit Lq ((viDS cfg).bp cx) s
  by_cases hs : s < (viDS cfg).geom.slots.length
  · obtain ⟨-, h2, h3⟩ := I.hgeomL () cx s hs
    exact ⟨h2, h3⟩
  · exact slFit_out Lq (by omega) _ s (I.hgt ()) (by
      show (viDS cfg).geom.slots.length ≤ s
      omega)

/-- **OUT-C's slots fit at S**, at every verdict and slot. -/
theorem slFit_outS (hL20 : 2 ^ 20 ≤ Lq) (v s : ℕ) :
    SlFit Lq (StageV.atLog (voS cfg v).bp (voS cfg v).bp.endpointLogN) s := by
  show SlFit Lq (voS cfg v).bp s
  by_cases hs : s < (voS cfg v).bp.geom.slots.length
  · exact SWNumO.hgeomL_O cfg hL20 v s hs
  · exact slFit_out Lq (by omega) _ s (SWNumO.hgt_O cfg v) (by omega)

theorem inS_logN : (viDS cfg).lay.logN = 12 := rfl

theorem inS_epLogN : (viDS cfg).pub.epLogN = 8 := rfl

theorem outS_logN (v : ℕ) : (voS cfg v).lay.logN = 12 := rfl

variable {N : Lg Lq → QB Lq → Prop} {TI : Lg Lq → Tr → Prop}

/-- **`XsS`'s `inC` at any predicate.** -/
theorem xsS_inCG (hS : TrStep N TI (OpOK Lq)) (hL20 : 2 ^ 20 ≤ Lq) (hM : MerkOK N cfg.P₀.stageTag)
    (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ sg t, TrpG N (fun lg => F lg ∧ TI lg t) ((XsS Lq cfg s).inC sg t)
      (fun lg o => F lg ∧ ∀ v, o = some v → TI lg v.1) := by
  intro F hF sg t
  have hA : 56 + 16 * (2 ^ (viDS cfg).lay.logN + 256) ≤ Lq := by
    rw [inS_logN]
    exact le_trans (by norm_num) hL20
  have hE : 56 + 16 * (2 ^ (viDS cfg).pub.epLogN + 256) ≤ Lq := by
    rw [inS_epLogN]
    exact le_trans (by norm_num) hL20
  show TrpG N _ ((incVerifyOC (lrV2OC (L := Lq)) (cfg.pubAt s).input cfg.P₀.stageTag 2 256 3 256
    (cfg.pubAt s).tokenRoot sg.1 t).bind fun x => .ret ((x.toOption).map fun r => (r.2, r.1.1, r.1.2, sg.1.bRoot))) _
  rw [FarDepSJ.pubAt_inputS cfg s]
  refine trpG_bind (incVerifyOC_trpG hS hL20 hF (viDS cfg) cfg.P₀.stageTag hM 2 256 3 256 _
    (slFit_inS Lq cfg hL20 s) hA hE sg.1 t) fun x => trpG_ret _ ?_
  intro lg h
  refine ⟨h.1, fun v hv => ?_⟩
  rcases x with e | ⟨r, t'⟩
  · cases hv
  · cases hv
    exact h.2 _ rfl

/-- **`XsS`'s `outC` at any predicate.** -/
theorem xsS_outCG (hS : TrStep N TI (OpOK Lq)) (hL20 : 2 ^ 20 ≤ Lq) (hM : MerkOK N cfg.P₀.stageTag)
    (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ sg t, TrpG N (fun lg => F lg ∧ TI lg t) ((XsS Lq cfg s).outC sg t)
      (fun lg o => F lg ∧ ∀ v, o = some v → TI lg v.1) := by
  intro F hF sg t
  have hA : 56 + 16 * (2 ^ (voS cfg s.verdict).lay.logN + 256) ≤ Lq := by
    rw [outS_logN]
    exact le_trans (by norm_num) hL20
  show TrpG N _ ((outcVerifyOC (lrV2OC (L := Lq)) (cfg.pubAt s).output cfg.P₀.stageTag 2 256 sg t).bind fun x =>
    .ret ((x.toOption).map fun r => (r.2, r.1.1, r.1.2))) _
  rw [OutShS.pubAt_outputS cfg s]
  refine trpG_bind (outcVerifyOC_trpG hS hL20 hF (voS cfg s.verdict) cfg.P₀.stageTag hM 2 256
    (slFit_outS Lq cfg hL20 s.verdict) hA sg t) fun x => trpG_ret _ ?_
  intro lg h
  refine ⟨h.1, fun v hv => ?_⟩
  rcases x with e | ⟨r, t'⟩
  · cases hv
  · cases hv
    exact h.2 _ rfl

/-- **NTX's `inC` AT `XsS`** (NoTraceC). -/
theorem xsS_inC (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ sg t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).inC sg t)
      (fun lg o => F lg ∧ ∀ v, o = some v → TrOK kJ lg v.1) :=
  xsS_inCG Lq cfg (trStep_ntq kJ hL64 (by omega)) hL20 (merkOK_ntq Lq kJ _) s

/-- **NTX's `outC` AT `XsS`** (NoTraceC, 13 of 14). -/
theorem xsS_outC (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ sg t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).outC sg t)
      (fun lg o => F lg ∧ ∀ v, o = some v → TrOK kJ lg v.1) :=
  xsS_outCG Lq cfg (trStep_ntq kJ hL64 (by omega)) hL20 (merkOK_ntq Lq kJ _) s

end AtS

/-! ## 6. Non-vacuity -/

section NonVac

/-- A one-entry group vector (`n = 0`, `q = 1`) with the empty claim passes. -/
theorem fx_gc : groupCheck 0 1 0 [[]] [Fp2.zero] [[Fp2.zero]] = none := by
  rw [groupCheck, if_neg (fun h => h rfl), if_neg (fun h => h rfl)]
  rfl

theorem fx_gc_len : ∀ v ∈ [[Fp2.zero]], v.length = 0 + 1 :=
  groupCheck_len 0 1 0 _ _ _ fx_gc (by decide) (by decide)

/-- A two-entry vector is refused. -/
theorem fx_gc_fail : groupCheck 0 1 0 [[]] [Fp2.zero] [[Fp2.zero, Fp2.zero]] ≠ none := by
  rw [groupCheck, if_pos (by decide)]
  exact Option.some_ne_none _

/-- Honest: `groupCheck` accepts a one-entry vector at `n + q = 1`, and its accepted vectors have that length;
control: a two-entry vector is refused (the length check is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (groupCheck 0 1 0 [[]] [Fp2.zero] [[Fp2.zero]] = none ∧ ∀ v ∈ [[Fp2.zero]], v.length = 0 + 1)
    ∧ groupCheck 0 1 0 [[]] [Fp2.zero] [[Fp2.zero, Fp2.zero]] ≠ none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, ⟨fx_gc, fx_gc_len⟩, fx_gc_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedSt
