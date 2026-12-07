/-
Shared trace, slot-cursor, witness-invariant, and site-extractor infrastructure for
`InstalledCover28Sealed`:
* `traceStateFrom`, `traceStateAt`, `traceStateAt_of_traceReachable`, `shieldReceipt_irrel_ready`
* `proveSlotCursor`, `proveSlotCursor_inv`, `proveLoop_first_error`, `proveLoop_pair_inv`
* `cfgAlgs`, `inInstanceV`, `outInstanceV`, head/opening helper lemmas (`maskFrom_ok`, `pcsFrom_ok_*`)
* `ShieldInstanceOk`, `HonestSampleDetOk`, `incAlphaBad_eq_true_iff`, `outcAlphaBad_eq_true_iff_chunk`
* `SiteExtractor`, `extractorFires`, `openingChallenges_to_sites`, `slotProve_cover_sites`,
  `incDefine_refuses_sites`, `blkDefine_refuses_sites`, `outcDefine_refuses_sites`

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28
import ZK60Formal.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
import ZK60Formal.HonestShieldU1SegRefusal
import ZK60Formal.HonestOpenFields
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.WriterShape
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace
open ZK60.Lib.SegmentRun.JHonest.CommitTotal
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal
open ZK60.Lib.SegmentRun.JHonest.PackTotal
open ZK60.Lib.SegmentRun.JHonest.FoldTotal
open ZK60.Lib.SegmentRun.JHonest.TowerTotal
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. Canonical trace-state extraction and `shieldReceipt` readiness irrelevance -/

/-- Step `NativeWiring.shieldPlan P` along a cursor list `cs` starting from `st`, returning
the unique state reached at target cursor `c`. -/
noncomputable def traceStateFrom (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    List Cursor → WireRun.RunState ProverTower.Committed → Cursor →
      Option (WireRun.RunState ProverTower.Committed)
  | [], _, _ => none
  | c' :: cs, st, c =>
    if c' = c then some st
    else
      match (NativeWiring.shieldPlan P).step c' s st with
      | .ok (st', _) => traceStateFrom P s cs st' c
      | .error () => none

/-- Canonical trace state at cursor `c` starting from `ReleaseRefusal.startOf P s t0`. -/
noncomputable def traceStateAt (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (c : Cursor) : Option (WireRun.RunState ProverTower.Committed) :=
  match ReleaseRefusal.startOf P s t0 with
  | none => none
  | some st0 => traceStateFrom P s JRunInterface.orderedCursors st0 c

private def cursorPos : Cursor → ℕ
  | .inC => 0
  | .block k => k.val + 1
  | .outC => blocks + 1
  | .done => blocks + 2

private theorem orderedCursors_split_pair :
    ∀ (c : Cursor), c ≠ .done → c.next ≠ .done →
      let pfx := JRunInterface.orderedCursors.take (cursorPos c)
      let rest := JRunInterface.orderedCursors.drop (cursorPos c + 2)
      JRunInterface.orderedCursors = pfx ++ c :: c.next :: rest ∧
        c ∉ pfx ∧ c.next ∉ pfx ∧ c ≠ c.next := by
  intro c hc hcn
  cases c with
  | inC => decide
  | outC => exact absurd rfl hcn
  | done => exact absurd rfl hc
  | block k =>
    revert hcn
    fin_cases k <;> decide

private theorem traceStateFrom_step_next (P : NativeWiring.ShieldInstance)
    (s : NativeWiring.NativeSample) :
    ∀ (pfx rest : List Cursor) (c₁ c₂ : Cursor)
      (stA st₁ st₂ : WireRun.RunState ProverTower.Committed) (f : Frame),
      c₁ ∉ pfx → c₂ ∉ pfx → c₁ ≠ c₂ →
      (NativeWiring.shieldPlan P).step c₁ s st₁ = .ok (st₂, f) →
      traceStateFrom P s (pfx ++ c₁ :: c₂ :: rest) stA c₁ = some st₁ →
      traceStateFrom P s (pfx ++ c₁ :: c₂ :: rest) stA c₂ = some st₂ := by
  intro pfx
  induction pfx with
  | nil =>
    intro rest c₁ c₂ stA st₁ st₂ f _ _ hne hstep hfrom
    simp only [List.nil_append, traceStateFrom, ↓reduceIte] at hfrom
    have hstEq : stA = st₁ := Option.some.inj hfrom
    subst hstEq
    simp only [List.nil_append, traceStateFrom, ite_eq_right hne, hstep, ↓reduceIte]
  | cons hd tl ih =>
    intro rest c₁ c₂ stA st₁ st₂ f hnin₁ hnin₂ hne hstep hfrom
    have hhd₁ : hd ≠ c₁ := fun h => hnin₁ (by simp [h])
    have hhd₂ : hd ≠ c₂ := fun h => hnin₂ (by simp [h])
    have hnin₁' : c₁ ∉ tl := fun h => hnin₁ (by simp [h])
    have hnin₂' : c₂ ∉ tl := fun h => hnin₂ (by simp [h])
    simp only [List.cons_append, traceStateFrom, ite_eq_right hhd₁] at hfrom
    simp only [List.cons_append, traceStateFrom, ite_eq_right hhd₂]
    cases hst : (NativeWiring.shieldPlan P).step hd s stA with
    | error e => rw [hst] at hfrom; cases hfrom
    | ok p =>
      rw [hst] at hfrom
      exact ih rest c₁ c₂ p.1 st₁ st₂ f hnin₁' hnin₂' hne hstep hfrom

/-- Any `TraceReachable P s t0 c st` with `c ≠ .done` is uniquely recovered by `traceStateAt P s t0 c = some st`. -/
theorem traceStateAt_of_traceReachable {P : NativeWiring.ShieldInstance} {s : NativeWiring.NativeSample}
    {t0 : Tr} : ∀ {c : Cursor} {st : WireRun.RunState ProverTower.Committed},
    c ≠ .done → TraceReachable P s t0 c st → traceStateAt P s t0 c = some st := by
  have hRec : ∀ {c : Cursor} {st : WireRun.RunState ProverTower.Committed},
      TraceReachable P s t0 c st →
      ∃ st0, ReleaseRefusal.startOf P s t0 = some st0 ∧
        (c ≠ .done → traceStateFrom P s JRunInterface.orderedCursors st0 c = some st) := by
    intro c st htr
    induction htr with
    | @start st0 hst0 =>
      refine ⟨st0, hst0, fun _ => ?_⟩
      change traceStateFrom P s (.inC :: _) st0 .inC = some st0
      simp [traceStateFrom]
    | @step c₁ c₂ st₁ st₂ f hne₁ hcEq htr₁ hstep₁ ih =>
      obtain ⟨st0, hst0, hfrom₁⟩ := ih
      refine ⟨st0, hst0, fun hne₂ => ?_⟩
      subst hcEq
      obtain ⟨heq, hnin₁, hnin₂, hne⟩ := orderedCursors_split_pair c₁ hne₁ hne₂
      rw [heq]
      exact traceStateFrom_step_next P s _ _ c₁ c₁.next st0 st₁ st₂ f hnin₁ hnin₂ hne hstep₁
        (by rw [← heq]; exact hfrom₁ hne₁)
  intro c st hne htr
  obtain ⟨st0, hst0, hfrom⟩ := hRec htr
  unfold traceStateAt
  rw [hst0]
  exact hfrom hne

/-- Concrete witness that `traceStateAt` returns `some st0` at `.inC` for any `JointCoinsOk` sample. -/
theorem traceStateAt_inC_of_start {P : NativeWiring.ShieldInstance} {s : NativeWiring.NativeSample}
    {t0 : Tr} (hcoins : JointCoinsOk s) :
    ∃ st0, ReleaseRefusal.startOf P s t0 = some st0 ∧ traceStateAt P s t0 .inC = some st0 := by
  obtain ⟨st0, hst0, _⟩ := startOf_total P s t0 hcoins
  exact ⟨st0, hst0, traceStateAt_of_traceReachable (by decide) (TraceReachable.start hst0)⟩

private theorem runTrace_step_congr {Ω St Frame Θ₁ Θ₂ : Type} (ω : Ω) :
    ∀ (l₁ : List (TracedSegment Ω St Frame Θ₁)) (l₂ : List (TracedSegment Ω St Frame Θ₂)) (st : St),
      l₁.map TracedSegment.step = l₂.map TracedSegment.step →
      runTrace ω l₁ st = runTrace ω l₂ st := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ st hmap
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons a₁ tl₁ ih =>
    intro l₂ st hmap
    cases l₂ with
    | nil => simp at hmap
    | cons a₂ tl₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hstep, htl⟩
      simp only [runTrace]
      rw [hstep]
      cases a₂.step ω st with
      | error _ => rfl
      | ok p => exact congrArg (Trace.next st p.2) (ih tl₂ p.1 htl)

private theorem drive_irrel_ready {Θ₁ Θ₂ : Type}
    (P : NativeWiring.ShieldInstance)
    (L₁ : (c : Cursor) → WireRun.LocalReady Θ₁ (NativeWiring.shieldPlan P) c)
    (L₂ : (c : Cursor) → WireRun.LocalReady Θ₂ (NativeWiring.shieldPlan P) c)
    (s : NativeWiring.NativeSample) (st0 : WireRun.RunState ProverTower.Committed) :
    WireRun.drive (NativeWiring.shieldPlan P) L₁ s st0 =
      WireRun.drive (NativeWiring.shieldPlan P) L₂ s st0 := by
  unfold WireRun.drive
  have hmap :
      (ScheduledTrace.scheduledParts fun c => WireRun.part (NativeWiring.shieldPlan P) c (L₁ c)).map
          TracedSegment.step =
        (ScheduledTrace.scheduledParts fun c => WireRun.part (NativeWiring.shieldPlan P) c (L₂ c)).map
          TracedSegment.step := by
    unfold ScheduledTrace.scheduledParts
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    rfl
  rw [runTrace_step_congr s _ _ st0 hmap]

/-- `WireVerify.shieldReceipt` is completely independent of the `LocalReady` certificate bundle `L`. -/
theorem shieldReceipt_irrel_ready {PB Θ₁ Θ₂ : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L₁ : (c : Cursor) → WireRun.LocalReady Θ₁ (NativeWiring.shieldPlan P) c)
    (L₂ : (c : Cursor) → WireRun.LocalReady Θ₂ (NativeWiring.shieldPlan P) c)
    (s : NativeWiring.NativeSample) :
    WireVerify.shieldReceipt P R L₁ s = WireVerify.shieldReceipt P R L₂ s := by
  have htr : ∀ t, NativeWiring.shieldTrace P L₁ s t = NativeWiring.shieldTrace P L₂ s t := by
    intro t
    have hdrv : WireRun.drive (NativeWiring.shieldPlan P) L₁ s = WireRun.drive (NativeWiring.shieldPlan P) L₂ s :=
      funext (drive_irrel_ready P L₁ L₂ s)
    change Option.map (WireRun.drive (NativeWiring.shieldPlan P) L₁ s)
        (InstalledProducer.start (NativeWiring.algorithms (NativeWiring.shieldConfig P) shdP_U shdP_hbij) s t.state t
          s.prepared s.unusedJoint) =
      Option.map (WireRun.drive (NativeWiring.shieldPlan P) L₂ s)
        (InstalledProducer.start (NativeWiring.algorithms (NativeWiring.shieldConfig P) shdP_U shdP_hbij) s t.state t
          s.prepared s.unusedJoint)
    rw [hdrv]
  unfold WireVerify.shieldReceipt
  cases R.entry.transcript with
  | none => rfl
  | some t => dsimp only; rw [htr t]

/-! ## 2. Transcript, slot-cursor, and `checkOpening` squeeze-site extractors -/

def squeezeIn (t : Tr) : HIn :=
  ⟨t.key, squeezeMsg t.state t.counter⟩

def drawTrAt (H : HIn → Dig) (t : Tr) (j : ℕ) : Tr :=
  (Tr.challengeFp2Vec H t j).2

theorem drawAt_eq_squeeze (H : HIn → Dig) (t : Tr) (j : ℕ) :
    HonestOpen.drawAt H t j = challengeFp2Of (H (squeezeIn (drawTrAt H t j))) := rfl

theorem challengeFp2Vec_getD_eq_squeeze (H : HIn → Dig) (n j : ℕ) (t : Tr) (hj : j < n) :
    (Tr.challengeFp2Vec H t n).1.getD j Fp2.zero =
      challengeFp2Of (H (squeezeIn (drawTrAt H t j))) :=
  HonestOracle.challengeFp2Vec_getD H n j t hj

theorem scProve_rounds_length (H : HIn → Dig) (n : ℕ) (p : WProver n) (t : Tr) :
    (scProve H n p t).1.length = n :=
  HonestClassify.scProve_length H n p t

def scChalTrAt (H : HIn → Dig) : List (List Fp2) → Tr → ℕ → Option Tr
  | [], _, _ => none
  | s :: _, t, 0 => some (Tr.absorbFp2 H t scLabel s)
  | s :: ss, t, j + 1 =>
    let rt := Tr.challengeFp2 H (Tr.absorbFp2 H t scLabel s)
    scChalTrAt H ss rt.2 j

theorem scChal_getD_eq_squeeze (H : HIn → Dig) :
    ∀ (rounds : List (List Fp2)) (t : Tr) (j : ℕ),
      j < rounds.length →
      ∃ tr', scChalTrAt H rounds t j = some tr' ∧
        (scChal H rounds t).1.getD j Fp2.zero = challengeFp2Of (H (squeezeIn tr')) := by
  intro rounds
  induction rounds with
  | nil => intro _ _ hj; simp at hj
  | cons s ss ih =>
    intro t j hj
    cases j with
    | zero =>
      refine ⟨Tr.absorbFp2 H t scLabel s, rfl, ?_⟩
      simp [scChal, Tr.challengeFp2, Tr.squeeze, squeezeIn]
    | succ j' =>
      simp only [List.length_cons] at hj
      obtain ⟨tr', htr', hget⟩ := ih (Tr.challengeFp2 H (Tr.absorbFp2 H t scLabel s)).2 j' (by omega)
      refine ⟨tr', htr', ?_⟩
      simpa [scChal, scChal._f] using hget

def proveSlotCursor (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2) :
    ℕ → ℕ → OwnedSchedule.SlotCursor → Option OwnedSchedule.SlotCursor
  | 0, _, cur => some cur
  | i + 1, s, cur =>
    match OwnedSchedule.advance H P elog sel D prepared stage b g a s cur with
    | .ok (_, cur') => proveSlotCursor H P elog sel D prepared stage b g a i (s + 1) cur'
    | .error () => none

theorem proveSlotCursor_complete_eq (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2) :
    ∀ (n s : ℕ) (cur0 curEnd : OwnedSchedule.SlotCursor) (slots : List SlotProof),
      OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n s cur0 = .ok (slots, curEnd) →
      proveSlotCursor H P elog sel D prepared stage b g a n s cur0 = some curEnd := by
  intro n
  induction n with
  | zero =>
    intro s cur0 curEnd slots h
    simp only [OwnedSchedule.proveLoop] at h
    have heq := (Prod.mk.inj (Except.ok.inj h)).2
    simp [proveSlotCursor, heq]
  | succ n ih =>
    intro s cur0 curEnd slots h
    change (OwnedSchedule.advance H P elog sel D prepared stage b g a s cur0 >>= fun p1 =>
      OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n (s + 1) p1.2 >>= fun p2 =>
      .ok (p1.1 :: p2.1, p2.2)) = .ok (slots, curEnd) at h
    cases hadv : OwnedSchedule.advance H P elog sel D prepared stage b g a s cur0 with
    | error e => rw [hadv] at h; cases h
    | ok p1 =>
      rw [hadv] at h
      simp only [Bind.bind, Except.bind] at h
      cases hloop : OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n (s + 1) p1.2 with
      | error e => rw [hloop] at h; cases h
      | ok p2 =>
        rw [hloop] at h
        have hEnd : p2.2 = curEnd := (Prod.mk.inj (Except.ok.inj h)).2
        rw [proveSlotCursor, hadv]
        exact ih (s + 1) p1.2 curEnd p2.1 (by rw [← hEnd]; exact hloop)

private theorem scheduledSlotTakes_succ_add (sel : ℕ → Option Lane) :
    ∀ i s, OwnedSchedule.scheduledSlotTakes sel (i + 1) s =
      (if (sel s).isSome = true then 1 else 0) + OwnedSchedule.scheduledSlotTakes sel i (s + 1)
  | _, _ => rfl

private theorem slotProve_inv (H : HIn → Dig) (Q : BlockParams) (D : SlotData Q) (s : ℕ)
    (hist : Hist) (acc : Block.Acc) (t : Tr)
    (sp : SlotProof) (r : SlotRec) (acc' : Block.Acc) (t' : Tr)
    (h : HonestClassify.slotProve H Q D s hist acc t = .ok (sp, r, acc', t')) :
    acc'.cs.length = acc.cs.length + 1 ∧
      acc'.scalars.length = acc.scalars.length + 1 ∧
      (∀ x ∈ r.draws, x.Canon) := by
  unfold HonestClassify.slotProve at h
  cases hdef : Q.define s hist (Tr.challengeFp2Vec H t (Q.draws s)).1 with
  | error _ => rw [hdef] at h; cases h
  | ok df =>
    rw [hdef] at h; dsimp only at h
    cases hsc : (slotC H Q s t).isZero
    · rw [hsc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hdrop : ((List.drop (slotShape Q s).1 (slotRho H Q D s hist acc t df)).any fun x =>
          x.isZero || decide (x = Fp2.one))
      · rw [hdrop] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h1 : slotDefChecks Q s acc df with
        | error _ => rw [h1] at h; cases h
        | ok _ =>
          rw [h1] at h; dsimp only at h
          cases h2 : hostedSum acc.scalars (slotSP H Q D s hist acc t df).scalar df.hosted with
          | error _ => rw [h2] at h; cases h
          | ok _ =>
            rw [h2] at h; dsimp only at h
            cases h3 : tabVals (oneMinusProd (List.drop (slotShape Q s).1 (slotRho H Q D s hist acc t df)))
                (List.take (slotShape Q s).1 (slotRho H Q D s hist acc t df))
                (slotSP H Q D s hist acc t df).terms df.tabs 0 with
            | error _ => rw [h3] at h; cases h
            | ok vals =>
              rw [h3] at h; dsimp only at h
              have hok := Except.ok.inj h
              have hrEq := (Prod.mk.inj (Prod.mk.inj hok).2).1
              have haccEq := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hok).2).2).1
              rw [← hrEq, ← haccEq]
              refine ⟨by simp [slotAcc], by simp [slotAcc], fun x hx => chalVec_canon H (Q.draws s) t x hx⟩
      · rw [hdrop] at h; simp only [↓reduceIte] at h; cases h
    · rw [hsc] at h; simp only [↓reduceIte] at h; cases h

private theorem jStSlotProve_inv (H : HIn → Dig) (Q : BlockParams) (D : SlotData Q)
    (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Block.Acc) (t : Tr)
    (res : SlotProof × SlotRec × Block.Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H Q D sel s hist acc t = .ok res) :
    res.2.2.1.cs.length = acc.cs.length + 1 ∧
      res.2.2.1.scalars.length = acc.scalars.length + 1 ∧
      (∀ x ∈ res.2.1.draws, x.Canon) := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · cases hsp : HonestClassify.slotProve H Q D s hist acc t with
    | error _ => rw [hsp] at h; cases h
    | ok p =>
      rw [hsp] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · have hok := Except.ok.inj h
          rw [← hok]
          exact slotProve_inv H Q D s hist acc t p.1 p.2.1 p.2.2.1 p.2.2.2 hsp

private theorem censusPush_inv (c : Census) (st : Stage) (ln : Lane) (t : TermClaim) (c' : Census)
    (hc : CensusInv c) (hp : censusPush c st ln t = some c') : CensusInv c' := by
  unfold censusPush at hp
  cases hst : st.site ln with
  | none => rw [hst] at hp; cases hp
  | some s =>
    rw [hst] at hp
    dsimp only at hp
    split_ifs at hp with hok
    · have hc' := Option.some.inj hp
      subst hc'
      intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · simpa [List.getElem_append_left hlt] using hc j hlt
      · simpa [List.getElem_append_right (le_refl _)] using hok

private theorem pushAll_inv (c : Census) (st : Stage) (recs : List (Lane × TermClaim)) (c' : Census)
    (hc : CensusInv c) (hp : pushAll c st recs = some c') : CensusInv c' := by
  induction recs generalizing c with
  | nil => simp only [pushAll, List.foldlM_nil, Option.pure_def, Option.some.injEq] at hp; exact hp ▸ hc
  | cons hd tl ih =>
    simp only [pushAll, List.foldlM_cons, Option.bind_eq_bind] at hp
    cases h1 : censusPush c st hd.1 hd.2 with
    | none => rw [h1] at hp; cases hp
    | some mid =>
      rw [h1] at hp
      exact ih mid (censusPush_inv c st hd.1 hd.2 mid hc h1) hp

theorem livePairs_take_spec {pairs : LivePairs} {stage : Stage} {lane : Lane} {tk : Fp2 × LivePairs}
    (h : pairs.take stage lane = some tk) : stage.site lane = some pairs.next ∧ pairs.next < sites := by
  unfold LivePairs.take pairTake at h
  cases hs : stage.site lane with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, Bind.bind, Option.bind] at h
    split_ifs at h with heq
    exact ⟨congrArg some heq, heq ▸ site_lt hs⟩

section OwnedSlotInv
open private orRefuse from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot

private theorem proveFromPrepared_inv (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (lane : Lane) (s : ℕ) (hist : Hist) (acc : Block.Acc) (t : Tr)
    (pairs : LivePairs) (census : Census) (out : OwnedSlot.OwnedRun)
    (hinv : CensusInv census)
    (hpr : OwnedSlot.proveFromPrepared H (StageV.atLog P (elog s)) (D s) prepared stage lane s
      hist acc t pairs census = .ok out) :
    CensusInv out.census ∧ out.slot.2.2.1.cs.length = acc.cs.length + 1 ∧
      out.slot.2.2.1.scalars.length = acc.scalars.length + 1 ∧
      (∀ x ∈ out.slot.2.1.draws, Fp2.Canon x) := by
  unfold OwnedSlot.proveFromPrepared OwnedSlot.proveOwnedSlot orRefuse at hpr
  cases htk : pairs.take stage lane
  · rw [htk] at hpr; cases hpr
  · rename_i pr
    simp only [htk, Bind.bind, Except.bind] at hpr
    cases hjs : jStSlotProve H (StageV.atLog P (elog s))
        (OwnedSlot.ownSlotData (StageV.atLog P (elog s)) (D s) lane
          (OwnedSlot.sourcePlane prepared pairs.next) pr.1)
        (some lane) s hist acc t with
    | error _ => rw [hjs] at hpr; cases hpr
    | ok r =>
      rw [hjs] at hpr; dsimp only at hpr
      cases hck : OwnedSlot.checkSelected (StageV.atLog P (elog s))
          (OwnedSlot.sourcePlane prepared pairs.next) pr.1 lane s hist r with
      | error _ => rw [hck] at hpr; cases hpr
      | ok checked =>
        rw [hck] at hpr; dsimp only at hpr
        cases hpush : pushAll census stage r.2.2.2.1 with
        | none => rw [hpush] at hpr; cases hpr
        | some cen' =>
          rw [hpush] at hpr; dsimp only at hpr
          have hout := Except.ok.inj hpr
          rw [← hout]
          have hinvJ := jStSlotProve_inv H _ _ _ _ _ _ _ r hjs
          exact ⟨pushAll_inv census stage r.2.2.2.1 cen' hinv hpush, hinvJ⟩

private theorem advance_censusInv (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2) (s : ℕ)
    (cur cur' : OwnedSchedule.SlotCursor) (sp : SlotProof)
    (hag : cur.pairs.agrees prepared) (hlen : cur.pairs.next = cur.census.length) (hinv : CensusInv cur.census)
    (hrc : ∀ r ∈ cur.recs, ∀ x ∈ r.draws, x.Canon)
    (hadv : OwnedSchedule.advance H P elog sel D prepared stage b g a s cur = .ok (sp, cur')) :
    cur'.pairs.agrees prepared ∧ cur'.pairs.next = cur'.census.length ∧
      CensusInv cur'.census ∧ cur'.pairs.next = cur.pairs.next + (if (sel s).isSome = true then 1 else 0) ∧
      cur'.acc.cs.length = cur.acc.cs.length + 1 ∧
      cur'.acc.scalars.length = cur.acc.scalars.length + 1 ∧
      (∀ r ∈ cur'.recs, ∀ x ∈ r.draws, x.Canon) := by
  have hpc := OwnedSchedule.advance_pairCounts H P elog sel D prepared stage b g a s cur cur' sp hag hlen hadv
  refine ⟨hpc.1, hpc.2.1, ?_, hpc.2.2, ?_⟩
  · unfold OwnedSchedule.advance at hadv
    cases hsel : sel s with
    | none =>
      simp only [hsel, Except.map] at hadv
      cases hj : jStSlotProve H (StageV.atLog P (elog s)) (D s Fp2.zero) none s
          (histOf b g a cur.recs) cur.acc cur.tr with
      | error _ => rw [hj] at hadv; cases hadv
      | ok r =>
        rw [hj] at hadv
        have hcur' := (Prod.mk.inj (Except.ok.inj hadv)).2
        rw [← hcur']
        exact hinv
    | some lane =>
      simp only [hsel, Except.map] at hadv
      cases hpr : OwnedSlot.proveFromPrepared H (StageV.atLog P (elog s)) (D s) prepared stage lane s
          (histOf b g a cur.recs) cur.acc cur.tr cur.pairs cur.census with
      | error _ => rw [hpr] at hadv; cases hadv
      | ok out =>
        rw [hpr] at hadv
        have hcur' := (Prod.mk.inj (Except.ok.inj hadv)).2
        rw [← hcur']
        exact (proveFromPrepared_inv H P elog D prepared stage lane s _ cur.acc cur.tr cur.pairs cur.census out hinv hpr).1
  · unfold OwnedSchedule.advance at hadv
    cases hsel : sel s with
    | none =>
      simp only [hsel, Except.map] at hadv
      cases hj : jStSlotProve H (StageV.atLog P (elog s)) (D s Fp2.zero) none s
          (histOf b g a cur.recs) cur.acc cur.tr with
      | error _ => rw [hj] at hadv; cases hadv
      | ok r =>
        rw [hj] at hadv
        have hcur' := (Prod.mk.inj (Except.ok.inj hadv)).2
        rw [← hcur']
        have hinvJ := jStSlotProve_inv H _ _ _ _ _ _ _ r hj
        refine ⟨hinvJ.1, hinvJ.2.1, fun rec hrec => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hrec
        rcases hrec with hmem | rfl
        · exact hrc rec hmem
        · exact hinvJ.2.2
    | some lane =>
      simp only [hsel, Except.map] at hadv
      cases hpr : OwnedSlot.proveFromPrepared H (StageV.atLog P (elog s)) (D s) prepared stage lane s
          (histOf b g a cur.recs) cur.acc cur.tr cur.pairs cur.census with
      | error _ => rw [hpr] at hadv; cases hadv
      | ok out =>
        rw [hpr] at hadv
        have hcur' := (Prod.mk.inj (Except.ok.inj hadv)).2
        rw [← hcur']
        have hinvP := proveFromPrepared_inv H P elog D prepared stage lane s _ cur.acc cur.tr cur.pairs cur.census out hinv hpr
        refine ⟨hinvP.2.1, hinvP.2.2.1, fun rec hrec => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hrec
        rcases hrec with hmem | rfl
        · exact hrc rec hmem
        · exact hinvP.2.2.2

end OwnedSlotInv

theorem proveSlotCursor_inv (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2) :
    ∀ (i s : ℕ) (cur0 cur : OwnedSchedule.SlotCursor),
      cur0.pairs.agrees prepared →
      cur0.pairs.next = cur0.census.length →
      CensusInv cur0.census →
      (∀ r ∈ cur0.recs, ∀ x ∈ r.draws, x.Canon) →
      proveSlotCursor H P elog sel D prepared stage b g a i s cur0 = some cur →
      cur.acc.cs.length = cur0.acc.cs.length + i ∧
        cur.acc.scalars.length = cur0.acc.scalars.length + i ∧
        (∀ r ∈ cur.recs, ∀ x ∈ r.draws, x.Canon) := by
  intro i
  induction i with
  | zero =>
    intro s cur0 cur _ _ _ hrc h
    simp only [proveSlotCursor, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, hrc⟩
  | succ i ih =>
    intro s cur0 cur hag hlen hinv hrc h
    unfold proveSlotCursor at h
    cases hadv : OwnedSchedule.advance H P elog sel D prepared stage b g a s cur0 with
    | error _ => rw [hadv] at h; cases h
    | ok p =>
      rw [hadv] at h
      have hpres := advance_censusInv H P elog sel D prepared stage b g a s cur0 p.2 p.1 hag hlen hinv hrc hadv
      obtain ⟨hcs, hsc, hrc'⟩ := ih (s + 1) p.2 cur hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.2.2.2 h
      refine ⟨by omega, by omega, hrc'⟩

theorem proveLoop_first_error (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2) :
    ∀ (n s : ℕ) (cur0 : OwnedSchedule.SlotCursor),
      cur0.pairs.agrees prepared →
      cur0.pairs.next = cur0.census.length →
      CensusInv cur0.census →
      (∀ r ∈ cur0.recs, ∀ x ∈ r.draws, x.Canon) →
      OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n s cur0 = .error () →
      ∃ i < n, ∃ cur,
        proveSlotCursor H P elog sel D prepared stage b g a i s cur0 = some cur ∧
        cur.pairs.agrees prepared ∧ cur.pairs.next = cur.census.length ∧ CensusInv cur.census ∧
        cur.pairs.next = cur0.pairs.next + OwnedSchedule.scheduledSlotTakes sel i s ∧
        cur.acc.cs.length = cur0.acc.cs.length + i ∧
        cur.acc.scalars.length = cur0.acc.scalars.length + i ∧
        (∀ r ∈ cur.recs, ∀ x ∈ r.draws, x.Canon) ∧
        OwnedSchedule.advance H P elog sel D prepared stage b g a (s + i) cur = .error () := by
  intro n
  induction n with
  | zero =>
    intro s cur0 _ _ _ _ h
    simp [OwnedSchedule.proveLoop] at h
  | succ n ih =>
    intro s cur0 hag hlen hinv hrc h
    change (OwnedSchedule.advance H P elog sel D prepared stage b g a s cur0 >>= fun p1 =>
      OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n (s + 1) p1.2 >>= fun p2 =>
      .ok (p1.1 :: p2.1, p2.2)) = .error () at h
    cases hadv : OwnedSchedule.advance H P elog sel D prepared stage b g a s cur0 with
    | error e =>
      cases e
      exact ⟨0, Nat.zero_lt_succ n, cur0, rfl, hag, hlen, hinv,
        by simp [OwnedSchedule.scheduledSlotTakes], rfl, rfl, hrc, hadv⟩
    | ok p1 =>
      rw [hadv] at h
      simp only [Bind.bind, Except.bind] at h
      cases hloop : OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n (s + 1) p1.2 with
      | ok p2 => rw [hloop] at h; cases h
      | error e =>
        cases e
        have hpres := advance_censusInv H P elog sel D prepared stage b g a s cur0 p1.2 p1.1 hag hlen hinv hrc hadv
        obtain ⟨i, hi, cur, hcur, hag', hlen', hinv', htake', hcs', hsc', hrc', hadv'⟩ :=
          ih (s + 1) p1.2 hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.2.2.2 hloop
        refine ⟨i + 1, Nat.succ_lt_succ hi, cur, ?_, hag', hlen', hinv', ?_, by omega, by omega, hrc', ?_⟩
        · simp [proveSlotCursor, hadv, hcur]
        · rw [htake', hpres.2.2.2.1, scheduledSlotTakes_succ_add]; omega
        · rw [show s + (i + 1) = (s + 1) + i by omega]; exact hadv'

theorem proveLoop_pair_inv (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2) :
    ∀ (n s : ℕ) (cur0 cur1 : OwnedSchedule.SlotCursor) (slots : List SlotProof),
      cur0.pairs.agrees prepared →
      cur0.pairs.next = cur0.census.length →
      CensusInv cur0.census →
      OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n s cur0 = .ok (slots, cur1) →
      cur1.pairs.next = cur0.pairs.next + OwnedSchedule.scheduledSlotTakes sel n s ∧
        cur1.pairs.next = cur1.census.length ∧ CensusInv cur1.census := by
  intro n
  induction n with
  | zero =>
    intro s cur0 cur1 slots hag hlen hinv h
    simp only [OwnedSchedule.proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨by simp [OwnedSchedule.scheduledSlotTakes], hlen, hinv⟩
  | succ n ih =>
    intro s cur0 cur1 slots hag hlen hinv h
    change (OwnedSchedule.advance H P elog sel D prepared stage b g a s cur0 >>= fun p1 =>
      OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n (s + 1) p1.2 >>= fun p2 =>
      .ok (p1.1 :: p2.1, p2.2)) = .ok (slots, cur1) at h
    cases hadv : OwnedSchedule.advance H P elog sel D prepared stage b g a s cur0 with
    | error _ => rw [hadv] at h; cases h
    | ok p1 =>
      rw [hadv] at h
      simp only [Bind.bind, Except.bind] at h
      cases hloop : OwnedSchedule.proveLoop H P elog sel D prepared stage b g a n (s + 1) p1.2 with
      | error _ => rw [hloop] at h; cases h
      | ok p2 =>
        rw [hloop] at h
        have hEnd : p2.2 = cur1 := (Prod.mk.inj (Except.ok.inj h)).2
        have hpc := OwnedSchedule.advance_pairCounts H P elog sel D prepared stage b g a s cur0 p1.2 p1.1 hag hlen hadv
        have hinv1 : CensusInv p1.2.census := by
          unfold OwnedSchedule.advance at hadv
          cases hsel : sel s with
          | none =>
            simp only [hsel, Except.map] at hadv
            cases hj : jStSlotProve H _ _ none s _ cur0.acc cur0.tr with
            | error _ => rw [hj] at hadv; cases hadv
            | ok r =>
              rw [hj] at hadv
              have := (Prod.mk.inj (Except.ok.inj hadv)).2; rw [← this]; exact hinv
          | some lane =>
            simp only [hsel, Except.map] at hadv
            cases hpr : OwnedSlot.proveFromPrepared H _ _ prepared stage lane s _ cur0.acc cur0.tr cur0.pairs cur0.census with
            | error _ => rw [hpr] at hadv; cases hadv
            | ok out =>
              rw [hpr] at hadv
              have := (Prod.mk.inj (Except.ok.inj hadv)).2; rw [← this]
              exact (proveFromPrepared_inv H P elog D prepared stage lane s _ cur0.acc cur0.tr cur0.pairs cur0.census out hinv hpr).1
        obtain ⟨htake, hlen', hinv'⟩ := ih (s + 1) p1.2 cur1 p2.1 hpc.1 hpc.2.1 hinv1 (by rw [← hEnd]; exact hloop)
        refine ⟨?_, hlen', hinv'⟩
        rw [htake, hpc.2.2, scheduledSlotTakes_succ_add]; omega

/-! ### Stage/Block transcript and cursor extractors -/

noncomputable def cfgAlgs (P : NativeWiring.ShieldInstance) :=
  NativeWiring.algorithms (NativeWiring.shieldConfig P) shdP_U shdP_hbij

noncomputable def inInstanceV (P : NativeWiring.ShieldInstance) : IncV :=
  (cfgAlgs P).input

noncomputable def outInstanceV (P : NativeWiring.ShieldInstance) : OutcV :=
  (cfgAlgs P).output

theorem inV_pcsVerify_a (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).pcsVerify P.H .a =
      fun root cl o t => StageV.pcsAt P.stageTag 12 2 256 P.H root (inInstanceV P).lay.aRows cl o t := rfl

theorem inV_pcsVerify_h (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).pcsVerify P.H .h =
      fun root cl o t => StageV.pcsAt P.stageTag 12 2 256 P.H root (inInstanceV P).lay.hRows cl o t := rfl

theorem inV_epVerify (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).epVerify P.H =
      fun root cl o t => StageV.pcsAt P.stageTag 8 3 256 P.H root (inInstanceV P).geo.epRows cl o t := rfl

theorem outV_pcsVerify_a (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).pcsVerify P.H .a =
      fun root cl o t => StageV.pcsAt P.stageTag 12 2 256 P.H root (outInstanceV P).lay.aRows cl o t := rfl

theorem outV_pcsVerify_h (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).pcsVerify P.H .h =
      fun root cl o t => StageV.pcsAt P.stageTag 12 2 256 P.H root (outInstanceV P).lay.hRows cl o t := rfl

theorem inV_maskVerify (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).maskVerify = maskField P.stageTag 4 := rfl

theorem outV_maskVerify (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).maskVerify = maskField P.stageTag 8 := rfl

theorem in_head_m (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) tr).m =
      rootOf P.H P.stageTag 12 (mTab 4 (cosetPt (rootFp 12)) s.input.m) := by
  unfold jIncSlotHead cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig; rfl

theorem in_head_a (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) tr).a =
      rootOf P.H P.stageTag 14 s.input.a := by
  unfold jIncSlotHead cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig; rfl

theorem in_head_h (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) tr).h =
      rootOf P.H P.stageTag 14
        (s.input.h (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) tr).draws) := by
  unfold jIncSlotHead cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig; rfl

theorem out_head_m (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) tr).m =
      rootOf P.H P.stageTag 12 (mTab 8 (cosetPt (rootFp 12)) s.output.m) := by
  unfold jOutcSlotHead cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig; rfl

theorem out_head_a (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) tr).a =
      rootOf P.H P.stageTag 14 s.output.a := by
  unfold jOutcSlotHead cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig; rfl

theorem out_head_h (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) tr).h =
      rootOf P.H P.stageTag 14
        (s.output.h (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) tr).draws) := by
  unfold jOutcSlotHead cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig; rfl

theorem maskFrom_ok (H : HIn → Dig) (tag : MTag) (nSlots : ℕ) (w : HonestOpen.MTable)
    (root : Dig) (fs : List Block.MaskFunctional) (tr : Tr)
    (hroot : root = rootOf H tag 12 (mTab nSlots (cosetPt (rootFp 12)) w)) :
    OpeningBackends.maskFrom H tag shdP_U shdP_hbij nSlots w root fs tr =
      .ok (bMask H tag shdP_U shdP_hbij w nSlots fs tr).1 := by
  subst hroot
  unfold OpeningBackends.maskFrom OpeningBackends.maskRootOf
  rw [ite_eq_right (not_not.mpr rfl)]

theorem pcsFrom_ok_14 (H : HIn → Dig) (tag : MTag) (T : HonestOpen.Table)
    (root : Dig) (cl : List Block.ZClaim) (tr : Tr)
    (hroot : root = rootOf H tag 14 T) :
    OpeningBackends.pcsFrom H tag ⟨12, 14, 256⟩ T root cl tr =
      .ok (bOpen H tag ⟨12, 2 ^ 2, 256, 256⟩ 14 T cl tr).1 := by
  subst hroot
  unfold OpeningBackends.pcsFrom
  rw [ite_eq_right (not_or.mpr ⟨by decide, not_not.mpr rfl⟩)]; rfl

theorem pcsFrom_ok_11 (H : HIn → Dig) (tag : MTag) (T : HonestOpen.Table)
    (root : Dig) (cl : List Block.ZClaim) (tr : Tr)
    (hroot : root = rootOf H tag 11 T) :
    OpeningBackends.pcsFrom H tag ⟨8, 11, 256⟩ T root cl tr =
      .ok (bOpen H tag ⟨8, 2 ^ 3, 256, 256⟩ 11 T cl tr).1 := by
  subst hroot
  unfold OpeningBackends.pcsFrom
  rw [ite_eq_right (not_or.mpr ⟨by decide, not_not.mpr rfl⟩)]; rfl

/-! ## 3. Genuine structural & witness-honesty predicates (`ShieldInstanceOk`, `HonestSampleDetOk`) -/

/-- Genuine structural admissibility of a `ShieldInstance` (zero mention of refusal/error/probability). -/
structure ShieldInstanceOk (P : NativeWiring.ShieldInstance) : Prop where
  hR : ShieldU1Run P.statement
  hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid
  hIn : P.statement.inp.Valid
  hOut : P.statement.out.Valid
  hV : P.statement.inp.V = 131072
  hInRow : P.inRow = 32 ∧ P.ioIn = 34 ∨ P.inRow = 34 ∧ P.ioIn = 32
  hIoOut : P.ioOut = 32 ∧ P.ioIn = 34 ∨ P.ioOut = 34 ∧ P.ioIn = 32
  hOutRow : P.ioOut = 32 ∧ P.outRow = 34 ∨ P.ioOut = 34 ∧ P.outRow = 32
  hEmbFold : P.embeddingFold = embFoldL P.statement.inp

/-- Genuine deterministic witness, table, polynomial-sumcheck, commitment, and wire-packing
invariants for `(P, t0, s)` (zero mention of `shieldPlan`, `step`, `shieldReceipt`, `.error`,
`fires`, `j8SiteBound`, `εcTarget`, or any probability bound). -/
structure HonestSampleDetOk (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) : Prop where
  hCoins : JointCoinsOk s
  hInA : TableOk s.input.a
  hInH : ∀ ch, TableOk (s.input.h ch)
  hTok : TableOk s.token
  hOutA : TableOk s.output.a
  hOutH : ∀ ch, TableOk (s.output.h ch)
  hInARows : s.input.a.rows.length = (inInstanceV P).lay.aRows
  hInHRows : ∀ ch, (s.input.h ch).rows.length = (inInstanceV P).lay.hRows
  hTokRows : s.token.rows.length = (inInstanceV P).geo.epRows
  hOutARows : s.output.a.rows.length = (outInstanceV P).lay.aRows
  hOutHRows : ∀ ch, (s.output.h ch).rows.length = (outInstanceV P).lay.hRows
  hTokenRoot : P.tokenRoot = HonestOpen.rootOf P.H P.stageTag 11 s.token
  hInMHonest : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.input.m 4
  hInAHonest : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.input.a
  hInHHonest : ∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (s.input.h ch)
  hTokHonest : ColsHonest shdP_U (lagK 8 (by norm_num)) 256 (cosetPt (rootFp 11)) (2 ^ 8 * 2 ^ 3) s.token
  hOutMHonest : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.output.m 8
  hOutAHonest : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.output.a
  hOutHHonest : ∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (s.output.h ch)
  hBlkMHonest : ∀ k : Fin blocks, MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) (s.middle k).mask 23
  -- Deterministic IN-C slot/opening/wire witness consistency:
  hInDet : ∀ (tr0 : Tr) (pairs : LivePairs) (census : Census) (bind srcRoot : Dig),
    tr0.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .inC →
    pairs.next = census.length → CensusInv census →
    let vi := inInstanceV P
    let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (jBindRootC P.H P.statementDigest bind srcRoot tr0)
    let bp := vi.bp (incCtx vi.pub head.draws)
    let cur0 := OwnedSchedule.slotStart head pairs census
    (∀ i < 4, 1 ≤ slotD (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)) i ∧
        slotD (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)) i < gP) ∧
    OwnedSchedule.LoopArithmetic P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero shdP_U 4 0 cur0 ∧
    (∀ i < 4, ∀ cur, proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i 0 cur0 = some cur →
      jStRoute P.H (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)) (jIncSel i) i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.tr = .ok () ∧
      (∀ (lane : Lane), jIncSel i = some lane →
        (∃ tk, cur.pairs.take .inC lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve P.H (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i))
           (OwnedSlot.ownSlotData _ ((cfgAlgs P).inSlot s head.draws i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i))
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census .inC r.2.2.2.1 = some cen'))) ∧
      (∀ (lane : Lane) (df : SlotDef) (rho es terms : List Fp2) (cl : Claims4),
        jIncSel i = some lane →
        ∃ cl' rs', jSlotClaims (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)) (some lane)
          rho es terms df.tabs 0 cl [] = .ok (cl', rs'))) ∧
    (∀ slots cur1,
      OwnedSchedule.proveLoop P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let hs := cur1.acc.claims.h ++ [vi.lay.logupSumClaim]
       fs.length = vi.lay.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 4)
             (mA shdP_U s.input.m 4) j) ∧
       (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c)) ∧
       (∀ c ∈ hs, ClaimTrue shdP_U (2 ^ 12) 12 (s.input.h head.draws).rows (toZClaim c)) ∧
       (∀ c ∈ cur1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c)) ∧
       cur1.acc.claims.a.length ≤ 16384 ∧ hs.length ≤ 16384 ∧
       cur1.acc.claims.out = [] ∧
       (∃ c p0 p1 p2, cur1.acc.claims.inp = [c] ∧ c.parts = [p0, p1, p2] ∧
         StageV.partRows p0 vi.pub.epN = (0, vi.geo.epDataRows) ∧
         StageV.partRows p1 vi.pub.epN = (vi.geo.epDataRows, vi.geo.epDataRows + 1) ∧
         StageV.partRows p2 vi.pub.epN = (vi.geo.epDataRows + 1, vi.geo.epDataRows + 2) ∧
         (c.parts.all fun p => !p.coef.isZero) = true) ∧
       (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims cur1.acc.claims.a (2 ^ 12) vi.lay.aRows vi.lay.aSiteRows none vi.lay.aProx = .ok () ∧
         openingGroupsAt cur1.acc.claims.a vi.lay.logN = .ok gA ∧ gA.length = incAGroups ∧
         (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
       (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims hs (2 ^ 12) vi.lay.hRows vi.lay.hSiteRows (some vi.lay.hURows) vi.lay.hProx = .ok () ∧
         openingGroupsAt hs vi.lay.logN = .ok gH ∧ gH.length = incHGroups ∧
         (gH.map Prod.snd).sum = hs.length) ∧
       (∀ (mProof : Block.MaskOpening) (aProof hProof epClose : Block.OpeningZk) (afterToken : Tr),
         let opened : OwnedEndpoints.Opened :=
           { maskProof := mProof, aProof := aProof, hProof := hProof,
             afterM := afterToken, afterA := afterToken, afterH := afterToken }
         let seg : StageSeg := { bRoot := none, core := opened.core head slots, closes := [epClose] }
         ∃ bytes, InWire.encodeInstalledJIn P.H P.stageTag (InWire.jInStageGeom vi) seg srcRoot bind
           (posTag P.H tr0) (posTag P.H afterToken) = .ok bytes)))
  -- Deterministic Block `k` slot/mask/tower/wire witness consistency:
  hBlkDet : ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census) (bind : Dig),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    let v := (cfgAlgs P).middle k
    let ro := (cfgAlgs P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (jBga P.H v skim trAbs).1
    let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : OwnedSchedule.SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs, pairs := pairs, census := census }
    (∀ i < 23, 1 ≤ slotD (StageV.atLog v.P v.P.endpointLogN) i ∧
        slotD (StageV.atLog v.P v.P.endpointLogN) i < gP) ∧
    OwnedSchedule.LoopArithmetic P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
      s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U 23 0 cur0 ∧
    (∀ i < 23, ∀ cur, proveSlotCursor P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 i 0 cur0 = some cur →
      jStRoute P.H (StageV.atLog v.P v.P.endpointLogN) (Blk.selected k.val i) i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.tr = .ok () ∧
      (∀ (lane : Lane), Blk.selected k.val i = some lane →
        (∃ tk, cur.pairs.take (.block k.val) lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve P.H (StageV.atLog v.P v.P.endpointLogN)
           (OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog v.P v.P.endpointLogN)
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census (.block k.val) r.2.2.2.1 = some cen'))) ∧
      (∀ (lane : Lane) (df : SlotDef) (rho es terms : List Fp2) (cl : Claims4),
        Blk.selected k.val i = some lane →
        ∃ cl' rs', jSlotClaims (StageV.atLog v.P v.P.endpointLogN) (some lane)
          rho es terms df.tabs 0 cl [] = .ok (cl', rs'))) ∧
    (∀ slots cur1,
      OwnedSchedule.proveLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let csA := cur1.acc.claims.a
       let csH := cur1.acc.claims.h ++ [v.P.logupSumClaim]
       fs.length = v.P.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 23)
             (mA shdP_U (s.middle k).mask 23) j) ∧
       cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] ∧
       (∃ src va vh, OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh) ∧
         ∀ afterMask,
         ∃ tb et, ((cfgAlgs P).blockOpen s k).tower bga core.aRoot core.hRoot src va vh afterMask = .ok tb ∧
           towerStep P.H v core.aRoot core.hRoot csA csH tb afterMask = some et ∧
           ∀ maskProof,
             (let jf : JFrame :=
               { aRoot := core.aRoot, hRoot := core.hRoot, maskRoot := core.maskRoot,
                 slots := slots, maskOpen := maskProof, tower := tb }
              ∃ bytes, BlockWire.encodeInstalledJBlock P.H P.stageTag v.P.geom v.revision2 k jf bind
                (posTag P.H trIn) (posTag P.H et) = .ok bytes))))
  -- Deterministic OUT-C slot/opening/joint-tower/wire witness consistency:
  hOutDet : ∀ (trIn : Tr) (pairs : LivePairs) (census : Census) (bind : Dig) (src : ProverTower.Committed),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census →
    let vo := outInstanceV P
    let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) trIn
    let bga := OutcV.bga head.draws
    let cur0 := OwnedSchedule.slotStart head pairs census
    (∀ i < 8, 1 ≤ slotD (StageV.atLog vo.bp vo.bp.endpointLogN) i ∧
        slotD (StageV.atLog vo.bp vo.bp.endpointLogN) i < gP) ∧
    OwnedSchedule.LoopArithmetic P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 shdP_U 8 0 cur0 ∧
    (∀ i < 8, ∀ cur, proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 i 0 cur0 = some cur →
      jStRoute P.H (StageV.atLog vo.bp vo.bp.endpointLogN) (jOutcSel i) i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.tr = .ok () ∧
      (∀ (lane : Lane), jOutcSel i = some lane →
        (∃ tk, cur.pairs.take .outC lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve P.H (StageV.atLog vo.bp vo.bp.endpointLogN)
           (OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog vo.bp vo.bp.endpointLogN)
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census .outC r.2.2.2.1 = some cen'))) ∧
      (∀ (lane : Lane) (df : SlotDef) (rho es terms : List Fp2) (cl : Claims4),
        jOutcSel i = some lane →
        ∃ cl' rs', jSlotClaims (StageV.atLog vo.bp vo.bp.endpointLogN) (some lane)
          rho es terms df.tabs 0 cl [] = .ok (cl', rs'))) ∧
    (∀ slots cur1,
      OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let hs := cur1.acc.claims.h ++ [vo.lay.logupSumClaim]
       fs.length = vo.lay.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 8)
             (mA shdP_U s.output.m 8) j) ∧
       (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim c)) ∧
       (∀ c ∈ hs, ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h head.draws).rows (toZClaim c)) ∧
       cur1.acc.claims.a.length ≤ 12000 ∧ hs.length ≤ 12000 ∧
       cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] ∧
       (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims cur1.acc.claims.a (2 ^ 12) vo.lay.aRows vo.lay.aSiteRows none vo.lay.aProx = .ok () ∧
         openingGroupsAt cur1.acc.claims.a vo.lay.logN = .ok gA ∧ gA.length = outcAGroups ∧
         (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
       (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims hs (2 ^ 12) vo.lay.hRows vo.lay.hSiteRows (some vo.lay.hURows) vo.lay.hProx = .ok () ∧
         openingGroupsAt hs vo.lay.logN = .ok gH ∧ gH.length = outcHGroups ∧
         (gH.map Prod.snd).sum = hs.length) ∧
       (∀ (mProof : Block.MaskOpening) (aProof hProof : Block.OpeningZk) (ending : Tr),
         let opened : OwnedEndpoints.Opened :=
           { maskProof := mProof, aProof := aProof, hProof := hProof,
             afterM := ending, afterA := ending, afterH := ending }
         let seg : StageSeg := { bRoot := none, core := opened.core head slots, closes := [] }
         InWire.validateStageWireShape (OutWire.jOutStageGeom vo.pub vo.geo.bLogN vo.blk) seg = .ok () ∧
         (∀ w, w = List.map WideExec.projectSite cur1.census →
           ∃ proof afterTower bytes,
             InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s src w ending =
               some (proof, afterTower) ∧
             OutWire.encodeInstalledJOut (OutWire.jOutStageGeom vo.pub vo.geo.bLogN vo.blk)
               OutWire.shield3bOutJointGeo (RetainedFrontier.packOut P.H P.stageTag (OutWire.jOutStageGeom vo.pub vo.geo.bLogN vo.blk))
               seg proof bind (posTag P.H trIn) (posTag P.H afterTower) = .ok bytes))))

/-! ## 4. Concrete `SiteExtractor` family and `sealedCover28Spec` -/

private noncomputable def outcAlphaChunkSet (gamma : Fp2) (idx : Fin 24) : Finset shdP_K :=
  (((List.range 16).map (fun o => idx.val * 16 + o)).filter (· < 256) |>.map
    (fun z => (StageV.u8Entry gamma z).toK shdP_U)).toFinset

private theorem outcAlphaChunkSet_card (gamma : Fp2) (idx : Fin 24) :
    (outcAlphaChunkSet gamma idx).card ≤ 2 ^ 17 := by
  unfold outcAlphaChunkSet
  refine le_trans (List.toFinset_card_le _) ?_
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem outcAlphaBad_eq_true_iff_chunk (ch : List Fp2)
    (hCan : (ch.getD 1 Fp2.zero).Canon) :
    outcAlphaBad ch = true →
    ∃ idx : Fin 24, (ch.getD 1 Fp2.zero).toK shdP_U ∈ outcAlphaChunkSet (ch.getD 0 Fp2.zero) idx := by
  intro h
  unfold outcAlphaBad at h
  obtain ⟨z, hzMem, hz0⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hzMem
  have hcanU : (u8Entry (ch.getD 0 Fp2.zero) z).Canon := Fp2.canon_add _ _
  have hsubCan : ((ch.getD 1 Fp2.zero).sub (u8Entry (ch.getD 0 Fp2.zero) z)).Canon :=
    Fp2.canon_sub _ _ hCan hcanU
  have hzK : ((ch.getD 1 Fp2.zero).sub (u8Entry (ch.getD 0 Fp2.zero) z)).toK shdP_U = 0 :=
    (isZero_iff_toK shdP_U shdP_hU _ hsubCan).mp hz0
  rw [Fp2.toK_sub shdP_U _ _ hCan hcanU, sub_eq_zero] at hzK
  refine ⟨⟨z / 16, by omega⟩, ?_⟩
  unfold outcAlphaChunkSet
  rw [List.mem_toFinset, List.mem_map]
  refine ⟨z, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z % 16, List.mem_range.mpr (Nat.mod_lt _ (by omega)), by dsimp only; omega⟩, decide_eq_true hzMem⟩, hzK.symm⟩

private theorem getD_map_finRange (ch : List Fp2) (m i : ℕ) (hi : i < m) :
    ((List.finRange m).map fun j => ch.getD j.val Fp2.zero).getD i Fp2.zero = ch.getD i Fp2.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi)]
  simp

private theorem incTauDiff_step_eq (Rp : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0)
    (hV : Rp.inp.V = 131072) (embDigest : Dig) (ch : List Fp2) (k : ℕ) (hk : k < 12) (v : Fin 131072) :
    incTauDiff Rp hV embDigest ch (k + 1) v =
      incTauDiff Rp hV embDigest ch k v +
        (ch.getD (3 + k) Fp2.zero).toK shdP_U * incTauSlope Rp hV ch k hk v := by
  unfold incTauDiff incTauSlope
  dsimp only
  have hvec : vecPref (fun j : Fin 12 => (ch.getD (3 + j.val) Fp2.zero).toK shdP_U) (k + 1) =
      Function.update (vecPref (fun j : Fin 12 => (ch.getD (3 + j.val) Fp2.zero).toK shdP_U) k)
        ⟨k, hk⟩ ((ch.getD (3 + k) Fp2.zero).toK shdP_U) := by
    funext j
    unfold vecPref Function.update
    by_cases hlt : j.val < k <;> by_cases heq : j = ⟨k, hk⟩
    · simp only [Fin.ext_iff] at heq; omega
    · simp [hlt, heq, Nat.lt_succ_of_lt hlt]
    · subst heq; simp
    · have hlt' : ¬ j.val < k + 1 := by
        intro h
        apply heq
        exact Fin.ext (by dsimp only; omega)
      simp [hlt, hlt', heq]
  have hupd := mleAt_vecPref_succ (fun c => (algebraMap Circuit.GF shdP_K) (shdEpad Rp.inp ⟨v.val, by omega⟩ c))
    (fun j : Fin 12 => (ch.getD (3 + j.val) Fp2.zero).toK shdP_U) k hk
  rw [hupd]
  ring

theorem incAlphaBad_eq_true_iff (Rp : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0)
    (hIn : Rp.inp.Valid) (hV : Rp.inp.V = 131072) (embDigest : Dig) (ch : List Fp2)
    (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon) :
    incAlphaBad (incCtx (shdP_incPub Rp embDigest (embFoldL Rp.inp)) ch) = true →
    ∃ idx : Fin 13,
      (ch.getD (2 + idx.val) Fp2.zero).toK shdP_U ∈
        incAlphaBadSet Rp hV embDigest idx ((List.finRange (2 + idx.val)).map fun j => ch.getD j.val Fp2.zero) := by
  intro hbad
  let I := shdP_incPub Rp embDigest (embFoldL Rp.inp)
  have hvoc : I.vocLog = 17 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.1
  change (incCtx I ch).tauTab.any (fun z => ((incCtx I ch).alpha.sub z).isZero) = true at hbad
  obtain ⟨z, hzMem, hzZero⟩ := List.any_eq_true.mp hbad
  unfold incCtx tauTable at hzMem
  obtain ⟨vNat, hvRng, hzEq⟩ := List.mem_map.mp hzMem
  have hvLt : vNat < 131072 := by rw [List.mem_range, hvoc] at hvRng; exact lt_of_lt_of_eq hvRng (by norm_num)
  let v : Fin 131072 := ⟨vNat, hvLt⟩
  have hvIv : vNat < I.v := by show vNat < 131072; exact hvLt
  rw [ite_eq_left hvIv] at hzEq
  have hzCan : z.Canon := by rw [← hzEq]; exact Fp2.canon_add _ _
  have halphaCan : (ch.getD 2 Fp2.zero).Canon := Fp2.canon_getD hchCan 2
  have hsub0 : ((ch.getD 2 Fp2.zero).sub z).toK shdP_U = 0 :=
    (isZero_iff_toK shdP_U shdP_hU _ (Fp2.canon_sub _ _ halphaCan hzCan)).mp hzZero
  rw [Fp2.toK_sub shdP_U _ _ halphaCan hzCan, sub_eq_zero] at hsub0
  have hrLen : (ch.drop 3).length = 12 := by rw [List.length_drop, hchLen]
  have hrCan : ∀ a ∈ ch.drop 3, a.Canon := fun a ha => hchCan a (List.mem_of_mem_drop ha)
  have hemb := embFoldL_hEmb shdP_U shdP_hU Rp.inp hIn (ch.drop 3) hrLen hrCan ⟨v.val, by omega⟩
  have hdrop_getD : ∀ j : Fin 12, ((ch.drop 3).getD j.val Fp2.zero).toK shdP_U = (ch.getD (3 + j.val) Fp2.zero).toK shdP_U := by
    intro j; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hfull : vecPref (fun j : Fin 12 => (ch.getD (3 + j.val) Fp2.zero).toK shdP_U) 12
      = fun j : Fin 12 => (ch.getD (3 + j.val) Fp2.zero).toK shdP_U := by
    funext j; unfold vecPref; exact ite_eq_left j.isLt
  have hf12 : incTauDiff Rp hV embDigest ch 12 v = 0 := by
    unfold incTauDiff incTauBase
    dsimp only
    rw [hfull, hsub0, ← hzEq]
    dsimp only
    rw [Fp2.toK_add shdP_U _ _ (Fp2.canon_add _ _) (Fp2.canon_mulBase _ _),
      Fp2.toK_add shdP_U _ _ (Fp2.canon_add _ _) (by split_ifs <;> [exact Fp2.canon_mul _ _; exact Fp2.canon_zero]),
      Fp2.toK_add shdP_U _ _ (kI_canon _) (Fp2.canon_mul _ _),
      Fp2.toK_mul shdP_U shdP_hU, kI_nat_toK shdP_U v.val (by omega)]
    have hctl : (if I.ctl v.val = true then (ch.getD 0 Fp2.zero).mul (ch.getD 0 Fp2.zero) else Fp2.zero).toK shdP_U
        = if I.ctl v.val = true then (ch.getD 0 Fp2.zero).toK shdP_U * (ch.getD 0 Fp2.zero).toK shdP_U else 0 := by
      split_ifs
      · exact Fp2.toK_mul shdP_U shdP_hU _ _
      · exact Fp2.toK_zero shdP_U
    rw [hctl]
    have hemb' : ((I.embFold (ch.drop 3)).getD v.val Fp2.zero).toK shdP_U
        = mleAt (fun c => algebraMap GF shdP_K (shdEpad Rp.inp ⟨v.val, by omega⟩ c))
            (fun j : Fin 12 => (ch.getD (3 + j.val) Fp2.zero).toK shdP_U) := by
      simpa only [I, shdP_incPub, hdrop_getD] using hemb
    rw [hemb']; ring
  have hstep : ∀ k, k < 12 →
      incTauDiff Rp hV embDigest ch (k + 1) v
        = incTauDiff Rp hV embDigest ch k v
          + (ch.getD (3 + k) Fp2.zero).toK shdP_U
            * (if hk : k < 12 then incTauSlope Rp hV ch k hk v else 0) := by
    intro k hk
    rw [dite_eq_left hk]
    exact incTauDiff_step_eq Rp hV embDigest ch k hk v
  rcases ZK60.HonestRun.seq_zero (fun k => incTauDiff Rp hV embDigest ch k v)
      (fun k => (ch.getD (3 + k) Fp2.zero).toK shdP_U)
      (fun k => if hk : k < 12 then incTauSlope Rp hV ch k hk v else 0) 12 hstep hf12 with hf0 | ⟨k, hk, _, hsk, hrk⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    unfold incAlphaBadSet
    dsimp only
    rw [dite_eq_left rfl, Finset.mem_image]
    refine ⟨v, Finset.mem_univ _, ?_⟩
    have hf0' : (ch.getD 2 Fp2.zero).toK shdP_U =
        incTauBase Rp embDigest (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero) v +
          (ch.getD 0 Fp2.zero).toK shdP_U * mleAt (fun c => algebraMap GF shdP_K (shdEpad Rp.inp ⟨v.val, by omega⟩ c)) (fun _ => 0) := by
      have hsub := hf0
      unfold incTauDiff vecPref at hsub
      simp only [Nat.not_lt_zero, ↓reduceIte] at hsub
      exact (sub_eq_zero.mp hsub).symm
    have hg0 : ((List.finRange 2).map fun j => ch.getD j.val Fp2.zero).getD 0 Fp2.zero = ch.getD 0 Fp2.zero :=
      getD_map_finRange ch 2 0 (by omega)
    have hg1 : ((List.finRange 2).map fun j => ch.getD j.val Fp2.zero).getD 1 Fp2.zero = ch.getD 1 Fp2.zero :=
      getD_map_finRange ch 2 1 (by omega)
    rw [hg0, hg1]
    exact hf0'.symm
  · refine ⟨⟨k + 1, by omega⟩, ?_⟩
    unfold incAlphaBadSet
    dsimp only
    rw [dite_eq_right (by omega), Finset.mem_image]
    refine ⟨v, Finset.mem_univ _, ?_⟩
    have hch0 : ((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero).getD 0 Fp2.zero = ch.getD 0 Fp2.zero :=
      getD_map_finRange ch (2 + (k + 1)) 0 (by omega)
    have hch1 : ((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero).getD 1 Fp2.zero = ch.getD 1 Fp2.zero :=
      getD_map_finRange ch (2 + (k + 1)) 1 (by omega)
    have hch2 : ((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero).getD 2 Fp2.zero = ch.getD 2 Fp2.zero :=
      getD_map_finRange ch (2 + (k + 1)) 2 (by omega)
    have hprefEq : vecPref (fun j : Fin 12 => (((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero).getD (3 + j.val) Fp2.zero).toK shdP_U) k =
        vecPref (fun j : Fin 12 => (ch.getD (3 + j.val) Fp2.zero).toK shdP_U) k := by
      funext j
      unfold vecPref
      split_ifs with hlt
      · exact congrArg (fun x : Fp2 => x.toK shdP_U) (getD_map_finRange ch (2 + (k + 1)) (3 + j.val) (by omega))
      · rfl
    have hdiff : incTauDiff Rp hV embDigest ((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero) k v =
        incTauDiff Rp hV embDigest ch k v := by
      unfold incTauDiff incTauBase
      dsimp only
      simp only [hch0, hch1, hch2, hprefEq]
    have hslope : incTauSlope Rp hV ((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero) k hk v =
        incTauSlope Rp hV ch k hk v := by
      unfold incTauSlope
      dsimp only
      simp only [hch0, hprefEq]
    change -incTauDiff Rp hV embDigest ((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero) k v /
        incTauSlope Rp hV ((List.finRange (2 + (k + 1))).map fun j => ch.getD j.val Fp2.zero) k hk v =
      (ch.getD (2 + (k + 1)) Fp2.zero).toK shdP_U
    rw [dite_eq_left hk] at hrk
    rw [hdiff, hslope, show 2 + (k + 1) = 3 + k by omega]
    exact hrk.symm

/-- Concrete uniform squeeze extractor `(PreCtx, trOf, prevOf, bad, card_le)` for every site
`(c, kind, idx)` across the 28 cursors. -/
structure SiteExtractor where
  PreCtx : Type
  [fintypePreCtx : Fintype PreCtx]
  trOf : NativeWiring.NativeSample → Option Tr
  prevOf : NativeWiring.NativeSample → Option PreCtx
  bad : PreCtx → Finset shdP_K
  boundK : ℕ
  card_le : ∀ x, (bad x).card ≤ boundK

attribute [instance] SiteExtractor.fintypePreCtx

noncomputable def zeroExtractor (k : ℕ) : SiteExtractor where
  PreCtx := Unit
  trOf _ := none
  prevOf _ := none
  bad _ := ∅
  boundK := k
  card_le _ := by simp

noncomputable def unitZeroExtractor (trOf : NativeWiring.NativeSample → Option Tr) : SiteExtractor where
  PreCtx := Unit
  trOf := trOf
  prevOf s := if (trOf s).isSome then some () else none
  bad _ := {0}
  boundK := 1
  card_le _ := by simp

noncomputable def unitDegExtractor (trOf : NativeWiring.NativeSample → Option Tr) : SiteExtractor where
  PreCtx := Unit
  trOf := trOf
  prevOf s := if (trOf s).isSome then some () else none
  bad _ := {0, 1}
  boundK := 2
  card_le _ := Finset.card_le_two

noncomputable def lineBadExtractor (pairOf : NativeWiring.NativeSample → Option (Tr × Fp2)) : SiteExtractor where
  PreCtx := Fp2
  trOf s := (pairOf s).map Prod.fst
  prevOf s := (pairOf s).map Prod.snd
  bad a := lineBad shdP_U a
  boundK := gP
  card_le a := lineBad_card shdP_U a

noncomputable def incAlphaBadAt (P : NativeWiring.ShieldInstance) (idx : ℕ)
    (pref : Fin (2 + idx) → Fp2) : Finset shdP_K :=
  if hV : P.statement.inp.V = 131072 then
    if hlt : idx < 13 then
      incAlphaBadSet P.statement hV P.embeddingDigest ⟨idx, hlt⟩ ((List.finRange (2 + idx)).map pref)
    else ∅
  else ∅

theorem incAlphaBadAt_card (P : NativeWiring.ShieldInstance) (idx : ℕ)
    (pref : Fin (2 + idx) → Fp2) :
    (incAlphaBadAt P idx pref).card ≤ 2 ^ 17 := by
  unfold incAlphaBadAt
  split
  · split
    · exact incAlphaBadSet_card _ _ _ _ _
    · simp
  · simp

noncomputable def outcAlphaChunkAt (gamma : Fp2) (idx : ℕ) : Finset shdP_K :=
  if hlt : idx < 24 then outcAlphaChunkSet gamma ⟨idx, hlt⟩ else ∅

theorem outcAlphaChunkAt_card (gamma : Fp2) (idx : ℕ) :
    (outcAlphaChunkAt gamma idx).card ≤ 2 ^ 17 := by
  unfold outcAlphaChunkAt
  split
  · exact outcAlphaChunkSet_card _ _
  · simp

def extractorFires (P : NativeWiring.ShieldInstance) (E : SiteExtractor)
    (s : NativeWiring.NativeSample) : Prop :=
  ∃ tr x, E.trOf s = some tr ∧ E.prevOf s = some x ∧
    (challengeFp2Of (P.H (squeezeIn tr))).toK shdP_U ∈ E.bad x


theorem extractorFires_unitZero (P : NativeWiring.ShieldInstance)
    (trOf : NativeWiring.NativeSample → Option Tr) (s : NativeWiring.NativeSample) (tr : Tr)
    (htr : trOf s = some tr) (hz : (challengeFp2Of (P.H (squeezeIn tr))).isZero = true) :
    extractorFires P (unitZeroExtractor trOf) s := by
  refine ⟨tr, (), htr, by simp [unitZeroExtractor, htr], ?_⟩
  simp only [unitZeroExtractor, Finset.mem_singleton]
  exact (isZero_iff_toK shdP_U shdP_hU _ (canon_challengeFp2Of _)).mp hz

theorem extractorFires_unitDeg (P : NativeWiring.ShieldInstance)
    (trOf : NativeWiring.NativeSample → Option Tr) (s : NativeWiring.NativeSample) (tr : Tr)
    (htr : trOf s = some tr)
    (hdeg : (challengeFp2Of (P.H (squeezeIn tr))).isZero = true ∨
      challengeFp2Of (P.H (squeezeIn tr)) = Fp2.one) :
    extractorFires P (unitDegExtractor trOf) s := by
  refine ⟨tr, (), htr, by simp [unitDegExtractor, htr], ?_⟩
  simp only [unitDegExtractor, Finset.mem_insert, Finset.mem_singleton]
  rcases hdeg with hz | hone
  · exact Or.inl ((isZero_iff_toK shdP_U shdP_hU _ (canon_challengeFp2Of _)).mp hz)
  · exact Or.inr (by rw [hone]; exact Fp2.toK_one shdP_U)

theorem openingChallenges_to_sites (H : HIn → Dig) (counts : List ℕ) (rows prox : ℕ)
    (t : Tr) (e : String) (hrow : prox + 1 < rows)
    (h : openingChallenges H counts rows prox t = .error e) :
    (∃ j < counts.sum, (HonestOpen.drawAt H t j).isZero = true) ∨
      (HonestOpen.drawAt H t (counts.sum + prox)).isZero = true ∨
      ((HonestOpen.drawAt H t (counts.sum + prox)).isZero = false ∧
        (HonestOpen.drawAt H t (counts.sum + prox + 1)).toK shdP_U ∈
          lineBad shdP_U (HonestOpen.drawAt H t (counts.sum + prox))) := by
  rcases HonestOpen.openingChallenges_refuses H counts rows prox t e h with hle | hj | hdet
  · omega
  · exact Or.inl hj
  · by_cases hz : (HonestOpen.drawAt H t (counts.sum + prox)).isZero = true
    · exact Or.inr (Or.inl hz)
    · have hne : (HonestOpen.drawAt H t (counts.sum + prox)).isZero = false := Bool.eq_false_iff.mpr hz
      refine Or.inr (Or.inr ⟨hne, HonestOpen.det_zero_line shdP_U _ _ (canon_challengeFp2Of _) hne hdet⟩)

theorem slotShape_e_bound_inC (P : NativeWiring.ShieldInstance)
    (ch : List Fp2) (i : ℕ) (hi : i < 4) :
    (slotShape (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) i).2.1 ≤ 36 := by
  have hL : (inInstanceV P).lay.sched.slots =
      (StageV.incSched (inInstanceV P).pub (inInstanceV P).geo.bLogN).slots := rfl
  change ((StageV.Lay.geomSlots (inInstanceV P).lay)[i]?.getD (0, 0, 0)).2.1 ≤ 36
  rw [StageV.Lay.geomSlots, hL]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;>
    simp [StageV.incSched]

theorem slotShape_e_bound_blk (P : NativeWiring.ShieldInstance) (k : Fin blocks)
    (i : ℕ) (hi : i < 23) :
    (slotShape (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i).2.1 ≤ 6 := by
  have hgeom : ((cfgAlgs P).middle k).P.geom.slots =
      (R13.geom W16R2.shieldSlots W16R2.shieldTerms 50 36 2504 9 2606).slots := by
    unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
      J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
    dsimp only
    cases RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
    | none => rfl
    | some Ly =>
      cases P.statement.blks[min k.val 25]? with
      | none => rfl
      | some b =>
        dsimp only
        split_ifs <;> rfl
  unfold slotShape StageV.atLog
  dsimp only
  rw [hgeom]
  have ⟨i', hi'⟩ : ∃ i' : Fin 23, i'.val = i := ⟨⟨i, hi⟩, rfl⟩
  subst hi'
  fin_cases i' <;> decide

theorem slotShape_e_bound_outC (P : NativeWiring.ShieldInstance) (i : ℕ) (hi : i < 8) :
    (slotShape (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) i).2.1 ≤ 18 := by
  have hL : (outInstanceV P).lay.sched.slots =
      (StageV.outcSched (outInstanceV P).pub (outInstanceV P).geo.bLogN).slots := rfl
  change ((StageV.Lay.geomSlots (outInstanceV P).lay)[i]?.getD (0, 0, 0)).2.1 ≤ 18
  rw [StageV.Lay.geomSlots, hL]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [StageV.outcSched]

theorem slotProve_cover_sites (H : HIn → Dig) (Q : BlockParams) (D : SlotData Q) (s : ℕ)
    (hist : Hist) (acc : Block.Acc) (t : Tr)
    (hchecks : ∀ df, Q.define s hist (Tr.challengeFp2Vec H t (Q.draws s)).1 = .ok df →
      slotDefChecks Q s acc df = .ok () ∧
        (∃ v, hostedSum acc.scalars (slotSP H Q D s hist acc t df).scalar df.hosted = .ok v) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q s).1 (slotRho H Q D s hist acc t df)))
          (List.take (slotShape Q s).1 (slotRho H Q D s hist acc t df))
          (slotSP H Q D s hist acc t df).terms df.tabs 0 = .ok vs)
    (herr : HonestClassify.slotProve H Q D s hist acc t = .error ()) :
    (∃ e, Q.define s hist (Tr.challengeFp2Vec H t (Q.draws s)).1 = .error e) ∨
      (challengeFp2Of (H (squeezeIn (slotT2 H Q s t)))).isZero = true ∨
      ∃ df, Q.define s hist (Tr.challengeFp2Vec H t (Q.draws s)).1 = .ok df ∧
        ∃ j < (slotShape Q s).2.1, ∃ tr',
          scChalTrAt H (slotSP H Q D s hist acc t df).rounds (slotT4 H Q s t (slotSP H Q D s hist acc t df).scalar)
            ((slotShape Q s).1 + j) = some tr' ∧
          ((challengeFp2Of (H (squeezeIn tr'))).isZero = true ∨
            challengeFp2Of (H (squeezeIn tr')) = Fp2.one) := by
  rcases HonestClassify.slotProve_refuses H Q D s hist acc t herr with
      ⟨e, hdef⟩ | ⟨df, hdef, hcases⟩
  · exact Or.inl ⟨e, hdef⟩
  · rcases hcases with hc | hdrop | ⟨e, hdc⟩ | ⟨e, hhs⟩ | ⟨e, htv⟩
    · exact Or.inr (Or.inl hc)
    · refine Or.inr (Or.inr ⟨df, hdef, ?_⟩)
      rw [List.any_eq_true] at hdrop
      obtain ⟨x, hxMem, hxBad⟩ := hdrop
      have hlenRho : (slotRho H Q D s hist acc t df).length = (slotShape Q s).1 + (slotShape Q s).2.1 := by
        unfold slotRho slotSP
        rw [scChal_length, scProve_rounds_length, slotN]
      obtain ⟨j, hj, hxEq⟩ := List.mem_iff_getElem.mp hxMem
      rw [List.length_drop, hlenRho, Nat.add_sub_cancel_left] at hj
      have hget : (slotRho H Q D s hist acc t df).getD ((slotShape Q s).1 + j) Fp2.zero = x := by
        rw [← hxEq, List.getElem_drop, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      have hroundsLen : ((slotShape Q s).1 + j) < (slotSP H Q D s hist acc t df).rounds.length := by
        unfold slotSP
        rw [scProve_rounds_length, slotN]
        omega
      obtain ⟨tr', htr', hsq⟩ := scChal_getD_eq_squeeze H (slotSP H Q D s hist acc t df).rounds
        (slotT4 H Q s t (slotSP H Q D s hist acc t df).scalar) ((slotShape Q s).1 + j) hroundsLen
      have hsqx : challengeFp2Of (H (squeezeIn tr')) = x := by
        rw [← hsq]; exact hget
      rw [Bool.or_eq_true, decide_eq_true_eq] at hxBad
      exact ⟨j, hj, tr', htr', hsqx ▸ hxBad⟩
    · obtain ⟨h1, _, _⟩ := hchecks df hdef
      rw [h1] at hdc; cases hdc
    · obtain ⟨_, ⟨v, h2⟩, _⟩ := hchecks df hdef
      rw [h2] at hhs; cases hhs
    · obtain ⟨_, _, ⟨vs, h3⟩⟩ := hchecks df hdef
      rw [h3] at htv; cases htv

theorem incDefine_refuses_sites (P : NativeWiring.ShieldInstance) (hPOk : ShieldInstanceOk P)
    (ch : List Fp2) (i : ℕ) (hi : i < 4)
    (hist : Hist) (dr : List Fp2)
    (hlen : dr.length = ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch)).draws i)
    (hcan : ∀ a ∈ dr, a.Canon) (e : String)
    (herr : ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch)).define i hist dr = .error e) :
    ∃ (idx : Fin (cursorSiteCounts .inC ⟨4, by decide⟩)),
      ∃ hnz : idx.val < incNzList.length,
        incNzList[idx.val].1 = i ∧ (dr.getD incNzList[idx.val].2 Fp2.zero).isZero = true := by
  have hvi : inInstanceV P = shdVi P.stageTag P.statement P.embeddingDigest P.inRow := by
    unfold inInstanceV cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig
    dsimp only
    rw [hPOk.hEmbFold]
  rw [hvi] at herr hlen
  change StageV.incDefine (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp))
      (shdP_incGeo P.inRow) (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) ch)
      i hist dr = .error e at herr
  have hlen' : dr.length = StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := hlen
  obtain ⟨p, hpMem, hpi, hpz⟩ := shdP_incDefine_refuses P.statement P.embeddingDigest P.inRow
    (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) ch) i hi hist dr hlen' hcan e herr
  obtain ⟨k, hkLt, hkEq⟩ := List.mem_iff_getElem.mp hpMem
  have hkBound : k < cursorSiteCounts .inC ⟨4, by decide⟩ := by
    have : incNzList.length = 8 := by decide
    have : cursorSiteCounts .inC ⟨4, by decide⟩ = 146 := by decide
    omega
  refine ⟨⟨k, hkBound⟩, hkLt, ?_, ?_⟩
  · simpa [hkEq] using hpi
  · simpa [hkEq] using hpz

theorem blkDefine_refuses_sites (P : NativeWiring.ShieldInstance) (k : Fin blocks)
    (i : ℕ) (hi : i < 23) (hist : Hist) (dr : List Fp2) (hcan : HistCanon hist dr) (e : String)
    (herr : ((cfgAlgs P).middle k).P.define i hist dr = .error e) :
    ∃ (idx : Fin (cursorSiteCounts (.block k) ⟨4, by decide⟩)),
      ∃ hnz : idx.val < blkU1NzList.length,
        blkU1NzList[idx.val].1 = i ∧ (dr.getD blkU1NzList[idx.val].2 Fp2.zero).isZero = true := by
  have hdef : ∃ cnA cnM ioIn ioOut pubs,
      ((cfgAlgs P).middle k).P.define i hist dr =
        defineS (DefW16.progW16 (Join.W16U1.cfgU1 cnA cnM) ioIn ioOut) pubs i hist dr := by
    unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
      J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
    dsimp only
    cases h1 : RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
    | none => exact ⟨_, _, _, _, _, rfl⟩
    | some Ly =>
      cases h2 : P.statement.blks[min k.val 25]? with
      | none => exact ⟨_, _, _, _, _, rfl⟩
      | some b =>
        dsimp only
        by_cases hcal : b.cal = shieldCal Ly
        · rw [dite_eq_left hcal]; exact ⟨_, _, _, _, _, rfl⟩
        · rw [dite_eq_right hcal]; exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨cnA, cnM, ioIn, ioOut, pubs, hdefEq⟩ := hdef
  rw [hdefEq] at herr
  obtain ⟨p, hpMem, hpi, hpz⟩ := shdU1_blkDefine_refuses cnA cnM ioIn ioOut pubs i hi hist dr hcan e herr
  obtain ⟨m, hmLt, hmEq⟩ := List.mem_iff_getElem.mp hpMem
  have hcnt : cursorSiteCounts (.block k) ⟨4, by decide⟩ = 146 := rfl
  have hmBound : m < cursorSiteCounts (.block k) ⟨4, by decide⟩ := by
    have : blkU1NzList.length = 16 := by decide
    omega
  refine ⟨⟨m, hmBound⟩, hmLt, ?_, ?_⟩
  · simpa [hmEq] using hpi
  · simpa [hmEq] using hpz

theorem outcDefine_refuses_sites (P : NativeWiring.ShieldInstance)
    (i : ℕ) (hi : i < 8) (hist : Hist) (dr : List Fp2)
    (hlen : dr.length = (outInstanceV P).bp.draws i) (hcan : ∀ a ∈ dr, a.Canon) (e : String)
    (herr : (outInstanceV P).bp.define i hist dr = .error e) :
    ∃ (idx : Fin (cursorSiteCounts .outC ⟨4, by decide⟩)),
      ∃ hnz : idx.val < outcNzList.length,
        outcNzList[idx.val].1 = i ∧ (dr.getD outcNzList[idx.val].2 Fp2.zero).isZero = true := by
  have hvo : outInstanceV P = shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict := rfl
  rw [hvo] at herr hlen
  obtain ⟨p, hpMem, hpi, hpz⟩ := shdP_outcDefine_refuses P.statement P.weightsDigest P.outRow P.verdict i hi hist dr hlen hcan e herr
  obtain ⟨m, hmLt, hmEq⟩ := List.mem_iff_getElem.mp hpMem
  have hmBound : m < cursorSiteCounts .outC ⟨4, by decide⟩ := by
    have : outcNzList.length = 23 := by decide
    have : cursorSiteCounts .outC ⟨4, by decide⟩ = 146 := by decide
    omega
  refine ⟨⟨m, hmBound⟩, hmLt, ?_, ?_⟩
  · simpa [hmEq] using hpi
  · simpa [hmEq] using hpz

theorem incNz_lt (P : NativeWiring.ShieldInstance) (i : ℕ) :
    ∀ p ∈ incNzList, p.1 = i →
      p.2 < StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := by
  intro p hp hp1
  subst hp1
  simp only [incNzList, List.mem_append, List.mem_map, List.mem_range'] at hp
  rcases hp with ⟨j, ⟨_, _, hj⟩, rfl⟩ | ⟨j, ⟨_, _, hj⟩, rfl⟩
  · dsimp only
    have hdraws : StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) 1 = 17 := by
      unfold StageV.incDraws
      rw [(shdP_incPub_logs P.statement P.embeddingDigest (embFoldL P.statement.inp)).1]
      rfl
    omega
  · dsimp only
    have hdraws : StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) 2 = 20 := by
      unfold StageV.incDraws
      rw [(shdP_incPub_logs P.statement P.embeddingDigest (embFoldL P.statement.inp)).2.1]
      rfl
    omega

theorem blkNz_lt (P : NativeWiring.ShieldInstance) (k : Fin blocks) (i : ℕ) :
    ∀ p ∈ blkU1NzList, p.1 = i → p.2 < ((cfgAlgs P).middle k).P.draws i := by
  intro p hp hp1
  subst hp1
  have hdraws : ((cfgAlgs P).middle k).P.draws = W16R2.shieldDraws := by
    unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
      J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
    dsimp only
    cases RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
    | none => rfl
    | some Ly =>
      cases P.statement.blks[min k.val 25]? with
      | none => rfl
      | some b =>
        dsimp only
        split_ifs <;> rfl
  rw [hdraws]
  simp only [blkU1NzList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem outcNz_lt (P : NativeWiring.ShieldInstance) (i : ℕ) :
    ∀ p ∈ outcNzList, p.1 = i → p.2 < (outInstanceV P).bp.draws i := by
  intro p hp hp1
  subst hp1
  have hdraws : (outInstanceV P).bp.draws = StageV.outcDraws (outInstanceV P).pub := rfl
  rw [hdraws]
  have hpub : (outInstanceV P).pub = rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict := rfl
  rw [hpub]
  simp only [outcNzList, List.mem_append, List.mem_map, List.mem_range'] at hp
  rcases hp with ((⟨j, ⟨_, _, hj⟩, rfl⟩ | ⟨j, ⟨_, _, hj⟩, rfl⟩) | ⟨j, ⟨_, _, hj⟩, rfl⟩) | ⟨j, ⟨_, _, hj⟩, rfl⟩
  · dsimp only
    have hdraws : StageV.outcDraws (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 2 = 7 := rfl
    omega
  · dsimp only
    have hdraws : StageV.outcDraws (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 4 = 15 := rfl
    omega
  · dsimp only
    have hdraws : StageV.outcDraws (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 5 = 23 := by
      unfold StageV.outcDraws
      rw [show (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict).ldo =
          (shdP_outcPub P.statement P.weightsDigest).ldo from rfl,
        (shdP_outcPub_logs P.statement P.weightsDigest).2.1]
      rfl
    omega
  · dsimp only
    have hdraws : StageV.outcDraws (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 6 = 15 := by
      unfold StageV.outcDraws
      rw [show (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict).ltab =
          (shdP_outcPub P.statement P.weightsDigest).ltab from rfl,
        (shdP_outcPub_logs P.statement P.weightsDigest).2.2.1]
      rfl
    omega


theorem traceStateFrom_zero_witness (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st0 : WireRun.RunState ProverTower.Committed) :
    ∃ st, traceStateFrom P s JRunInterface.orderedCursors st0 .inC = some st :=
  ⟨st0, by simp [traceStateFrom, JRunInterface.orderedCursors]⟩

theorem traceStateAt_inC_witness (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (hcoins : JointCoinsOk s) :
    ∃ st, traceStateAt P s t0 .inC = some st :=
  let ⟨st0, _, h⟩ := traceStateAt_inC_of_start hcoins
  ⟨st0, h⟩

theorem proveSlotCursor_zero_witness (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : ∀ s, Fp2 → SlotData (StageV.atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (b g a : Fp2) (s : ℕ)
    (cur0 : OwnedSchedule.SlotCursor) :
    ∃ cur, proveSlotCursor H P elog sel D prepared stage b g a 0 s cur0 = some cur :=
  ⟨cur0, rfl⟩

/-! ## Discriminating non-vacuity witness (`STRONG`) -/

private def baseFixtureInstance : NativeWiring.ShieldInstance where
  statement :=
    { inp :=
        { V := 131072
          bos := 0
          emb := fun _ _ => 0
          isT := fun _ => false
          kap := fun _ => 0
          ns := 0 }
      blks := []
      out :=
        { limbs := 0
          c := 0
          ceps := 0
          g0 := 0
          cn := 0
          tn := 0
          wΔ := fun _ => 0 }
      row := ⟨0, by decide⟩ }
  embeddingDigest := zeroDig
  embeddingFold := fun _ => []
  weightsDigest := zeroDig
  inRow := 32
  outRow := 34
  verdict := 0
  ioIn := 34
  ioOut := 32
  checkOpening := fun _ _ _ _ => .ok ()
  H := fun _ => zeroDig
  stageTag := .legacy
  towerTags := fun _ => .legacy
  blockKey := zeroDig
  jointKey := zeroDig
  tokenRoot := zeroDig
  statementDigest := fun d => d
  blockDigest := fun _ => zeroDig

/-- Discriminating non-vacuity specification referencing `lineBadExtractor` and `inInstanceV`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false ∧ (lineBadExtractor (fun _ => none)).boundK = gP
  honestAccepts b :=
    (b = false → (lineBadExtractor (fun _ => none)).boundK ≠ 0) ∧
      (inInstanceV baseFixtureInstance).lay.logN = 12

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨false, ⟨rfl, rfl⟩, ⟨fun _ => by decide, rfl⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
