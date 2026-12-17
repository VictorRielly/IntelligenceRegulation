/-
Profile J v2 (D109), the reduction lane, the census key clause part 1: **a structural key calculus** (every query of
a computation is asked at a key meeting `Kp`, and its value meets a post-condition) and **the transcript-only
components of S's hashing steps in it**, for any key predicate `Kp` that holds of the input transcript's key and of the
stage tag's keys.

Unlike `NoTrW.TrStep`, no fit is assumed: an absorb that does not fit `L` asks nothing and keeps the key, so these
facts hold for every frame, whatever its sizes.

* **`KeyW Kp Q x`** (structural: every query on every path at a key meeting `Kp`, `Q` of every value), `kw_ret`,
  `kw_mono`, **`kw_bind`**, `kw_allQ`, **`kw_log`** (at every oracle: every logged key meets `Kp`, `Q` of the value),
  `kw_ebind`, `kw_obind`;
* transcripts: `kw_ops`, `kw_new`, `kw_sq`, `kw_ab`, `kw_chVec`, `kw_idxLoop`, `kw_chIdx`, `kw_scLoop`,
  `kw_scVerify` (each from a transcript keyed in `Kp`, the output transcript keyed alike);
* the slot loops: `jcJStSlotStepX_t'`, `kw_slotStep`, **`kw_slotsLoop`**, `kw_stSlotStep`, **`kw_stSlotsLoop`**;
* the openings: `kw_groupDraws`, `kw_gdFold`, `kw_openCh`, `kw_checkOpening`, `kw_checkTokenEp`, `kw_rhos`,
  `kw_absorbVecs`, `colsCheckOC_mq`, **`kw_pcsVerify`**, `kw_pcsAt`;
* the mask check **`kw_maskVerify`**, `kw_maskField`;
* the stage verifiers **`kw_incVerify`**, `kw_outcSlots`, **`kw_outcVerify`** (at S's leaf `lrV2OC`).

No premise carries a conclusion: `Kp` of the input key and of the tag's keys are facts of the configuration. No
probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64` a squeeze from a transcript keyed `none` meets `KeyW` at
`Kp := (· = none)`; failure control: it does not meet it at `Kp := (· ≠ none)` (the key clause is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrM
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcSkip
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedKW

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC jcScLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcScVerifyOC jcSlotStepOC jcSlotsLoopOC jcJSlotStepX jcSlotStepX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcJSlotStepX_okD jcSlotStepX_okD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcIdxLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotStepOC jcStSlotsLoopOC jcJStSlotStepX)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (groupDrawsOC gdFoldOC openingChallengesOC checkOpeningOC colsCheckOC
  pcsVerifyOC pcsAtOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (rhosOC absorbVecsOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind obind ocFoldl)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (checkTokenEpOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (incVerifyOC outcSlotsOC outcVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskVerifyOC maskFieldOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrM (MQ)

/-! ## 1. The calculus -/

section Calc

variable {L : ℕ} (Kp : Option Dig → Prop)

/-- **Every query on every path is asked at a key meeting `Kp`, and every value meets `Q`.** -/
def KeyW {α : Type} (Q : α → Prop) : OC (QB L) Dig α → Prop
  | .ret a => Q a
  | .ask q k => Kp q.1 ∧ ∀ o, KeyW Q (k o)

theorem kw_ret {α : Type} {Q : α → Prop} (a : α) (h : Q a) : KeyW (L := L) Kp Q (.ret a) := h

theorem kw_mono {α : Type} {Q Q' : α → Prop} (hQ : ∀ a, Q a → Q' a) :
    ∀ {x : OC (QB L) Dig α}, KeyW Kp Q x → KeyW Kp Q' x
  | .ret a, h => hQ a h
  | .ask _ k, h => ⟨h.1, fun o => kw_mono hQ (x := k o) (h.2 o)⟩

theorem kw_bind {α β : Type} {Q1 : α → Prop} {Q2 : β → Prop} {f : α → OC (QB L) Dig β}
    (hf : ∀ a, Q1 a → KeyW Kp Q2 (f a)) : ∀ {x : OC (QB L) Dig α}, KeyW Kp Q1 x → KeyW Kp Q2 (x.bind f)
  | .ret a, h => hf a h
  | .ask _ k, h => ⟨h.1, fun o => kw_bind hf (x := k o) (h.2 o)⟩

theorem kw_bindRet {α β : Type} {Q1 : α → Prop} {Q2 : β → Prop} {x : OC (QB L) Dig α} {f : α → β}
    (hx : KeyW Kp Q1 x) (h : ∀ a, Q1 a → Q2 (f a)) : KeyW Kp Q2 (x.bind fun a => .ret (f a)) := by
  refine kw_bind Kp (fun a ha => ?_) hx
  exact h a ha

theorem kw_allQ {α : Type} {Q : α → Prop} (hQ : ∀ a, Q a) :
    ∀ {x : OC (QB L) Dig α}, AllQ (fun z : QB L => Kp z.1) x → KeyW Kp Q x
  | .ret a, _ => hQ a
  | .ask _ k, h => ⟨h.1, fun o => kw_allQ hQ (x := k o) (h.2 o)⟩

/-- **At every oracle**: every logged query is keyed in `Kp`, and the value meets `Q`. -/
theorem kw_log {α : Type} {Q : α → Prop} (G : QB L → Dig) :
    ∀ {x : OC (QB L) Dig α}, KeyW Kp Q x → (∀ e ∈ (x.runLog G).2, Kp e.1.1) ∧ Q (x.run G)
  | .ret a, h => ⟨fun e he => by simp [OC.runLog] at he, h⟩
  | .ask q k, h => by
    obtain ⟨h1, h2⟩ := kw_log G (x := k (G q)) (h.2 (G q))
    refine ⟨fun e he => ?_, h2⟩
    simp only [OC.runLog, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact h1 e he

theorem kw_ebind {ε α β : Type} {A : OC (QB L) Dig (Except ε α)} {k : α → OC (QB L) Dig (Except ε β)}
    {Q1 : α → Prop} {Q2 : Except ε β → Prop} (hA : KeyW Kp (fun e => ∀ a, e = .ok a → Q1 a) A)
    (herr : ∀ x, Q2 (.error x)) (hk : ∀ a, Q1 a → KeyW Kp Q2 (k a)) : KeyW Kp Q2 (ebind A k) := by
  unfold ebind
  refine kw_bind Kp (fun e he => ?_) hA
  cases e with
  | error x => exact herr x
  | ok a => exact hk a (he a rfl)

theorem kw_ebind_ret_ok {ε α β : Type} (a : α) (k : α → OC (QB L) Dig (Except ε β)) :
    ebind (OC.ret (Except.ok a)) k = k a := rfl

/-- An `ebind` over a pure check. -/
theorem kw_ebindR {ε α β : Type} (x : Except ε α) {k : α → OC (QB L) Dig (Except ε β)} {Q2 : Except ε β → Prop}
    (herr : ∀ e, Q2 (.error e)) (hk : ∀ a, x = .ok a → KeyW Kp Q2 (k a)) : KeyW Kp Q2 (ebind (.ret x) k) := by
  unfold ebind
  cases x with
  | error e => exact herr e
  | ok a => exact hk a rfl

theorem kw_obind {α β : Type} {A : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)}
    {Q1 : α → Prop} {Q2 : Option β → Prop} (hA : KeyW Kp (fun o => ∀ a, o = some a → Q1 a) A)
    (hn : Q2 none) (hk : ∀ a, Q1 a → KeyW Kp Q2 (k a)) : KeyW Kp Q2 (obind A k) := by
  unfold obind
  refine kw_bind Kp (fun o ho => ?_) hA
  cases o with
  | none => exact hn
  | some a => exact hk a (ho a rfl)

end Calc

/-! ## 2. Transcripts -/

section Tr

variable {L : ℕ} (Kp : Option Dig → Prop)

theorem kp_of {t' t : Tr} (h : Kp t.key) (e : t'.key = t.key) : Kp t'.key := by rw [e]; exact h

theorem kw_ops : ∀ (t : Tr) (ops : List Op), Kp t.key →
    KeyW Kp (fun t' : Tr => t'.key = t.key) (jOpsOC (L := L) t ops)
  | t, [], _ => rfl
  | t, .absorb l x :: ops, h => by
    rw [jOpsOC]
    split
    · exact ⟨h, fun o => kw_ops { t with state := o } ops h⟩
    · exact kw_ops { t with state := zeroDig } ops h
  | t, .squeeze :: ops, h => by
    rw [jOpsOC]
    split
    · exact ⟨h, fun o => kw_ops { t with state := o, counter := t.counter + 1 } ops h⟩
    · exact kw_ops { t with state := zeroDig, counter := t.counter + 1 } ops h

theorem kw_new (domain : List UInt8) (k : Option Dig) (hk : Kp k) :
    KeyW Kp (fun t : Tr => t.key = k) (jcNewOC (L := L) domain k) := by
  unfold jcNewOC
  split
  · exact ⟨hk, fun _ => rfl⟩
  · rfl

theorem kw_sq (t : Tr) (h : Kp t.key) : KeyW Kp (fun r : Dig × Tr => r.2.key = t.key) (jcSqOC (L := L) t) := by
  unfold jcSqOC
  split
  · exact ⟨h, fun _ => rfl⟩
  · rfl

theorem kw_ab (t : Tr) (l x : List UInt8) (h : Kp t.key) :
    KeyW Kp (fun t' : Tr => t'.key = t.key) (jcAbOC (L := L) t l x) := kw_ops Kp t _ h

theorem kw_chVec : ∀ (t : Tr) (n : ℕ), Kp t.key →
    KeyW Kp (fun r : List Fp2 × Tr => r.2.key = t.key) (jcChVecOC (L := L) t n)
  | t, 0, _ => rfl
  | t, n + 1, h => by
    unfold jcChVecOC
    refine kw_bind Kp (fun r hr => ?_) (kw_sq Kp t h)
    refine kw_bind Kp (fun rs hrs => ?_) (kw_chVec r.2 n (kp_of Kp h hr))
    exact hrs.trans hr

theorem kw_idxLoop (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ), Kp t.key →
    KeyW Kp (fun r : List ℕ × Tr => r.2.key = t.key) (jcIdxLoopOC (L := L) bound fuel t rem acc)
  | 0, t, _, _, _ => rfl
  | fuel + 1, t, rem, acc, h => by
    rw [jcIdxLoopOC]
    split_ifs
    · rfl
    · refine kw_bind Kp (fun r hr => ?_) (kw_sq Kp t h)
      exact hr
    · refine kw_bind Kp (fun r hr => ?_) (kw_sq Kp t h)
      exact kw_mono Kp (fun z hz => hz.trans hr) (kw_idxLoop bound fuel r.2 _ _ (kp_of Kp h hr))

theorem kw_chIdx (t : Tr) (n bound : ℕ) (h : Kp t.key) :
    KeyW Kp (fun o : Option (List ℕ × Tr) => ∀ v, o = some v → v.2.key = t.key) (jcChIdxOC (L := L) t n bound) := by
  unfold jcChIdxOC
  split_ifs
  · refine kw_bind Kp (fun r hr => ?_) (kw_idxLoop Kp bound n t n [] h)
    intro v hv
    cases hv
    exact hr
  · exact fun v hv => by cases hv

theorem kw_scLoop (degree : ℕ) : ∀ (j : ℕ) (claim : Fp2) (chs : List Fp2) (rounds : List (List Fp2)) (t : Tr),
    Kp t.key → KeyW Kp (fun r : Except ScErr (Fp2 × List Fp2) × Tr => r.2.key = t.key)
      (jcScLoopOC (L := L) degree j claim chs rounds t)
  | _, _, _, [], t, _ => rfl
  | j, claim, chs, s :: ss, t, h => by
    simp only [jcScLoopOC]
    split_ifs with h1
    · rfl
    · split
      · split_ifs with h2
        · rfl
        · exact kw_bind Kp (fun t1 h1' => kw_bind Kp (fun r hr => kw_mono Kp (fun z hz => hz.trans (hr.trans h1'))
            (kw_scLoop degree (j + 1) _ _ ss r.2 (kp_of Kp (kp_of Kp h h1') hr))) (kw_sq Kp t1 (kp_of Kp h h1')))
            (kw_ab Kp t _ _ h)
      · rfl

theorem kw_scVerify (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun r : Except ScErr (Fp2 × List Fp2) × Tr => r.2.key = t.key)
      (jcScVerifyOC (L := L) claimed degree nRounds rounds t) := by
  unfold jcScVerifyOC
  split_ifs
  · rfl
  · exact kw_scLoop Kp degree 0 claimed [] rounds t h

end Tr

/-! ## 3. The slot loops -/

section Slots

variable {L : ℕ} (Kp : Option Dig → Prop)

/-- An accepted stage slot returns the transcript after `pb-term`. -/
theorem jcJStSlotStepX_t' (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (r : SlotRec) (a : Acc)
    (new : List (Lane × TermClaim)) (t' : Tr)
    (h : jcJStSlotStepX P sel s hist sp acc dr ct sv t6 = .ok (r, a, new, t')) : t' = t6 := by
  unfold jcJStSlotStepX at h
  obtain ⟨u, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨r1, a1, t1⟩, hs, h⟩ := ex_bind_ok h
  obtain ⟨df, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨cl, recs⟩, -, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, -, rfl⟩ := h
  exact (jcSlotStepX_okD P s hist sp acc dr ct sv t6 r1 a1 t1 hs).1

/-- The output predicate of a slot computation: an accepted one ends on a transcript keyed like `t`. -/
def SOk (t : Tr) (x : Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr)) : Prop :=
  ∀ v, x = .ok v → v.2.2.2.key = t.key

theorem kw_slotStep (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun x : Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) => ∀ v, x = .ok v →
      v.2.2.2.key = t.key) (jcSlotStepOC (L := L) P k s hist sp acc t) := by
  unfold jcSlotStepOC
  refine kw_bind Kp (fun dr hdr => ?_) (kw_chVec Kp t _ h)
  refine kw_bind Kp (fun t2 h2 => ?_) (kw_ab Kp dr.2 _ _ (kp_of Kp h hdr))
  refine kw_bind Kp (fun sq hsq => ?_) (kw_sq Kp t2 (kp_of Kp h (h2.trans hdr)))
  refine kw_bind Kp (fun t4 h4 => ?_) (kw_ab Kp sq.2 _ _ (kp_of Kp h (hsq.trans (h2.trans hdr))))
  refine kw_bind Kp (fun sv hsv => ?_) (kw_scVerify Kp _ _ _ _ t4 (kp_of Kp h (h4.trans (hsq.trans (h2.trans hdr)))))
  refine kw_bind Kp (fun t6 h6 => ?_)
    (kw_ab Kp sv.2 _ _ (kp_of Kp h (hsv.trans (h4.trans (hsq.trans (h2.trans hdr))))))
  intro v hv
  obtain ⟨r, a, new, t'⟩ := v
  have ht := (jcJSlotStepX_okD P k s hist sp acc dr _ sv t6 r a new t' hv).1
  show t'.key = t.key
  rw [ht]
  exact h6.trans (hsv.trans (h4.trans (hsq.trans (h2.trans hdr))))

theorem kw_slotsLoop (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      Kp t.key → KeyW Kp (SOk t) (jcSlotsLoopOC (L := L) P k b g a recs s sps acc ios t)
  | recs, s, [], acc, ios, t, _ => fun v hv => by cases hv; rfl
  | recs, s, sp :: sps, acc, ios, t, h => by
    simp only [jcSlotsLoopOC]
    refine kw_bind Kp (fun x hx => ?_) (kw_slotStep Kp P k s _ sp acc t h)
    rcases x with e | ⟨r, acc', new, t'⟩
    · exact fun v hv => by cases hv
    · have ht' : t'.key = t.key := hx _ rfl
      exact kw_mono Kp (fun z hz v hv => (hz v hv).trans ht')
        (kw_slotsLoop P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t' (kp_of Kp h ht'))

theorem kw_stSlotStep (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun x : Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) => ∀ v, x = .ok v →
      v.2.2.2.key = t.key) (jcStSlotStepOC (L := L) P sel s hist sp acc t) := by
  unfold jcStSlotStepOC
  refine kw_bind Kp (fun dr hdr => ?_) (kw_chVec Kp t _ h)
  refine kw_bind Kp (fun t2 h2 => ?_) (kw_ab Kp dr.2 _ _ (kp_of Kp h hdr))
  refine kw_bind Kp (fun sq hsq => ?_) (kw_sq Kp t2 (kp_of Kp h (h2.trans hdr)))
  refine kw_bind Kp (fun t4 h4 => ?_) (kw_ab Kp sq.2 _ _ (kp_of Kp h (hsq.trans (h2.trans hdr))))
  refine kw_bind Kp (fun sv hsv => ?_) (kw_scVerify Kp _ _ _ _ t4 (kp_of Kp h (h4.trans (hsq.trans (h2.trans hdr)))))
  refine kw_bind Kp (fun t6 h6 => ?_)
    (kw_ab Kp sv.2 _ _ (kp_of Kp h (hsv.trans (h4.trans (hsq.trans (h2.trans hdr))))))
  intro v hv
  obtain ⟨r, a, new, t'⟩ := v
  have ht := jcJStSlotStepX_t' P sel s hist sp acc dr _ sv t6 r a new t' hv
  show t'.key = t.key
  rw [ht]
  exact h6.trans (hsv.trans (h4.trans (hsq.trans (h2.trans hdr))))

theorem kw_stSlotsLoop (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      Kp t.key → KeyW Kp (SOk t) (jcStSlotsLoopOC (L := L) P elog selOf b g a recs s sps acc ios t)
  | recs, s, [], acc, ios, t, _ => fun v hv => by cases hv; rfl
  | recs, s, sp :: sps, acc, ios, t, h => by
    simp only [jcStSlotsLoopOC]
    refine kw_bind Kp (fun x hx => ?_) (kw_stSlotStep Kp _ _ s _ sp acc t h)
    rcases x with e | ⟨r, acc', new, t'⟩
    · exact fun v hv => by cases hv
    · have ht' : t'.key = t.key := hx _ rfl
      exact kw_mono Kp (fun z hz v hv => (hz v hv).trans ht')
        (kw_stSlotsLoop P elog selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t' (kp_of Kp h ht'))

end Slots

/-! ## 4. The openings -/

section Open

variable {L : ℕ} (Kp : Option Dig → Prop)

/-- The output predicate of an `Except _ Tr` computation: an accepted one ends on a transcript keyed like `t`. -/
def EOk {ε : Type} (t : Tr) (e : Except ε Tr) : Prop := ∀ t', e = .ok t' → t'.key = t.key

theorem kw_groupDraws : ∀ (n : ℕ) (t : Tr), Kp t.key → KeyW Kp (EOk t) (groupDrawsOC (L := L) n t)
  | 0, t, _ => fun t' h => by cases h; rfl
  | n + 1, t, h => by
    rw [groupDrawsOC]
    refine kw_bind Kp (fun r hr => ?_) (kw_sq Kp t h)
    split
    · exact fun t' h' => by cases h'
    · exact kw_mono Kp (fun z hz t' ht' => (hz t' ht').trans hr) (kw_groupDraws n r.2 (kp_of Kp h hr))

theorem kw_gdFold : ∀ (cs : List ℕ) (t : Tr), Kp t.key → KeyW Kp (EOk t) (gdFoldOC (L := L) cs t)
  | [], t, _ => fun t' h => by cases h; rfl
  | c :: cs, t, h => by
    rw [gdFoldOC]
    exact kw_ebind Kp (kw_groupDraws Kp c t h) (fun x t' hx => by cases hx)
      fun t' ht' => kw_mono Kp (fun z hz t'' h'' => (hz t'' h'').trans ht') (kw_gdFold cs t' (kp_of Kp h ht'))

theorem kw_openCh (counts : List ℕ) (rows prox : ℕ) (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun _ => True) (openingChallengesOC (L := L) counts rows prox t) := by
  unfold openingChallengesOC
  refine kw_ebind Kp (kw_gdFold Kp counts t h) (fun _ => trivial) fun t1 h1 => ?_
  exact kw_bindRet Kp (kw_chVec Kp t1 rows (kp_of Kp h h1)) fun _ _ => trivial

theorem kw_checkOpening (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun _ => True) (checkOpeningOC (L := L) g logN claims t) := by
  unfold checkOpeningOC
  refine kw_ebind Kp (Q1 := fun _ => True) (fun _ _ => trivial) (fun _ => trivial) fun _ _ => ?_
  refine kw_ebind Kp (Q1 := fun _ => True) (fun _ _ => trivial) (fun _ => trivial) fun _ _ => ?_
  split_ifs
  · trivial
  · exact kw_openCh Kp _ _ _ t h

theorem kw_checkTokenEp (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun _ => True) (checkTokenEpOC (L := L) cl data n t) := by
  unfold checkTokenEpOC
  split
  · split
    · split_ifs
      · exact kw_openCh Kp _ _ _ t h
      · trivial
    · trivial
  · trivial

theorem kw_rhos (rows : ℕ) : ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr), Kp t.key →
    KeyW Kp (fun r : List (List Fp2) × List Fp2 × Tr => r.2.2.key = t.key) (rhosOC (L := L) rows gs t)
  | [], t, h => by
    rw [rhosOC]
    exact kw_bindRet Kp (kw_chVec Kp t rows h) fun r hr => hr
  | g :: gs, t, h => by
    rw [rhosOC]
    refine kw_bind Kp (fun l hl => ?_) (kw_chVec Kp t _ h)
    exact kw_bindRet Kp (kw_rhos rows gs l.2 (kp_of Kp h hl)) fun rest hrest => hrest.trans hl

theorem kw_foldAb (lab : List UInt8) : ∀ (vs : List (List Fp2)) (t : Tr), Kp t.key →
    KeyW Kp (fun t' : Tr => t'.key = t.key)
      (ocFoldl (fun t v => jcAbOC (L := L) t lab (v.flatMap Fp2.toBytes)) t vs)
  | [], t, _ => rfl
  | v :: vs, t, h => by
    rw [ocFoldl]
    exact kw_bind Kp (fun t1 h1 => kw_mono Kp (fun z hz => hz.trans h1) (kw_foldAb lab vs t1 (kp_of Kp h h1)))
      (kw_ab Kp t _ _ h)

theorem kw_absorbVecs (vs : List (List Fp2)) (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun t' : Tr => t'.key = t.key) (absorbVecsOC (L := L) vs t) := by
  unfold absorbVecsOC
  exact kw_foldAb Kp _ vs t h

/-- **The PCS column loop at S's leaf asks only non-`47`-byte queries under the tag's keys.** -/
theorem colsCheckOC_mq (tag : MTag) (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) :
    ∀ (cs : List OCol) (ws : List ℕ), AllQ (MQ (L := L) tag) (colsCheckOC (lrV2OC (L := L)) tag root rows rhos evAt cs ws)
  | [], _ => by rw [colsCheckOC]; trivial
  | _ :: _, [] => by rw [colsCheckOC]; trivial
  | (j, col, salt, path) :: cs, wj :: ws => by
    rw [colsCheckOC]
    split_ifs
    · trivial
    · trivial
    · refine allQ_bind (NoTrM.colLeafOC_mq tag col salt) fun lf => allQ_bind (NoTrM.jcFoldPathOC_mq tag lf j path)
        fun r => ?_
      split_ifs
      · trivial
      · split
        · trivial
        · exact colsCheckOC_mq tag root rows rhos evAt cs ws

theorem kw_pcsVerify (tag : MTag) (hT : ∀ q : QB L, MQ tag q → Kp q.1) (prm : PcsPrm) (pt : ℕ → Fp)
    (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cm : ℕ) (claims : List Exec.ZClaim) (op : Exec.OpeningZk) (t : Tr)
    (h : Kp t.key) : KeyW Kp (EOk t) (pcsVerifyOC (lrV2OC (L := L)) tag prm pt ev root rows cm claims op t) := by
  unfold pcsVerifyOC
  split
  · exact fun t' h' => by cases h'
  split
  · exact fun t' h' => by cases h'
  split
  · exact fun t' h' => by cases h'
  split
  · exact fun t' h' => by cases h'
  refine kw_bind Kp (fun r hr => ?_) (kw_rhos Kp rows _ t h)
  split
  · exact fun t' h' => by cases h'
  refine kw_bind Kp (fun t1 h1 => ?_) (kw_absorbVecs Kp _ r.2.2 (kp_of Kp h hr))
  split
  · exact fun t' h' => by cases h'
  refine kw_bind Kp (fun t2 h2 => ?_) (kw_ab Kp t1 _ _ (kp_of Kp h (h1.trans hr)))
  refine kw_bind Kp (fun ci hci => ?_) (kw_chIdx Kp t2 _ _ (kp_of Kp h (h2.trans (h1.trans hr))))
  rcases ci with _ | ⟨idx, t3⟩
  · exact fun t' h' => by cases h'
  · have ht3 : t3.key = t.key := (hci _ rfl).trans (h2.trans (h1.trans hr))
    dsimp only
    split_ifs
    · exact fun t' h' => by cases h'
    · refine kw_bind Kp (fun e _ => ?_) (kw_allQ Kp (fun _ => trivial) (allQ_mono hT (colsCheckOC_mq _ _ _ _ _ _ _)))
      intro t' h'
      rcases e with _ | e
      · cases h'
        exact ht3
      · cases h'

theorem kw_pcsAt (tag : MTag) (hT : ∀ q : QB L, MQ tag q → Kp q.1) (logN lr' q : ℕ) (root : Dig) (rows : ℕ)
    (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) (h : Kp t.key) :
    KeyW Kp (EOk t) (pcsAtOC (lrV2OC (L := L)) tag logN lr' q root rows cl o t) := by
  unfold pcsAtOC
  exact kw_bindRet Kp (kw_pcsVerify Kp tag hT _ _ _ _ _ _ _ _ t h) fun e he t' h' => he t' ((mapErr_ok _ e t').mp h')

end Open

/-! ## 5. The mask check -/

section Mask

variable {L : ℕ} (Kp : Option Dig → Prop)

theorem kw_maskVerify (tag : MTag) (hT : ∀ q : QB L, MQ tag q → Kp q.1) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ)
    (fs : List Exec.MaskFunctional) (op : Exec.MaskOpening) (t : Tr) (h : Kp t.key) :
    KeyW Kp (EOk t) (maskVerifyOC (lrV2OC (L := L)) tag ω512 ω4096 root S fs op t) := by
  unfold maskVerifyOC
  refine kw_bind Kp (fun r0 hr0 => ?_) (kw_sq Kp t h)
  by_cases h1 : op.q.length ≠ 2 * mMsg
  · rw [if_pos h1]
    exact fun t' h' => by cases h'
  rw [if_neg h1]
  by_cases h2 : ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg))
      ≠ (combinedWeights S fs (challengeFp2Of r0.1)).2
  · rw [if_pos h2]
    exact fun t' h' => by cases h'
  rw [if_neg h2]
  refine kw_bind Kp (fun t1 h1' => ?_) (kw_ab Kp r0.2 _ _ (kp_of Kp h hr0))
  refine kw_bind Kp (fun r1 hr1 => ?_) (kw_chVec Kp t1 _ (kp_of Kp h (h1'.trans hr0)))
  by_cases h3 : op.prox.length ≠ 2 * mMsg
  · rw [if_pos h3]
    exact fun t' h' => by cases h'
  rw [if_neg h3]
  refine kw_bind Kp (fun t2 h2' => ?_) (kw_ab Kp r1.2 _ _ (kp_of Kp h (hr1.trans (h1'.trans hr0))))
  refine kw_bind Kp (fun ci hci => ?_) (kw_chIdx Kp t2 _ _ (kp_of Kp h (h2'.trans (hr1.trans (h1'.trans hr0)))))
  rcases ci with _ | ⟨idx, t5⟩
  · exact fun t' h' => by cases h'
  · have ht5 : t5.key = t.key := (hci _ rfl).trans (h2'.trans (hr1.trans (h1'.trans hr0)))
    dsimp only
    split_ifs
    · exact fun t' h' => by cases h'
    · refine kw_bind Kp (fun e _ => ?_) (kw_allQ Kp (fun _ => trivial)
        (allQ_mono hT (NoTrM.mColsOC_mq tag _ _ _ _ _ _ _ _ _ _)))
      intro t' h'
      rcases e with _ | e
      · cases h'
        exact ht5
      · cases h'

theorem kw_maskField (tag : MTag) (hT : ∀ q : QB L, MQ tag q → Kp q.1) (S : ℕ) (root : Dig)
    (fs : List Block.MaskFunctional) (mo : Block.MaskOpening) (t : Tr) (h : Kp t.key) :
    KeyW Kp (EOk t) (maskFieldOC (lrV2OC (L := L)) tag S root fs mo t) := by
  unfold maskFieldOC
  exact kw_bindRet Kp (kw_maskVerify Kp tag hT _ _ root S _ _ t h) fun e he t' h' => he t' ((mapErr_ok _ e t').mp h')

end Mask

/-! ## 6. The stage verifiers at S's leaf -/

section Stage

variable {L : ℕ} (Kp : Option Dig → Prop)

theorem kw_withPre (pre : String) (x : Except String Tr) (t : Tr) (h : EOk t x) : EOk t (withPre pre x) :=
  fun t' h' => h t' ((withPre_ok pre x t').mp h')

theorem kw_preW {x : OC (QB L) Dig (Except String Tr)} {t : Tr} {pre : String} (hx : KeyW Kp (EOk t) x) :
    KeyW Kp (fun e : Except String Tr => ∀ a, e = .ok a → a.key = t.key) (x.bind fun e => .ret (withPre pre e)) :=
  kw_bindRet Kp hx fun e he => kw_withPre pre e t he

/-- The output predicate of a stage verifier: an accepted one ends on a transcript keyed like `t`. -/
def VOk (t : Tr) {β : Type} (e : Except String (β × Tr)) : Prop := ∀ v, e = .ok v → v.2.key = t.key

theorem kw_incVerify (V : IncV) (tag : MTag) (hT : ∀ q : QB L, MQ tag q → Kp q.1) (lr' q elr eq : ℕ) (epRoot : Dig)
    (seg : StageSeg) (t : Tr) (h : Kp t.key) :
    KeyW Kp (VOk t) (incVerifyOC (lrV2OC (L := L)) V tag lr' q elr eq epRoot seg t) := by
  have herr : ∀ x, VOk (β := List (Lane × TermClaim) × List Block.ZClaim) t (.error x) := fun x v hv => by cases hv
  unfold incVerifyOC
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_bind Kp (fun t1 h1 => ?_) (kw_ops Kp t _ h)
  refine kw_bind Kp (fun p hp => ?_) (kw_chVec Kp t1 _ (kp_of Kp h h1))
  refine kw_bind Kp (fun tH hH => ?_) (kw_ops Kp p.2 _ (kp_of Kp h (hp.trans h1)))
  have kH : tH.key = t.key := hH.trans (hp.trans h1)
  refine kw_ebind Kp (kw_stSlotsLoop Kp _ _ _ _ _ _ [] 0 _ {} [] tH (kp_of Kp h kH)) herr fun r hr => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  have k4 : r.2.2.2.key = t.key := hr.trans kH
  refine kw_ebind Kp (kw_preW Kp (kw_maskField Kp tag hT _ _ _ _ _ (kp_of Kp h k4)))
    herr fun t5 h5 => ?_
  have k5 : t5.key = t.key := h5.trans k4
  refine kw_ebind Kp (Q1 := fun _ => True) (kw_mono Kp (fun _ _ _ _ => trivial) (kw_checkOpening Kp _ _ _ t5 (kp_of Kp h k5))) herr
    fun _ _ => ?_
  refine kw_ebind Kp (kw_preW Kp (kw_pcsAt Kp tag hT _ _ _ _ _ _ _ t5
    (kp_of Kp h k5))) herr fun t6 h6 => ?_
  have k6 : t6.key = t.key := h6.trans k5
  refine kw_ebind Kp (Q1 := fun _ => True) (kw_mono Kp (fun _ _ _ _ => trivial) (kw_checkOpening Kp _ _ _ t6 (kp_of Kp h k6))) herr
    fun _ _ => ?_
  refine kw_ebind Kp (kw_preW Kp (kw_pcsAt Kp tag hT _ _ _ _ _ _ _ t6
    (kp_of Kp h k6))) herr fun t7 h7 => ?_
  have k7 : t7.key = t.key := h7.trans k6
  refine kw_ebind Kp (Q1 := fun _ => True) (kw_mono Kp (fun _ _ _ _ => trivial) (kw_checkTokenEp Kp _ _ _ t7 (kp_of Kp h k7))) herr
    fun _ _ => ?_
  refine kw_ebind Kp (kw_preW Kp (kw_pcsAt Kp tag hT _ _ _ _ _ _ _ t7
    (kp_of Kp h k7))) herr fun t8 h8 => ?_
  intro v hv
  cases hv
  exact h8.trans k7

theorem kw_outcSlots (V : OutcV) (core : Core) (t : Tr) (h : Kp t.key) :
    KeyW Kp (fun x : Except String (List Fp2 × List SlotRec × Acc × List (Lane × TermClaim) × Tr) => ∀ v,
      x = .ok v → v.2.2.2.2.key = t.key) (outcSlotsOC (L := L) V core t) := by
  unfold outcSlotsOC
  refine kw_bind Kp (fun t1 h1 => ?_) (kw_ops Kp t _ h)
  refine kw_bind Kp (fun p hp => ?_) (kw_chVec Kp t1 _ (kp_of Kp h h1))
  refine kw_bind Kp (fun tH hH => ?_) (kw_ops Kp p.2 _ (kp_of Kp h (hp.trans h1)))
  have kH : tH.key = t.key := hH.trans (hp.trans h1)
  refine kw_bind Kp (fun x hx => ?_) (kw_stSlotsLoop Kp _ _ _ _ _ _ [] 0 _ {} [] tH (kp_of Kp h kH))
  intro v hv
  rcases x with e | r
  · cases hv
  · cases hv
    exact (hx r rfl).trans kH

theorem kw_outcVerify (V : OutcV) (tag : MTag) (hT : ∀ q : QB L, MQ tag q → Kp q.1) (lr' q : ℕ) (seg : StageSeg)
    (t : Tr) (h : Kp t.key) :
    KeyW Kp (VOk t) (outcVerifyOC (lrV2OC (L := L)) V tag lr' q seg t) := by
  have herr : ∀ x, VOk (β := List (Lane × TermClaim) × List Block.ZClaim) t (.error x) := fun x v hv => by cases hv
  unfold outcVerifyOC
  generalize ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoA V = gA
  generalize ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoH V = gH
  generalize V.lay = ly
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebind Kp (kw_outcSlots Kp V seg.core t h) herr fun r hr => ?_
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebind Kp (kw_preW Kp (kw_maskField Kp tag hT _ _ _ _ _ (kp_of Kp h hr))) herr fun t5 h5 => ?_
  have k5 : t5.key = t.key := h5.trans hr
  refine kw_ebindR Kp _ herr fun _ _ => ?_
  refine kw_ebind Kp (Q1 := fun _ => True) (kw_mono Kp (fun _ _ _ _ => trivial)
    (kw_checkOpening Kp _ _ _ t5 (kp_of Kp h k5))) herr fun _ _ => ?_
  refine kw_ebind Kp (kw_preW Kp (kw_pcsAt Kp tag hT _ _ _ _ _ _ _ t5 (kp_of Kp h k5))) herr fun t6 h6 => ?_
  have k6 : t6.key = t.key := h6.trans k5
  refine kw_ebind Kp (Q1 := fun _ => True) (kw_mono Kp (fun _ _ _ _ => trivial)
    (kw_checkOpening Kp _ _ _ t6 (kp_of Kp h k6))) herr fun _ _ => ?_
  refine kw_ebind Kp (kw_preW Kp (kw_pcsAt Kp tag hT _ _ _ _ _ _ _ t6 (kp_of Kp h k6))) herr fun t7 h7 => ?_
  intro v hv
  cases hv
  exact h7.trans k6

end Stage

/-! ## 7. Non-vacuity -/

section NonVac

/-- The fixture transcript: zero state, counter `0`, key `none`. -/
def fxKT : Tr := ⟨zeroDig, 0, none⟩

theorem fx_kw : KeyW (L := 64) (fun k => k = none) (fun r : Dig × Tr => r.2.key = fxKT.key) (jcSqOC fxKT) :=
  kw_sq _ fxKT rfl

theorem fx_kw_fail : ¬ KeyW (L := 64) (fun k => k ≠ none) (fun _ : Dig × Tr => True) (jcSqOC fxKT) := by
  unfold jcSqOC
  rw [dif_pos (by rw [NoTrG.sqMsg_len]; decide)]
  intro h
  exact h.1 rfl

/-- Honest: a squeeze from a transcript keyed `none` asks only at `none`; control: it does not ask only outside
`none`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := KeyW (L := 64) (fun k => k = none) (fun r : Dig × Tr => r.2.key = fxKT.key) (jcSqOC fxKT) ∧
    ¬ KeyW (L := 64) (fun k => k ≠ none) (fun _ : Dig × Tr => True) (jcSqOC fxKT)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_kw, fx_kw_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedKW
