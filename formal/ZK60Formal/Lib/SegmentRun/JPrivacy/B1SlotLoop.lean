/-
Route (b1), D110, item 2c, step 5 (part 2b): the tagged twins of the slot loops, prover and verifier.

* `liftI`, `fgt_bindC_liftI` (a pure tail mapped past the position information), **`ebindC`** (the count-threading
  `Except` bind), `fgt_ebindC`, `run_ebindC`, `rlog_ebindC`, `honest_ebindC`.
* **`ownedSlotT`**, **`advanceT`**, **`proveLoopT`** (twins of `QLSlot.ownedSlotOC`, `advanceOC`, `proveLoopOC`; the
  loop returns one `SlotI` per slot), `fgt_proveLoopT` (it forgets to `proveLoopOC`, no premise),
  **`honest_proveLoopT`** (honest at every oracle, no premise).
* **`SlotsOk`** (the slots' spines and `pb-term`s held at their infos' positions), `slotsOk_mono`,
  **`proveLoopT_some`** (on success the loop's slots are `SlotsOk` at the log after it, from the loop's start
  transcript, and the loop ends at the last slot's transcript).
* **`vLoopT`** (twin of the verifier's slot loop `SrcRep.jcSlotsLoopOC`), **`toOC_vLoopT`**, **`honest_vLoopT`**
  (honest when the prover's slots are `SlotsOk`).

Fixture: the empty loop returns its cursor and no info, with no fresh point; failure control: `SlotsOk` of one slot
with no info is false.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Slot

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (ownSlotData checkSelected OwnedRun)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (ownedSlotOC advanceOC proveLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsLoopOC jcSlotStepOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot
open private orRefuse from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-! ## 1. Except binds carrying position information -/

section Gen

variable {Q D : Type}

/-- A pure tail mapped past the position information (a refusal carries the default information). -/
def liftI {ε ε' α β δ : Type} [Inhabited δ] (g : Except ε α → Except ε' β) : Except ε (α × δ) → Except ε' (β × δ)
  | .error e => (g (.error e)).map fun z => (z, default)
  | .ok (y, i) => (g (.ok y)).map fun z => (z, i)

theorem map_fst_liftI {ε ε' α β δ : Type} [Inhabited δ] (g : Except ε α → Except ε' β) (x : Except ε (α × δ)) :
    Except.map Prod.fst (liftI g x) = g (x.map Prod.fst) := by
  rcases x with e | ⟨y, i⟩
  · exact b1sl_map_fst _ _
  · exact b1sl_map_fst _ _

theorem fgt_bindC_liftI {ε ε' α β δ : Type} [Inhabited δ] (T : TOC Q D (Except ε (α × δ))) (c : ℕ)
    (g : Except ε α → Except ε' β) (S : OC Q D (Except ε α)) (hT : fgt (Except.map Prod.fst) T = S) :
    fgt (Except.map Prod.fst) (bindC T c fun x _ => ret (liftI g x)) = S.bind fun x => .ret (g x) := by
  rw [← hT]
  unfold fgt
  rw [toOC_bindC_eq (G := fun x => .ret (liftI g x)) T c _ (fun _ _ => rfl), b1_oc_bind_assoc, b1_oc_bind_assoc]
  congr 1
  funext x
  show OC.ret (Except.map Prod.fst (liftI g x)) = OC.ret (g (Except.map Prod.fst x))
  rw [map_fst_liftI g]

theorem liftI_ok {ε ε' α β δ : Type} [Inhabited δ] (g : Except ε α → Except ε' β)
    (hg : ∀ e v, g (.error e) ≠ .ok v) (x : Except ε (α × δ)) (w : β × δ) (h : liftI g x = .ok w) :
    ∃ y, x = .ok (y, w.2) ∧ g (.ok y) = .ok w.1 := by
  rcases x with e | ⟨y, i⟩
  · exfalso
    unfold liftI at h
    dsimp only at h
    rcases hge : g (.error e) with e' | v
    · rw [hge] at h
      cases h
    · exact hg e v hge
  · unfold liftI at h
    dsimp only at h
    rcases hgy : g (.ok y) with e' | v
    · rw [hgy] at h
      cases h
    · rw [hgy] at h
      cases h
      exact ⟨y, rfl, hgy⟩

/-- **The count-threading `Except` bind.** -/
def ebindC {ε α β : Type} (T : TOC Q D (Except ε α)) (c : ℕ) (k : α → ℕ → TOC Q D (Except ε β)) :
    TOC Q D (Except ε β) :=
  bindC T c fun e m => match e with
    | .error x => ret (.error x)
    | .ok a => k a m

theorem fgt_ebindC {ε α β δ δ' : Type} (T : TOC Q D (Except ε (α × δ))) (c : ℕ)
    (k : α × δ → ℕ → TOC Q D (Except ε (β × δ'))) (S : OC Q D (Except ε α)) (K : α → OC Q D (Except ε β))
    (hT : fgt (Except.map Prod.fst) T = S) (hk : ∀ x m, fgt (Except.map Prod.fst) (k x m) = K x.1) :
    fgt (Except.map Prod.fst) (ebindC T c k) = ebind S K := by
  unfold ebindC ebind
  rw [fgt_bindC_eq (G := fun e => match e with
    | .error x => .ret (.error x)
    | .ok a => K a.1) T c _ (fun e m => by
      rcases e with x | a
      · rfl
      · exact hk a m)]
  rw [← hT]
  unfold fgt
  rw [b1_oc_bind_assoc]
  congr 1
  funext e
  rcases e with x | ⟨a, i⟩ <;> rfl

theorem run_ebindC {ε α β : Type} (H : Q → D) (T : TOC Q D (Except ε α)) (c : ℕ) (k : α → ℕ → TOC Q D (Except ε β)) :
    (ebindC T c k).run H = (T.run H).bind fun a => (k a (c + (rlog H T).length)).run H := by
  unfold ebindC
  rw [run_bindC]
  cases T.run H <;> rfl

theorem rlog_ebindC {ε α β : Type} (H : Q → D) (T : TOC Q D (Except ε α)) (c : ℕ)
    (k : α → ℕ → TOC Q D (Except ε β)) (a : α) (h : T.run H = .ok a) :
    rlog H (ebindC T c k) = rlog H T ++ rlog H (k a (c + (rlog H T).length)) := by
  unfold ebindC
  rw [rlog_bindC, h]

theorem honest_ebindC {ε α β : Type} [Inhabited Q] (H : Q → D) (T : TOC Q D (Except ε α)) (c : ℕ)
    (k : α → ℕ → TOC Q D (Except ε β)) (log : List Q) (hT : Honest H T log)
    (hk : ∀ a, T.run H = .ok a → Honest H (k a (c + (rlog H T).length)) (log ++ rlog H T)) :
    Honest H (ebindC T c k) log := by
  unfold ebindC
  rw [honest_bindC]
  refine ⟨hT, ?_⟩
  revert hk
  cases T.run H with
  | error x => exact fun _ => trivial
  | ok a => exact fun hk => hk a rfl

end Gen

/-! ## 2. The prover's loop -/

section Prover

variable {L : ℕ}

/-- The owned slot's pure tail (`ownedSlotOC`'s continuation). -/
def ownPost (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane) (s : ℕ) (hist : Hist) (next : LivePairs)
    (census : Census) (stage : Stage) (x : Except Unit (SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)) :
    Except Unit OwnedRun := do
  let r ← x
  let checked ← checkSelected P plane pair lane s hist r
  let c ← orRefuse (pushAll census stage r.2.2.2.1)
  .ok ⟨r, checked, next, c⟩

/-- **The owned slot's twin** (`ownedSlotOC`). -/
def ownedSlotT (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp) (stage : Stage) (lane : Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) (c : ℕ) :
    TOC (QB L) Dig (Except Unit (OwnedRun × SlotI)) :=
  match pairs.take stage lane with
  | none => ret (.error ())
  | some (pair, next) =>
    bindC (jStSlotProveT P (ownSlotData P D lane plane pair) (some lane) s hist acc tr c) c fun x _ =>
      ret (liftI (ownPost P plane pair lane s hist next census stage) x)

theorem fgt_ownedSlotT (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp) (stage : Stage) (lane : Lane)
    (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) (c : ℕ) :
    fgt (Except.map Prod.fst) (ownedSlotT (L := L) P D plane stage lane s hist acc tr pairs census c) =
      ownedSlotOC P D plane stage lane s hist acc tr pairs census := by
  unfold ownedSlotT ownedSlotOC
  rcases pairs.take stage lane with _ | ⟨pair, next⟩
  · rfl
  · exact fgt_bindC_liftI _ c _ _ (fgt_jStSlotProveT _ _ _ _ _ _ _ c)

/-- **One step of the loop's twin** (`advanceOC`). -/
def advanceT (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (before : SlotCursor) (c : ℕ) :
    TOC (QB L) Dig (Except Unit ((SlotProof × SlotCursor) × SlotI)) :=
  match sel s with
  | none =>
    bindC (jStSlotProveT (atLog P (elog s)) (D s Fp2.zero) none s (histOf beta gamma alpha before.recs) before.acc
      before.tr c) c fun x _ => ret (liftI (fun x => x.map fun r => appendSlot before r before.pairs before.census) x)
  | some lane =>
    bindC (ownedSlotT (atLog P (elog s)) (D s) (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s
      (histOf beta gamma alpha before.recs) before.acc before.tr before.pairs before.census c) c fun x _ =>
        ret (liftI (fun x => x.map fun r => appendSlot before r.slot r.pairs r.census) x)

theorem fgt_advanceT (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (before : SlotCursor) (c : ℕ) :
    fgt (Except.map Prod.fst) (advanceT (L := L) P elog sel D prepared stage beta gamma alpha s before c) =
      advanceOC P elog sel D prepared stage beta gamma alpha s before := by
  unfold advanceT advanceOC
  rcases sel s with _ | lane
  · exact fgt_bindC_liftI _ c _ _ (fgt_jStSlotProveT _ _ _ _ _ _ _ c)
  · exact fgt_bindC_liftI _ c _ _ (fgt_ownedSlotT _ _ _ _ _ _ _ _ _ _ _ c)

/-- **The loop's twin** (`proveLoopOC`): one `SlotI` per slot. -/
def proveLoopT (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) : ℕ → ℕ → SlotCursor → ℕ →
      TOC (QB L) Dig (Except Unit ((List SlotProof × SlotCursor) × List SlotI))
  | 0, _, st, _ => ret (.ok (([], st), []))
  | m + 1, s, st, c =>
    ebindC (advanceT P elog sel D prepared stage beta gamma alpha s st c) c fun pn c1 =>
      ebindC (proveLoopT P elog sel D prepared stage beta gamma alpha m (s + 1) pn.1.2 c1) c1 fun tl _ =>
        ret (.ok ((pn.1.1 :: tl.1.1, tl.1.2), pn.2 :: tl.2))

/-- **The loop's twin forgets to the loop**, with no premise. -/
theorem fgt_proveLoopT (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) : ∀ (m s : ℕ) (st : SlotCursor) (c : ℕ),
      fgt (Except.map Prod.fst) (proveLoopT (L := L) P elog sel D prepared stage beta gamma alpha m s st c) =
        proveLoopOC P elog sel D prepared stage beta gamma alpha m s st
  | 0, s, st, c => by
    rw [proveLoopT, proveLoopOC]
    rfl
  | m + 1, s, st, c => by
    rw [proveLoopT, proveLoopOC]
    exact fgt_ebindC _ c _ _ _ (fgt_advanceT P elog sel D prepared stage beta gamma alpha s st c) fun pn c1 =>
      fgt_ebindC _ c1 _ _ _ (fgt_proveLoopT P elog sel D prepared stage beta gamma alpha m (s + 1) pn.1.2 c1)
        fun tl _ => rfl

theorem honest_ownedSlotT (G : QB L → Dig) (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp)
    (stage : Stage) (lane : Lane) (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census)
    (c : ℕ) (log : List (QB L)) (hc : log.length = c) :
    Honest G (ownedSlotT P D plane stage lane s hist acc tr pairs census c) log := by
  unfold ownedSlotT
  rcases pairs.take stage lane with _ | ⟨pair, next⟩
  · trivial
  · rw [honest_bindC]
    exact ⟨honest_jStSlotProveT G _ _ _ _ _ _ _ c log hc, trivial⟩

theorem honest_advanceT (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (before : SlotCursor) (c : ℕ) (log : List (QB L)) (hc : log.length = c) :
    Honest G (advanceT P elog sel D prepared stage beta gamma alpha s before c) log := by
  unfold advanceT
  rcases sel s with _ | lane
  · rw [honest_bindC]
    exact ⟨honest_jStSlotProveT G _ _ _ _ _ _ _ c log hc, trivial⟩
  · rw [honest_bindC]
    exact ⟨honest_ownedSlotT G _ _ _ _ _ _ _ _ _ _ _ c log hc, trivial⟩

/-- **The loop's twin is honest** at every oracle. -/
theorem honest_proveLoopT (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) : ∀ (m s : ℕ) (st : SlotCursor) (c : ℕ) (log : List (QB L)), log.length = c →
      Honest G (proveLoopT P elog sel D prepared stage beta gamma alpha m s st c) log
  | 0, _, _, _, _, _ => trivial
  | m + 1, s, st, c, log, hc => by
    rw [proveLoopT]
    refine honest_ebindC G _ c _ log (honest_advanceT G P elog sel D prepared stage beta gamma alpha s st c log hc)
      fun pn _ => honest_ebindC G _ _ _ _ (honest_proveLoopT G P elog sel D prepared stage beta gamma alpha m (s + 1)
        pn.1.2 _ _ (by rw [List.length_append, hc])) fun _ _ => trivial

end Prover

/-! ## 3. The slots held in the log -/

section Held

variable {L : ℕ}

/-- **The slots' spines and `pb-term`s are held at their infos' positions**, slot after slot from `t`. -/
def SlotsOk (G : QB L → Dig) (log : List (QB L)) (d : ℕ → ℕ) : ℕ → Tr → List SlotProof → List SlotI → Prop
  | _, _, [], _ => True
  | _, _, _ :: _, [] => False
  | s, t, sp :: sps, i :: is =>
    (∀ j < (OC.queries G (slotSpine (L := L) (d s) s sp t)).length,
      log[i.1 + j]? = (OC.queries G (slotSpine (L := L) (d s) s sp t))[j]?) ∧
    (∀ j < (OC.queries G (slotTerm (L := L) sp ((slotSpine (L := L) (d s) s sp t).run G))).length,
      log[i.2 + j]? = (OC.queries G (slotTerm (L := L) sp ((slotSpine (L := L) (d s) s sp t).run G)))[j]?) ∧
    SlotsOk G log d (s + 1) ((slotTerm (L := L) sp ((slotSpine (L := L) (d s) s sp t).run G)).run G) sps is

theorem slotsOk_mono (G : QB L → Dig) (log log' : List (QB L)) (d : ℕ → ℕ) :
    ∀ (s : ℕ) (t : Tr) (sps : List SlotProof) (is : List SlotI), SlotsOk G log d s t sps is →
      SlotsOk G (log ++ log') d s t sps is
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, [], h => h
  | s, _t, _sp :: sps, _i :: is, ⟨h1, h2, h3⟩ =>
    ⟨b1sl_blk_ext _ _ _ _ h1, b1sl_blk_ext _ _ _ _ h2, slotsOk_mono G log log' d (s + 1) _ sps is h3⟩

/-- The transcript after the slots, slot after slot from `t`. -/
def slotsEnd (G : QB L → Dig) (d : ℕ → ℕ) : ℕ → Tr → List SlotProof → Tr
  | _, t, [] => t
  | s, t, sp :: sps => slotsEnd G d (s + 1) ((slotTerm (L := L) sp ((slotSpine (L := L) (d s) s sp t).run G)).run G) sps

theorem ownPost_ok (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane) (s : ℕ) (hist : Hist)
    (next : LivePairs) (census : Census) (stage : Stage)
    (z : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr) (r : OwnedRun)
    (h : ownPost P plane pair lane s hist next census stage (.ok z) = .ok r) : r.slot = z := by
  unfold ownPost at h
  obtain ⟨r0, hr0, h⟩ := b1sl_bind_ok h
  cases hr0
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  cases h
  rfl

/-- **One step on success**: its fresh log is the slot's spine and `pb-term` at the info's positions; the cursor moves
to the transcript after `pb-term`. -/
theorem advanceT_some (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (before : SlotCursor) (c : ℕ) (sp : SlotProof) (nx : SlotCursor) (i : SlotI)
    (h : (advanceT (L := L) P elog sel D prepared stage beta gamma alpha s before c).run G = .ok ((sp, nx), i)) :
    i.1 = c ∧ i.2 = c + (OC.queries G (slotSpine (L := L) (P.draws s) s sp before.tr)).length ∧
      rlog G (advanceT P elog sel D prepared stage beta gamma alpha s before c) =
        OC.queries G (slotSpine (L := L) (P.draws s) s sp before.tr) ++
          OC.queries G (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp before.tr).run G)) ∧
      nx.tr = (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp before.tr).run G)).run G := by
  unfold advanceT at h ⊢
  rcases hsel : sel s with _ | lane
  · rw [hsel] at h
    dsimp only at h ⊢
    rw [run_bindC, b1sl_run_ret] at h
    rw [rlog_bindC, b1sl_rlog_ret, List.append_nil]
    obtain ⟨z, hz, hg⟩ := liftI_ok _ (fun e v h => by cases h) _ _ h
    have hg' := Except.ok.inj hg
    have hsp : z.1 = sp := congrArg Prod.fst hg'
    have hnx : z.2.2.2.2 = nx.tr := congrArg (fun p => p.2.tr) hg'
    obtain ⟨hi1, hi2, hrl, ht⟩ := jStSlotProveT_some G _ _ _ _ _ _ _ c z i hz
    rw [← hsp, ← hnx]
    exact ⟨hi1, hi2, hrl, ht⟩
  · rw [hsel] at h
    dsimp only at h ⊢
    rw [run_bindC, b1sl_run_ret] at h
    rw [rlog_bindC, b1sl_rlog_ret, List.append_nil]
    unfold ownedSlotT at h ⊢
    rcases htk : before.pairs.take stage lane with _ | ⟨pair, next⟩
    · rw [htk] at h
      cases h
    rw [htk] at h
    dsimp only at h ⊢
    rw [run_bindC, b1sl_run_ret] at h
    rw [rlog_bindC, b1sl_rlog_ret, List.append_nil]
    obtain ⟨ro, h1, hg⟩ := liftI_ok _ (fun e v h => by cases h) _ _ h
    obtain ⟨z, hz, hpost⟩ := liftI_ok _ (fun e v h => by cases h) _ _ h1
    have hro := ownPost_ok _ _ _ _ _ _ _ _ _ z ro hpost
    have hg' := Except.ok.inj hg
    have hsp : ro.slot.1 = sp := congrArg Prod.fst hg'
    have hnx : ro.slot.2.2.2.2 = nx.tr := congrArg (fun p => p.2.tr) hg'
    rw [hro] at hsp hnx
    obtain ⟨hi1, hi2, hrl, ht⟩ := jStSlotProveT_some G _ _ _ _ _ _ _ c z i hz
    rw [← hsp, ← hnx]
    exact ⟨hi1, hi2, hrl, ht⟩

/-- **The loop's twin on success**: its slots are held at their infos' positions in the log after it, slot after slot
from the loop's start transcript, and the loop ends at the last slot's transcript. -/
theorem proveLoopT_some (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) : ∀ (m s : ℕ) (st : SlotCursor) (c : ℕ) (sps : List SlotProof) (st' : SlotCursor)
      (is : List SlotI),
      (proveLoopT (L := L) P elog sel D prepared stage beta gamma alpha m s st c).run G = .ok ((sps, st'), is) →
      ∀ log₀ : List (QB L), log₀.length = c →
        SlotsOk G (log₀ ++ rlog G (proveLoopT P elog sel D prepared stage beta gamma alpha m s st c)) P.draws s st.tr
          sps is ∧ st'.tr = slotsEnd G P.draws s st.tr sps
  | 0, s, st, c, sps, st', is, h, log₀, _ => by
    rw [proveLoopT] at h
    cases h
    exact ⟨trivial, rfl⟩
  | m + 1, s, st, c, sps, st', is, h, log₀, hc => by
    rw [proveLoopT] at h ⊢
    rw [run_ebindC] at h
    obtain ⟨⟨⟨sp, nx⟩, i⟩, ha, h⟩ := b1sl_bind_ok h
    rw [run_ebindC] at h
    obtain ⟨⟨⟨sps', st''⟩, is'⟩, hl, h⟩ := b1sl_bind_ok h
    cases h
    obtain ⟨hi1, hi2, hrl, ht⟩ := advanceT_some G P elog sel D prepared stage beta gamma alpha s st c sp nx i ha
    rw [rlog_ebindC G _ c _ _ ha, rlog_ebindC G _ _ _ _ hl, b1sl_rlog_ret, List.append_nil]
    have ih := proveLoopT_some G P elog sel D prepared stage beta gamma alpha m (s + 1) nx _ sps' st'' is' hl
      (log₀ ++ rlog G (advanceT P elog sel D prepared stage beta gamma alpha s st c))
      (by rw [List.length_append, hc])
    rw [ht] at ih
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_, ?_⟩, ih.2⟩
    · dsimp only at hj ⊢
      rw [hi1, hrl, List.append_assoc, b1sl_off _ _ c j hc, List.getElem?_append_left hj]
    · dsimp only at hj ⊢
      rw [hi2, hrl, List.append_assoc, Nat.add_assoc, b1sl_off _ _ c _ hc, b1sl_off _ _ _ j rfl,
        List.getElem?_append_left hj]
    · rw [← List.append_assoc]
      exact ih.1

end Held

/-! ## 4. The verifier's loop -/

section Verifier

variable {L : ℕ}

/-- **The verifier loop's twin** (`jcSlotsLoopOC`): slot by slot, the verifier slot's twin at the next info. -/
def vLoopT (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr → List SlotI → ℕ →
      TOC (QB L) Dig (Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr))
  | recs, _, [], acc, ios, t, _, _ => ret (.ok (recs, acc, ios, t))
  | recs, s, sp :: sps, acc, ios, t, is, c =>
    bindC (vSlotT P k s (histOf b g a recs) sp acc t (is.headD (0, 0)) c) c fun x c' =>
      match x with
      | .error e => ret (.error e)
      | .ok (r, acc', new, t') => vLoopT P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t' is.tail c'

/-- **The verifier loop's twin forgets to the verifier loop.** -/
theorem toOC_vLoopT (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI) (c : ℕ),
      toOC (vLoopT (L := L) P k b g a recs s sps acc ios t is c) = jcSlotsLoopOC P k b g a recs s sps acc ios t
  | recs, s, [], acc, ios, t, is, c => rfl
  | recs, s, sp :: sps, acc, ios, t, is, c => by
    rw [vLoopT, jcSlotsLoopOC]
    rw [toOC_bindC_eq (G := fun x => match x with
      | .error e => .ret (.error e)
      | .ok (r, acc', new, t') => jcSlotsLoopOC P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t') _ c _
      (fun x c' => by
        rcases x with e | ⟨r, acc', new, t'⟩
        · rfl
        · exact toOC_vLoopT P k b g a _ _ sps _ _ t' is.tail c'), toOC_vSlotT]
    rfl

/-- **The verifier loop's twin is honest** when the prover's slots are held at their infos' positions. -/
theorem honest_vLoopT (G : QB L → Dig) (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI) (c : ℕ) (log : List (QB L)), SlotsOk G log P.draws s t sps is →
      Honest G (vLoopT P k b g a recs s sps acc ios t is c) log
  | recs, s, [], acc, ios, t, is, c, log, _ => trivial
  | recs, s, sp :: sps, acc, ios, t, [], c, log, h => (h : False).elim
  | recs, s, sp :: sps, acc, ios, t, i :: is, c, log, ⟨h1, h2, h3⟩ => by
    rw [vLoopT, honest_bindC]
    refine ⟨honest_vSlotT G P k s _ sp acc t i c log h1 h2, ?_⟩
    rcases hx : (vSlotT (L := L) P k s (histOf b g a recs) sp acc t ((i :: is).headD (0, 0)) c).run G with
      e | ⟨r, acc', new, t'⟩
    · trivial
    · have ht := vSlotT_ok G P k s _ sp acc t i c _ hx
      dsimp only at ht ⊢
      rw [ht]
      exact honest_vLoopT G P k b g a _ _ sps _ _ _ is _ _ (slotsOk_mono G log _ P.draws _ _ sps is h3)

end Verifier

/-! ## 5. Fixture and failure control -/

section NonVac

/-- **Fixture**: the loop of zero slots returns its cursor and no information, with no fresh point. -/
theorem b1slp_zero (G : QB 64 → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (st : SlotCursor) (c : ℕ) :
    (proveLoopT P elog sel D prepared stage beta gamma alpha 0 s st c).run G = .ok (([], st), []) ∧
      rlog G (proveLoopT P elog sel D prepared stage beta gamma alpha 0 s st c) = [] := by
  rw [proveLoopT]
  exact ⟨rfl, rfl⟩

/-- **Failure control**: one slot with no position information is never held. -/
theorem b1slp_noinfo (G : QB 64 → Dig) (log : List (QB 64)) (d : ℕ → ℕ) (s : ℕ) (t : Tr) (sp : SlotProof) :
    ¬ SlotsOk G log d s t [sp] [] := id

/-- **Non-vacuity**: at zero slots the loop's twin returns its cursor with no fresh point, and a slot without
information is never held. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises m := m = 0
  honestAccepts m := ∀ (G : QB 64 → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (st : SlotCursor) (sp : SlotProof),
    rlog G (proveLoopT P elog sel D prepared stage beta gamma alpha m 0 st 0) = [] ∧
      ¬ SlotsOk G [] P.draws 0 st.tr [sp] []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun G P elog sel D prepared stage beta gamma alpha st sp =>
    ⟨(b1slp_zero G P elog sel D prepared stage beta gamma alpha 0 st 0).2, b1slp_noinfo G [] P.draws 0 st.tr sp⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop
