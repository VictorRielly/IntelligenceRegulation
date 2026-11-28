/-
D63 step L9 (the executable verifier), the [A26] split evaluation carried one level further up, from `blockSlots`
(`ExecBlockVerifySplit.lean`) to `verify_core` (`blockVerify`), `verify_one_fork` (`forkVerify`) and the stage's slot
loop (`stSlotsLoop`, `StageVerifyExecLay.lean`). Here:
* `blockVerifySplit`, `forkVerifySplit`, `stSlotsLoopSplit`: the twins of `blockVerify`, `forkVerify`, `stSlotsLoop`,
  line for line, differing from the original only in one name each (`blockSlots` → `blockSlotsSplit` in
  `blockVerifySplit`; `blockVerify` → `blockVerifySplit` in `forkVerifySplit`; `slotStep` → `slotStepSplit` and the
  recursive call in `stSlotsLoopSplit`);
* `blockVerifySplit_mapError`, `forkVerifySplit_mapError`, `stSlotsLoopSplit_mapError`: each twin and its original
  refuse together and agree on every accepted result; only the refusal text may differ. No hypothesis;
* `ok_iff_of_mapError_unit` (one general fact about `Except`) and the acceptance corollaries
  `blockVerifySplit_ok_iff`, `forkVerifySplit_ok_iff`, `stSlotsLoopSplit_ok_iff`: for every result `r`, the twin
  accepts with `r` exactly when the original does.
-/
import ZK60Formal.ExecBlockVerifySplit
import ZK60Formal.StageVerifyExecLay

set_option autoImplicit false

namespace ZK60.Exec.Block

/-! ## Acceptance from the refusal-forgetting equality -/

/-- Two `Except` values equal once the refusal text is forgotten accept with the same result. -/
theorem ok_iff_of_mapError_unit {ε α : Type} {x y : Except ε α}
    (h : x.mapError (fun _ => ()) = y.mapError (fun _ => ())) (r : α) : x = .ok r ↔ y = .ok r := by
  cases x <;> cases y <;> simp_all [Except.mapError]

section Verify

variable (H : HIn → Dig)

/-- **`verify_core`, the split evaluation**: `blockVerify` with the slot phase through `blockSlotsSplit`. -/
def blockVerifySplit (P : BlockParams) (core : Core) (t : Tr) : Except String ((List ZClaim × List ZClaim) × Tr) := do
  P.preChecks
  pathsDepth "A" P.aPath 0 core.aOpen.columns
  pathsDepth "H" P.hPath 0 core.hOpen.columns
  pathsDepth "M" P.maskPath 0 core.maskOpen.columns
  let (_, _, acc, t) ← blockSlotsSplit H P core t
  let fs := acc.fs ++ acc.hostFs
  if fs.length ≠ P.nFunctionals then throw "private block: functional count differs from the declared schedule"
  let t ← match P.maskVerify H core.maskRoot fs core.maskOpen t with
    | .ok t => pure t
    | .error e => throw s!"M: {e}"
  let hc := acc.claims.h ++ [P.logupSumClaim]
  P.checkOpening H .a acc.claims.a t
  let t ← match P.pcsVerify H .a core.aRoot acc.claims.a core.aOpen t with
    | .ok t => pure t
    | .error e => throw s!"A: {e}"
  P.checkOpening H .h hc t
  let t ← match P.pcsVerify H .h core.hRoot hc core.hOpen t with
    | .ok t => pure t
    | .error e => throw s!"H: {e}"
  pure ((acc.claims.inp, acc.claims.out), t)

/-- **The split `verify_core` is `blockVerify`**: a refusal exactly when the other refuses, the same claims and
transcript when either accepts (the refusal text forgotten). -/
theorem blockVerifySplit_mapError (P : BlockParams) (core : Core) (t : Tr) :
    (blockVerifySplit H P core t).mapError (fun _ => ()) = (blockVerify H P core t).mapError (fun _ => ()) := by
  unfold blockVerifySplit blockVerify
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  exact mapError_bind_left _ _ _ (blockSlotsSplit_mapError H P core t)

/-- **`verify_one_fork`, the split evaluation**: `forkVerify` over `blockVerifySplit`. -/
def forkVerifySplit (P : BlockParams) (bindg : Dig) (l k : ℕ) (t : Tr) (bytes : List UInt8) :
    Except String ((List ZClaim × List ZClaim) × Tr) := do
  let (core, endTag) ← decodeFork P.geom bindg l k (posTag H t) bytes
  let (io, t') ← blockVerifySplit H P core t
  if posTag H t' ≠ endTag then throw s!"fork {k}'s end tag is not the verifier's own fork-{k} position"
  pure (io, t')

/-- **The split `verify_one_fork` is `forkVerify`**, refusal for refusal. -/
theorem forkVerifySplit_mapError (P : BlockParams) (bindg : Dig) (l k : ℕ) (t : Tr) (bytes : List UInt8) :
    (forkVerifySplit H P bindg l k t bytes).mapError (fun _ => ())
      = (forkVerify H P bindg l k t bytes).mapError (fun _ => ()) := by
  unfold forkVerifySplit forkVerify
  refine mapError_bind_congr _ _ _ _ (fun x _ => ?_)
  obtain ⟨core, endTag⟩ := x
  exact mapError_bind_left _ _ _ (blockVerifySplit_mapError H P core t)

/-- Acceptance: `blockVerifySplit` accepts with `r` exactly when `blockVerify` does. -/
theorem blockVerifySplit_ok_iff (P : BlockParams) (core : Core) (t : Tr) (r : (List ZClaim × List ZClaim) × Tr) :
    blockVerifySplit H P core t = .ok r ↔ blockVerify H P core t = .ok r :=
  ok_iff_of_mapError_unit (blockVerifySplit_mapError H P core t) r

/-- Acceptance: `forkVerifySplit` accepts with `r` exactly when `forkVerify` does. -/
theorem forkVerifySplit_ok_iff (P : BlockParams) (bindg : Dig) (l k : ℕ) (t : Tr) (bytes : List UInt8)
    (r : (List ZClaim × List ZClaim) × Tr) :
    forkVerifySplit H P bindg l k t bytes = .ok r ↔ forkVerify H P bindg l k t bytes = .ok r :=
  ok_iff_of_mapError_unit (forkVerifySplit_mapError H P bindg l k t bytes) r

end Verify

end ZK60.Exec.Block

namespace ZK60.Exec.StageV

open ZK60.Exec ZK60.Exec.Block

section Loop

variable (H : HIn → Dig)

/-- **The stage's slot loop, the split evaluation**: `stSlotsLoop` over `slotStepSplit`. -/
def stSlotsLoopSplit (P : BlockParams) (elog : ℕ → ℕ) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → Tr → Except String (List SlotRec × Acc × Tr)
  | recs, _, [], acc, t => .ok (recs, acc, t)
  | recs, s, sp :: sps, acc, t =>
    match slotStepSplit H (atLog P (elog s)) s (histOf b g a recs) sp acc t with
    | .error e => .error e
    | .ok (r, acc', t') => stSlotsLoopSplit P elog b g a (recs ++ [r]) (s + 1) sps acc' t'

/-- **The split stage slot loop is `stSlotsLoop`**, refusal for refusal, for every width map and every slot list. -/
theorem stSlotsLoopSplit_mapError (P : BlockParams) (elog : ℕ → ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (t : Tr),
      (stSlotsLoopSplit H P elog b g a recs s sps acc t).mapError (fun _ => ())
        = (stSlotsLoop H P elog b g a recs s sps acc t).mapError (fun _ => ())
  | recs, _, [], acc, t => rfl
  | recs, s, sp :: sps, acc, t => by
    have h := slotStepSplit_mapError H (atLog P (elog s)) s (histOf b g a recs) sp acc t
    simp only [stSlotsLoopSplit, stSlotsLoop]
    cases h1 : slotStepSplit H (atLog P (elog s)) s (histOf b g a recs) sp acc t with
    | error e =>
      cases h2 : slotStep H (atLog P (elog s)) s (histOf b g a recs) sp acc t with
      | error e' => rfl
      | ok q => rw [h1, h2] at h; simp [Except.mapError] at h
    | ok p =>
      cases h2 : slotStep H (atLog P (elog s)) s (histOf b g a recs) sp acc t with
      | error e' => rw [h1, h2] at h; simp [Except.mapError] at h
      | ok q =>
        rw [h1, h2] at h
        have hpq : p = q := by simpa [Except.mapError] using h
        subst hpq
        obtain ⟨r, acc', t'⟩ := p
        exact stSlotsLoopSplit_mapError P elog b g a (recs ++ [r]) (s + 1) sps acc' t'

/-- Acceptance: `stSlotsLoopSplit` accepts with `r` exactly when `stSlotsLoop` does. -/
theorem stSlotsLoopSplit_ok_iff (P : BlockParams) (elog : ℕ → ℕ) (b g a : Fp2) (recs : List SlotRec) (s : ℕ)
    (sps : List SlotProof) (acc : Acc) (t : Tr) (r : List SlotRec × Acc × Tr) :
    stSlotsLoopSplit H P elog b g a recs s sps acc t = .ok r ↔ stSlotsLoop H P elog b g a recs s sps acc t = .ok r :=
  ok_iff_of_mapError_unit (stSlotsLoopSplit_mapError H P elog b g a recs s sps acc t) r

end Loop

end ZK60.Exec.StageV

#print axioms ZK60.Exec.Block.ok_iff_of_mapError_unit
#print axioms ZK60.Exec.Block.blockVerifySplit_mapError
#print axioms ZK60.Exec.Block.forkVerifySplit_mapError
#print axioms ZK60.Exec.StageV.stSlotsLoopSplit_mapError
#print axioms ZK60.Exec.Block.blockVerifySplit_ok_iff
#print axioms ZK60.Exec.Block.forkVerifySplit_ok_iff
#print axioms ZK60.Exec.StageV.stSlotsLoopSplit_ok_iff
