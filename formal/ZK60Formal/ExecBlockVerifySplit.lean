/-
D63 step L9 (the executable verifier), the [A26] split evaluation carried up from `tabVals` (`ExecMleSplit.lean`) to
the slot, the slot loop and `blockSlots`: `hashline/src/private_block/argument.rs` lines 2249–2275 (`run_slot`'s verify
arm, `SplitEq::new(&rho)` at 2262, used at 2268, on by default) evaluates each public table through the split form;
`ExecBlockVerify.lean`'s `slotStep` uses the full form. Here:
* `scLoop_canon`, `scVerify_canon`: every challenge `sumcheck::verify` returns on acceptance is a canonical word (a
  transcript draw, `canon_challengeFp2Of`), for every degree (no side condition);
* `slotStepSplit`, `slotsLoopSplit`, `blockSlotsSplit`: the twins of `slotStep`, `slotsLoop`, `blockSlots`, line for
  line, differing from the original only in the names (`tabVals` → `tabValsSplit` in the body of `slotStepSplit`,
  the one changed line; `slotStep` → `slotStepSplit` and the recursive call in `slotsLoopSplit`; `slotsLoop` →
  `slotsLoopSplit` in `blockSlotsSplit`);
* `slotStepSplit_mapError`, `slotsLoopSplit_mapError`, `blockSlotsSplit_mapError`: each twin and its original refuse
  together and agree on every accepted result (record, accumulator, transcript); only the refusal text may differ.
  No hypothesis: `rho`'s canonicity comes from `scVerify_canon` inside the proof.
-/
import ZK60Formal.ExecMleSplit
import ZK60Formal.ExecBlockVerify

namespace ZK60.Exec

section Canon

variable (H : HIn → Dig)

/-- `sumcheck::verify`'s loop returns, on acceptance, the challenges it started with followed by transcript draws:
canonical words when the starting ones are. -/
theorem scLoop_canon (degree : ℕ) :
    ∀ (ss : List (List Fp2)) (j : ℕ) (claim : Fp2) (chs : List Fp2) (t : Tr) (fin : Fp2) (rs : List Fp2),
      (∀ a ∈ chs, a.Canon) → (scLoop H degree j claim chs ss t).1 = .ok (fin, rs) → ∀ a ∈ rs, a.Canon
  | [], j, claim, chs, t, fin, rs, hc, h => by
    simp only [scLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact hc
  | s :: ss, j, claim, chs, t, fin, rs, hc, h => by
    unfold scLoop at h
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · refine scLoop_canon degree ss _ _ _ _ fin rs (fun a ha => ?_) h
          rcases List.mem_append.mp ha with ha | ha
          · exact hc a ha
          · rw [List.mem_singleton.mp ha]
            exact canon_challengeFp2Of _
      · simp at h

/-- **Every challenge `sumcheck::verify` returns on acceptance is canonical**, for every degree and round count. -/
theorem scVerify_canon (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) (fin : Fp2)
    (rs : List Fp2) (h : (scVerify H claimed degree nRounds rounds t).1 = .ok (fin, rs)) : ∀ a ∈ rs, a.Canon := by
  unfold scVerify at h
  split at h
  · simp at h
  · exact scLoop_canon H degree rounds 0 claimed [] t fin rs (by simp) h

end Canon

end ZK60.Exec

namespace ZK60.Exec.Block

/-! ## Two `Except` congruences (the refusal text forgotten) -/

theorem mapError_bind_congr {ε ε' α β : Type} (g : ε → ε') (x : Except ε α) (f f' : α → Except ε β)
    (h : ∀ a, x = .ok a → (f a).mapError g = (f' a).mapError g) :
    (x >>= f).mapError g = (x >>= f').mapError g := by
  cases x with
  | error e => rfl
  | ok a => exact h a rfl

theorem mapError_bind_left {ε α β : Type} (x y : Except ε α) (f : α → Except ε β)
    (h : x.mapError (fun _ => ()) = y.mapError (fun _ => ())) :
    (x >>= f).mapError (fun _ => ()) = (y >>= f).mapError (fun _ => ()) := by
  cases x with
  | error e =>
    cases y with
    | error e' => rfl
    | ok b => simp [Except.mapError] at h
  | ok a =>
    cases y with
    | error e' => simp [Except.mapError] at h
    | ok b =>
      have hab : a = b := by simpa [Except.mapError] using h
      subst hab
      rfl

theorem scCheck_ok_same (s : ℕ) (nm : String) (x : Except ScErr (Fp2 × List Fp2)) (r : Fp2 × List Fp2)
    (h : scCheck s nm x = .ok r) : x = .ok r := by
  cases x with
  | ok q => simpa [scCheck] using h
  | error e => simp [scCheck] at h

section Verify

variable (H : HIn → Dig)

/-- **One slot, the split evaluation**: `slotStep` with the terminal values through `tabValsSplit`. -/
def slotStepSplit (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    Except String (SlotRec × Acc × Tr) := do
  let nd := slotShape P s
  let n := nd.1
  let e := nd.2.1
  let d := nd.2.2
  let dr := t.challengeFp2Vec H (P.draws s)
  let df ← P.define s hist dr.1
  slotDefChecks P s acc df
  let nPriv := (df.tabs.filter Tab.isPriv).length
  let t2 := dr.2.absorbU64 H labPbSlot (UInt64.ofNat s)
  let ct := t2.challengeFp2 H
  let c := ct.1
  exGuard c.isZero "zero CFS mask challenge; discard attempt"
  exGuard (decide (sp.terms.length ≠ nPriv)) s!"private block: slot {s} terminal count"
  let t4 := ct.2.absorbFp2 H labPbScalar [sp.scalar]
  let claimed ← hostedSum acc.scalars sp.scalar df.hosted
  let sv := scVerify H claimed d (n + e) sp.rounds t4
  let fr ← scCheck s (P.name s) sv.1
  let fin := fr.1
  let rhoFull := fr.2
  let rho := rhoFull.take n
  let es := rhoFull.drop n
  let vals ← tabValsSplit (oneMinusProd es) rho sp.terms df.tabs 0
  let gVal := (fin.sub (df.poly vals)).mul c.inv
  exGuard (es.any (fun x => x.isZero || decide (x = Fp2.one))) "degenerate terminal mask challenge; discard attempt"
  let t6 := sv.2.absorbFp2 H labPbTerm sp.terms
  pure (⟨dr.1, c, sp.scalar, claimed, rho, es, sp.terms, fin⟩, slotAcc P s acc df c sp.scalar gVal rhoFull sp.terms, t6)

/-- **The split slot is `slotStep`**: a refusal exactly when the other refuses, the same record, accumulator and
transcript when either accepts (the refusal text forgotten). -/
theorem slotStepSplit_mapError (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    (slotStepSplit H P s hist sp acc t).mapError (fun _ => ())
      = (slotStep H P s hist sp acc t).mapError (fun _ => ()) := by
  unfold slotStepSplit slotStep
  dsimp only
  refine mapError_bind_congr _ _ _ _ (fun df _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun claimed _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun fr hfr => ?_)
  refine mapError_bind_left _ _ _ ?_
  exact tabValsSplit_mapError _ _ _
    (fun a ha => scVerify_canon H _ _ _ _ _ fr.1 fr.2 (scCheck_ok_same _ _ _ _ hfr) a (List.mem_of_mem_take ha)) _ _

/-- **`argument`'s slot loop, the split evaluation**: `slotsLoop` over `slotStepSplit`. -/
def slotsLoopSplit (P : BlockParams) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → Tr → Except String (List SlotRec × Acc × Tr)
  | recs, _, [], acc, t => .ok (recs, acc, t)
  | recs, s, sp :: sps, acc, t =>
    match slotStepSplit H P s (histOf b g a recs) sp acc t with
    | .error e => .error e
    | .ok (r, acc', t') => slotsLoopSplit P b g a (recs ++ [r]) (s + 1) sps acc' t'

/-- **The split slot loop is `slotsLoop`**, refusal for refusal, for every slot list (no condition on any slot). -/
theorem slotsLoopSplit_mapError (P : BlockParams) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (t : Tr),
      (slotsLoopSplit H P b g a recs s sps acc t).mapError (fun _ => ())
        = (slotsLoop H P b g a recs s sps acc t).mapError (fun _ => ())
  | recs, _, [], acc, t => rfl
  | recs, s, sp :: sps, acc, t => by
    have h := slotStepSplit_mapError H P s (histOf b g a recs) sp acc t
    simp only [slotsLoopSplit, slotsLoop]
    cases h1 : slotStepSplit H P s (histOf b g a recs) sp acc t with
    | error e =>
      cases h2 : slotStep H P s (histOf b g a recs) sp acc t with
      | error e' => rfl
      | ok q => rw [h1, h2] at h; simp [Except.mapError] at h
    | ok p =>
      cases h2 : slotStep H P s (histOf b g a recs) sp acc t with
      | error e' => rw [h1, h2] at h; simp [Except.mapError] at h
      | ok q =>
        rw [h1, h2] at h
        have hpq : p = q := by simpa [Except.mapError] using h
        subst hpq
        obtain ⟨r, acc', t'⟩ := p
        exact slotsLoopSplit_mapError P b g a (recs ++ [r]) (s + 1) sps acc' t'

/-- `blockSlots` over `slotsLoopSplit`. -/
def blockSlotsSplit (P : BlockParams) (core : Core) (t : Tr) : Except String ((Fp2 × Fp2 × Fp2) × List SlotRec × Acc × Tr) :=
  let t1 := absorbRoot H t labA core.aRoot P.aRows P.logCols
  let t2 := t1.absorb H labM core.maskRoot.toList
  let b := t2.challengeFp2 H
  let g := b.2.challengeFp2 H
  let a := g.2.challengeFp2 H
  let t3 := absorbRoot H a.2 labH core.hRoot P.hRows P.logCols
  match slotsLoopSplit H P b.1 g.1 a.1 [] 0 core.slots {} t3 with
  | .ok r => .ok ((b.1, g.1, a.1), r)
  | .error e => .error e

/-- **The split `blockSlots` is `blockSlots`**, refusal for refusal. -/
theorem blockSlotsSplit_mapError (P : BlockParams) (core : Core) (t : Tr) :
    (blockSlotsSplit H P core t).mapError (fun _ => ()) = (blockSlots H P core t).mapError (fun _ => ()) := by
  unfold blockSlotsSplit blockSlots
  dsimp only
  generalize ((absorbRoot H t labA core.aRoot P.aRows P.logCols).absorb H labM core.maskRoot.toList).challengeFp2 H = b
  generalize b.2.challengeFp2 H = g
  generalize g.2.challengeFp2 H = a
  have h := slotsLoopSplit_mapError H P b.1 g.1 a.1 [] 0 core.slots {}
    (absorbRoot H a.2 labH core.hRoot P.hRows P.logCols)
  revert h
  cases slotsLoopSplit H P b.1 g.1 a.1 [] 0 core.slots {} (absorbRoot H a.2 labH core.hRoot P.hRows P.logCols) <;>
    cases slotsLoop H P b.1 g.1 a.1 [] 0 core.slots {} (absorbRoot H a.2 labH core.hRoot P.hRows P.logCols) <;>
    intro h <;> simp_all [Except.mapError]

end Verify

end ZK60.Exec.Block

#print axioms ZK60.Exec.scLoop_canon
#print axioms ZK60.Exec.scVerify_canon
#print axioms ZK60.Exec.Block.slotStepSplit_mapError
#print axioms ZK60.Exec.Block.slotsLoopSplit_mapError
#print axioms ZK60.Exec.Block.blockSlotsSplit_mapError
