/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 1 (census lanes): **a stage's readings of one
transcript agree** (profile J, `w16b6j-dev-v1`).

The per-outcome facts `StgClaimsAt` / `StgMAt` / `StgDefAtV` quantify over EVERY reading of a stage at a transcript
`τ`, while J's census (`JStageIOV`) speaks of the accumulator of the stage verifier the run itself executed. They meet
here: two readings of the same transcript (same `Pof`, `m`, `hdrLen`, `bgaOf`) have the same header, the same head
challenges, the same roots' operations, the same slot proofs, hence the same slot phase result (records, accumulator,
transcript). The cores may differ only in their openings (`maskOpen`, `aOpen`, `hOpen`), which the slot phase does not
read.

* `jcsuOp`, **`jcsu_opTrace_ops`**: a trace determines its operations (an absorb item carries label and bytes, a squeeze
  item is a squeeze); `jcsu_opTrace_inj`.
* `jcsu_flat_inj`: canonical `Fp2` lists are determined by their bytes (`Fp2.fromBytes_toBytes`, 16 bytes each).
* `jcsu_scOps_len`, `jcsu_scOps_inj`, `jcsu_slotPre_len`, `jcsu_slot_inj`, **`jcsu_full_inj`**: the slots' operations
  determine canonical slot proofs of equal round counts (scalar, rounds, terms are absorbed as `Fp2` bytes).
* `jcsu_ch_eq`: the slot phase's head challenges are the squeezes after the `A` / `M` root absorbs.
* **`jcsu_rd_unique`**: two readings of one transcript have equal headers, challenges, slot proofs, root operations and
  slot phase results (the schedules' slot and terminal counts agree, `hgt`); **`jcsu_acc_eq`**: hence equal records and
  accumulators.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a concrete operation list (an absorb then a squeeze) the trace returns
the operations, and two different operation lists (`[squeeze]`, `[absorb [] []]`) have different traces at every hash
function (the reading separates them); `jcsu_flat_inj` applied to the canonical singleton `[0]`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunStgRun
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify

/-! ## 1. A trace determines its operations -/

/-- The operation an item of a trace records. -/
def jcsuOp : TItem × Dig → Op
  | (.absorb l x, _) => .absorb l x
  | (.squeeze _, _) => .squeeze

/-- **A trace determines its operations.** -/
theorem jcsu_opTrace_ops (H : HIn → Dig) : ∀ (t : Tr) (ops : List Op), (opTrace H t ops).map jcsuOp = ops
  | _, [] => rfl
  | t, .absorb l x :: ops => by
    show jcsuOp (.absorb l x, (t.absorb H l x).state) :: (opTrace H (t.absorb H l x) ops).map jcsuOp = _
    rw [jcsu_opTrace_ops H _ ops]
    rfl
  | t, .squeeze :: ops => by
    show jcsuOp (.squeeze t.counter, (t.squeeze H).1) :: (opTrace H (t.squeeze H).2 ops).map jcsuOp = _
    rw [jcsu_opTrace_ops H _ ops]
    rfl

theorem jcsu_opTrace_inj (H : HIn → Dig) (t : Tr) (a b : List Op) (h : opTrace H t a = opTrace H t b) : a = b := by
  rw [← jcsu_opTrace_ops H t a, ← jcsu_opTrace_ops H t b, h]

/-! ## 2. The slots' operations determine canonical slot proofs -/

/-- Canonical `Fp2` lists are determined by their bytes. -/
theorem jcsu_flat_inj : ∀ (a b : List Fp2), (∀ x ∈ a, x.Canon) → (∀ x ∈ b, x.Canon) →
    a.flatMap Fp2.toBytes = b.flatMap Fp2.toBytes → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by
    have e := congrArg List.length h
    rw [flatMap_toBytes_length, flatMap_toBytes_length] at e
    simp at e
  | x :: a, [], _, _, h => by
    have e := congrArg List.length h
    rw [flatMap_toBytes_length, flatMap_toBytes_length] at e
    simp at e
  | x :: a, y :: b, ha, hb, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Fp2.toBytes_length, Fp2.toBytes_length])
    have hxy : x = y := by
      rw [← Fp2.fromBytes_toBytes x (ha x List.mem_cons_self), h1,
        Fp2.fromBytes_toBytes y (hb y List.mem_cons_self)]
    rw [hxy, jcsu_flat_inj a b (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz)) h2]

theorem jcsu_scOps_len : ∀ a : List (List Fp2), (scOps a).length = 2 * a.length
  | [] => rfl
  | r :: a => by
    have e := jcsu_scOps_len a
    unfold scOps at e ⊢
    rw [List.flatMap_cons, List.length_append, e, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    ring

theorem jcsu_scOps_inj : ∀ (a b : List (List Fp2)), a.length = b.length → (∀ r ∈ a, ∀ x ∈ r, x.Canon) →
    (∀ r ∈ b, ∀ x ∈ r, x.Canon) → scOps a = scOps b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | r :: a, s :: b, hl, ha, hb, h => by
    unfold scOps at h
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h rfl
    simp only [List.cons.injEq, Op.absorb.injEq, true_and, and_true] at h1
    have hrs : r = s := jcsu_flat_inj r s (ha r List.mem_cons_self) (hb s List.mem_cons_self) h1
    rw [hrs, jcsu_scOps_inj a b (by simpa using hl) (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq)) h2]

theorem jcsu_slotPre_len (P : Block.BlockParams) (j : ℕ) (sp : Block.SlotProof) :
    (Block.slotPreOps P j sp).length = P.draws j + 3 := by
  simp [Block.slotPreOps, Block.drawOps]

/-- **One slot's operations determine a canonical slot proof of a given round count.** -/
theorem jcsu_slot_inj (P : Block.BlockParams) (j : ℕ) (sp sp' : Block.SlotProof) (hc : Block.SlotCanon sp)
    (hc' : Block.SlotCanon sp') (hr : sp.rounds.length = sp'.rounds.length) (R R' : List Op)
    (h : Block.slotPreOps P j sp ++ (scOps sp.rounds ++ ([Block.termOp sp] ++ R))
      = Block.slotPreOps P j sp' ++ (scOps sp'.rounds ++ ([Block.termOp sp'] ++ R'))) :
    sp = sp' ∧ R = R' := by
  obtain ⟨hp, h1⟩ := List.append_inj h (by rw [jcsu_slotPre_len, jcsu_slotPre_len])
  obtain ⟨hs, h2⟩ := List.append_inj h1 (by rw [jcsu_scOps_len, jcsu_scOps_len, hr])
  obtain ⟨ht, hR⟩ := List.append_inj h2 rfl
  unfold Block.slotPreOps at hp
  have hp2 := List.append_cancel_left hp
  simp only [List.cons.injEq, Op.absorb.injEq, true_and, Block.flatMap_singleton_toBytes] at hp2
  have hsc : sp.scalar = sp'.scalar := by
    rw [← Fp2.fromBytes_toBytes sp.scalar hc.1, hp2.1, Fp2.fromBytes_toBytes sp'.scalar hc'.1]
  have hro : sp.rounds = sp'.rounds := jcsu_scOps_inj _ _ hr hc.2.1 hc'.2.1 hs
  simp only [List.cons.injEq, Block.termOp, Op.absorb.injEq, true_and, and_true] at ht
  have hte : sp.terms = sp'.terms := jcsu_flat_inj _ _ hc.2.2 hc'.2.2 ht
  refine ⟨?_, hR⟩
  cases sp
  cases sp'
  simp only at hsc hro hte
  rw [hsc, hro, hte]

/-- **The slots' operations determine canonical slot proofs of given round counts.** -/
theorem jcsu_full_inj (P : Block.BlockParams) : ∀ (j : ℕ) (a b : List Block.SlotProof) (R R' : List Op),
    a.length = b.length →
    (∀ (i : ℕ) (x y : Block.SlotProof), a[i]? = some x → b[i]? = some y → x.rounds.length = y.rounds.length) →
    (∀ x ∈ a, Block.SlotCanon x) → (∀ y ∈ b, Block.SlotCanon y) →
    Block.fullOps P j a ++ R = Block.fullOps P j b ++ R' → a = b ∧ R = R'
  | _, [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa [Block.fullOps] using h⟩
  | _, [], _ :: _, _, _, h, _, _, _, _ => by simp at h
  | _, _ :: _, [], _, _, h, _, _, _, _ => by simp at h
  | j, x :: a, y :: b, R, R', hl, hrl, ha, hb, h => by
    simp only [Block.fullOps, List.append_assoc] at h
    obtain ⟨hxy, hrest⟩ := jcsu_slot_inj P j x y (ha x List.mem_cons_self) (hb y List.mem_cons_self)
      (hrl 0 x y rfl rfl) _ _ h
    obtain ⟨hab, hR⟩ := jcsu_full_inj P (j + 1) a b R R' (by simpa using hl)
      (fun i x' y' h1 h2 => hrl (i + 1) x' y' h1 h2) (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz)) hrest
    exact ⟨by rw [hxy, hab], hR⟩

/-! ## 3. Two readings of one transcript agree -/

section Rd

variable {L : ℕ}

/-- The slot phase's head challenges are the squeezes after the `A` / `M` root absorbs. -/
theorem jcsu_ch_eq (H : HIn → Dig) (P : Block.BlockParams) (m : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (core : Block.Core) (t : Tr) (ch : List Fp2) (rs : List Block.SlotRec) (acc : Block.Acc) (t' : Tr)
    (h : StageFS.stageSlots H P m bgaOf core t = .ok (ch, rs, acc, t')) :
    ch = ((runOps H t (Block.rootOpsA P core)).challengeFp2Vec H m).1 := by
  rw [StageFS.stageSlots_eq] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · cases h

theorem jcsu_rootOpsA_len (P : Block.BlockParams) (core : Block.Core) : (Block.rootOpsA P core).length = 4 := rfl

/-- **TWO READINGS OF ONE TRANSCRIPT AGREE**: the same header, head challenges, root operations, slot proofs, and the same
slot phase result. -/
theorem jcsu_rd_unique (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (G : QB L → Dig) (τ : List (TItem × Dig))
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hdr' : List Op) (core' : Block.Core) (ch' : List Fp2) (rs' : List Block.SlotRec)
    (h1 : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs)
    (h2 : StgRd key domain L Pof m hdrLen bgaOf G τ hdr' core' ch' rs') :
    hdr = hdr' ∧ ch = ch' ∧ core.slots = core'.slots
      ∧ Block.rootOpsA (Pof ch) core = Block.rootOpsA (Pof ch') core'
      ∧ StageFS.stageRootOps (Pof ch) core m = StageFS.stageRootOps (Pof ch') core' m
      ∧ StageFS.stageSlots (liftH G) (Pof ch) m bgaOf core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
        = StageFS.stageSlots (liftH G) (Pof ch') m bgaOf core'
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr') := by
  obtain ⟨hl1, -, hc1, hsh1, ⟨acc1, t1, hs1⟩, T1, -, hτ1⟩ := h1
  obtain ⟨hl2, -, hc2, hsh2, ⟨acc2, t2, hs2⟩, T2, -, hτ2⟩ := h2
  have hops := jcsu_opTrace_inj (liftH G) (Tr.newKeyed (liftH G) domain key) _ _ (hτ1.symm.trans hτ2)
  simp only [List.append_assoc] at hops
  obtain ⟨hh, hr⟩ := List.append_inj hops (hl1.trans hl2.symm)
  subst hh
  obtain ⟨hst, hrest⟩ := List.append_inj hr (by rw [StageFS.stageRootOps_length, StageFS.stageRootOps_length])
  have hA : Block.rootOpsA (Pof ch) core = Block.rootOpsA (Pof ch') core' := by
    have e := hst
    unfold StageFS.stageRootOps at e
    exact (List.append_inj e (by rw [jcsu_rootOpsA_len, jcsu_rootOpsA_len])).1
  have hch : ch = ch' := by
    rw [jcsu_ch_eq _ _ _ _ _ _ _ _ _ _ hs1, jcsu_ch_eq _ _ _ _ _ _ _ _ _ _ hs2, hA]
  subst hch
  have hsl : core.slots = core'.slots := by
    refine (jcsu_full_inj (Pof ch) 0 core.slots core'.slots T1 T2 (hsh1.1.trans hsh2.1.symm) ?_ hc1.1 hc2.1
      hrest).1
    intro i x y hx hy
    have hi : i < (Pof ch).geom.slots.length := by
      rw [← hsh1.1]
      exact (List.getElem?_eq_some_iff.mp hx).1
    have hi' : i < (Pof ch).geom.terms.length := by rw [← hgt ch]; exact hi
    rw [(hsh1.2 i x _ _ hx (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')).1,
      (hsh2.2 i y _ _ hy (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')).1]
  refine ⟨rfl, rfl, hsl, hA, hst, ?_⟩
  rw [StageFS.stageSlots_eq, StageFS.stageSlots_eq, hA, hst, hsl]

/-- **Two readings of one transcript have the same records and accumulator.** -/
theorem jcsu_acc_eq (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (G : QB L → Dig) (τ : List (TItem × Dig))
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hdr' : List Op) (core' : Block.Core) (ch' : List Fp2) (rs' : List Block.SlotRec)
    (h1 : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs)
    (h2 : StgRd key domain L Pof m hdrLen bgaOf G τ hdr' core' ch' rs')
    (acc acc' : Block.Acc) (t t' : Tr)
    (ha : StageFS.stageSlots (liftH G) (Pof ch) m bgaOf core
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t))
    (ha' : StageFS.stageSlots (liftH G) (Pof ch') m bgaOf core'
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr') = .ok (ch', rs', acc', t')) :
    rs = rs' ∧ acc = acc' := by
  obtain ⟨-, -, -, -, -, e⟩ := jcsu_rd_unique key domain Pof m hdrLen bgaOf G τ hgt hdr core ch rs hdr' core' ch' rs'
    h1 h2
  rw [ha, ha'] at e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  exact ⟨e.2.1, e.2.2.1⟩

end Rd

/-! ## 4. Non-vacuity -/

section NonVac

/-- A concrete trace returns its operations. -/
theorem jcsu_fix_ops (H : HIn → Dig) (t : Tr) :
    (opTrace H t [.absorb [1] [2], .squeeze]).map jcsuOp = [.absorb [1] [2], .squeeze] :=
  jcsu_opTrace_ops H t _

/-- The reading separates two different operation lists at every hash function. -/
theorem jcsu_fix_sep (H : HIn → Dig) (t : Tr) : opTrace H t [.squeeze] ≠ opTrace H t [.absorb [] []] := by
  intro h
  have e := jcsu_opTrace_inj H t _ _ h
  simp at e

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (H : HIn → Dig) (t : Tr), opTrace H t [.squeeze] ≠ opTrace H t [.absorb [] []]
  honestAccepts _ := (∀ (H : HIn → Dig) (t : Tr),
      (opTrace H t [.absorb [1] [2], .squeeze]).map jcsuOp = [.absorb [1] [2], .squeeze])
    ∧ ∀ b : List Fp2, (∀ x ∈ b, x.Canon) → [Fp2.zero].flatMap Fp2.toBytes = b.flatMap Fp2.toBytes →
      [Fp2.zero] = b

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcsu_fix_sep, jcsu_fix_ops, fun b hb h => jcsu_flat_inj [Fp2.zero] b (by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact (by decide : Fp2.zero.Canon)) hb h⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq
