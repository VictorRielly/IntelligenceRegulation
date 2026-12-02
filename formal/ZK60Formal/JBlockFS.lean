/-
D63 for profile J (`w16b6j-dev-v1`), lane J6, MILESTONE 1, part 3: **the slots' Fiat–Shamir knowledge layer on J's
header**, so that the sumcheck term of `jblock_knowledge_acc` is a THEOREM, not a hypothesis.

J's block runs W16R2's slot loop (`jBlockSlots_sim`, `JBlockVerify.lean`), but on a different header: `absorb_source`
adds three absorbs after each root (`block_compact.rs:156-162`), so the operations before slot 0 are SIXTEEN
(`A`, rows, log-cols, data rows, code log, pads, `M`; three squeezes; `H` and its five), not W16R2's ten, and the
roots sit at `hdrLen`, `hdrLen + 6`, `hdrLen + 10` of the trace (W16R2: `+ 0`, `+ 3`, `+ 7`). Everything that reads
those positions is restated here for J's header, with the PROOFS of W16R2's lemmas carried over (`ExecBlockFS.lean`
`tSeen_trace`, `ExtractW16Slots.lean` `blockWinX_slotsWin`, `CountW16Slots.lean` `block_sumchecks_fs_knowledge_pos`,
`ExtractW16Block.lean` `blockSlots_fin_canon`, `ExtractW16Terminal.lean` `blockSlots_terminal`); the slot loop's own
lemmas (`slotsLoop_ok`, `slotsLoop_terminal`, `tSlots_trace`, the generic `exec_sumchecks_fs_knowledge_pos`) are
REUSED unchanged.

* `srcOps`, `jRootOpsA`, `jRootOpsH`, `jRootOps`, `jBlockOps`, `blockSlotsJ` (`blockSlotsJ_eq`): J's header as
  operations; `jHdr_eq`, `blockSlotsJ_of`: `JBlockVerify.lean`'s `jBga`/`jHdr` are these;
* `tRootJ`, `tSeenJ`, `tRootJ_trace`, `tSeenJ_trace`, `rootsAtJ`, `rootsAtJ_trace`, `rootsAtJ_append`: the trace
  readers at J's positions;
* `jBlockSlotX`, `jBlockSchedX`, `BlockWinJ`, `blockWinXJ_slotsWin`, **`jblock_sumchecks_fs_knowledge_pos`**: the
  bound `(q·dmax + blockND)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + ℓ + 1`, with
  `ℓ = blockLen … (hdrLen + 6)` (six more operations than W16R2's header);
* `SlotsAccJ`, `BlockWinTJ`, `blockSlotsJ_fin_canon`, `blockSlotsJ_terminal`, `blockWinTJ_blockWinJ`,
  **`jblock_terminal_knowledge_pos`**: with the claims' and `M`'s truth;
* **`jblock_knowledge`**: `jblock_knowledge_acc` with the sumcheck term discharged. Its remaining hypotheses: the first
  rung (D89), the later rungs, `M`, the IO terminals (run level), the relations and lookups, `SlotEval`/`hpolyC`/
  `hdeg` (the slot polynomials, as W16R2's), and `hdec` (J's frame decoder gives a canonical core of the shape, as
  W16R2's `decodeFork_spec` does for W16R2's frames).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JBlockSound
import ZK60Formal.CountW16Slots
import ZK60Formal.ExtractW16Block

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## J's header as operations -/

/-- `absorb_source`'s six absorbs. -/
def srcOps (label : List UInt8) (root : Dig) (s : SrcShape) : List Op :=
  [.absorb label root.toList, .absorb labRows (le64 (UInt64.ofNat s.lanes)),
    .absorb labLogCols (le64 (UInt64.ofNat s.widthLog)), .absorb labDataRows (le64 (UInt64.ofNat s.dataRows)),
    .absorb labCodeLog (le64 (UInt64.ofNat s.codeLog)), .absorb labPads (le64 (UInt64.ofNat s.pads))]

/-- `absorb_source(A)` and `M`. -/
def jRootOpsA (sA : SrcShape) (core : Core) : List Op := srcOps labA core.aRoot sA ++ [.absorb labM core.maskRoot.toList]

/-- `absorb_source(H)`. -/
def jRootOpsH (sH : SrcShape) (core : Core) : List Op := srcOps labH core.hRoot sH

/-- **The operations before slot 0's `define`**, J's: `A` and its five, `M`, `β`, `γ`, `α`, `H` and its five. -/
def jRootOps (sA sH : SrcShape) (core : Core) : List Op :=
  jRootOpsA sA core ++ ([.squeeze, .squeeze, .squeeze] ++ jRootOpsH sH core)

/-- J's run of slots as L8 reads it. -/
def jBlockOps (P : BlockParams) (sA sH : SrcShape) (hdr : List Op) (core : Core) : List (List Op × List (List Fp2)) :=
  slotOpsFrom P (hdr ++ jRootOps sA sH core) 0 core.slots

section Ops

variable (H : HIn → Dig)

/-- **J's block up to the end of its slot loop**, W16R2's accumulator (`blockSlots` on J's header). -/
def blockSlotsJ (P : BlockParams) (sA sH : SrcShape) (core : Core) (t : Tr) :
    Except String ((Fp2 × Fp2 × Fp2) × List SlotRec × Acc × Tr) :=
  match slotsLoop H P ((runOps H t (jRootOpsA sA core)).challengeFp2 H).1
      (((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1
      ((((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1 [] 0 core.slots {}
      (runOps H t (jRootOps sA sH core)) with
  | .ok r => .ok ((((runOps H t (jRootOpsA sA core)).challengeFp2 H).1,
      (((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1,
      ((((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1), r)
  | .error e => .error e

theorem blockSlotsJ_eq (P : BlockParams) (sA sH : SrcShape) (core : Core) (t : Tr) : blockSlotsJ H P sA sH core t =
    match slotsLoop H P ((runOps H t (jRootOpsA sA core)).challengeFp2 H).1
      (((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1
      ((((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1 [] 0 core.slots {}
      (runOps H t (jRootOps sA sH core)) with
    | .ok r => .ok ((((runOps H t (jRootOpsA sA core)).challengeFp2 H).1,
        (((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1,
        ((((runOps H t (jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1), r)
    | .error e => .error e := rfl

/-- `JBlockVerify.lean`'s header transcript is `runOps` of J's root operations. -/
theorem jHdr_eq {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) :
    jHdr H J core t = runOps H t (jRootOps J.srcA J.srcH core) := by
  simp only [jHdr, jBga, jPreA, absorbSource, absorbRoot, Tr.absorbU64, Tr.challengeFp2, jRootOps, jRootOpsA,
    jRootOpsH, srcOps, List.cons_append, List.nil_append, runOps]

/-- `JBlockVerify.lean`'s LogUp challenges are the three squeezes after `jRootOpsA`. -/
theorem jBga_eq {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) :
    (jBga H J core t).1 = (((runOps H t (jRootOpsA J.srcA core)).challengeFp2 H).1,
      (((runOps H t (jRootOpsA J.srcA core)).challengeFp2 H).2.challengeFp2 H).1,
      ((((runOps H t (jRootOpsA J.srcA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1) := by
  simp only [jBga, jPreA, absorbSource, absorbRoot, Tr.absorbU64, jRootOpsA, srcOps, List.cons_append,
    List.nil_append, runOps]

/-- **J's slot run is `blockSlotsJ`**: the W16R2 slot loop of `jBlockVerify_ok` on `jHdr` with `jBga`. -/
theorem blockSlotsJ_of {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) (rs : List SlotRec) (acc : Acc)
    (t4 : Tr) (h : slotsLoop H J.P (jBga H J core t).1.1 (jBga H J core t).1.2.1 (jBga H J core t).1.2.2 [] 0 core.slots
      {} (jHdr H J core t) = .ok (rs, acc, t4)) :
    blockSlotsJ H J.P J.srcA J.srcH core t = .ok ((jBga H J core t).1, rs, acc, t4) := by
  rw [jHdr_eq, jBga_eq] at h
  rw [blockSlotsJ_eq, h, jBga_eq]

theorem jSlotPre_blockOps (P : BlockParams) (sA sH : SrcShape) (hdr : List Op) (core : Core) (k : ℕ)
    (sp : SlotProof) (ok : List Op × List (List Fp2)) (h : core.slots[k]? = some sp)
    (hok : (jBlockOps P sA sH hdr core)[k]? = some ok) :
    slotPre (jBlockOps P sA sH hdr core) k ok
      = hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k) ++ slotPreOps P k sp := by
  rw [jBlockOps, slotPre_from P _ 0 core.slots k sp ok h hok, Nat.zero_add]

end Ops

/-! ## The trace readers at J's positions -/

/-- The header (`hdrLen` entries) and `A`'s six absorbs and `M`'s skipped, `β`, `γ`, `α`, `H`'s six skipped. -/
def tRootJ (hdrLen : ℕ) : TRd (Fp2 × Fp2 × Fp2) :=
  TRd.bnd (tSkipN (hdrLen + 7)) fun _ => TRd.bnd tChal fun b => TRd.bnd tChal fun g => TRd.bnd tChal fun a =>
  TRd.bnd (tSkipN 6) fun _ => TRd.ret (b, g, a)

/-- **The reader of J's trace before slot `k`'s rounds.** -/
def tSeenJ (P : BlockParams) (hdrLen k : ℕ) : TRd Seen :=
  TRd.bnd (tRootJ hdrLen) fun bga => TRd.bnd (tSlots P 0 k) fun vs => TRd.bnd (tSlotPre P k) fun v =>
    TRd.ret (bga, vs ++ [v])

/-- **The roots J's trace shows**: `A` right after the header, `M` six later, `H` ten later. -/
def rootsAtJ (hdrLen : ℕ) (τ : List (TItem × Dig)) : RootsO :=
  (absAt τ hdrLen, absAt τ (hdrLen + 6), absAt τ (hdrLen + 10))

section Trace

variable (H : HIn → Dig)

theorem tSkipN_six (e₁ e₂ e₃ e₄ e₅ e₆ : TItem × Dig) (rest : List (TItem × Dig)) :
    tSkipN 6 (e₁ :: e₂ :: e₃ :: e₄ :: e₅ :: e₆ :: rest) = some ((), rest) := by
  simp [tSkipN]

/-- J's roots' part of the trace reads as `blockSlotsJ` draws `β`, `γ`, `α`. -/
theorem tRootJ_trace (sA sH : SrcShape) (core : Core) (hdr : List Op) (t : Tr)
    (rest : List (TItem × Dig)) :
    tRootJ hdr.length (opTrace H t (hdr ++ jRootOps sA sH core) ++ rest)
      = some ((((runOps H t (hdr ++ jRootOpsA sA core)).challengeFp2 H).1,
          (((runOps H t (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1,
          ((((runOps H t (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1),
          rest) := by
  have h7 : (opTrace H t (hdr ++ jRootOpsA sA core)).length = hdr.length + 7 := by
    rw [opTrace_length, List.length_append]
    rfl
  have hsplit : opTrace H t (hdr ++ jRootOps sA sH core) ++ rest = opTrace H t (hdr ++ jRootOpsA sA core)
      ++ (opTrace H (runOps H t (hdr ++ jRootOpsA sA core)) ([.squeeze, .squeeze, .squeeze] ++ jRootOpsH sH core)
        ++ rest) := by
    simp only [jRootOps, opTrace_append, runOps_append, List.append_assoc]
  unfold tRootJ
  rw [hsplit, TRd.bnd_def, tSkipN_app _ _ _ h7]
  simp only [opTrace, List.cons_append, List.nil_append, jRootOpsH, srcOps, TRd.bnd_def, tChal_cons, tSkipN_six,
    TRd.ret_apply]
  rfl

/-- **On J's trace the roots are the core's.** -/
theorem rootsAtJ_trace (sA sH : SrcShape) (core : Core) (hdr X : List Op) (t : Tr) :
    rootsAtJ hdr.length (opTrace H t (hdr ++ jRootOps sA sH core ++ X)) = rootsOf core := by
  have hl : (opTrace H t hdr).length = hdr.length := opTrace_length H t hdr
  have h0 : (opTrace H t hdr).length ≤ hdr.length := by rw [hl]
  have h6 : (opTrace H t hdr).length ≤ hdr.length + 6 := by rw [hl]; omega
  have h10 : (opTrace H t hdr).length ≤ hdr.length + 10 := by rw [hl]; omega
  rw [List.append_assoc, opTrace_append]
  unfold rootsAtJ absAt rootsOf
  rw [List.getElem?_append_right h0, List.getElem?_append_right h6, List.getElem?_append_right h10, hl]
  simp [jRootOps, jRootOpsA, jRootOpsH, srcOps, opTrace]

/-- The roots read off a prefix of at least `hdrLen + 11` entries do not change with what follows. -/
theorem rootsAtJ_append (hdrLen : ℕ) (l ext : List (TItem × Dig)) (hl : hdrLen + 11 ≤ l.length) :
    rootsAtJ hdrLen (l ++ ext) = rootsAtJ hdrLen l := by
  have h0 : hdrLen < l.length := by omega
  have h6 : hdrLen + 6 < l.length := by omega
  have h10 : hdrLen + 10 < l.length := by omega
  unfold rootsAtJ absAt
  rw [List.getElem?_append_left h0, List.getElem?_append_left h6, List.getElem?_append_left h10]

/-- The lengths of J's root operations: each at most `81` bytes. -/
theorem jRootOps_len (sA sH : SrcShape) (core : Core) (L : ℕ) (hL : 81 ≤ L) :
    ∀ op ∈ jRootOps sA sH core, op.len ≤ L := by
  intro op hop
  simp only [jRootOps, jRootOpsA, jRootOpsH, srcOps, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Op.len, labA, labM, labH, labRows, labLogCols, labDataRows, labCodeLog,
      labPads, List.length_cons, List.length_nil, List.Vector.toList_length, le64_length] <;> omega


end Trace

/-- **J's trace before slot `k`'s rounds reads as the records show** (`ExecBlockFS.lean`'s `tSeen_trace`, on J's
header; its proof carried over). -/
theorem tSeenJ_trace (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core) (hdr : List Op) (t0 : Tr) (k : ℕ) (sp : SlotProof)
    (hsp : core.slots[k]? = some sp)
    (hr : ∀ i q, core.slots[i]? = some q → q.rounds.length = (slotShape P i).1 + (slotShape P i).2.1)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (hbga : bga = (((runOps H t0 (hdr ++ jRootOpsA sA core)).challengeFp2 H).1,
      (((runOps H t0 (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1,
      ((((runOps H t0 (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1))
    (hrs : rs.length = core.slots.length)
    (hv : ∀ i q r, core.slots[i]? = some q → rs[i]? = some r →
      (r.draws, r.c, [r.scalar].flatMap Fp2.toBytes)
        = preVals H P (slotTr H P (runOps H t0 (hdr ++ jRootOps sA sH core)) 0 core.slots i) i q) :
    tSeenJ P hdr.length k (opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k) ++ slotPreOps P k sp))
      = some (seenOf bga rs k, []) := by
  have hk : k < core.slots.length := (List.getElem?_eq_some_iff.mp hsp).1
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = runOps H t0 (hdr ++ jRootOps sA sH core) := ⟨_, rfl⟩
  have hlenk : (core.slots.take k).length = k := by rw [List.length_take]; omega
  have hsplit : opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k) ++ slotPreOps P k sp)
      = opTrace H t0 (hdr ++ jRootOps sA sH core) ++ (opTrace H t3 (fullOps P 0 (core.slots.take k))
          ++ opTrace H (runOps H t3 (fullOps P 0 (core.slots.take k))) (slotPreOps P k sp)) := by
    rw [ht3]
    simp only [opTrace_append, runOps_append, List.append_assoc]
  have hslots := tSlots_trace H P (core.slots.take k) 0 t3
    (opTrace H (runOps H t3 (fullOps P 0 (core.slots.take k))) (slotPreOps P k sp))
    (fun i q hq => by
      rw [Nat.zero_add]
      rw [List.getElem?_take] at hq
      split_ifs at hq
      exact hr i q hq)
  rw [hlenk] at hslots
  have hpre := tSlotPre_trace' H P k sp (runOps H t3 (fullOps P 0 (core.slots.take k)))
  have hW : walk H P t3 0 (core.slots.take k) ++ [preVals H P (runOps H t3 (fullOps P 0 (core.slots.take k))) k sp]
      = (rs.take (k + 1)).map (fun r => (r.draws, r.c, [r.scalar].flatMap Fp2.toBytes)) := by
    apply List.ext_getElem?
    intro i
    have hwl : (walk H P t3 0 (core.slots.take k)).length = k := by rw [walk_length, hlenk]
    rcases Nat.lt_trichotomy i k with hik | hik | hik
    · obtain ⟨q, hq⟩ : ∃ q, core.slots[i]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨r, hr'⟩ : ∃ r, rs[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hq' : (core.slots.take k)[i]? = some q := by rw [List.getElem?_take_of_lt hik, hq]
      have hr'' : (rs.take (k + 1))[i]? = some r := by rw [List.getElem?_take_of_lt (by omega), hr']
      rw [List.getElem?_append_left (by omega), walk_getElem?, hq', List.getElem?_map, hr'']
      simp only [Option.map_some, Option.some.injEq]
      rw [slotTr_take H P t3 0 core.slots i k hik.le, Nat.zero_add, hv i q r hq hr', ← ht3]
    · subst hik
      obtain ⟨r, hr'⟩ : ∃ r, rs[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hr'' : (rs.take (i + 1))[i]? = some r := by rw [List.getElem?_take_of_lt (by omega), hr']
      rw [List.getElem?_append_right (by omega), hwl, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_map, hr'']
      simp only [Option.map_some, Option.some.injEq]
      rw [hv i sp r hsp hr', ← ht3]
      rfl
    · rw [List.getElem?_eq_none_iff.mpr (by simp [hwl]; omega), List.getElem?_eq_none_iff.mpr (by simp; omega)]
  unfold tSeenJ
  rw [hsplit, TRd.bnd_def, tRootJ_trace H sA sH core hdr t0 _]
  dsimp only
  rw [TRd.bnd_def, hslots]
  dsimp only
  rw [TRd.bnd_def, hpre]
  dsimp only
  rw [TRd.ret_apply, ← hbga, hW]
  rfl



/-! ## J's schedule over the extracted tables -/

section Win

variable {K : Type} [Field K] [Algebra GF K]

/-- **L9's `BlockWin` on J's header**: a header of `hdrLen` operations, a canonical core of the shape, `blockSlotsJ`
accepts, every slot's terminal check holds for `f`, and some slot's claimed sum is false of it. -/
def BlockWinJ (U : K) (key : Option Dig) (domain : List UInt8) (L : ℕ) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (G : QB L → Dig)
    (out : JOut) : Prop :=
  out.1.1.length = hdrLen ∧ (∀ op ∈ out.1.1, op.len ≤ L) ∧ CoreCanon out.2 ∧ CoreShape P.geom out.2
  ∧ ∃ bga rs acc t', blockSlotsJ (liftH G) P sA sH out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)
        = .ok (bga, rs, acc, t')
    ∧ (∀ k r, rs[k]? = some r →
        r.fin.toK U = f k (seenOf bga rs k) (fun i => ((r.rho ++ r.es).getD i Fp2.zero).toK U))
    ∧ ∃ k r, rs[k]? = some r ∧ IndDegLE (slotShape P k).2.2 (f k (seenOf bga rs k))
        ∧ r.claimed.toK U ≠ cubeSum (f k (seenOf bga rs k))

end Win

section Sched

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **Slot `k` of J's schedule over the extracted tables**: its window opens after the header, J's sixteen root
operations and its own `draws k + 3` (slot 0), or the previous `pb-term` and its own (later slots). -/
def jBlockSlotX (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (k : ℕ) :
    SlotX K L where
  s := (if k = 0 then hdrLen + 16 else 1) + (P.draws k + 3)
  d := (slotShape P k).2.2
  n := (slotShape P k).1 + (slotShape P k).2.1
  stmt Lg τ :=
    match tSeenJ P hdrLen k τ with
    | some (sn, _) => (F (cuts3 absOf Lg (rootsAtJ hdrLen τ)) (rootsAtJ hdrLen τ) k sn, claimOf P k sn)
    | none => (fun _ => 0, Fp2.zero)

/-- J's schedule over the extracted tables. -/
def jBlockSchedX (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    List (SlotX K L) :=
  (List.range P.geom.slots.length).map (jBlockSlotX P hdrLen absOf F)

omit [Algebra GF K] in
/-- J's item count is W16R2's at a header six operations longer. -/
theorem slotsLenX_jBlockSchedX (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    slotsLenX (jBlockSchedX P hdrLen absOf F) = blockLen P.draws P.geom.slots (hdrLen + 6) := by
  simp only [slotsLenX, jBlockSchedX, blockLen, List.map_map]
  rfl

omit [Algebra GF K] in
theorem slotsND_jBlockSchedX (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    slotsND (jBlockSchedX P hdrLen absOf F) = blockND P.geom.slots := by
  simp only [slotsND, jBlockSchedX, blockND, List.map_map]
  rfl

/-- **`BlockWinJ` with the polynomial over the extracted tables is the slots' win at that log** (`ExtractW16Slots.lean`'s
`blockWinX_slotsWin` on J's header; its proof carried over). -/
theorem blockWinXJ_slotsWin (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams)
    (sA sH : SrcShape) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length) (hL : 81 ≤ L) (G : QB L → Dig) (Lg : List (QB L × Dig))
    (out : JOut)
    (hwin : BlockWinJ U key domain L P sA sH hdrLen (fun k sn => F (cuts3 absOf Lg (rootsOf out.2)) (rootsOf out.2) k sn) G out) :
    SlotsWin U key domain L (slotsAt (jBlockSchedX P hdrLen absOf F) Lg) G (jBlockOps P sA sH out.1.1 out.2) := by
  obtain ⟨⟨hdr, bytes⟩, core⟩ := out
  obtain ⟨hhl, hhfit, hcan, hsh, bga, rs, acc, t', hacc, hterm, kf, rf, hrf, hdeg, hfalse⟩ := hwin
  simp only at hhl hhfit hcan hsh hacc
  have hslen : core.slots.length = P.geom.slots.length := by
    rw [hsh.1]
  rw [blockSlotsJ_eq] at hacc
  simp only [← runOps_append] at hacc
  split at hacc
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hacc
    obtain ⟨hbga, hres⟩ := hacc
    subst hres
    have hd1 : ∀ i, i < core.slots.length → 1 ≤ (slotShape P (0 + i)).2.2 := fun i hi => by
      rw [Nat.zero_add]; exact (hgeom i (by omega)).1
    obtain ⟨rs', hrs', hlen, hall⟩ := slotsLoop_ok (liftH G) P _ _ _ core.slots [] 0 {} _ rs acc t' hd1 hloop
    simp only [List.nil_append] at hrs'
    subst hrs'
    have hbga' : bga = (((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOpsA sA core)).challengeFp2 (liftH G)).1,
        (((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOpsA sA core)).challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).1,
        ((((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOpsA sA core)).challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).1) :=
      hbga.symm
    have hcanS : ∀ i q, core.slots[i]? = some q → SlotCanon q := fun i q h => hcan.1 q (List.mem_of_getElem? h)
    have hround : ∀ i q, core.slots[i]? = some q → q.rounds.length = (slotShape P i).1 + (slotShape P i).2.1 := by
      intro i q hq
      have hi : i < P.geom.slots.length := by rw [← hslen]; exact (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨s, hs⟩ : ∃ s, P.geom.slots[i]? = some s := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨tt, htt⟩ : ∃ tt, P.geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := (hsh.2.1 i q s tt hq hs htt).1
      rw [this, slotShape, List.getD_eq_getElem?_getD, hs, Option.getD_some]
    have hterms : ∀ i q, core.slots[i]? = some q → q.terms.length = slotTerms P i := by
      intro i q hq
      have hi : i < P.geom.slots.length := by rw [← hslen]; exact (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨s, hs⟩ : ∃ s, P.geom.slots[i]? = some s := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨tt, htt⟩ : ∃ tt, P.geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := (hsh.2.1 i q s tt hq hs htt).2.2
      rw [this, slotTerms, List.getD_eq_getElem?_getD, htt, Option.getD_some]
    have hscal : ∀ r' ∈ rs, r'.scalar.Canon := by
      intro r' hr'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr'
      obtain ⟨q, hq⟩ : ∃ q, core.slots[i]? = some q :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1)⟩
      rw [(hall i q r' hq hi).2.1]
      exact (hcanS i q hq).1
    have hslot : ∀ k sl, (slotsAt (jBlockSchedX P hdrLen absOf F) Lg)[k]? = some sl →
        k < core.slots.length ∧ sl = (jBlockSlotX P hdrLen absOf F k).at Lg := by
      intro k sl h
      simp only [slotsAt, jBlockSchedX, List.map_map, List.getElem?_map] at h
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk'
      rw [List.getElem_range] at hget
      subst hget
      exact ⟨by rw [hslen]; simpa using hlt, rfl⟩
    have hstmt : ∀ k q r, core.slots[k]? = some q → rs[k]? = some r →
        ((jBlockSlotX P hdrLen absOf F k).at Lg).stmt (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k) ++ slotPreOps P k q))
          = (F (cuts3 absOf Lg (rootsOf core)) (rootsOf core) k (seenOf bga rs k), r.claimed) := by
      intro k q r hq hr
      have htr := tSeenJ_trace (liftH G) P sA sH core hdr (Tr.newKeyed (liftH G) domain key) k q hq hround bga rs hbga' hlen
        (fun i q' r' h1 h2 => by simpa using (hall i q' r' h1 h2).1)
      have hrt : rootsAtJ hdr.length (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k) ++ slotPreOps P k q)) = rootsOf core := by
        rw [List.append_assoc (hdr ++ jRootOps sA sH core)]
        exact rootsAtJ_trace _ _ _ _ _ _ _
      have hhl' : hdr.length = hdrLen := hhl
      simp only [SlotX.at, jBlockSlotX]
      rw [← hhl', htr]
      simp only
      rw [hrt]
      obtain ⟨-, hsc, ⟨df, hdf, hcl⟩, -⟩ := hall k q r hq hr
      rw [claimOf_seenOf P bga rs k r hr hscal df (by rw [hbga']; simpa [histOf] using hdf)
        (by rw [hsc]; simpa using hcl)]
    have hpre : ∀ k q ok, core.slots[k]? = some q → (jBlockOps P sA sH hdr core)[k]? = some ok →
        slotPre (jBlockOps P sA sH hdr core) k ok = hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k)
          ++ slotPreOps P k q := fun k q ok h1 h2 => jSlotPre_blockOps P sA sH hdr core k q ok h1 h2
    have hok : ∀ k q, core.slots[k]? = some q →
        (jBlockOps P sA sH hdr core)[k]? = some ((if k = 0 then hdr ++ jRootOps sA sH core else [termOp (core.slots.getD (k - 1) q)])
          ++ slotPreOps P k q, q.rounds) := by
      intro k q hq
      rw [jBlockOps, slotOpsFrom_get P _ 0 core.slots k q hq, Nat.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [jBlockOps, slotOpsFrom_length, slotsAt, List.length_map, jBlockSchedX, List.length_map, List.length_range,
        hslen]
    · intro k sl ok h1 h2
      obtain ⟨hk, rfl⟩ := hslot k sl h1
      obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hk⟩
      obtain ⟨r, hr⟩ : ∃ r, rs[k]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hok k q hq, Option.some.injEq] at h2
      subst h2
      have hst := hstmt k q r hq hr
      rw [hpre k q _ hq (hok k q hq)]
      rw [hst]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [SlotX.at, jBlockSlotX, List.length_append, slotPreOps_length]
        split_ifs with hk0
        · simp only [List.length_append, hhl]
          rfl
        · rfl
      · intro op hop
        simp only [List.mem_append] at hop
        rcases hop with hop | hop
        · split_ifs at hop with hk0
          · simp only [List.mem_append] at hop
            rcases hop with hop | hop
            · exact hhfit op hop
            · exact jRootOps_len sA sH core L hL op hop
          · simp only [List.mem_singleton] at hop
            subst hop
            have hkm : k - 1 < core.slots.length := by omega
            have hq' : core.slots[k - 1]? = some (core.slots.getD (k - 1) q) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm, Option.getD_some]
            exact termOp_len _ (slotTerms P (k - 1)) L (hterms _ _ hq') (hgeom (k - 1) (by omega)).2
        · exact slotPreOps_len P k q L hL op hop
      · exact (hcanS k q hq).2.1
      · obtain ⟨-, -, ⟨df, -, hcl⟩, -⟩ := hall k q r hq hr
        exact hostedSum_canon _ q.scalar _ _ (hcanS k q hq).1 hcl
      · obtain ⟨-, -, -, hsv⟩ := hall k q r hq hr
        simp only [Nat.zero_add] at hsv
        refine ⟨r.fin, r.rho ++ r.es, ?_, hterm k r hr⟩
        have hT : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k) ++ slotPreOps P k q)
            = runOps (liftH G) (slotTr (liftH G) P (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOps sA sH core)) 0 core.slots k) (slotPreOps P k q) := by
          rw [runOps_append, runOps_append]
          rfl
        rw [hT]
        exact hsv
    · obtain ⟨hk, -⟩ : kf < core.slots.length ∧ True := ⟨by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hrf).1, trivial⟩
      obtain ⟨q, hq⟩ : ∃ q, core.slots[kf]? = some q := ⟨_, List.getElem?_eq_getElem hk⟩
      refine ⟨kf, (jBlockSlotX P hdrLen absOf F kf).at Lg, _, ?_, hok kf q hq, ?_⟩
      · have hk' : kf < (List.range P.geom.slots.length).length := by rw [List.length_range, ← hslen]; exact hk
        rw [slotsAt, jBlockSchedX, List.map_map, List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem_range]
        rfl
      · rw [hpre kf q _ hq (hok kf q hq), hstmt kf q rf hq hrf]
        exact ⟨hdeg, hfalse⟩
  · cases hacc


/-- **Fiat–Shamir soundness of J's slots, knowledge version, per position** (`CountW16Slots.lean`'s
`block_sumchecks_fs_knowledge_pos` on J's header; its proof carried over): at most
`(q·dmax + blockND)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + blockLen … (hdrLen + 6) + 1`. -/
theorem jblock_sumchecks_fs_knowledge_pos [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ (slotShape P k).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinJ U key domain L P sA sH hdrLen
        (fun k sn => F (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
          (rootsOf (A.run G).2) k sn) G (A.run G))
      ≤ (((q * dmax + blockND P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1) Dig
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1 + 1) Dig := by
  let A' : OC (QB L) Dig (List (List Op × List (List Fp2))) := A.bind (fun out => .ret (jBlockOps P sA sH out.1.1 out.2))
  have hA' : A'.Bounded q :=
    (hA.bind (fun out => (show (OC.ret (jBlockOps P sA sH out.1.1 out.2) : OC (QB L) Dig (List (List Op × List (List Fp2)))).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A'.run G = jBlockOps P sA sH (A.run G).1.1 (A.run G).2 := fun G => by
    simp only [A', OC.run_bind]
    rfl
  have hlog : ∀ G, (A'.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A']
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hsl : ∀ sl ∈ jBlockSchedX P hdrLen (absOfC (chainEncB key domain hs L hL)) F,
      1 ≤ sl.d ∧ sl.d < gP ∧ sl.d ≤ dmax ∧ 56 + 16 * (sl.d + 1) ≤ L := by
    intro sl hsl
    simp only [jBlockSchedX, List.mem_map, List.mem_range] at hsl
    obtain ⟨k, hk, rfl⟩ := hsl
    obtain ⟨h1, h2, h3, -⟩ := hgeom k hk
    exact ⟨h1, lt_of_le_of_lt h2 hdp, h2, h3⟩
  have hwin : ∀ k sl, (jBlockSchedX P hdrLen (absOfC (chainEncB key domain hs L hL)) F)[k]? = some sl →
      hdrLen + 11 < slotsLenX ((jBlockSchedX P hdrLen (absOfC (chainEncB key domain hs L hL)) F).take k) + sl.s := by
    intro k sl h
    have h0 : (jBlockSlotX (K := K) P hdrLen (absOfC (chainEncB key domain hs L hL)) F 0).s
        = hdrLen + 16 + (P.draws 0 + 3) := by
      simp [jBlockSlotX]
    simp only [jBlockSchedX, List.getElem?_map] at h
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk'
    rw [List.getElem_range] at hget
    subst k'
    rw [List.length_range] at hlt
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · subst hk0
      rw [List.take_zero, h0]
      show hdrLen + 11 < 0 + (hdrLen + 16 + (P.draws 0 + 3))
      omega
    · obtain ⟨m, hm⟩ : ∃ m, P.geom.slots.length = m + 1 := ⟨P.geom.slots.length - 1, by omega⟩
      obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 1 := ⟨k - 1, by omega⟩
      rw [jBlockSchedX, hm, List.range_succ_eq_map, List.map_cons, List.take_succ_cons]
      simp only [slotsLenX, List.map_cons, List.sum_cons]
      rw [h0]
      omega
  have hstab : ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + 11 → (∀ y ∈ qs, y ∈ P1.map Prod.fst) →
      P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sl ∈ jBlockSchedX P hdrLen (absOfC (chainEncB key domain hs L hL)) F, ∀ ext : List (TItem × Dig),
        sl.stmt (proverLog A' P1) (τ.map entB ++ ext) = sl.stmt (proverLog A' P1') (τ.map entB ++ ext) := by
    intro G P1 P1' τ qs hc hl hq hpre _ sl hsl ext
    simp only [jBlockSchedX, List.mem_map, List.mem_range] at hsl
    obtain ⟨k, -, rfl⟩ := hsl
    have hrt : rootsAtJ hdrLen (τ.map entB ++ ext) = rootsAtJ hdrLen (τ.map entB) :=
      rootsAtJ_append hdrLen _ ext (by rw [List.length_map, hl])
    have hcut : cuts3 (absOfC (chainEncB key domain hs L hL)) (proverLog A' P1) (rootsAtJ hdrLen (τ.map entB))
        = cuts3 (absOfC (chainEncB key domain hs L hL)) (proverLog A' P1') (rootsAtJ hdrLen (τ.map entB)) := by
      unfold cuts3 rootsAtJ
      simp only
      rw [cutO_stable _ G τ qs hc P1 P1' hq hpre A' hdrLen, cutO_stable _ G τ qs hc P1 P1' hq hpre A' (hdrLen + 6),
        cutO_stable _ G τ qs hc P1 P1' hq hpre A' (hdrLen + 10)]
    simp only [jBlockSlotX]
    rw [hrt, hcut]
  have hmain := exec_sumchecks_fs_knowledge_pos U hU hK2 key domain hs L hL hL64
    (jBlockSchedX P hdrLen (absOfC (chainEncB key domain hs L hL)) F) dmax hsl (hdrLen + 11) hwin q A' hA' hstab
  rw [slotsLenX_jBlockSchedX, slotsND_jBlockSchedX] at hmain
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro G hwinG
  rw [Set.mem_ofPred_eq] at hwinG ⊢
  rw [hlog G, hrun G]
  exact blockWinXJ_slotsWin U key domain P sA sH hdrLen (absOfC (chainEncB key domain hs L hL)) F
    (fun k hk => ⟨(hgeom k hk).1, (hgeom k hk).2.2.2⟩) hgt hL81 G (A.runLog G).2 (A.run G) hwinG


end Sched

/-! ## With the claims' and `M`'s truth -/

section Term

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- `ExtractW16Block.lean`'s `blockSlots_fin_canon` on J's header (its proof carried over). -/
theorem blockSlotsJ_fin_canon (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (t' : Tr) (hacc : blockSlotsJ H P sA sH core t = .ok (bga, rs, acc, t'))
    (hcan : CoreCanon core) (hsh : CoreShape P.geom core)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2) : ∀ r ∈ rs, r.fin.Canon := by
  have hslen : core.slots.length = P.geom.slots.length := by
    rw [hsh.1]
  rw [blockSlotsJ_eq] at hacc
  split at hacc
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hacc
    obtain ⟨-, hres⟩ := hacc
    subst hres
    have hd1 : ∀ i, i < core.slots.length → 1 ≤ (slotShape P (0 + i)).2.2 := fun i hi => by
      rw [Nat.zero_add]; exact hgeom i (by omega)
    obtain ⟨rs', hrs', hlen, hall⟩ := slotsLoop_ok H P _ _ _ core.slots [] 0 {} _ rs acc t' hd1 hloop
    simp only [List.nil_append] at hrs'
    subst hrs'
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hil : i < core.slots.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨q, hq⟩ : ∃ q, core.slots[i]? = some q := ⟨_, List.getElem?_eq_getElem hil⟩
    obtain ⟨-, -, ⟨df, -, hcl⟩, hsv⟩ := hall i q r hq hi
    have hcc : r.claimed.Canon := hostedSum_canon _ q.scalar _ _ (hcan.1 q (List.mem_of_getElem? hq)).1 hcl
    exact scVerify_fin_canon H r.claimed hcc _ _ (hd1 i hil) _ _ _ _ hsv
  · cases hacc


/-- `ExtractW16Terminal.lean`'s `blockSlots_terminal` on J's header (its proof carried over). -/
theorem blockSlotsJ_terminal (U : K) (hU : U ^ 2 = algebraMap GF K 7) (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core)
    (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (t' : Tr)
    (hacc : blockSlotsJ H P sA sH core t = .ok (bga, rs, acc, t')) (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K)
    (hcl : ClaimsTrue U cs acc.claims) (hm : MTrue U ms acc.fs)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hfin : ∀ r ∈ rs, r.fin.Canon)
    (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (hEval : SlotEval U P cs ms f) :
    ∀ k r, rs[k]? = some r →
      r.fin.toK U = f k (seenOf bga rs k) (fun i => ((r.rho ++ r.es).getD i Fp2.zero).toK U) := by
  intro k r hr
  rw [blockSlotsJ_eq] at hacc
  split at hacc
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hacc
    obtain ⟨hbga, hres⟩ := hacc
    subst hres
    subst hbga
    obtain ⟨-, -, rs', hrs', hlen, hall⟩ := slotsLoop_terminal H P _ _ _ core.slots [] 0 {} _ rs acc t' hloop
    simp only [List.nil_append] at hrs'
    subst hrs'
    obtain ⟨sp, hsp⟩ : ∃ sp, core.slots[k]? = some sp :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hr).1)⟩
    obtain ⟨df, vals, rhoFull, hdf, hc0, hcc, -, hrho, hes, hvals, hev, hclk⟩ := hall k sp r hsp hr
    simp only [Nat.zero_add, List.nil_append] at hdf hrho hes hev
    have htrue : ∀ q ∈ slotClaimList P r.rho r.es sp.terms df.tabs 0, cs q.1 q.2 = q.2.value.toK U :=
      fun q hq => hcl q.1 q.2 (hclk q hq)
    have hmk := hm _ hev
    simp only at hmk
    rw [hEval core (_, _, _) rs k r sp df vals rhoFull hsp hr hdf hrho hes hvals htrue, hmk]
    exact fin_identity U hU r.fin (df.poly vals) r.c (hfin r (List.mem_of_getElem? hr)) (hpolyC k _ _ df hdf vals)
      hcc hc0
  · cases hacc

/-- **J's slots accept** (`SlotsAcc` on J's header): the header, a canonical core of the shape, `blockSlotsJ`. -/
def SlotsAccJ (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  out.1.1.length = hdrLen ∧ (∀ op ∈ out.1.1, op.len ≤ L) ∧ CoreCanon out.2 ∧ CoreShape P.geom out.2
  ∧ ∃ t', blockSlotsJ (liftH G) P sA sH out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)
      = .ok (bga, rs, acc, t')

/-- **J's slots' win with the claims and `M` functionals TRUE of some data** (`BlockWinT` on J's header). -/
def BlockWinTJ (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (cs : Cm → Block.ZClaim → K)
    (ms : List (ℕ × List Fp2) → K) (G : QB L → Dig) (out : JOut) : Prop :=
  ∃ bga rs acc, SlotsAccJ key domain P sA sH hdrLen G out bga rs acc ∧ ClaimsTrue U cs acc.claims
    ∧ MTrue U ms acc.fs
    ∧ ∃ k r, rs[k]? = some r ∧ IndDegLE (slotShape P k).2.2 (f k (seenOf bga rs k))
      ∧ r.claimed.toK U ≠ cubeSum (f k (seenOf bga rs k))

/-- **The claims' truth discharges the terminal premise on J's header** (`blockWinT_blockWin`). -/
theorem blockWinTJ_blockWinJ (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : SlotEval U P cs ms f) (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2)
    (G : QB L → Dig) (out : JOut) (h : BlockWinTJ U key domain P sA sH hdrLen f cs ms G out) :
    BlockWinJ U key domain L P sA sH hdrLen f G out := by
  obtain ⟨bga, rs, acc, ⟨h1, h2, h3, h4, t', hacc⟩, hcl, hm, hfalse⟩ := h
  refine ⟨h1, h2, h3, h4, bga, rs, acc, t', hacc, ?_, hfalse⟩
  exact blockSlotsJ_terminal U hU _ P sA sH _ _ bga rs acc t' hacc cs ms hcl hm hpolyC
    (blockSlotsJ_fin_canon _ P sA sH _ _ bga rs acc t' hacc h3 h4 hgeom) f hEval

/-- **J's slots with the claims' and `M`'s truth, per position** (`block_terminal_knowledge_pos` on J's header). -/
theorem jblock_terminal_knowledge_pos [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu rt, SlotEval U P (csX cu rt) (msX cu rt) (F cu rt)) (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ (slotShape P k).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinTJ U key domain P sA sH hdrLen
        (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
        (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
        (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) G (A.run G))
      ≤ (((q * dmax + blockND P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1) Dig
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1 + 1) Dig := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (jblock_sumchecks_fs_knowledge_pos U hU hK2 key domain hs hL hL64 hL81 P sA sH hdrLen F dmax hdp hgeom hgt q A hA)
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  exact blockWinTJ_blockWinJ U hU key domain P sA sH hdrLen _ _ _ hpolyC (hEval _ _) (fun k hk => (hgeom k hk).1) G
    (A.run G) hG

end Term

/-! ## One J block's knowledge statement, with the sumcheck term discharged -/

section Know

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]

/-- **One J block's knowledge statement on J's block verifier's acceptance, with the slots' Fiat–Shamir term
proved** (D63 lane J6): `jblock_knowledge_acc` with `εsc` the per-position bound on J's header. The first rung (D89)
enters only through `hFirst`; `hdec` is the frame decoder's guarantee (a canonical core of the shape). -/
theorem jblock_knowledge [Fintype K] [DecidableEq K] {SrcC FP : Type} (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (J : JParams SrcC FP) (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), J.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu rt, SlotEval U J.P (csX cu rt) (msX cu rt) (F cu rt))
    (hdeg : ∀ cu rt j sn, IndDegLE (slotShape J.P j).2.2 (F cu rt j sn)) (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2 ∧ (slotShape J.P j).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (Pb : ZK60.Block.BlockPublic S) (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf)
    (B : ZK60.Layout.W16Pub S Pb Lay) (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams)
    (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q)
    -- the frame decoder's guarantee (`BlockFrame::decode`; W16R2's frames: `decodeFork_spec`)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (W2Good : (QB L → Dig) → Prop) (εfirst εlater εM εend εrel εlk : ℝ≥0∞)
    (hFirst : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ W2Good G ∧ ¬ TowerTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εfirst)
    (hLater : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ W2Good G) ≤ εlater)
    (hM : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)) ≤ εM)
    (hEnd : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ IOTrue U (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εend)
    (hRel : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) ≤ εrel)
    (hLk : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams)
      ≤ εlk) :
    prH (fun G : QB L → Dig => JBlockAcc key domain J k hdrLen G (A.run G)
        ∧ ¬ ZK60.Block.BlockSat Pb
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X (Lay.dPos p))
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X2 (Lay.dPos p))
          (ZK60.Layout.toWit Lay (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))))
      ≤ εfirst + εlater + εM + εend
        + ((((q * dmax + blockND J.P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + blockLen J.P.draws J.P.geom.slots (hdrLen + 6) + 1) Dig
          + collBound (q + blockLen J.P.draws J.P.geom.slots (hdrLen + 6) + 1 + 1) Dig) + εrel + εlk := by
  refine jblock_knowledge_acc U key domain hs hL J k hdrLen F csX msX Pb Lay B fams hF hW h24 xtE A W2Good
    εfirst εlater εM εend _ εrel εlk hFirst hLater hM hEnd ?_ hRel hLk
  refine le_trans (MeasureTheory.measure_mono ?_)
    (jblock_terminal_knowledge_pos U hU hK2 key domain hs hL hL64 hL81 J.P J.srcA J.srcH hdrLen F csX msX hpolyC
      hEval dmax hdp hgeom hgt q A hA)
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  obtain ⟨bga, rs, acc, hw, ho, hncl⟩ := hG
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hcan, hsh⟩ := hdec G hacc
  obtain ⟨hl, hfit, -⟩ := hacc
  push Not at hncl
  obtain ⟨j, r, hr, hne⟩ := hncl
  subst hbga
  exact ⟨_, rs, acc, ⟨hl, hfit, hcan, hsh, t4, blockSlotsJ_of (liftH G) J (A.run G).2 _ rs acc t4 hWl⟩, ho.1, ho.mfs,
    j, r, hr, hdeg _ _ _ _, hne⟩

end Know

end ZK60.J.Blk
