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

/-- **J's root header** (D102 step 5): `A` and its five `absorb_source` fields, `M`; then `H` and its five. Its
positions are computed from its skeleton (`jRootHdr_pos`: `0`, `6`, `10`, length `16`). -/
def jRootHdr (sA sH : SrcShape) : ZK60.Lib.RootHdr where
  pre := jRootOpsA sA
  post := jRootOpsH sH
  preSkel := [some labA, some labRows, some labLogCols, some labDataRows, some labCodeLog, some labPads, some labM]
  postSkel := [some labH, some labRows, some labLogCols, some labDataRows, some labCodeLog, some labPads]
  pre_skel _ := rfl
  post_skel _ := rfl
  pre_A _ := rfl
  pre_M _ := rfl
  post_H _ := rfl

/-- **J's positions, computed from its skeleton**: `A` at `0`, `M` at `6`, `H` at `10`, the header `16` long. -/
theorem jRootHdr_pos (sA sH : SrcShape) :
    (jRootHdr sA sH).posA = 0 ∧ (jRootHdr sA sH).posM = 6 ∧ (jRootHdr sA sH).posH = 10 ∧ (jRootHdr sA sH).preLen = 7
      ∧ (jRootHdr sA sH).postLen = 6 ∧ (jRootHdr sA sH).len = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- J's header is spaced (`0 + 1 < 7`, `10 + 1 < 16`). -/
theorem jRootHdr_spaced (sA sH : SrcShape) : (jRootHdr sA sH).Spaced := by
  show 0 + 1 < 7 ∧ 10 + 1 < 16
  decide

/-- J's root operations are its header's. -/
theorem jRootOps_eq (sA sH : SrcShape) (core : Core) : jRootOps sA sH core = (jRootHdr sA sH).ops core := rfl

theorem tRootJ_eq (sA sH : SrcShape) (hdrLen : ℕ) : tRootJ hdrLen = tRootR (jRootHdr sA sH) hdrLen := rfl

theorem tSeenJ_eq (sA sH : SrcShape) (P : BlockParams) (hdrLen k : ℕ) :
    tSeenJ P hdrLen k = tSeenR (jRootHdr sA sH) P hdrLen k := rfl

theorem rootsAtJ_eq (sA sH : SrcShape) (hdrLen : ℕ) (τ : List (TItem × Dig)) :
    rootsAtJ hdrLen τ = rootsAtR (jRootHdr sA sH) hdrLen τ := rfl

/-- `blockSlotsJ` is the loop at J's header. -/
theorem blockSlotsJ_eqR (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core) (t : Tr) :
    blockSlotsJ H P sA sH core t = blockSlotsR H (jRootHdr sA sH) P core t :=
  blockSlotsJ_eq H P sA sH core t

theorem jBlockOps_eqR (P : BlockParams) (sA sH : SrcShape) (hdr : List Op) (core : Core) :
    jBlockOps P sA sH hdr core = blockOpsR (jRootHdr sA sH) P hdr core := rfl

/-- J's item count at its header is W16R2's at a header six operations longer (`16 = 6 + 10`). -/
theorem blockLenR_jRootHdr (sA sH : SrcShape) (draws : ℕ → ℕ) (slots : List (ℕ × ℕ × ℕ)) (hdrLen : ℕ) :
    blockLenR (jRootHdr sA sH).len draws slots hdrLen = blockLen draws slots (hdrLen + 6) := by
  rw [show (jRootHdr sA sH).len = 16 from rfl, blockLen_eq]
  unfold blockLenR
  congr 1

section Trace

variable (H : HIn → Dig)

theorem tSkipN_six (e₁ e₂ e₃ e₄ e₅ e₆ : TItem × Dig) (rest : List (TItem × Dig)) :
    tSkipN 6 (e₁ :: e₂ :: e₃ :: e₄ :: e₅ :: e₆ :: rest) = some ((), rest) := by
  simp [tSkipN]

/-- J's roots' part of the trace reads as `blockSlotsJ` draws `β`, `γ`, `α` (`tRootR_trace` at J's header). -/
theorem tRootJ_trace (sA sH : SrcShape) (core : Core) (hdr : List Op) (t : Tr)
    (rest : List (TItem × Dig)) :
    tRootJ hdr.length (opTrace H t (hdr ++ jRootOps sA sH core) ++ rest)
      = some ((((runOps H t (hdr ++ jRootOpsA sA core)).challengeFp2 H).1,
          (((runOps H t (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1,
          ((((runOps H t (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1),
          rest) :=
  tRootR_trace H (jRootHdr sA sH) core hdr t rest

/-- **On J's trace the roots are the core's** (`rootsAtR_trace` at J's header). -/
theorem rootsAtJ_trace (sA sH : SrcShape) (core : Core) (hdr X : List Op) (t : Tr) :
    rootsAtJ hdr.length (opTrace H t (hdr ++ jRootOps sA sH core ++ X)) = rootsOf core :=
  rootsAtR_trace H (jRootHdr sA sH) core hdr X t

/-- The roots read off a prefix of at least `hdrLen + 11` entries do not change with what follows. -/
theorem rootsAtJ_append (hdrLen : ℕ) (l ext : List (TItem × Dig)) (hl : hdrLen + 11 ≤ l.length) :
    rootsAtJ hdrLen (l ++ ext) = rootsAtJ hdrLen l :=
  rootsAtR_append (jRootHdr ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩) ZK60.Lib.core0 hdrLen l ext hl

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
      = some (seenOf bga rs k, []) :=
  tSeenR_trace H (jRootHdr sA sH) P core hdr t0 k sp hsp hr bga rs hbga hrs hv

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

/-- `BlockWinJ` is the win at J's header, on the header and the core. -/
theorem blockWinJ_eqR (U : K) (key : Option Dig) (domain : List UInt8) (L : ℕ) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (G : QB L → Dig)
    (out : JOut) :
    BlockWinJ U key domain L P sA sH hdrLen f G out
      = BlockWinR (jRootHdr sA sH) U key domain L P hdrLen f G (out.1.1, out.2) := by
  unfold BlockWinJ BlockWinR
  rw [blockSlotsJ_eqR]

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

omit [Algebra GF K] in
theorem jBlockSlotX_eqR (sA sH : SrcShape) (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (k : ℕ) :
    jBlockSlotX P hdrLen absOf F k = blockSlotXR (jRootHdr sA sH) P hdrLen absOf F k := rfl

omit [Algebra GF K] in
theorem jBlockSchedX_eqR (sA sH : SrcShape) (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    jBlockSchedX P hdrLen absOf F = blockSchedXR (jRootHdr sA sH) P hdrLen absOf F := rfl

/-- **`BlockWinJ` with the polynomial over the extracted tables is the slots' win at that log** (`ExtractW16Slots.lean`'s
`blockWinXR_slotsWin` at J's header). -/
theorem blockWinXJ_slotsWin (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams)
    (sA sH : SrcShape) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length) (hL : 81 ≤ L) (G : QB L → Dig) (Lg : List (QB L × Dig))
    (out : JOut)
    (hwin : BlockWinJ U key domain L P sA sH hdrLen (fun k sn => F (cuts3 absOf Lg (rootsOf out.2)) (rootsOf out.2) k sn) G out) :
    SlotsWin U key domain L (slotsAt (jBlockSchedX P hdrLen absOf F) Lg) G (jBlockOps P sA sH out.1.1 out.2) := by
  rw [blockWinJ_eqR] at hwin
  rw [jBlockSchedX_eqR sA sH, jBlockOps_eqR]
  exact blockWinXR_slotsWin (jRootHdr sA sH) U key domain P hdrLen absOf F hgeom hgt hL
    (fun c op hop => jRootOps_len sA sH c L hL op (by rw [jRootOps_eq]; exact hop)) G Lg (out.1.1, out.2) hwin

/-- **Fiat–Shamir soundness of J's slots, knowledge version, per position** (`CountW16Slots.lean`'s
`block_sumchecks_fs_knowledge_posR` at J's header): at most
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
  let A₀ : OC (QB L) Dig (List Op × Core) := A.bind (fun out => .ret (out.1.1, out.2))
  have hA₀ : A₀.Bounded q :=
    (hA.bind (fun out => (show (OC.ret (out.1.1, out.2) : OC (QB L) Dig (List Op × Core)).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A₀.run G = ((A.run G).1.1, (A.run G).2) := fun G => by
    simp only [A₀, OC.run_bind]
    rfl
  have hlog : ∀ G, (A₀.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A₀]
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have h := block_sumchecks_fs_knowledge_posR (jRootHdr sA sH) U hU hK2 key domain hs hL hL64 hL81 P hdrLen F dmax
    hdp hgeom hgt (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop)) q A₀ hA₀
  rw [blockLenR_jRootHdr] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [hlog G, hrun G]
  rw [blockWinJ_eqR] at hG
  exact hG

end Sched

/-! ## With the claims' and `M`'s truth -/

section Term

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- `ExtractW16Block.lean`'s `blockSlots_fin_canon` on J's header (`blockSlotsR_fin_canon` at J's header). -/
theorem blockSlotsJ_fin_canon (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (t' : Tr) (hacc : blockSlotsJ H P sA sH core t = .ok (bga, rs, acc, t'))
    (hcan : CoreCanon core) (hsh : CoreShape P.geom core)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2) : ∀ r ∈ rs, r.fin.Canon := by
  rw [blockSlotsJ_eqR] at hacc
  exact blockSlotsR_fin_canon H (jRootHdr sA sH) P core t bga rs acc t' hacc hcan hsh hgeom

/-- `ExtractW16Terminal.lean`'s `blockSlots_terminal` on J's header (`blockSlotsR_terminal` at J's header). -/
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
  rw [blockSlotsJ_eqR] at hacc
  exact blockSlotsR_terminal U hU H (jRootHdr sA sH) P core t bga rs acc t' hacc cs ms hcl hm hpolyC hfin f hEval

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

theorem slotsAccJ_eqR (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) :
    SlotsAccJ key domain P sA sH hdrLen G out bga rs acc
      = SlotsAccR (jRootHdr sA sH) key domain P hdrLen G (out.1.1, out.2) bga rs acc := by
  unfold SlotsAccJ SlotsAccR
  rw [blockSlotsJ_eqR]

/-- `BlockWinTJ` is the win at J's header, on the header and the core. -/
theorem blockWinTJ_eqR (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K) (G : QB L → Dig) (out : JOut) :
    BlockWinTJ U key domain P sA sH hdrLen f cs ms G out
      = BlockWinTR (jRootHdr sA sH) U key domain P hdrLen f cs ms G (out.1.1, out.2) := by
  unfold BlockWinTJ BlockWinTR
  simp only [slotsAccJ_eqR]

/-- **The claims' truth discharges the terminal premise on J's header** (`blockWinTR_blockWinR` at J's header). -/
theorem blockWinTJ_blockWinJ (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : SlotEval U P cs ms f) (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2)
    (G : QB L → Dig) (out : JOut) (h : BlockWinTJ U key domain P sA sH hdrLen f cs ms G out) :
    BlockWinJ U key domain L P sA sH hdrLen f G out := by
  rw [blockWinTJ_eqR] at h
  rw [blockWinJ_eqR]
  exact blockWinTR_blockWinR (jRootHdr sA sH) U hU key domain P hdrLen f cs ms hpolyC hEval hgeom G (out.1.1, out.2) h

/-- **J's slots with the claims' and `M`'s truth, per position** (`block_terminal_knowledge_posR` at J's header). -/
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
  let A₀ : OC (QB L) Dig (List Op × Core) := A.bind (fun out => .ret (out.1.1, out.2))
  have hA₀ : A₀.Bounded q :=
    (hA.bind (fun out => (show (OC.ret (out.1.1, out.2) : OC (QB L) Dig (List Op × Core)).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A₀.run G = ((A.run G).1.1, (A.run G).2) := fun G => by
    simp only [A₀, OC.run_bind]
    rfl
  have hlog : ∀ G, (A₀.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A₀]
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hcut : ∀ G, cutsOf key domain hs hL A₀ G = cutsOf key domain hs hL A G := fun G => by
    simp only [cutsOf, hlog G, hrun G]
  have h := block_terminal_knowledge_posR (jRootHdr sA sH) U hU hK2 key domain hs hL hL64 hL81 P hdrLen F csX msX
    hpolyC hEval dmax hdp hgeom hgt (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop)) q A₀ hA₀
  rw [blockLenR_jRootHdr] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [hcut G, hrun G]
  rw [blockWinTJ_eqR] at hG
  exact hG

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
