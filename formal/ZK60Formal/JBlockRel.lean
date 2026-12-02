/-
D63 for profile J (`w16b6j-dev-v1`), lane J6, MILESTONE 2, part 1: **the relations' and the lookups' Fiat–Shamir
layer on J's header**, so that `hRel` and `hLk` of `jblock_knowledge` (`JBlockFS.lean`) are THEOREMS of per-outcome
facts of W16R2's form on J's slot run, not hypotheses.

**Why a port and not a transfer.** J's slot loop is W16R2's (`jSlotsLoop_sim`), and the relations' and the lookups'
per-outcome facts (`hv`, `hgd`, `hbr`, `hhr` of `CoverW16.lean`) read only the slot run (`bga`, `rs`) and the extracted
data; W16R2's `RunBlkU1Spec.lean` already states the host identities without `AccT` (`formAt_hosts_u1_raw`). What
reads J's header is the Fiat–Shamir half: the define draws' windows (`defPos`), what `define` saw (`tHistD`: the
LogUp challenges at `hdrLen + 4 … 6` in W16R2, at `hdrLen + 7 … 9` in J), the roots the trace shows (W16R2 `+ 0`, `+ 3`,
`+ 7`; J `+ 0`, `+ 6`, `+ 10`) and LogUp's window (W16R2 `hdrLen + 4`, J `hdrLen + 7`). Here those are restated for J's
sixteen root operations (`absorb_source` adds three absorbs after each root, `block_compact.rs:156-162`) and W16R2's
proofs carried over; the generic layers (`fs_sq_knowledge_pos`, `defSq_rbr`'s Schwartz–Zippel, `lkSt3_rbr`,
`run_blocks_union`, `first_fail`) are REUSED unchanged.

* `jAllOps`, `jRootOps_length`, `jDef_window`, `tHistDJ`, `tHistDJ_trace`: J's operations up to the end of the slot
  loop and the windows of the draws (`defPos P (hdrLen + 6) k`: six more operations before slot 0 than W16R2);
* `defSqJ`, `defSqJ_rbr`, `defSqJ_stab`, `DefWinJ`, `defWinJ_event`, **`jblock_defines_fs_knowledge_pos`**,
  **`rel_of_definesJ_pos`**: `(q·dmax + Σ draws·dg)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`,
  `T = q + defLen P (hdrLen + 6) + 1`, per define schedule;
* `lkSqJ`, `lkOpsJ`, `LkWinJ`, `lkSqJ_stab`, `lkWinJ_event`, **`jblock_logup_fs_knowledge_pos`**, **`lk_of_logupJ_pos`**:
  LogUp's `(q·e + 3·e)/|K|·… + collBound (q + (hdrLen + 16) + 1) + …`;
* `slotsAccJ_of_jAccW`, `AccTJ`, `cover_layersJ`, `hcoverR_layersJ`, `EvHlpOfJ`, `hcoverH_layersJ`, `hsplit_twoJ`:
  the covers of `CoverW16.lean` on J's acceptance (with the frame decoder's guarantee `hdec`, as `jblock_knowledge`);
* **`jrel_bound`**, **`jlk_bound`**: `jblock_knowledge`'s `hRel` and `hLk` from layered define schedules and LogUp;
* **`jblock_knowledge_rl`**: `jblock_knowledge` with `hRel` and `hLk` discharged this way. Its remaining hypotheses:
  the first rung (D89), the later rungs' Fiat–Shamir lift, `M`, the IO terminals (run level), `SlotEval`/`hpolyC`/
  `hdeg`, `hdec`, and the instance's per-outcome algebra (`hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr`: W16R2's
  shape-specific facts, which read only the slot run).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JBlockFS
import ZK60Formal.CoverW16

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## J's operations up to the end of the slot loop, and the windows of the draws -/

section Pos

/-- The verifier's operations up to the end of J's slot loop: the header, J's sixteen root operations, every slot. -/
def jAllOps (P : BlockParams) (sA sH : SrcShape) (out : JOut) : List Op :=
  out.1.1 ++ jRootOps sA sH out.2 ++ fullOps P 0 out.2.slots

theorem jRootOps_length (sA sH : SrcShape) (core : Core) : (jRootOps sA sH core).length = 16 := rfl

theorem jRootOpsA_length (sA : SrcShape) (core : Core) : (jRootOpsA sA core).length = 7 := rfl

/-- **Slot `k`'s draws on J's trace** (`def_window` on J's header): the window is `defPos P (hdrLen + 6) k`. -/
theorem jDef_window (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core) (hdr : List Op) (t0 : Tr)
    (k : ℕ) (q : SlotProof) (hq : core.slots[k]? = some q)
    (hr : ∀ i q, core.slots[i]? = some q → q.rounds.length = (slotShape P i).1 + (slotShape P i).2.1) :
    (opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)).take (defPos P (hdr.length + 6) k)
        = opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k))
      ∧ (∃ rest, (opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)).drop
          (defPos P (hdr.length + 6) k)
        = opTrace H (slotTr H P (runOps H t0 (hdr ++ jRootOps sA sH core)) 0 core.slots k) (drawOps (P.draws k))
          ++ rest)
      ∧ defPos P (hdr.length + 6) k
        ≤ (opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)).length := by
  have hk : k < core.slots.length := (List.getElem?_eq_some_iff.mp hq).1
  have hqk : core.slots[k] = q := (List.getElem?_eq_some_iff.mp hq).2
  have hlenk : (core.slots.take k).length = k := by rw [List.length_take]; omega
  have hdrop : core.slots.drop k = q :: core.slots.drop (k + 1) := by rw [List.drop_eq_getElem_cons hk, hqk]
  obtain ⟨Y, hY⟩ : ∃ Y : List Op, Y = [.absorb labPbSlot (le64 (UInt64.ofNat k)), .squeeze,
      .absorb labPbScalar ([q.scalar].flatMap Fp2.toBytes)] ++ scOps q.rounds ++ [termOp q]
      ++ fullOps P (k + 1) (core.slots.drop (k + 1)) := ⟨_, rfl⟩
  have hfo : fullOps P 0 core.slots = fullOps P 0 (core.slots.take k) ++ (drawOps (P.draws k) ++ Y) := by
    rw [hY]
    conv_lhs => rw [← List.take_append_drop k core.slots]
    rw [fullOps_append, hlenk, Nat.zero_add, hdrop]
    simp only [fullOps, slotPreOps, List.append_assoc]
  obtain ⟨X, hXd⟩ : ∃ X, X = hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k) := ⟨_, rfl⟩
  have hlenX : (opTrace H t0 X).length = defPos P (hdr.length + 6) k := by
    show _ = hdr.length + 6 + 10 + defOff P 0 k
    rw [opTrace_length, hXd, List.length_append, List.length_append, jRootOps_length,
      fullOps_length P 0 _ (fun i sp hsp => by
        rw [Nat.zero_add]
        rw [List.getElem?_take] at hsp
        split_ifs at hsp
        exact hr i sp hsp), hlenk]
  have htr : opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)
      = opTrace H t0 X ++ (opTrace H (runOps H t0 X) (drawOps (P.draws k))
        ++ opTrace H (runOps H (runOps H t0 X) (drawOps (P.draws k))) Y) := by
    rw [hfo, ← List.append_assoc (hdr ++ jRootOps sA sH core), ← hXd, opTrace_append, opTrace_append]
  have hst : runOps H t0 X = slotTr H P (runOps H t0 (hdr ++ jRootOps sA sH core)) 0 core.slots k := by
    rw [hXd, runOps_append]
    rfl
  refine ⟨?_, ⟨opTrace H (runOps H (runOps H t0 X) (drawOps (P.draws k))) Y, ?_⟩, ?_⟩
  · rw [htr, ← hlenX, List.take_left' rfl, hXd]
  · rw [htr, ← hlenX, List.drop_left' rfl, hst]
  · rw [htr, List.length_append, hlenX]
    exact Nat.le_add_right _ _

end Pos

/-! ## What `define` saw, read off J's header -/

section Hist

/-- **The reader of J's header of slot `k`'s draws**: the LogUp challenges (at J's positions) and the earlier slots'
draws (`Hist`). -/
def tHistDJ (P : BlockParams) (hdrLen k : ℕ) : TRd Hist :=
  TRd.bnd (tRootJ hdrLen) fun bga => TRd.bnd (tSlots P 0 k) fun vs => TRd.ret ⟨bga.1, bga.2.1, bga.2.2, vs.map (·.1)⟩

/-- **On J's trace, the header reads as `define`'s history** (`tHistD_trace` on J's header; its proof carried over). -/
theorem tHistDJ_trace (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core) (hdr : List Op) (t0 : Tr)
    (k : ℕ) (hk : k ≤ core.slots.length)
    (hr : ∀ i q, core.slots[i]? = some q → q.rounds.length = (slotShape P i).1 + (slotShape P i).2.1)
    (rs : List SlotRec) (hrs : rs.length = core.slots.length)
    (hv : ∀ i q r, core.slots[i]? = some q → rs[i]? = some r →
      r.draws = (preVals H P (slotTr H P (runOps H t0 (hdr ++ jRootOps sA sH core)) 0 core.slots i) i q).1) :
    tHistDJ P hdr.length k (opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k)))
      = some (histOf ((runOps H t0 (hdr ++ jRootOpsA sA core)).challengeFp2 H).1
          (((runOps H t0 (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).1
          ((((runOps H t0 (hdr ++ jRootOpsA sA core)).challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1
          (rs.take k), []) := by
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = runOps H t0 (hdr ++ jRootOps sA sH core) := ⟨_, rfl⟩
  have hlenk : (core.slots.take k).length = k := by rw [List.length_take]; omega
  have hsplit : opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k))
      = opTrace H t0 (hdr ++ jRootOps sA sH core) ++ opTrace H t3 (fullOps P 0 (core.slots.take k)) := by
    rw [ht3, opTrace_append]
  have hslots := tSlots_trace H P (core.slots.take k) 0 t3 []
    (fun i q hq => by
      rw [Nat.zero_add]
      rw [List.getElem?_take] at hq
      split_ifs at hq
      exact hr i q hq)
  rw [hlenk, List.append_nil] at hslots
  have hW : (walk H P t3 0 (core.slots.take k)).map (·.1) = (rs.take k).map SlotRec.draws := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hik : i < k
    · obtain ⟨q, hq⟩ : ∃ q, core.slots[i]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨r, hr'⟩ : ∃ r, rs[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hq' : (core.slots.take k)[i]? = some q := by rw [List.getElem?_take_of_lt hik, hq]
      rw [walk_getElem?, hq', List.getElem?_take_of_lt hik, hr']
      simp only [Option.map_some, Option.some.injEq]
      rw [slotTr_take H P t3 0 core.slots i k hik.le, Nat.zero_add, hv i q r hq hr', ← ht3]
    · have hwl : (walk H P t3 0 (core.slots.take k)).length = k := by rw [walk_length, hlenk]
      have h1 : (walk H P t3 0 (core.slots.take k)).length ≤ i := by omega
      have h2 : (rs.take k).length ≤ i := by
        rw [List.length_take]
        omega
      rw [List.getElem?_eq_none_iff.mpr h1, List.getElem?_eq_none_iff.mpr h2]
      rfl
  unfold tHistDJ histOf
  rw [hsplit, TRd.bnd_def, tRootJ_trace H sA sH core hdr t0 _]
  dsimp only
  rw [TRd.bnd_def, hslots]
  dsimp only
  rw [TRd.ret_apply, hW]

end Hist

/-! ## The define draws on J's header -/

section Def

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **Slot `k`'s draws as a sub-protocol of J's schedule** (`defSq` on J's header): window `defPos P (hdrLen + 6) k`,
its `P.draws k` squeezes, Schwartz–Zippel's state for `Φ` at the cuts and roots J's trace shows and what `define` saw. -/
def defSqJ (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) (k : ℕ) : SqX K L where
  a := defPos P (hdrLen + 6) k
  n := P.draws k
  e := dg k
  St Lg hdr τ :=
    match tHistDJ P hdrLen k hdr with
    | some (h, _) => szSt (Φ (cuts3 absOf Lg (rootsAtJ hdrLen hdr)) (rootsAtJ hdrLen hdr) k h) τ
    | none => True

variable [Fintype K] [DecidableEq K]

omit [Algebra GF K] in
theorem defSqJ_rbr (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) (k : ℕ)
    (hdeg : ∀ cu rt h, IndDegLE (dg k) (Φ cu rt k h)) : (defSqJ P hdrLen absOf Φ dg k).Rbr := by
  intro Lg hdr τ m hτ hns
  simp only [defSqJ] at hns ⊢
  split at hns
  · exact szSt_escape _ (hdeg _ _ _) τ m hτ hns
  · exact absurd trivial hns

end Def

section DefThm

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The prover wins against the slots' draws on J's header** (`DefWin` on `SlotsAccJ`). -/
def DefWinJ (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (ks : List ℕ) (Gd : Cuts3 L → RootsO → ℕ → Hist → Prop)
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (cu : Cuts3 L) (rt : RootsO) (G : QB L → Dig) (out : JOut) : Prop :=
  ∃ bga rs acc, SlotsAccJ key domain P sA sH hdrLen G out bga rs acc
    ∧ (∃ k ∈ ks, ¬ Gd cu rt k (histOf bga.1 bga.2.1 bga.2.2 (rs.take k)))
    ∧ ∀ k ∈ ks, ∀ r, rs[k]? = some r →
      Φ cu rt k (histOf bga.1 bga.2.1 bga.2.2 (rs.take k)) (fun i => (r.draws.getD i.val Fp2.zero).toK U) = 0

/-- **A win against the draws on J's header is the composed event** (`defWin_event`, its proof carried over). -/
theorem defWinJ_event (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (ks : List ℕ) (hks : ∀ k ∈ ks, k < P.geom.slots.length) (Gd : Cuts3 L → RootsO → ℕ → Hist → Prop)
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ)
    (hΦ : ∀ cu rt k h, k ∈ ks → (∀ x, Φ cu rt k h x = 0) → Gd cu rt k h)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (out : JOut)
    (hw : DefWinJ U key domain P sA sH hdrLen ks Gd Φ
      (cuts3 (absOfC (chainEncB key domain hs L hL)) Lg (rootsOf out.2)) (rootsOf out.2) G out) :
    (∀ op ∈ jAllOps P sA sH out, op.len ≤ L) ∧ (jAllOps P sA sH out).length ≤ defLen P (hdrLen + 6)
      ∧ (∃ sx ∈ ks.map (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg),
          sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).length
          ∧ ¬ sx.St Lg ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).take sx.a) [])
      ∧ ∀ sx ∈ ks.map (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg),
          ∃ (ks' : List UInt64) (ds : List Dig) (rest : List (TItem × Dig)), ks'.length = sx.n ∧ ds.length = sx.n
          ∧ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).drop sx.a
            = (ks'.map TItem.squeeze).zip ds ++ rest
          ∧ sx.St Lg ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).take sx.a)
            (ds.map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U))) := by
  obtain ⟨⟨hdr, b6⟩, core⟩ := out
  obtain ⟨bga, rs, acc, ⟨hhl, hhfit, -, hsh, t', hacc⟩, ⟨kf, hkf, hgf⟩, hzero⟩ := hw
  simp only at hhl hhfit hsh hacc hgf hzero
  have hslen : core.slots.length = P.geom.slots.length := hsh.1
  rw [blockSlotsJ_eq] at hacc
  simp only [← runOps_append] at hacc
  split at hacc
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hacc
    obtain ⟨hbga, hres⟩ := hacc
    subst hres
    subst hbga
    have hshape : ∀ i q, core.slots[i]? = some q → q.rounds.length = (slotShape P i).1 + (slotShape P i).2.1
        ∧ (∀ r ∈ q.rounds, r.length = (slotShape P i).2.2 + 1) ∧ q.terms.length = slotTerms P i := by
      intro i q hq
      have hi : i < P.geom.slots.length := by rw [← hslen]; exact (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨s, hs'⟩ : ∃ s, P.geom.slots[i]? = some s := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨tt, htt⟩ : ∃ tt, P.geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨h1, h2, h3⟩ := hsh.2.1 i q s tt hq hs' htt
      have e1 : slotShape P i = s := by rw [slotShape, List.getD_eq_getElem?_getD, hs', Option.getD_some]
      have e2 : slotTerms P i = tt := by rw [slotTerms, List.getD_eq_getElem?_getD, htt, Option.getD_some]
      rw [e1, e2]
      exact ⟨h1, h2, h3⟩
    have hround : ∀ i q, core.slots[i]? = some q → q.rounds.length = (slotShape P i).1 + (slotShape P i).2.1 :=
      fun i q hq => (hshape i q hq).1
    have hd1 : ∀ i, i < core.slots.length → 1 ≤ (slotShape P (0 + i)).2.2 := fun i hi => by
      rw [Nat.zero_add]
      exact (hgeom i (by omega)).1
    obtain ⟨rs', hrs', hlen, hall⟩ := slotsLoop_ok (liftH G) P _ _ _ core.slots [] 0 {} _ rs acc t' hd1 hloop
    simp only [List.nil_append] at hrs'
    subst hrs'
    have hv : ∀ i q r, core.slots[i]? = some q → rs[i]? = some r →
        r.draws = (preVals (liftH G) P (slotTr (liftH G) P (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ jRootOps sA sH core)) 0 core.slots i) i q).1 := by
      intro i q r hq hr
      have h1 := congrArg Prod.fst (hall i q r hq hr).1
      rw [Nat.zero_add] at h1
      exact h1
    have hfit : ∀ op ∈ jAllOps P sA sH ((hdr, b6), core), op.len ≤ L := by
      intro op hop
      simp only [jAllOps, List.mem_append] at hop
      rcases hop with (hop | hop) | hop
      · exact hhfit op hop
      · exact jRootOps_len sA sH core L hL81 op hop
      · refine fullOps_fit P L 0 core.slots (fun i q hq => ?_) op hop
        obtain ⟨-, hrl, htl⟩ := hshape i q hq
        have hi : i < P.geom.slots.length := by rw [← hslen]; exact (List.getElem?_eq_some_iff.mp hq).1
        obtain ⟨-, hLr, hLt⟩ := hgeom i hi
        exact ⟨slotPreOps_len P (0 + i) q L hL81, scOps_len L _ hLr q.rounds hrl, termOp_len q _ L htl hLt⟩
    have hlenOps : (jAllOps P sA sH ((hdr, b6), core)).length = defLen P (hdrLen + 6) := by
      simp only [jAllOps, defLen, List.length_append, jRootOps_length]
      rw [fullOps_length P 0 core.slots (fun i sp hsp => by rw [Nat.zero_add]; exact hround i sp hsp), hslen, hhl]
    have hSt : ∀ k q, core.slots[k]? = some q → ∀ τr,
        (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg k).St Lg
          ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH ((hdr, b6), core))).take
            (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg k).a) τr
        ↔ szSt (Φ (cuts3 (absOfC (chainEncB key domain hs L hL)) Lg (rootsOf core)) (rootsOf core) k
            (histOf ((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOpsA sA core)).challengeFp2
              (liftH G)).1
              (((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOpsA sA core)).challengeFp2
                (liftH G)).2.challengeFp2 (liftH G)).1
              ((((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOpsA sA core)).challengeFp2
                (liftH G)).2.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).1 (rs.take k))) τr := by
      intro k q hq τr
      have hk : k < core.slots.length := (List.getElem?_eq_some_iff.mp hq).1
      have hw1 := (jDef_window (liftH G) P sA sH core hdr (Tr.newKeyed (liftH G) domain key) k q hq hround).1
      rw [hhl] at hw1
      have hhist := tHistDJ_trace (liftH G) P sA sH core hdr (Tr.newKeyed (liftH G) domain key) k hk.le hround rs
        (by omega) hv
      rw [hhl] at hhist
      have hroots := rootsAtJ_trace (liftH G) sA sH core hdr (fullOps P 0 (core.slots.take k))
        (Tr.newKeyed (liftH G) domain key)
      rw [hhl] at hroots
      have e1 : (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH ((hdr, b6), core))).take
          (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg k).a
          = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
              (hdr ++ jRootOps sA sH core ++ fullOps P 0 (core.slots.take k)) :=
        hw1
      rw [e1]
      simp only [defSqJ, hhist, hroots]
    refine ⟨hfit, le_of_eq hlenOps, ?_, ?_⟩
    · have hkf' : kf < core.slots.length := by rw [hslen]; exact hks kf hkf
      obtain ⟨q, hq⟩ : ∃ q, core.slots[kf]? = some q := ⟨_, List.getElem?_eq_getElem hkf'⟩
      refine ⟨defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg kf, List.mem_map.mpr ⟨kf, hkf, rfl⟩,
        ?_, ?_⟩
      · have hw3 := (jDef_window (liftH G) P sA sH core hdr (Tr.newKeyed (liftH G) domain key) kf q hq hround).2.2
        rw [hhl] at hw3
        exact hw3
      · rw [hSt kf q hq, szSt_nil]
        intro h0
        exact hgf (hΦ _ _ kf _ hkf h0)
    · intro sx hsx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
      have hk' : k < core.slots.length := by rw [hslen]; exact hks k hk
      obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hk'⟩
      obtain ⟨r, hr⟩ : ∃ r, rs[k]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨rest, hw2⟩ :=
        (jDef_window (liftH G) P sA sH core hdr (Tr.newKeyed (liftH G) domain key) k q hq hround).2.1
      rw [hhl] at hw2
      obtain ⟨ks', ds, h1, h2, h3, h4⟩ := opTrace_drawOps (liftH G) (P.draws k)
        (slotTr (liftH G) P (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ jRootOps sA sH core)) 0
          core.slots k)
      refine ⟨ks', ds, rest, h2, h3, ?_, ?_⟩
      · show (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)).drop (defPos P (hdrLen + 6) k) = _
        rw [hw2, h1]
      · rw [hSt k q hq]
        have h4' : ds.map challengeFp2Of = r.draws := by
          rw [hv k q r hq hr]
          exact h4
        have hm : ds.map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U))
            = (r.draws.map (Fp2.toK U)).map (fun c => (([] : List UInt8), c)) := by
          rw [← h4']
          simp only [List.map_map, Function.comp_def]
        have hlenr : (r.draws.map (Fp2.toK U)).length = P.draws k := by
          rw [List.length_map, ← h4', List.length_map, h3]
        rw [hm, szSt_full_map _ _ _ hlenr]
        have hf : (fun i : Fin (P.draws k) => (r.draws.map (Fp2.toK U)).getD i.val 0)
            = (fun i : Fin (P.draws k) => (r.draws.getD i.val Fp2.zero).toK U) :=
          funext (fun i => ZK60.Exec.Block.getD_map_toK U _ _)
        rw [hf]
        exact hzero k hk r hr
  · cases hacc

omit [Algebra GF K] in
/-- The draws' states on J's header are frozen once the header up to the `H` root is logged (`cutO_stable`). -/
theorem defSqJ_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P : BlockParams) (hdrLen : ℕ) (ks : List ℕ)
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) {β : Type}
    (A : OC (QB L) Dig β) :
    ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + 11 → (∀ y ∈ qs, y ∈ P1.map Prod.fst) →
      P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sx ∈ ks.map (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg), ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P1) (τ.map entB ++ ext) = sx.St (proverLog A P1') (τ.map entB ++ ext) := by
  intro G P1 P1' τ qs hc hl hq hpre _ sx hsx ext
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  have hrt : rootsAtJ hdrLen (τ.map entB ++ ext) = rootsAtJ hdrLen (τ.map entB) :=
    rootsAtJ_append hdrLen _ ext (by rw [List.length_map, hl])
  have hcut : cuts3 (absOfC (chainEncB key domain hs L hL)) (proverLog A P1) (rootsAtJ hdrLen (τ.map entB))
      = cuts3 (absOfC (chainEncB key domain hs L hL)) (proverLog A P1') (rootsAtJ hdrLen (τ.map entB)) := by
    unfold cuts3 rootsAtJ
    simp only
    rw [cutO_stable _ G τ qs hc P1 P1' hq hpre A hdrLen, cutO_stable _ G τ qs hc P1 P1' hq hpre A (hdrLen + 6),
      cutO_stable _ G τ qs hc P1 P1' hq hpre A (hdrLen + 10)]
  simp only [defSqJ]
  rw [hrt, hcut]

/-- **The slots' draws under Fiat–Shamir on J's header, per position** (`block_defines_fs_knowledge_pos` on J's
header): `(q·dmax + Σ draws·dg)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + defLen P (hdrLen + 6)
+ 1`. -/
theorem jblock_defines_fs_knowledge_pos [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (ks : List ℕ) (hks : ∀ k ∈ ks, k < P.geom.slots.length) (Gd : Cuts3 L → RootsO → ℕ → Hist → Prop)
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) (dmax : ℕ)
    (hdg : ∀ k ∈ ks, dg k ≤ dmax) (hdeg : ∀ k ∈ ks, ∀ cu rt h, IndDegLE (dg k) (Φ cu rt k h))
    (hΦ : ∀ cu rt k h, k ∈ ks → (∀ x, Φ cu rt k h x = 0) → Gd cu rt k h)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => DefWinJ U key domain P sA sH hdrLen ks Gd Φ (cutsOf key domain hs hL A G)
        (rootsOf (A.run G).2) G (A.run G))
      ≤ (((q * dmax + defND P ks dg) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen P (hdrLen + 6) + 1) Dig + collBound (q + defLen P (hdrLen + 6) + 1 + 1) Dig := by
  have hmain := fs_sq_knowledge_pos U hU hK2 key domain hs hL hL64
    (ks.map (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg)) dmax
    (fun sx hsx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
      exact defSqJ_rbr P hdrLen _ Φ dg k (hdeg k hk))
    (fun sx hsx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
      exact hdg k hk)
    (jAllOps P sA sH) (defLen P (hdrLen + 6)) (hdrLen + 11)
    (fun sx hsx => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
      show hdrLen + 11 < hdrLen + 6 + 10 + defOff P 0 k
      omega)
    q A hA (defSqJ_stab key domain hs hL P hdrLen ks Φ dg A)
  have hnd : sqND (ks.map (defSqJ P hdrLen (absOfC (chainEncB key domain hs L hL)) Φ dg)) = defND P ks dg := by
    unfold sqND defND
    exact congrArg List.sum (List.map_map.trans rfl)
  rw [hnd] at hmain
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  exact defWinJ_event U key domain hs hL hL81 P sA sH hdrLen ks hks Gd Φ dg hΦ hgeom hgt G (A.runLog G).2 (A.run G) hG

/-- **An event from define schedules on J's header, per position** (`rel_of_defines_pos` on J's header). -/
theorem rel_of_definesJ_pos [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length) (nd : ℕ) (D : ℕ → DefSched K L P) (dmax ND : ℕ)
    (hks : ∀ i, i < nd → ∀ k ∈ (D i).ks, k < P.geom.slots.length)
    (hdg : ∀ i, i < nd → ∀ k ∈ (D i).ks, (D i).dg k ≤ dmax)
    (hdeg : ∀ i, i < nd → ∀ k ∈ (D i).ks, ∀ cu rt h, IndDegLE ((D i).dg k) ((D i).Φ cu rt k h))
    (hΦ : ∀ i, i < nd → ∀ cu rt k h, k ∈ (D i).ks → (∀ x, (D i).Φ cu rt k h x = 0) → (D i).Gd cu rt k h)
    (hND : ∀ i, i < nd → defND P (D i).ks (D i).dg ≤ ND)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) (Ev : (QB L → Dig) → Prop)
    (hcover : ∀ G, Ev G → ∃ i, i < nd ∧ DefWinJ U key domain P sA sH hdrLen (D i).ks (D i).Gd (D i).Φ
      (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) G (A.run G)) :
    prH Ev ≤ (nd : ℝ≥0∞) * ((((q * dmax + ND) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen P (hdrLen + 6) + 1) Dig + collBound (q + defLen P (hdrLen + 6) + 1 + 1) Dig) := by
  have hu := run_blocks_union nd (fun i G => DefWinJ U key domain P sA sH hdrLen (D i).ks (D i).Gd (D i).Φ
      (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) G (A.run G))
    (fun _ => (((q * dmax + ND) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen P (hdrLen + 6) + 1) Dig + collBound (q + defLen P (hdrLen + 6) + 1 + 1) Dig)
    (fun i hi => (jblock_defines_fs_knowledge_pos U hU hK2 key domain hs hL hL64 hL81 P sA sH hdrLen (D i).ks
      (hks i hi) (D i).Gd (D i).Φ (D i).dg dmax (hdg i hi) (hdeg i hi) (hΦ i hi) hgeom hgt q A hA).trans
      (add_le_add (add_le_add (mul_le_mul' (ENNReal.div_le_div_right
        (Nat.cast_le.mpr (Nat.add_le_add_left (hND i hi) _)) _) le_rfl) le_rfl) le_rfl))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hu
  refine le_trans (MeasureTheory.measure_mono ?_) hu
  intro G hG
  exact hcover G hG

end DefThm

/-! ## LogUp on J's header -/

section LogUp

variable {K : Type} [Field K] [Algebra GF K] [DecidableEq K] {L : ℕ}
variable {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ]

/-- **LogUp as a squeeze-run sub-protocol of J's schedule** (`lkSq` on J's header): its window at entry `hdrLen + 7`
(after the header, `absorb_source(A)`'s six absorbs and `M`), its three squeezes `β, γ, α`, its lookups read off the
prover's log cut at the `A` root the header shows. -/
def lkSqJ (hdrLen : ℕ) (absOf : QB L → Option (List UInt8)) (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K)
    (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K) : SqX K L where
  a := hdrLen + 7
  n := 3
  e := Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card
  St Lg hdr τ := lkSt3 (Alk (cutO absOf (absAt hdr hdrLen) Lg)) T (mlk (cutO absOf (absAt hdr hdrLen) Lg)) τ

omit [Algebra GF K] in
theorem lkSqJ_rbr [Fintype K] (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K) : (lkSqJ hdrLen absOf Alk T mlk).Rbr :=
  fun _ _ τ mg hτ hns => lkSt3_rbr _ T _ hN τ mg hτ hns

/-- J's verifier operations up to the `H` source's absorbs: the header and J's sixteen root operations. -/
def lkOpsJ (sA sH : SrcShape) (out : JOut) : List Op := out.1.1 ++ jRootOps sA sH out.2

/-- The `A` root is the absorb right after the header, on J's header too. -/
theorem absAt_jRootsA (H : HIn → Dig) (sA : SrcShape) (core : Core) (hdr : List Op) (t : Tr) :
    absAt (opTrace H t (hdr ++ jRootOpsA sA core)) hdr.length = some core.aRoot.toList := by
  have hl : (opTrace H t hdr).length = hdr.length := opTrace_length H t hdr
  have h0 : (opTrace H t hdr).length ≤ hdr.length := by rw [hl]
  unfold absAt
  rw [opTrace_append, List.getElem?_append_right h0, hl, Nat.sub_self]
  simp [jRootOpsA, srcOps, opTrace]

/-- **The prover wins against LogUp on J's header** (`LkWin` on `SlotsAccJ`). -/
def LkWinJ (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (cuA : List (QB L × Dig)) (G : QB L → Dig) (out : JOut) : Prop :=
  ∃ bga rs acc, SlotsAccJ key domain P sA sH hdrLen G out bga rs acc
    ∧ (∃ l, ∀ j, T j ≠ Alk cuA l)
    ∧ ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk cuA l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk cuA) (bga.2.2.toK U) Hh

omit [Algebra GF K] in
/-- LogUp's state is frozen once the header up to the `A` root is logged (`cutO_stable`). -/
theorem lkSqJ_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hdrLen : ℕ) (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K)
    (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K) {β : Type} (A : OC (QB L) Dig β) :
    ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + 1 → (∀ y ∈ qs, y ∈ P1.map Prod.fst) →
      P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sx ∈ [lkSqJ hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk], ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P1) (τ.map entB ++ ext) = sx.St (proverLog A P1') (τ.map entB ++ ext) := by
    intro G P1 P1' τ qs hc hl hq hpre _ sx hsx ext
    rw [List.mem_singleton] at hsx
    subst hsx
    have hab : absAt (τ.map entB ++ ext) hdrLen = absAt (τ.map entB) hdrLen := by
      unfold absAt
      rw [List.getElem?_append_left (by rw [List.length_map, hl]; omega)]
    have hcut := cutO_stable (chainEncB key domain hs L hL) G τ qs hc P1 P1' hq hpre A hdrLen
    show (fun τr => lkSt3 (Alk (cutO (absOfC (chainEncB key domain hs L hL)) (absAt (τ.map entB ++ ext) hdrLen)
        (proverLog A P1))) T (mlk (cutO (absOfC (chainEncB key domain hs L hL)) (absAt (τ.map entB ++ ext) hdrLen)
        (proverLog A P1))) τr)
      = (fun τr => lkSt3 (Alk (cutO (absOfC (chainEncB key domain hs L hL)) (absAt (τ.map entB ++ ext) hdrLen)
        (proverLog A P1'))) T (mlk (cutO (absOfC (chainEncB key domain hs L hL)) (absAt (τ.map entB ++ ext) hdrLen)
        (proverLog A P1'))) τr)
    rw [hab, hcut]

/-- **A win against LogUp on J's header is the composed event** (`lkWin_event`, its proof carried over). -/
theorem lkWinJ_event (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig)
    (hG : LkWinJ U key domain P sA sH hdrLen Alk T mlk (cutsOf key domain hs hL A G).1 G (A.run G)) :
    (∀ op ∈ lkOpsJ sA sH (A.run G), op.len ≤ L) ∧ (lkOpsJ sA sH (A.run G)).length ≤ hdrLen + 16
      ∧ (∃ sx ∈ [lkSqJ hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk],
          sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).length
          ∧ ¬ sx.St (A.runLog G).2
            ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).take sx.a) [])
      ∧ ∀ sx ∈ [lkSqJ hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk],
          ∃ (ks : List UInt64) (ds : List Dig) (rest : List (TItem × Dig)), ks.length = sx.n ∧ ds.length = sx.n
          ∧ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).drop sx.a
            = (ks.map TItem.squeeze).zip ds ++ rest
          ∧ sx.St (A.runLog G).2
            ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).take sx.a)
            (ds.map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U))) := by
  obtain ⟨bga, _rs, _acc, ⟨hhl, hhfit, -, -, t', hacc⟩, ⟨l, hl⟩, Hh, hH⟩ := hG
  have hbga : bga = (((runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)).challengeFp2 (liftH G)).1,
      (((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)).challengeFp2
        (liftH G)).2.challengeFp2 (liftH G)).1,
      ((((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)).challengeFp2
        (liftH G)).2.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).1) := by
    rw [blockSlotsJ_eq] at hacc
    simp only [← runOps_append] at hacc
    split at hacc
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hacc
      exact hacc.1.symm
    · cases hacc
  have hfit : ∀ op ∈ lkOpsJ sA sH (A.run G), op.len ≤ L := by
    intro op hop
    rcases List.mem_append.mp hop with hop | hop
    · exact hhfit op hop
    · exact jRootOps_len sA sH _ L hL81 op hop
  have htr : opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)
        ++ (opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
            ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)) (drawOps 3)
          ++ opTrace (liftH G) (runOps (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
            ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)) (drawOps 3)) (jRootOpsH sH (A.run G).2)) := by
    have hops : lkOpsJ sA sH (A.run G) = ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2) ++ (drawOps 3
        ++ jRootOpsH sH (A.run G).2) := by
      simp only [lkOpsJ, jRootOps, List.append_assoc]
      rfl
    rw [hops, opTrace_append (liftH G) (Tr.newKeyed (liftH G) domain key)
      ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2) (drawOps 3 ++ jRootOpsH sH (A.run G).2),
      opTrace_append (liftH G) _ (drawOps 3) (jRootOpsH sH (A.run G).2)]
  have hlA : (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)).length = hdrLen + 7 := by
    rw [opTrace_length, List.length_append, hhl, jRootOpsA_length]
  obtain ⟨ks', ds, h1, h2, h3, h4⟩ := opTrace_drawOps (liftH G) 3
    (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2))
  obtain ⟨d1, d2, d3, rfl⟩ := List.length_eq_three.mp h3
  rw [challengeFp2Vec_three] at h4
  simp only [List.map_cons, List.map_nil] at h4
  obtain ⟨e1, h4⟩ := List.cons.inj h4
  obtain ⟨e2, h4⟩ := List.cons.inj h4
  obtain ⟨e3, -⟩ := List.cons.inj h4
  have hb1 : (challengeFp2Of d1).toK U = bga.1.toK U := by rw [hbga]; exact congrArg (Fp2.toK U) e1
  have hb2 : (challengeFp2Of d2).toK U = bga.2.1.toK U := by rw [hbga]; exact congrArg (Fp2.toK U) e2
  have hb3 : (challengeFp2Of d3).toK U = bga.2.2.toK U := by rw [hbga]; exact congrArg (Fp2.toK U) e3
  have hhead : (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).take (hdrLen + 7)
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2) := by
    rw [htr, ← hlA, List.take_left' rfl]
  have hroot : absAt (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)) hdrLen = some (A.run G).2.aRoot.toList := by
    rw [← hhl]
    exact absAt_jRootsA (liftH G) sA (A.run G).2 (A.run G).1.1 _
  have hlen : (lkOpsJ sA sH (A.run G)).length = hdrLen + 16 := by
    rw [lkOpsJ, List.length_append, hhl, jRootOps_length]
  refine ⟨hfit, le_of_eq hlen, ⟨lkSqJ hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk,
    List.mem_singleton_self _, ?_, ?_⟩, ?_⟩
  · show hdrLen + 7 ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).length
    rw [htr, List.length_append, hlA]
    exact Nat.le_add_right _ _
  · show ¬ lkSt3 (Alk (cutO (absOfC (chainEncB key domain hs L hL))
        (absAt ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).take (hdrLen + 7))
          hdrLen) (A.runLog G).2)) T (mlk (cutO (absOfC (chainEncB key domain hs L hL))
        (absAt ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).take (hdrLen + 7))
          hdrLen) (A.runLog G).2)) []
    rw [hhead, hroot]
    simp only [lkSt3, not_forall, not_exists]
    exact ⟨l, hl⟩
  · intro sx hsx
    rw [List.mem_singleton] at hsx
    subst hsx
    refine ⟨ks', [d1, d2, d3], opTrace (liftH G) (runOps (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      ((A.run G).1.1 ++ jRootOpsA sA (A.run G).2)) (drawOps 3)) (jRootOpsH sH (A.run G).2), h2, rfl, ?_, ?_⟩
    · show (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).drop (hdrLen + 7) = _
      rw [htr, ← hlA, List.drop_left' rfl, h1]
    · show lkSt3 (Alk (cutO (absOfC (chainEncB key domain hs L hL))
        (absAt ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).take (hdrLen + 7))
          hdrLen) (A.runLog G).2)) T (mlk (cutO (absOfC (chainEncB key domain hs L hL))
        (absAt ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (lkOpsJ sA sH (A.run G))).take (hdrLen + 7))
          hdrLen) (A.runLog G).2)) ([d1, d2, d3].map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U)))
      rw [hhead, hroot]
      simp only [List.map_cons, List.map_nil, lkSt3]
      rw [hb1, hb2, hb3]
      exact ⟨Hh, hH⟩

/-- **LogUp under Fiat–Shamir on J's header, per position** (`block_logup_fs_knowledge_pos` on J's header):
`(q·e + 3·e)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `e = N + 2M`, `T = q + (hdrLen + 16) + 1`. -/
theorem jblock_logup_fs_knowledge_pos [Fintype K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => LkWinJ U key domain P sA sH hdrLen Alk T mlk (cutsOf key domain hs hL A G).1 G
        (A.run G))
      ≤ (((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
            + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + (hdrLen + 16) + 1) Dig + collBound (q + (hdrLen + 16) + 1 + 1) Dig := by
  have hnd : sqND [lkSqJ hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk]
      = 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card) := rfl
  have hmain := fs_sq_knowledge_pos U hU hK2 key domain hs hL hL64
    [lkSqJ hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk]
    (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
    (fun sx hsx => by
      rw [List.mem_singleton] at hsx
      subst hsx
      exact lkSqJ_rbr hdrLen _ Alk T mlk hN)
    (fun sx hsx => by
      rw [List.mem_singleton] at hsx
      subst hsx
      exact le_rfl)
    (lkOpsJ sA sH) (hdrLen + 16) (hdrLen + 1)
    (fun sx hsx => by
      rw [List.mem_singleton] at hsx
      subst hsx
      show hdrLen + 1 < hdrLen + 7
      omega)
    q A hA (lkSqJ_stab key domain hs hL hdrLen Alk T mlk A)
  rw [hnd] at hmain
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  exact lkWinJ_event U key domain hs hL hL81 P sA sH hdrLen Alk T mlk A G hG

/-- **An event from LogUp on J's header, per position** (`lk_of_logup_pos` on J's header). -/
theorem lk_of_logupJ_pos [Fintype K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) (Ev EvH : (QB L → Dig) → Prop) (εhelp : ℝ≥0∞)
    (hHelp : prH EvH ≤ εhelp)
    (hsplit : ∀ G, Ev G → EvH G
      ∨ LkWinJ U key domain P sA sH hdrLen Alk T mlk (cutsOf key domain hs hL A G).1 G (A.run G)) :
    prH Ev ≤ εhelp + ((((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
            + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + (hdrLen + 16) + 1) Dig + collBound (q + (hdrLen + 16) + 1 + 1) Dig) := by
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add hHelp (jblock_logup_fs_knowledge_pos U hU hK2 key domain hs hL hL64 hL81 P sA sH hdrLen Alk T mlk hN q
      A hA)))
  intro G hG
  exact hsplit G hG

end LogUp

/-! ## The covers on J's acceptance -/

section Cover

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **J's acceptance with its W16R2 slot run, on a canonical core of the shape, is `SlotsAccJ`.** -/
theorem slotsAccJ_of_jAccW {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP)
    (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccW key domain J k hdrLen G out bga rs acc) (hcs : CoreCanon out.2 ∧ CoreShape J.P.geom out.2) :
    SlotsAccJ key domain J.P J.srcA J.srcH hdrLen G out bga rs acc := by
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hl, hfit, -⟩ := hacc
  subst hbga
  exact ⟨hl, hfit, hcs.1, hcs.2, t4, blockSlotsJ_of (liftH G) J out.2 _ rs acc t4 hWl⟩

/-- **The accepting outcomes `hRel` and `hLk` speak of, on J** (`AccT` on J's acceptance): J accepts with its W16R2
slot run, `OpenTrue` of the extracted data, and every claimed sum is its slot polynomial's cube sum. -/
def AccTJ {SrcC FP : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP)
    (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  JAccW key domain J k hdrLen G (A.run G) bga rs acc
    ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
    ∧ ∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j))

/-- **Layered define schedules cover a failing goal at one accepting J outcome** (`cover_layers` on `SlotsAccJ`). -/
theorem cover_layersJ (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (n : ℕ) (D : ℕ → DefSched K L P) (cu : Cuts3 L) (rt : RootsO) (G : QB L → Dig) (out : JOut)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (Goal : Prop)
    (hacc : SlotsAccJ key domain P sA sH hdrLen G out bga rs acc)
    (hv : ∀ i, i < n → (∀ j, j < i → SchedGd (D j) cu rt bga rs) → SchedVan U P (D i) cu rt bga rs)
    (hgd : (∀ i, i < n → SchedGd (D i) cu rt bga rs) → Goal) (hng : ¬ Goal) :
    ∃ i, i < n ∧ DefWinJ U key domain P sA sH hdrLen (D i).ks (D i).Gd (D i).Φ cu rt G out := by
  rcases first_fail (fun i => SchedGd (D i) cu rt bga rs) n with hall | ⟨i, hi, hb, hn⟩
  · exact absurd (hgd hall) hng
  · refine ⟨i, hi, bga, rs, acc, hacc, ?_, hv i hi hb⟩
    by_contra hno
    apply hn
    intro k hk
    by_contra hgk
    exact hno ⟨k, hk, hgk⟩

variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf]

/-- **`hRel`'s event on J is covered by `n` layered define schedules on J's header** (`hcoverR_layers` on J), from
the per-outcome facts of W16R2's form on `AccTJ` and the frame decoder's guarantee. -/
theorem hcoverR_layersJ {SrcC FP : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP)
    (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (Pb : ZK60.Block.BlockPublic S) (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf)
    (B : ZK60.Layout.W16Pub S Pb Lay) (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf)
    (A : OC (QB L) Dig JOut) (n : ℕ) (DR : ℕ → DefSched K L J.P)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hv : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc → ∀ i, i < n →
      (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgd : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      (∀ i, i < n → SchedGd (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) :
    ∀ G, (∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)))
      → ∃ i, i < n ∧ DefWinJ U key domain J.P J.srcA J.srcH hdrLen (DR i).ks (DR i).Gd (DR i).Φ
        (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) G (A.run G) := by
  intro G hG
  obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hG
  have hT : AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc := ⟨hw, ho, hcl⟩
  exact cover_layersJ U key domain J.P J.srcA J.srcH hdrLen n DR _ _ G (A.run G) bga rs acc _
    (slotsAccJ_of_jAccW key domain J k hdrLen G (A.run G) bga rs acc hw (hdec G hw.1)) (hv G bga rs acc hT)
    (hgd G bga rs acc hT) hng

/-- **The helpers' event on J**: an accepting J outcome (`AccTJ`) whose helpers' start claims `HGd` fail. -/
def EvHlpOfJ {SrcC FP : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP)
    (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (A : OC (QB L) Dig JOut) (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc
    ∧ ¬ HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga

/-- **The helpers' event on J is covered by `n` layered define schedules on J's header** (`hcoverH_layers` on J). -/
theorem hcoverH_layersJ {SrcC FP : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP)
    (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (A : OC (QB L) Dig JOut) (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (n : ℕ)
    (DH : ℕ → DefSched K L J.P)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hv : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc → ∀ i, i < n →
      (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgd : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      (∀ i, i < n → SchedGd (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga) :
    ∀ G, EvHlpOfJ U key domain hs hL J k hdrLen F csX msX A HGd G → ∃ i, i < n ∧ DefWinJ U key domain J.P J.srcA
      J.srcH hdrLen (DH i).ks (DH i).Gd (DH i).Φ (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) G (A.run G) := by
  intro G hG
  obtain ⟨bga, rs, acc, hT, hng⟩ := hG
  exact cover_layersJ U key domain J.P J.srcA J.srcH hdrLen n DH _ _ G (A.run G) bga rs acc _
    (slotsAccJ_of_jAccW key domain J k hdrLen G (A.run G) bga rs acc hT.1 (hdec G hT.1.1)) (hv G bga rs acc hT)
    (hgd G bga rs acc hT) hng

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] in
/-- **`hLk`'s event on J splits into the helpers' event and a win against LogUp on J's header** (`hsplit_two` on J),
from the lookup-list bridge `hbr` and the helpers' LogUp relation `hhr`, both of W16R2's form on `AccTJ`. -/
theorem hsplit_twoJ {SrcC FP : Type} {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (U : K)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (Pb : ZK60.Block.BlockPublic S) (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf)
    (B : ZK60.Layout.W16Pub S Pb Lay) (fams : List (ℕ × ℕ))
    (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf)
    (A : OC (QB L) Dig JOut) (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hbr : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL A G).1) (bga.2.2.toK U)
          Hh) :
    ∀ G, (∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams)
      → EvHlpOfJ U key domain hs hL J k hdrLen F csX msX A HGd G
        ∨ LkWinJ U key domain J.P J.srcA J.srcH hdrLen Alk T mlk (cutsOf key domain hs hL A G).1 G (A.run G) := by
  intro G hG
  obtain ⟨bga, rs, acc, hw, ho, hcl, hnl⟩ := hG
  have hT : AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc := ⟨hw, ho, hcl⟩
  by_cases hh : HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga
  · exact Or.inr ⟨bga, rs, acc, slotsAccJ_of_jAccW key domain J k hdrLen G (A.run G) bga rs acc hw (hdec G hw.1),
      hbr G bga rs acc hT hnl, hhr G bga rs acc hT hh⟩
  · exact Or.inl ⟨bga, rs, acc, hT, hh⟩

end Cover

/-! ## `hRel` and `hLk` of `jblock_knowledge`, discharged -/

section Know

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]

omit [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **`jblock_knowledge`'s `hRel`, a theorem** (D63 lane J6): `hRel`'s event on J is at most `nR` define schedules'
per-position bound on J's header, given W16R2's per-outcome facts (`hvR`: each schedule vanishes at the drawn
challenges once the earlier ones' start claims hold; `hgdR`: all start claims give `W16Rels`) on `AccTJ`. -/
theorem jrel_bound [Fintype K] [DecidableEq K] {SrcC FP : Type} (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (J : JParams SrcC FP) (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hgeom : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (Pb : ZK60.Block.BlockPublic S) (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf)
    (B : ZK60.Layout.W16Pub S Pb Lay) (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (nR : ℕ) (DR : ℕ → DefSched K L J.P) (dd NDd : ℕ)
    (hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < J.P.geom.slots.length)
    (hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ dd)
    (hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h))
    (hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h)
    (hNDR : ∀ i, i < nR → defND J.P (DR i).ks (DR i).dg ≤ NDd)
    (hvR : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc → ∀ i, i < nR →
      (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdR : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) :
    prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)))
      ≤ (nR : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen J.P (hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (hdrLen + 6) + 1 + 1) Dig) :=
  rel_of_definesJ_pos U hU hK2 key domain hs hL hL64 hL81 J.P J.srcA J.srcH hdrLen hgeom hgt nR DR dd NDd hksR hdgR
    hdegR hΦR hNDR q A hA _
    (hcoverR_layersJ U key domain hs hL J k hdrLen F csX msX Pb Lay B xtE A nR DR hdec hvR hgdR)

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **`jblock_knowledge`'s `hLk`, a theorem** (D63 lane J6): `hLk`'s event on J is at most the helpers' `nH` define
schedules' bound plus LogUp's per-position bound on J's header, given W16R2's per-outcome facts on `AccTJ` (the
helpers' layers `hvH`, `hgdH`; the lookup-list bridge `hbr`; the helpers' LogUp relation `hhr`). -/
theorem jlk_bound [Fintype K] [DecidableEq K] {SrcC FP : Type} {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (J : JParams SrcC FP) (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hgeom : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (Pb : ZK60.Block.BlockPublic S) (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf)
    (B : ZK60.Layout.W16Pub S Pb Lay) (fams : List (ℕ × ℕ))
    (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (nH : ℕ) (DH : ℕ → DefSched K L J.P) (dd NDd : ℕ)
    (hksH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, j < J.P.geom.slots.length)
    (hdgH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, (DH i).dg j ≤ dd)
    (hdegH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, ∀ cu rt h, IndDegLE ((DH i).dg j) ((DH i).Φ cu rt j h))
    (hΦH : ∀ i, i < nH → ∀ cu rt j h, j ∈ (DH i).ks → (∀ x, (DH i).Φ cu rt j h x = 0) → (DH i).Gd cu rt j h)
    (hNDH : ∀ i, i < nH → defND J.P (DH i).ks (DH i).dg ≤ NDd)
    (hvH : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc → ∀ i, i < nH →
      (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdH : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (hbr : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL A G).1) (bga.2.2.toK U)
          Hh) :
    prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams)
      ≤ (nH : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + defLen J.P (hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (hdrLen + 6) + 1 + 1) Dig)
        + ((((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
            + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + (hdrLen + 16) + 1) Dig + collBound (q + (hdrLen + 16) + 1 + 1) Dig) :=
  lk_of_logupJ_pos U hU hK2 key domain hs hL hL64 hL81 J.P J.srcA J.srcH hdrLen Alk T mlk hN q A hA _
    (EvHlpOfJ U key domain hs hL J k hdrLen F csX msX A HGd) _
    (rel_of_definesJ_pos U hU hK2 key domain hs hL hL64 hL81 J.P J.srcA J.srcH hdrLen hgeom hgt nH DH dd NDd hksH
      hdgH hdegH hΦH hNDH q A hA _ (hcoverH_layersJ U key domain hs hL J k hdrLen F csX msX A HGd nH DH hdec hvH hgdH))
    (hsplit_twoJ U key domain hs hL J k hdrLen F csX msX Pb Lay B fams xtE A HGd Alk T mlk hdec hbr hhr)

/-- **One J block's knowledge statement with the slots', the relations' and the lookups' Fiat–Shamir terms proved**
(D63 lane J6, milestone 2): `jblock_knowledge` with `hRel` (`jrel_bound`) and `hLk` (`jlk_bound`) discharged on J's
header. Remaining hypotheses: the first rung (D89), the later rungs' Fiat–Shamir lift, `M`'s test, the IO terminals
(run level), the slot polynomials (`SlotEval`, `hpolyC`, `hdeg`), the frame decoder's guarantee `hdec`, and the
instance's per-outcome algebra of W16R2's form (`hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr`, read off the slot run). -/
theorem jblock_knowledge_rl [Fintype K] [DecidableEq K] {SrcC FP : Type} {ι π κ : Type} [Fintype ι] [Fintype π]
    [Fintype κ] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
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
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (W2Good : (QB L → Dig) → Prop) (εfirst εlater εM εend : ℝ≥0∞)
    (hFirst : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ W2Good G ∧ ¬ TowerTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εfirst)
    (hLater : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ W2Good G) ≤ εlater)
    (hM : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)) ≤ εM)
    (hEnd : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ IOTrue U (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εend)
    -- the relations: `nR` layered define schedules (W16R2's per-outcome algebra on J's slot run)
    (nR : ℕ) (DR : ℕ → DefSched K L J.P) (dd NDd : ℕ)
    (hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < J.P.geom.slots.length)
    (hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ dd)
    (hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h))
    (hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h)
    (hNDR : ∀ i, i < nR → defND J.P (DR i).ks (DR i).dg ≤ NDd)
    (hvR : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc → ∀ i, i < nR →
      (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdR : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)))
    -- the lookups: the helpers' `nH` layered define schedules, the bridge and LogUp
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (nH : ℕ) (DH : ℕ → DefSched K L J.P)
    (hksH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, j < J.P.geom.slots.length)
    (hdgH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, (DH i).dg j ≤ dd)
    (hdegH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, ∀ cu rt h, IndDegLE ((DH i).dg j) ((DH i).Φ cu rt j h))
    (hΦH : ∀ i, i < nH → ∀ cu rt j h, j ∈ (DH i).ks → (∀ x, (DH i).Φ cu rt j h x = 0) → (DH i).Gd cu rt j h)
    (hNDH : ∀ i, i < nH → defND J.P (DH i).ks (DH i).dg ≤ NDd)
    (hvH : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc → ∀ i, i < nH →
      (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdH : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (hbr : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL A G).1) (bga.2.2.toK U)
          Hh) :
    prH (fun G : QB L → Dig => JBlockAcc key domain J k hdrLen G (A.run G)
        ∧ ¬ ZK60.Block.BlockSat Pb
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X (Lay.dPos p))
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X2 (Lay.dPos p))
          (ZK60.Layout.toWit Lay (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))))
      ≤ εfirst + εlater + εM + εend
        + ((((q * dmax + blockND J.P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + blockLen J.P.draws J.P.geom.slots (hdrLen + 6) + 1) Dig
          + collBound (q + blockLen J.P.draws J.P.geom.slots (hdrLen + 6) + 1 + 1) Dig)
        + (nR : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + defLen J.P (hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (hdrLen + 6) + 1 + 1) Dig)
        + ((nH : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + defLen J.P (hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (hdrLen + 6) + 1 + 1) Dig)
          + ((((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
              + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
            / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + (hdrLen + 16) + 1) Dig + collBound (q + (hdrLen + 16) + 1 + 1) Dig)) := by
  have hg3 : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L :=
    fun j hj => ⟨(hgeom j hj).1, (hgeom j hj).2.2⟩
  exact jblock_knowledge U hU hK2 key domain hs hL hL64 hL81 J k hdrLen F csX msX hpolyC hEval hdeg dmax hdp hgeom hgt
    Pb Lay B fams hF hW h24 xtE q A hA hdec W2Good εfirst εlater εM εend _ _ hFirst hLater hM hEnd
    (jrel_bound U hU hK2 key domain hs hL hL64 hL81 J k hdrLen F csX msX hg3 hgt Pb Lay B xtE q A hA hdec nR DR dd NDd
      hksR hdgR hdegR hΦR hNDR hvR hgdR)
    (jlk_bound U hU hK2 key domain hs hL hL64 hL81 J k hdrLen F csX msX hg3 hgt Pb Lay B fams xtE q A hA hdec HGd nH DH
      dd NDd hksH hdgH hdegH hΦH hNDH hvH hgdH Alk T mlk hN hbr hhr)

end Know

end ZK60.J.Blk
