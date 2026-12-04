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

theorem jAllOps_eqR (P : BlockParams) (sA sH : SrcShape) (out : JOut) :
    jAllOps P sA sH out = allOpsR (jRootHdr sA sH) P (out.1.1, out.2) := rfl

/-- J's windows are W16R2's at a header six operations longer (`16 = 6 + 10`). -/
theorem defPosR_jRootHdr (sA sH : SrcShape) (P : BlockParams) (hdrLen k : ℕ) :
    defPosR (jRootHdr sA sH) P hdrLen k = defPos P (hdrLen + 6) k := by
  unfold defPosR defPos
  rw [show (jRootHdr sA sH).len = 16 from rfl]

theorem defLenR_jRootHdr (sA sH : SrcShape) (P : BlockParams) (hdrLen : ℕ) :
    defLenR (jRootHdr sA sH) P hdrLen = defLen P (hdrLen + 6) := by
  unfold defLenR defLen
  rw [show (jRootHdr sA sH).len = 16 from rfl]

/-- **Slot `k`'s draws on J's trace** (`def_windowR` at J's header): the window is `defPos P (hdrLen + 6) k`. -/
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
  rw [← defPosR_jRootHdr sA sH]
  exact def_windowR H (jRootHdr sA sH) P core hdr t0 k q hq hr

end Pos

/-! ## What `define` saw, read off J's header -/

section Hist

/-- **The reader of J's header of slot `k`'s draws**: the LogUp challenges (at J's positions) and the earlier slots'
draws (`Hist`). -/
def tHistDJ (P : BlockParams) (hdrLen k : ℕ) : TRd Hist :=
  TRd.bnd (tRootJ hdrLen) fun bga => TRd.bnd (tSlots P 0 k) fun vs => TRd.ret ⟨bga.1, bga.2.1, bga.2.2, vs.map (·.1)⟩

theorem tHistDJ_eqR (sA sH : SrcShape) (P : BlockParams) (hdrLen k : ℕ) :
    tHistDJ P hdrLen k = tHistDR (jRootHdr sA sH) P hdrLen k := rfl

/-- **On J's trace, the header reads as `define`'s history** (`tHistDR_trace` at J's header). -/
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
          (rs.take k), []) :=
  tHistDR_trace H (jRootHdr sA sH) P core hdr t0 k hk hr rs hrs hv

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

omit [Algebra GF K] in
theorem defSqJ_eqR (sA sH : SrcShape) (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) :
    defSqJ P hdrLen absOf Φ dg = defSqR (jRootHdr sA sH) P hdrLen absOf Φ dg := by
  funext k
  unfold defSqJ defSqR
  rw [defPosR_jRootHdr]
  rfl

variable [Fintype K] [DecidableEq K]

omit [Algebra GF K] in
theorem defSqJ_rbr (P : BlockParams) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) (k : ℕ)
    (hdeg : ∀ cu rt h, IndDegLE (dg k) (Φ cu rt k h)) : (defSqJ P hdrLen absOf Φ dg k).Rbr := by
  rw [defSqJ_eqR ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩]
  exact defSqR_rbr _ P hdrLen absOf Φ dg k hdeg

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

theorem defWinJ_eqR (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (ks : List ℕ) (Gd : Cuts3 L → RootsO → ℕ → Hist → Prop)
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (cu : Cuts3 L) (rt : RootsO) (G : QB L → Dig) (out : JOut) :
    DefWinJ U key domain P sA sH hdrLen ks Gd Φ cu rt G out
      = DefWinR (jRootHdr sA sH) U key domain P hdrLen ks Gd Φ cu rt G (out.1.1, out.2) := by
  unfold DefWinJ DefWinR
  simp only [slotsAccJ_eqR]

/-- **A win against the draws on J's header is the composed event** (`defWinR_event` at J's header). -/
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
  rw [defWinJ_eqR] at hw
  have h := defWinR_event (jRootHdr sA sH) U key domain hs hL hL81 P hdrLen ks hks Gd Φ dg hΦ hgeom hgt
    (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop)) G Lg (out.1.1, out.2) hw
  rw [defLenR_jRootHdr, ← defSqJ_eqR sA sH] at h
  exact h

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
  rw [defSqJ_eqR ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩]
  exact defSqR_stab (jRootHdr ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩) key domain hs hL P hdrLen ks Φ dg A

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
  have h := block_defines_fs_knowledge_posR (jRootHdr sA sH) U hU hK2 key domain hs hL hL64 hL81 P hdrLen ks hks Gd Φ
    dg dmax hdg hdeg hΦ hgeom hgt (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop))
    (jRootHdr_spaced sA sH) q A₀ hA₀
  rw [defLenR_jRootHdr] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [hcut G, hrun G]
  rw [defWinJ_eqR] at hG
  exact hG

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
  lkSqR_rbr (jRootHdr ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩) hdrLen absOf Alk T mlk hN

omit [Algebra GF K] in
theorem lkSqJ_eqR (sA sH : SrcShape) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K) :
    lkSqJ hdrLen absOf Alk T mlk = lkSqR (jRootHdr sA sH) hdrLen absOf Alk T mlk := rfl

/-- J's verifier operations up to the `H` source's absorbs: the header and J's sixteen root operations. -/
def lkOpsJ (sA sH : SrcShape) (out : JOut) : List Op := out.1.1 ++ jRootOps sA sH out.2

theorem lkOpsJ_eqR (sA sH : SrcShape) (out : JOut) : lkOpsJ sA sH out = lkOpsR (jRootHdr sA sH) (out.1.1, out.2) := rfl

/-- The `A` root is the absorb right after the header, on J's header too. -/
theorem absAt_jRootsA (H : HIn → Dig) (sA : SrcShape) (core : Core) (hdr : List Op) (t : Tr) :
    absAt (opTrace H t (hdr ++ jRootOpsA sA core)) hdr.length = some core.aRoot.toList :=
  absAt_rootsAR H (jRootHdr sA ⟨0, 0, 0, 0, 0⟩) core hdr t

/-- **The prover wins against LogUp on J's header** (`LkWin` on `SlotsAccJ`). -/
def LkWinJ (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (cuA : List (QB L × Dig)) (G : QB L → Dig) (out : JOut) : Prop :=
  ∃ bga rs acc, SlotsAccJ key domain P sA sH hdrLen G out bga rs acc
    ∧ (∃ l, ∀ j, T j ≠ Alk cuA l)
    ∧ ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk cuA l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk cuA) (bga.2.2.toK U) Hh

theorem lkWinJ_eqR (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ) (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (cuA : List (QB L × Dig)) (G : QB L → Dig) (out : JOut) :
    LkWinJ U key domain P sA sH hdrLen Alk T mlk cuA G out
      = LkWinR (jRootHdr sA sH) U key domain P hdrLen Alk T mlk cuA G (out.1.1, out.2) := by
  unfold LkWinJ LkWinR
  simp only [slotsAccJ_eqR]

omit [Algebra GF K] in
/-- LogUp's state is frozen once the header up to the `A` root is logged (`cutO_stable`). -/
theorem lkSqJ_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hdrLen : ℕ) (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K)
    (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K) {β : Type} (A : OC (QB L) Dig β) :
    ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + 1 → (∀ y ∈ qs, y ∈ P1.map Prod.fst) →
      P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sx ∈ [lkSqJ hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk], ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P1) (τ.map entB ++ ext) = sx.St (proverLog A P1') (τ.map entB ++ ext) :=
  lkSqR_stab (jRootHdr ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩) key domain hs hL hdrLen Alk T mlk A

/-- **A win against LogUp on J's header is the composed event** (`lkWinR_event` at J's header). -/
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
  let A₀ : OC (QB L) Dig (List Op × Core) := A.bind (fun out => .ret (out.1.1, out.2))
  have hrun : ∀ G, A₀.run G = ((A.run G).1.1, (A.run G).2) := fun G => by
    simp only [A₀, OC.run_bind]
    rfl
  have hlog : ∀ G, (A₀.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A₀]
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hcut : ∀ G, cutsOf key domain hs hL A₀ G = cutsOf key domain hs hL A G := fun G => by
    simp only [cutsOf, hlog G, hrun G]
  rw [lkWinJ_eqR, ← hcut G, ← hrun G] at hG
  have h := lkWinR_event (jRootHdr sA sH) U key domain hs hL hL81 P hdrLen Alk T mlk
    (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop)) A₀ G hG
  rw [hrun G, hlog G] at h
  exact h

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

/-! ## D102 step 5: the generic block verifier at both root headers, non-vacuity and a bound fixture -/

section NonVacuityR

/-- **The generic theorems' premises at both root headers, on an honest run** (D102 step 5.2–5.4): W16R2's and J's
root operations fit 81-byte hash inputs (`hRL` of `blockWinR_slotsWin`, `block_sumchecks_fs_knowledge_posR`,
`defWinR_event`, `lkWinR_event`); the generic slot loop `blockSlotsR` accepts the honest run of the core `core0` at
both headers; the roots read at the computed positions (`rootsAtR`) of the honest trace are the core's. -/
theorem blockVerifierR_nonVacuity (H : HIn → Dig) (P : BlockParams) (t : Tr) :
    (∀ c, ∀ op ∈ (ZK60.Lib.w16Hdr P).ops c, op.len ≤ 81)
      ∧ (∀ c, ∀ op ∈ (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩).ops c, op.len ≤ 81)
      ∧ (∃ r, blockSlotsR H (ZK60.Lib.w16Hdr P) P ZK60.Lib.core0 t = .ok r)
      ∧ (∃ r, blockSlotsR H (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) P ZK60.Lib.core0 t = .ok r)
      ∧ rootsAtR (ZK60.Lib.w16Hdr P) 0 (opTrace H t ((ZK60.Lib.w16Hdr P).ops ZK60.Lib.core0))
          = rootsOf ZK60.Lib.core0
      ∧ rootsAtR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) 0 (opTrace H t ((jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩).ops ZK60.Lib.core0)) = rootsOf ZK60.Lib.core0 := by
  refine ⟨fun c op hop => rootOps_len P c 81 le_rfl op (by rw [rootOps_eq]; exact hop),
    fun c op hop => jRootOps_len _ _ c 81 le_rfl op (by rw [jRootOps_eq]; exact hop), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · simpa using rootsAtR_trace H (ZK60.Lib.w16Hdr P) ZK60.Lib.core0 [] [] t
  · simpa using rootsAtR_trace H (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) ZK60.Lib.core0 [] [] t

/-- **The bound at J's header, evaluated** (the fixture for `block_sumchecks_fs_soundR` /
`block_sumchecks_fs_knowledgeR` at `jRootHdr`): with the rung's shape, round degree `≤ 5`, a header of at most
`2^19` operations and `q ≤ 2^64` queries, the bound at J's item count `blockLenR 16 … = h + 1050` is at most `2^-61`,
strictly below `1`. -/
theorem jHdr_rung_bound_lt_one (q h : ℕ) (hq : q ≤ 2 ^ 64) (hh : h ≤ 2 ^ 19) :
    (((q + blockLenR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩).len W16R2.rungDraws W16R2.rungSlots h + 1) * 5 : ℕ) : ℝ≥0∞)
        / ((gP ^ 2 : ℕ) : ℝ≥0∞) * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
      + collBound (q + blockLenR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩).len W16R2.rungDraws W16R2.rungSlots h + 1) Dig
      + collBound (q + blockLenR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩).len W16R2.rungDraws W16R2.rungSlots h + 1 + 1) Dig < 1 := by
  rw [blockLenR_jRootHdr, W16R2.rung_len]
  have hT : q + (h + 6 + 1044) + 1 ≤ 2 ^ 64 + 2 ^ 20 := by
    norm_num at hq hh ⊢
    omega
  refine lt_of_le_of_lt (block_bound_le gP _ 5 (by norm_num [gP]) (by norm_num [gP]) hT (by norm_num)) ?_
  exact pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num)) (by norm_num)

/-- **A one-slot block shape**: one slot of one round of individual degree `1` and one term, no draws; the rest
inert (`BlockHelperExportCheck.pChk`'s stand-ins). A NON-EMPTY slot list for the fixture below. -/
def oneSlotP : BlockParams where
  geom := ⟨[(1, 0, 1)], [1], 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
  logCols := 0
  endpointLogN := 0
  aRows := 0
  hRows := 0
  aPath := 0
  hPath := 0
  maskPath := 0
  preChecks := .ok ()
  kind _ := .priv
  name _ := ""
  draws _ := 0
  define _ _ _ := .error "stand-in"
  nFunctionals := 0
  logupSumClaim := ⟨[], Fp2.zero⟩
  maskVerify _ _ _ _ t := .ok t
  checkOpening _ _ _ _ := .ok ()
  pcsVerify _ _ _ _ _ t := .ok t

/-- **The generic slot theorem applied at J's header to a non-empty slot list, bound evaluated below `1`** (D102
step 5.2 failure fixture, part 1): `block_sumchecks_fs_knowledge_posR` at `jRootHdr` and `oneSlotP` (one slot), for
ANY prover of at most `q ≤ 2^64` queries and ANY slot polynomials over the extracted tables: the probability of the
generic bad event `BlockWinR` (the slots accept, every terminal check holds, the slot's claimed sum is false) is at
most `(q + 1)/p²·(1 + p/2^128)² + collBound (q + 22) + collBound (q + 23) ≤ 2^-61 < 1`. -/
theorem jHdr_oneSlot_fs_lt_one {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) {L : ℕ} (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64)
    (hL20 : 2 ^ 20 ≤ L)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape oneSlotP k).1 + (slotShape oneSlotP k).2.1) → K) → K)
    (q : ℕ) (hq : q ≤ 2 ^ 64) (A : OC (QB L) Dig (List Op × Core)) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) U key domain L oneSlotP 0
        (fun k sn => F (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
          (rootsOf (A.run G).2) k sn) G (A.run G)) < 1 := by
  have h81 : 81 ≤ L := le_trans (by norm_num) hL20
  have h := block_sumchecks_fs_knowledge_posR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) U hU hK2 key domain hs hL hL64 h81 oneSlotP 0 F 1
    (by norm_num [gP])
    (fun k hk => by
      have hk0 : k = 0 := by simpa [oneSlotP] using hk
      subst hk0
      show 1 ≤ 1 ∧ 1 ≤ 1 ∧ 56 + 16 * (1 + 1) ≤ L ∧ 55 + 16 * 1 ≤ L
      exact ⟨le_rfl, le_rfl, le_trans (by norm_num) hL20, le_trans (by norm_num) hL20⟩)
    rfl (fun c op hop => jRootOps_len _ _ c L h81 op (by rw [jRootOps_eq]; exact hop)) q A hA
  have hF : Fintype.card K = gP ^ 2 :=
    card_of_pairs gP (Equiv.ofBijective _ (ZK60.Hiding.fp2_bijective hK2 hU seven_not_square))
  have hnd : blockND oneSlotP.geom.slots = 1 := rfl
  have hlen : blockLen oneSlotP.draws oneSlotP.geom.slots (0 + 6) = 21 := rfl
  rw [blockLenR_jRootHdr, hF, hnd, hlen] at h
  have hT : q + 21 + 1 ≤ 2 ^ 64 + 2 ^ 20 := by
    norm_num at hq ⊢
    omega
  refine lt_of_le_of_lt h (lt_of_le_of_lt (le_trans ?_ (block_bound_le gP (q + 21 + 1) 1 (by norm_num [gP])
    (by norm_num [gP]) hT (by norm_num))) (pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num))
    (by norm_num)))
  refine add_le_add (add_le_add (mul_le_mul' (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _) le_rfl)
    le_rfl) le_rfl

/-- The one-slot, one-round model's round polynomial `g X = X` (D102 step 5.2 failure fixture, part 2). -/
def slotModelG (x : ZMod 5) : ZMod 5 := x

/-- The model's slot polynomial `f ≡ 0`: its true sum over `{0, 1}` is `0`. -/
def slotModelF (_ : ZMod 5) : ZMod 5 := 0

/-- **The model's bad event at the challenge `ρ`** (the event `BlockWinR` charges per round: `blockND`'s `n·d/|K|`):
the claimed sum `g 0 + g 1 = 1` is false for `f`, the round check holds by construction, and the terminal check
`g ρ = f ρ` holds. -/
def slotModelWin (ρ : ZMod 5) : Prop :=
  slotModelG 0 + slotModelG 1 ≠ slotModelF 0 + slotModelF 1 ∧ slotModelG ρ = slotModelF ρ

/-- **The event has a member**: the challenge `0`. -/
theorem slotModel_event : slotModelWin 0 := by
  unfold slotModelWin slotModelG slotModelF
  decide

/-- **Its exact probability** over a uniform challenge: `1/5 = d/|K|`, the per-round Schwartz–Zippel charge attained. -/
theorem slotModel_probability :
    (PMF.uniformOfFintype (ZMod 5)).toOuterMeasure {ρ | slotModelWin ρ} = (5 : ℝ≥0∞)⁻¹ := by
  have hset : {ρ | slotModelWin ρ} = {(0 : ZMod 5)} := by
    ext ρ
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    revert ρ
    unfold slotModelWin slotModelG slotModelF
    decide
  rw [hset, PMF.toOuterMeasure_apply_singleton]
  norm_num [PMF.uniformOfFintype_apply, ZMod.card]

/-- **The model's fixture**: a member, strictly positive probability, at most the charge `1/5`, which is below `1`. -/
theorem slotModel_nontrivial :
    slotModelWin 0 ∧ 0 < (PMF.uniformOfFintype (ZMod 5)).toOuterMeasure {ρ | slotModelWin ρ}
      ∧ (PMF.uniformOfFintype (ZMod 5)).toOuterMeasure {ρ | slotModelWin ρ} ≤ (5 : ℝ≥0∞)⁻¹
      ∧ (5 : ℝ≥0∞)⁻¹ < 1 := by
  refine ⟨slotModel_event, ?_, slotModel_probability.le, ENNReal.inv_lt_one.mpr (by norm_num)⟩
  rw [slotModel_probability]
  exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top

end NonVacuityR

end ZK60.J.Blk
