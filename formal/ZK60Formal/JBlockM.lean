/-
D63 for profile J (`w16b6j-dev-v1`), lane J6, MILESTONE 3, part 1: **`M` on J's transcript**, so that the `hM` term of
`jblock_knowledge` / `jblock_knowledge_rl` is a THEOREM (`M`'s Fiat–Shamir chain bound plus the extraction failure at
`M`'s columns), not a hypothesis.

Read 2026-12-02 at head 67db4a6e8 (paths relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`;
nothing there is changed):
* `pb/protocol.rs:4493-4552` (`verify_core_inner`, the body `verify_core_joint` calls at `:4476`): the mask paths' depth
  check (`:4528`), `absorb_source(A)`, `M`, `β`, `γ`, `α`, `absorb_source(H)`, the slot loop (`argument_with_joint`,
  `:4541`), then **`zk::mask_verify_tagged(&v.mask_root, &lay.mask_specs(), &acc.fs, v.mask_open, ntt, tr, &tag)`**
  (`:4552`), the SAME call W16R2's path makes (one function body serves both paths); then `finish_claims` and the
  compact tower (`:4560-4564`), which run AFTER `M`.

So `M` on J is W16R2's `M` test (`maskField tag S`, `ExecOpeningBlock.lean`; J1's record: `M`'s 50 rows are W16R2's),
reached on a different transcript: J's header has SIXTEEN root operations (`JBlockFS.lean`), so `M`'s root sits at
`hdrLen + 6` (W16R2 `+ 3`) and `M`'s window at `hdrLen + 16 + |slots|` (W16R2 `+ 10`); and `M` is followed by the
tower, not by W16R2's two regular openings.

**The step parse.** L20's chain theorem (`mask_knowledge_chain_pos`) reads ANY chain of heads that parses, fits and has
at most `2^20` items. J's chain here is the verifier's operations up to `M`'s end (`vSJ`: the header, J's root
operations, the slots, `M`'s steps), with the step rule `W` of `M`'s three runs (`θ`, the `2S + 2` row coefficients,
the `64` indices) fixed by the counter at `M`'s window, `hdrSq + 3 + |slot squeezes|` (J's root operations squeeze
three times, as W16R2's). The tower's operations come after `M`'s window and are not read by `M`'s event.

**The objects.**
* `JMProf`, `JMProf.W`, `W_r0` .. `W_r2`, `JMProf.aM`: J's `M` profile and its step rule;
* `vSJ`, `GoodOJ`, `headsJ`, `headsJ_len`, `headsJ_hd`, `stpOK_vSJ`, `vSJ_trace`: the parse of J's run up to `M`'s end;
* `tAccRdJ`, `tAccRdJ_trace`, `tAccRdJ_slotTrace`: the accumulator's reader on J's trace (`BlockInstRead.lean`'s
  `tAccRd` with `tRootJ`);
* `blockVJ`, `rootsVJ`, `EvXJ`, **`extract_fail_jm`**: the extraction failure at `M`'s columns (one root);
* `chJ`, `DmJ`, `GMJ`, `EvMJ`, **`evMJ_bound`**: `M`'s chain event and its bound `q·maskEps + 3·maskEps + coll`;
* `RunAccJ`, **`run_accJ`**: what J's acceptance gives (the chain IS J's trace up to `M`'s end, `M`'s accepted check,
  the counter, the parse at `M`'s window, the reader);
* **`jm_alt`** (`hexec` for `M`), **`jm_sem`** (`hsem` for `M`), **`jm_cover`**: on J's acceptance, if `M`'s
  functionals are false of the extracted table, then `EvMJ` or `EvXJ`;
* **`jM_bound`**: `hM` of `jblock_knowledge`, with `εM = jMEps q`;
* **`jblock_knowledge_m`**: `jblock_knowledge_rl` with `hM` discharged.

**Hypotheses `M` needs beyond `jblock_knowledge_rl`'s.** `hPm` (J's `maskVerify` is `maskField tag S`, the call above),
`hsq` (the header has `hdrSq` squeezes: the run's, as W16R2's event restricts it), `hms` (`msX` reads the table
extracted at `M`'s root, as W16R2's), `L ≥ 2^20`, `8·(2S + 4) ≤ L`, at least one functional.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JBlockRel
import ZK60Formal.BlockInstRead

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## J's `M` profile and its step rule -/

/-- **J's `M` profile**: the tag, `M`'s spec count `S`, the header's length and squeeze count (the run's), and the
bounds the step parse needs. -/
structure JMProf {SrcC FP : Type} (J : JParams SrcC FP) where
  tag : MTag
  S : ℕ
  hdrLen : ℕ
  hdrSq : ℕ
  hS : 2 * S + 2 ≤ 2 ^ 20
  hlen : hdrLen + 16 + Link.shapeLen J.P 0 J.P.geom.slots + (2 * S + 69) ≤ 2 ^ 20
  hsq : hdrSq + 3 + Link.shapeSq J.P 0 J.P.geom.slots + (2 * S + 67) < 2 ^ 64

namespace JMProf

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- The counter at `M`'s window. -/
def cM : ℕ := pr.hdrSq + 3 + Link.shapeSq J.P 0 J.P.geom.slots

/-- `M`'s three runs. -/
def ns : List ℕ := [1, 2 * pr.S + 2, 64]

/-- **The step rule**: `wRuns` of `M`'s runs from `M`'s window counter. -/
def W : UInt64 → ℕ := fun k => Link.wRuns pr.cM pr.ns k.toNat

/-- `M`'s window: after the header, J's sixteen root operations and the slots. -/
def aM : ℕ := pr.hdrLen + 16 + Link.shapeLen J.P 0 J.P.geom.slots

theorem ns_pos : ∀ n ∈ pr.ns, 0 < n := by
  intro n hn
  simp only [ns, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> omega

theorem W_pos : ∀ k, 0 < pr.W k := fun _ => Link.wRuns_pos _ _ pr.ns_pos _

theorem W_le : ∀ k, pr.W k ≤ 2 ^ 64 := by
  have h4 := pr.hS
  refine fun k => Link.wRuns_le _ _ _ (by norm_num) (fun n hn => ?_) _
  simp only [ns, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> omega

theorem W_at (i : ℕ) (hi : i < 3) (k : ℕ) (hk : k = pr.cM + (pr.ns.take i).sum) (hk64 : k < 2 ^ 64) :
    pr.W (UInt64.ofNat k) = pr.ns.getD i 1 := by
  unfold W
  rw [Link.u64_ofNat_toNat hk64, hk]
  exact Link.wRuns_at _ _ pr.ns_pos i (by simp [ns]; omega)

/-- Before `M`'s window every width is `1`. -/
theorem W_lt (k : ℕ) (hk : k < pr.cM) : pr.W (UInt64.ofNat k) = 1 := by
  have h := pr.hsq
  unfold W
  rw [Link.u64_ofNat_toNat (by unfold cM at hk; omega)]
  exact Link.wRuns_lt _ _ pr.ns_pos k hk

/-- The width at `M`'s `θ` squeeze. -/
theorem W_r0 (k : ℕ) (hk : k = pr.cM) : pr.W (UInt64.ofNat k) = 1 := by
  have h := pr.hsq
  have e : (pr.ns.take 0).sum = 0 := rfl
  exact pr.W_at 0 (by norm_num) k (by omega) (by unfold cM at hk; omega)

/-- The width at `M`'s row coefficients. -/
theorem W_r1 (k : ℕ) (hk : k = pr.cM + 1) : pr.W (UInt64.ofNat k) = 2 * pr.S + 2 := by
  have h := pr.hsq
  have e : (pr.ns.take 1).sum = 1 + 0 := rfl
  exact pr.W_at 1 (by norm_num) k (by omega) (by unfold cM at hk; omega)

/-- The width at `M`'s indices. -/
theorem W_r2 (k : ℕ) (hk : k = pr.cM + (2 * pr.S + 3)) : pr.W (UInt64.ofNat k) = 64 := by
  have h := pr.hsq
  have e : (pr.ns.take 2).sum = 1 + (2 * pr.S + 2 + 0) := rfl
  exact pr.W_at 2 (by norm_num) k (by omega) (by unfold cM at hk; omega)

end JMProf

/-! ## J's run up to `M`'s end, as steps -/

theorem jRootOps_sq (sA sH : SrcShape) (core : Core) : Link.sqN (jRootOps sA sH core) = 3 := by
  simp [jRootOps, jRootOpsA, jRootOpsH, srcOps, Link.sqN]

section Parse

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ)

/-- **J's verifier's steps up to `M`'s end**: the header, J's root operations, the slots (single steps), `M`'s steps. -/
def vSJ (o : JOut) : List Link.Stp := Link.opsStps (jAllOps J.P J.srcA J.srcH o) ++ Link.mStps pr.S o.2.maskOpen

/-- **An output of the profile's shape**: the header's length and squeeze count, the parse, every operation fits `L`,
at most `2^20` operations. -/
def GoodOJ (o : JOut) : Prop :=
  o.1.1.length = pr.hdrLen ∧ Link.sqN o.1.1 = pr.hdrSq ∧ Link.StpOK pr.W 0 (vSJ pr o)
    ∧ (∀ op ∈ Link.stpsOps (vSJ pr o), op.len ≤ L) ∧ (Link.stpsOps (vSJ pr o)).length ≤ 2 ^ 20

/-- **The chain's heads**: J's step heads on an output of the shape, else none. -/
noncomputable def headsJ (o : JOut) : List (ItB L) :=
  haveI := Classical.propDecidable (GoodOJ pr L o)
  if GoodOJ pr L o then liftItems L (Link.stpHeads 0 (vSJ pr o)) else []

/-- The chain's steps. -/
noncomputable def stBJ : Steps (ItB L) := stepsB L pr.W pr.W_pos pr.W_le

theorem headsJ_good (o : JOut) (h : GoodOJ pr L o) : headsJ pr L o = liftItems L (Link.stpHeads 0 (vSJ pr o)) := by
  unfold headsJ
  exact ite_eq_left h

theorem headsJ_fit (hL64 : L < 2 ^ 64) (o : JOut) (h : GoodOJ pr L o) :
    ∀ it ∈ Link.stpHeads 0 (vSJ pr o), it.Ok ∧ it.len ≤ L :=
  fun it hit => opItems_fit L hL64 0 _ h.2.2.2.1 it (Link.stpHeads_mem pr.W 0 _ h.2.2.1 it hit)

/-- **At most `2^20` chain items** on every output. -/
theorem headsJ_len (hL64 : L < 2 ^ 64) (o : JOut) : ((headsJ pr L o).flatMap (stBJ pr L).items).length ≤ 2 ^ 20 := by
  by_cases h : GoodOJ pr L o
  · rw [headsJ_good pr L o h]
    have e := Link.flatMap_stpHeads L pr.W pr.W_pos pr.W_le 0 _ h.2.2.1 (headsJ_fit pr L hL64 o h)
    have hl := congrArg List.length e
    rw [List.length_map, opItems_length] at hl
    unfold stBJ
    rw [hl]
    exact h.2.2.2.2
  · unfold headsJ
    rw [ite_eq_right h]
    simp

/-- **The first `hdrLen + 8` heads are single items** on every output. -/
theorem headsJ_hd (hL64 : L < 2 ^ 64) (o : JOut) :
    (((headsJ pr L o).take (pr.hdrLen + 8)).flatMap (stBJ pr L).items).length ≤ pr.hdrLen + 8 := by
  by_cases h : GoodOJ pr L o
  · rw [headsJ_good pr L o h]
    unfold stBJ
    exact (Link.heads_single L pr.W pr.W_pos pr.W_le _ _ 0 (pr.hdrLen + 8) (by
      simp only [jAllOps, List.length_append, h.1, jRootOps_length]; omega) h.2.2.1 (headsJ_fit pr L hL64 o h)).le
  · unfold headsJ
    rw [ite_eq_right h]
    simp

/-- **J's run parses** under the profile's step rule, on an output whose header has the profile's squeeze count and
whose slots have the shape's. -/
theorem stpOK_vSJ (o : JOut) (hsq : Link.sqN o.1.1 = pr.hdrSq)
    (hsh : Link.fullSq J.P 0 o.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) : Link.StpOK pr.W 0 (vSJ pr o) := by
  have h64 := pr.hsq
  have hX : Link.sqN (jAllOps J.P J.srcA J.srcH o) = pr.cM := by
    rw [jAllOps, Link.sqN_append, Link.sqN_append, jRootOps_sq, Link.fullOps_sq, hsq, hsh]
    rfl
  have hc0 : Link.StpOK pr.W (UInt64.ofNat 0) (Link.opsStps (jAllOps J.P J.srcA J.srcH o)) :=
    Link.stpOK_opsStps pr.W 0 _ (fun j hj => by rw [Nat.zero_add]; exact pr.W_lt j (by omega))
  refine Link.StpOK.append pr.W 0 _ _ hc0 ?_
  rw [Link.stpsSq_opsStps, hX, Link.u64_zero_add]
  exact Link.stpOK_mStps pr.W pr.S pr.cM _ (pr.W_r0 _ rfl) (pr.W_r1 _ rfl) (pr.W_r2 _ (by omega))

/-- **J's run's trace up to `M`'s end**: the slot phase, then `M` on the transcript after it. -/
theorem vSJ_trace (H : HIn → Dig) (t0 : Tr) (o : JOut) :
    opTrace H t0 (Link.stpsOps (vSJ pr o))
      = opTrace H t0 (jAllOps J.P J.srcA J.srcH o)
        ++ opTrace H (runOps H t0 (jAllOps J.P J.srcA J.srcH o)) (Link.stpsOps (Link.mStps pr.S o.2.maskOpen)) := by
  rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps, opTrace_append]

theorem mem_vSJ_ops (o : JOut) (op : Op) (h : op ∈ Link.stpsOps (vSJ pr o)) :
    op ∈ jAllOps J.P J.srcA J.srcH o ∨ op ∈ Link.stpsOps (Link.mStps pr.S o.2.maskOpen) := by
  rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps] at h
  exact List.mem_append.mp h

theorem vSJ_ops_length (o : JOut) :
    (Link.stpsOps (vSJ pr o)).length = (jAllOps J.P J.srcA J.srcH o).length + (2 * pr.S + 69) := by
  rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps, List.length_append, Link.stpsOps_mStps_length]

end Parse

/-! ## The accumulator's reader on J's trace -/

/-- **J's accumulator reader**: J's header and roots (`tRootJ`: `β`, `γ`, `α`), then every slot of the shape
(`BlockInstRead.lean`'s `tAccLoop`, unchanged). -/
def tAccRdJ (P : BlockParams) (hdrLen : ℕ) (τ : List (TItem × Dig)) : Acc :=
  accOfRd (TRd.bnd (tRootJ hdrLen) (fun bga => tAccLoop P bga.1 bga.2.1 bga.2.2 [] 0 P.geom.slots.length {}) τ)

/-- **On J's own accepting trace the reader returns the verifier's accumulator** (`tAccRd_trace` on J's header). -/
theorem tAccRdJ_trace (H : HIn → Dig) (P : BlockParams) (sA sH : SrcShape) (core : Core) (hdr : List Op) (t0 : Tr)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (t' : Tr) (hcan : CoreCanon core)
    (hsh : core.slots.length = P.geom.slots.length)
    (hd : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2)
    (h : blockSlotsJ H P sA sH core (runOps H t0 hdr) = .ok (bga, rs, acc, t')) :
    tAccRdJ P hdr.length (opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)) = acc := by
  rw [blockSlotsJ_eq] at h
  simp only [← runOps_append] at h
  split at h
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hres⟩ := h
    subst hres
    have hrd := slotsLoop_read H P _ _ _ core.slots [] 0 {} _ rs acc t' [] (fun sp hsp => hcan.1 sp hsp)
      (fun i hi => by
        rw [Nat.zero_add]
        exact hd i (by rw [← hsh]; exact hi)) hloop
    rw [List.append_nil, hsh] at hrd
    have hfinal : TRd.bnd (tRootJ hdr.length)
        (fun bga => tAccLoop P bga.1 bga.2.1 bga.2.2 [] 0 P.geom.slots.length {})
        (opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)) = some (acc, []) := by
      have hs : opTrace H t0 (hdr ++ jRootOps sA sH core ++ fullOps P 0 core.slots)
          = opTrace H t0 (hdr ++ jRootOps sA sH core)
            ++ opTrace H (runOps H t0 (hdr ++ jRootOps sA sH core)) (fullOps P 0 core.slots) :=
        opTrace_append H t0 (hdr ++ jRootOps sA sH core) (fullOps P 0 core.slots)
      rw [hs, TRd.bnd_def, tRootJ_trace H sA sH core hdr t0 _]
      exact hrd
    unfold tAccRdJ
    rw [hfinal]
    rfl
  · cases h

/-- J's own trace up to the end of its slot loop. -/
noncomputable def jSlotTrace {L : ℕ} {SrcC FP : Type} (J : JParams SrcC FP) (key : Option Dig) (domain : List UInt8)
    (G : QB L → Dig) (o : JOut) : List (TItem × Dig) :=
  opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH o)

/-- **The reader on J's accepting slot phase** (`hRd` on J). -/
theorem tAccRdJ_slotTrace {L : ℕ} {SrcC FP : Type} (J : JParams SrcC FP) (hdrLen : ℕ) (key : Option Dig)
    (domain : List UInt8) (hd : ∀ k, k < J.P.geom.slots.length → 1 ≤ (slotShape J.P k).2.2) (G : QB L → Dig)
    (o : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (h : SlotsAccJ key domain J.P J.srcA J.srcH hdrLen G o bga rs acc) :
    tAccRdJ J.P hdrLen (jSlotTrace J key domain G o) = acc := by
  obtain ⟨hlen, -, hcan, hsh, t', hbs⟩ := h
  rw [← hlen]
  exact tAccRdJ_trace (liftH G) J.P J.srcA J.srcH o.2 o.1.1 (Tr.newKeyed (liftH G) domain key) bga rs acc t' hcan
    hsh.1 hd hbs

/-! ## The extraction failure at `M`'s columns -/

section Extract

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **J's verifier's Merkle work on `M`**: `checkAll` of the first `nM` opened columns of `M` at depth `dM`. -/
noncomputable def blockVJ (nM dM : ℕ) (out : JOut) : OC (QB L) Dig Unit :=
  (Link.merkleEncV tag L h64).checkAll dM (Link.colsV L nM out.2.maskOpen.columns)

theorem blockVJ_bounded (nM dM : ℕ) (out : JOut) : (blockVJ tag L h64 nM dM out).Bounded (nM * (dM + 2)) :=
  ((Link.merkleEncV tag L h64).checkAll_bounded dM _).mono (Nat.mul_le_mul_right _ (Link.colsV_length L nM _))

/-- `M`'s root, as the prover output it. -/
def rootsVJ (out : JOut) : List Dig := [out.2.maskRoot]

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **The extraction failure at `M`'s columns**: an opened column verifies against `M`'s root, all its queries were
asked by the prover or by the verifier's Merkle work on `M`, and it is not the column extracted from the prover's log
cut at that root's first absorption. -/
def EvXJ (nM dM : ℕ) (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  ∃ r ∈ rootsVJ (A.run G), ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (Link.ColV L)), (Link.merkleEncV tag L h64).Opens G h r j o
    ∧ (∀ v ∈ (Link.merkleEncV tag L h64).openQs G j o, v ∈ OC.queries G (A.bind (blockVJ tag L h64 nM dM)))
    ∧ (Link.merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) r (A.runLog G).2) h j r
      ≠ some o.col

/-- **The extraction failure at `M`'s columns is rare** (`extract_fail_run` at `V = blockVJ`, one root). -/
theorem extract_fail_jm (nM dM q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (EvXJ tag L h64 key domain hs hL nM dM A)
      ≤ collBound (q + nM * (dM + 2)) Dig
        + ((2 * (q + nM * (dM + 2)) * (q + nM * (dM + 2)) + (1 + 1) * (q + nM * (dM + 2)) : ℕ) : ℝ≥0∞)
          / Fintype.card Dig := by
  classical
  exact extract_fail_run (Link.merkleEncV tag L h64) (absD (chainEncB key domain hs L hL)) A rootsVJ 1
    (fun _ => le_rfl) (blockVJ tag L h64 nM dM) _ (OC.Bounded.bind hA (blockVJ_bounded tag L h64 nM dM))

/-- The verifier's Merkle work on `M` asks every checked column's queries. -/
theorem blockVJ_queries (nM dM : ℕ) (A : OC (QB L) Dig JOut) (G : QB L → Dig)
    (jo : ℕ × MerkleOpening Dig Dig (Link.ColV L)) (hjo : jo ∈ Link.colsV L nM (A.run G).2.maskOpen.columns)
    (hl : jo.2.path.length = dM) :
    ∀ v ∈ (Link.merkleEncV tag L h64).openQs G jo.1 jo.2, v ∈ OC.queries G (A.bind (blockVJ tag L h64 nM dM)) := by
  intro v hv
  have h1 := (Link.merkleEncV tag L h64).checkAll_queries G dM _ jo hjo hl v hv
  rw [OC.queries_bind]
  exact List.mem_append_right _ h1

/-- **An accepted `M` column, outside the extraction failure, is the extracted one** (read through `colX` at the
position where the header absorbs `M`'s root). -/
theorem colXJ_of_col (nM dM : ℕ) (A : OC (QB L) Dig JOut) (G : QB L → Dig)
    (hX : ¬ EvXJ tag L h64 key domain hs hL nM dM A G) (d ipos : ℕ) (hdr : List (TItem × Dig))
    (habs : absAt hdr ipos = some (A.run G).2.maskRoot.toList) (c : Column) (hfit : 8 * c.col.length ≤ L)
    (hpath : c.path.length = d)
    (hv : verifyPath (liftH G) tag (A.run G).2.maskRoot c.j
      (saltLeaf (liftH G) tag (colDigest (liftH G) tag c.col) c.salt) c.path = true)
    (hq : ∀ v ∈ (Link.merkleEncV tag L h64).openQs G c.j ⟨⟨c.col, hfit⟩, c.salt, c.path⟩,
      v ∈ OC.queries G (A.bind (blockVJ tag L h64 nM dM))) :
    (Link.colX tag L h64 key domain hs hL d ipos (A.runLog G).2 hdr c.j).map Subtype.val = some c.col := by
  rw [Link.colX_root tag L h64 key domain hs hL d ipos _ hdr _ habs]
  have hop := Link.opensV_of_exec tag L h64 G d (A.run G).2.maskRoot c.j c.col hfit c.salt c.path hpath hv
  by_cases he : (Link.merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) (A.run G).2.maskRoot
      (A.runLog G).2) d c.j (A.run G).2.maskRoot = some ⟨c.col, hfit⟩
  · rw [he]
    rfl
  · exact absurd ⟨_, List.mem_singleton_self _, d, c.j, ⟨⟨c.col, hfit⟩, c.salt, c.path⟩, hop, hq, he⟩ hX

end Extract

/-! ## `M`'s chain event on J's chain, and its bound -/

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **J's chain the FS theorems read**, on an oracle and an output. -/
noncomputable def chJ (G : QB L → Dig) (o : JOut) : List (TItem × Dig) :=
  cChain (chainEncB key domain hs L hL) (fun it : ItB L => it.1) (stBJ pr L) G (headsJ pr L o)

/-- **`M`'s data at its window on J's chain**: the functionals J's reader reads, the table extracted at `M`'s root
(absorbed at `hdrLen + 6`, so `colsM` at `hdrLen + 3`). -/
noncomputable def DmJ (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    MData K (Fin (2 ^ 12)) (Fin pr.S) (Fin (2 * pr.S + 2)) J.P.nFunctionals 512 :=
  Link.mDataOf U pr.S J.P.nFunctionals ((tAccRdJ J.P pr.hdrLen hdr).fs ++ (tAccRdJ J.P pr.hdrLen hdr).hostFs)
    (Link.colsM pr.tag L h64 key domain hs hL (pr.hdrLen + 3) log hdr)

/-- **`M`'s good predicate** on the extracted data, on J's chain. -/
def GMJ (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  MGood (Link.mEtaE (K := K)) (Link.mOmega (K := K)) 1 1024 1023
    (DmJ U pr L h64 key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).wt
    (DmJ U pr L h64 key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).val
    (DmJ U pr L h64 key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).Ub
    (DmJ U pr L h64 key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).u
    (DmJ U pr L h64 key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).La
    (DmJ U pr L h64 key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).Lb

/-- **`M`'s chain event on J's chain**: its window at a step's end with a claim false of the extracted data, `M`
alive at the end of the chain. -/
def EvMJ (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  (pr.aM ≤ (chJ pr L key domain hs hL G (A.run G)).length
      ∧ tRem pr.W ((chJ pr L key domain hs hL G (A.run G)).take pr.aM) = some 0
      ∧ ¬ GMJ U pr L h64 key domain hs hL A G)
    ∧ subSt pr.W (maskCSubX U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM
        (DmJ U pr L h64 key domain hs hL (A.runLog G).2) (Equiv.refl _) (fun _ => False))
      (chJ pr L key domain hs hL G (A.run G))

/-- The extracted `M` table is frozen once the chain's first `hdrLen + 8` entries are logged. -/
theorem colsMJ_stable (G : QB L → Dig) (τ : List (ItB L × Dig)) (qs : List (QB L))
    (hc : (chainEncB key domain hs L hL).Chain G τ qs) (hτ : τ.length = pr.hdrLen + 8) (Pl Pl' : List (QB L × Dig))
    (hq : ∀ y ∈ qs, y ∈ Pl.map Prod.fst) (hpre : Pl <+: Pl') {γ : Type} (A : OC (QB L) Dig γ)
    (ext : List (TItem × Dig)) (a : ℕ) (ha : pr.hdrLen + 8 ≤ a) :
    Link.colsM pr.tag L h64 key domain hs hL (pr.hdrLen + 3) (proverLog A Pl)
        ((τ.map (toTE (fun it : ItB L => it.1)) ++ ext).take a)
      = Link.colsM pr.tag L h64 key domain hs hL (pr.hdrLen + 3) (proverLog A Pl')
          ((τ.map (toTE (fun it : ItB L => it.1)) ++ ext).take a) := by
  funext j
  unfold Link.colsM
  rw [Link.colX_stable pr.tag L h64 key domain hs hL 12 (pr.hdrLen + 3 + 3) (pr.hdrLen + 8) (by omega) G τ qs hc hτ Pl
    Pl' hq hpre A ext a ha j]

/-- **`M`'s chain bound on J's chain** (L20's `mask_knowledge_chain_pos` at J's heads, step rule and extraction):
`q·maskEps + 3·maskEps + coll`, `maskEps ≤ 2^-106`. -/
theorem evMJ_bound (hL64 : L < 2 ^ 64) (hk : 0 < J.P.nFunctionals) (q : ℕ) (A : OC (QB L) Dig JOut)
    (hA : A.Bounded q) :
    prH (EvMJ U hbij pr L h64 key domain hs hL A)
      ≤ (q : ℝ≥0∞) * maskEps (K := K) J.P.nFunctionals pr.S + 3 * maskEps (K := K) J.P.nFunctionals pr.S
        + collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig :=
  mask_knowledge_chain_pos U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega_prim hk pr.S pr.aM
    (DmJ U pr L h64 key domain hs hL) (Equiv.refl _) pr.W pr.W_pos (chainEncB key domain hs L hL)
    (fun it : ItB L => it.1) (stBJ pr L) (stepsB_ok L pr.W pr.W_pos pr.W_le) (headsJ pr L) (2 ^ 20)
    (headsJ_len pr L hL64) (pr.hdrLen + 8) (by unfold JMProf.aM; omega) (headsJ_hd pr L hL64) q A hA
    (fun G Pl Pl' τ qs hc hl hq hpre _ ext => by
      unfold DmJ
      rw [colsMJ_stable pr L h64 key domain hs hL G τ qs hc hl Pl Pl' hq hpre A ext pr.aM
        (by unfold JMProf.aM; omega)])

end Kinds

/-! ## J's accepted run, as the chain theorems read it -/

section Run

theorem jAllOps_fit (P : BlockParams) (sA sH : SrcShape) (o : JOut) (L : ℕ) (hL81 : 81 ≤ L)
    (hh : ∀ op ∈ o.1.1, op.len ≤ L) (hsh : CoreShape P.geom o.2) (hgt : P.geom.slots.length = P.geom.terms.length)
    (hgeomL : ∀ k, k < P.geom.slots.length → 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L) :
    ∀ op ∈ jAllOps P sA sH o, op.len ≤ L := by
  intro op hop
  simp only [jAllOps, List.mem_append] at hop
  rcases hop with (hop | hop) | hop
  · exact hh op hop
  · exact jRootOps_len sA sH o.2 L hL81 op hop
  · exact Link.slots_fit P ([], o.2) L hL81 (fun _ h => by cases h) hsh hgt hgeomL op
      (List.mem_append_right _ hop)

/-- **What J's acceptance gives** for `M`: the chain is J's trace up to the slots' end then `M`'s steps; its length;
`M`'s accepted check on the reader's functionals; the counter and the parse at `M`'s window. -/
structure RunAccJ {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (o : JOut) (G : QB L → Dig) (acc : Acc) (tM tA : Tr) : Prop where
  chain : chJ pr L key domain hs hL G o
    = jSlotTrace J key domain G o ++ opTrace (liftH G) tM (Link.stpsOps (Link.mStps pr.S o.2.maskOpen))
  len : (jSlotTrace J key domain G o).length = pr.aM
  nf : (acc.fs ++ acc.hostFs).length = J.P.nFunctionals
  mok : MaskOk (liftH G) pr.tag (rootFp 9) (rootFp 12) o.2.maskRoot pr.S ((acc.fs ++ acc.hostFs).map toMF)
    (toMO o.2.maskOpen) tM tA
  cM : tM.counter = UInt64.ofNat pr.cM
  remM : tRem pr.W (jSlotTrace J key domain G o) = some 0
  rd : tAccRdJ J.P pr.hdrLen (jSlotTrace J key domain G o) = acc

/-- **J's acceptance with its W16R2 slot run, with the run's header and a canonical core of the shape**, gives
`RunAccJ` (L22's `cChain_stps` and `run_acc` on J's heads). -/
theorem run_accJ {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccW key domain J k pr.hdrLen G out bga rs acc) (hcs : CoreCanon out.2 ∧ CoreShape J.P.geom out.2)
    (hsq : Link.sqN out.1.1 = pr.hdrSq) :
    ∃ tM tA, RunAccJ pr L key domain hs hL out G acc tM tA := by
  have hsa := slotsAccJ_of_jAccW key domain J k pr.hdrLen G out bga rs acc hw hcs
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, hnf, hmv, -, -⟩ := hw
  obtain ⟨hlen, hfitH, -⟩ := hacc
  obtain ⟨hcan, hshape⟩ := hcs
  have hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape J.P i).2.2 :=
    fun i hi => (hgeomL i (by rw [← hshape.1]; exact hi)).1
  subst hbga
  have htM : t4 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH out) := by
    have := Link.slotsLoop_tr (liftH G) J.P _ _ _ out.2.slots [] 0 {} _ rs acc t4 (fun i hi => by simpa using hd1 i hi)
      hWl
    rw [this, jHdr_eq, jAllOps, runOps_append, runOps_append]
  rw [hPm] at hmv
  have hMok : MaskOk (liftH G) pr.tag (rootFp 9) (rootFp 12) out.2.maskRoot pr.S
      ((acc.fs ++ acc.hostFs).map toMF) (toMO out.2.maskOpen) t4 t5 := by
    have h1 := hmv
    rw [maskField, mapErr_ok, w16r2MCheck_ok_iff] at h1
    exact h1
  -- the shape
  obtain ⟨hfl, hfs⟩ := Link.slots_shape J.P ([], out.2) hshape hgt
  have hX0 : (jAllOps J.P J.srcA J.srcH out).length = pr.aM := by
    simp only [jAllOps, List.length_append, hlen, jRootOps_length, Link.fullOps_length, hfl, JMProf.aM]
  have hsqX : Link.sqN (jAllOps J.P J.srcA J.srcH out) = pr.cM := by
    rw [jAllOps, Link.sqN_append, Link.sqN_append, jRootOps_sq, Link.fullOps_sq, hsq, hfs]
    rfl
  -- every operation fits, the run parses, at most `2^20` items
  have hfit : ∀ op ∈ Link.stpsOps (vSJ pr out), op.len ≤ L := by
    intro op hop
    rcases mem_vSJ_ops pr out op hop with hop | hop
    · exact jAllOps_fit J.P J.srcA J.srcH out L (by omega) hfitH hshape hgt (fun j hj => (hgeomL j hj).2) op hop
    · have hq : out.2.maskOpen.q.length ≤ 2 ^ 15 := by
        have e : out.2.maskOpen.q.length = 2 * mMsg := hMok.1
        rw [e]
        norm_num [mMsg]
      have hp : out.2.maskOpen.prox.length ≤ 2 ^ 15 := by
        have e : out.2.maskOpen.prox.length = 2 * mMsg := hMok.2.2.1
        rw [e]
        norm_num [mMsg]
      exact Link.mStps_fit pr.S _ hq hp L hL20 op hop
  have hlen20 : (Link.stpsOps (vSJ pr out)).length ≤ 2 ^ 20 := by
    have := pr.hlen
    rw [vSJ_ops_length, hX0]
    unfold JMProf.aM
    omega
  have hokv := stpOK_vSJ pr out hsq hfs
  have hch : chJ pr L key domain hs hL G out
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr out)) := by
    unfold chJ
    rw [headsJ_good pr L out ⟨hlen, hsq, hokv, hfit, hlen20⟩]
    exact Link.cChain_stps L pr.W pr.W_pos pr.W_le key domain hs hL hL64 G _ hokv hfit
  rw [vSJ_trace, ← htM] at hch
  -- the counter
  have ht0 : (Tr.newKeyed (liftH G) domain key).counter = UInt64.ofNat 0 := rfl
  have hkM : t4.counter = UInt64.ofNat pr.cM := by
    rw [htM, Link.ctr_runOps _ _ _ 0 ht0, Nat.zero_add, hsqX]
  -- the parse at `M`'s window
  have hokX : Link.StpOK pr.W (UInt64.ofNat 0) (Link.opsStps (jAllOps J.P J.srcA J.srcH out)) :=
    Link.stpOK_opsStps pr.W 0 _ (fun j hj => by rw [Nat.zero_add]; exact pr.W_lt j (by omega))
  have hpreM : tRem pr.W (jSlotTrace J key domain G out) = some 0 := by
    have := Link.tRem_opTrace_stps_nil pr.W (liftH G) _ (Tr.newKeyed (liftH G) domain key) hokX
    rwa [Link.stpsOps_opsStps] at this
  have hXl : (jSlotTrace J key domain G out).length = pr.aM := by
    unfold jSlotTrace
    rw [opTrace_length]
    exact hX0
  have hrd := tAccRdJ_slotTrace J pr.hdrLen key domain (fun j hj => (hgeomL j hj).1) G out _ rs acc hsa
  exact ⟨t4, t5, ⟨hch, hXl, hnf, hMok, hkM, hpreM, hrd⟩⟩

end Run

/-! ## `hexec` and `hsem` for `M` on J -/

section Alt

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

omit [DecidableEq K] in
include hU in
/-- **`hexec` for `M` on J** (deterministic): on J's acceptance with the run's header and a canonical core of the
shape, outside the extraction failure at `M`'s columns, `M`'s good predicate holds or its chain event does. -/
theorem jm_alt {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hrowsM : 8 * (2 * pr.S + 4) ≤ L) (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (hw : JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2) (hsq : Link.sqN (A.run G).1.1 = pr.hdrSq)
    (hX : ¬ EvXJ pr.tag L (by omega) key domain hs hL 256 12 A G) :
    GMJ U pr L (by omega) key domain hs hL A G ∨ EvMJ U hbij pr L (by omega) key domain hs hL A G := by
  have h64 : 64 ≤ L := by omega
  by_cases hg : GMJ U pr L h64 key domain hs hL A G
  · exact Or.inl hg
  right
  obtain ⟨tM, tA, R⟩ := run_accJ pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL G (A.run G) bga rs acc hw hcs hsq
  have hlen : (A.run G).1.1.length = pr.hdrLen := hw.1.1
  have hroots := rootsAtJ_trace (liftH G) J.srcA J.srcH (A.run G).2 (A.run G).1.1
    (fullOps J.P 0 (A.run G).2.slots) (Tr.newKeyed (liftH G) domain key)
  simp only [rootsAtJ, rootsOf, hlen, Prod.mk.injEq] at hroots
  have habsM : absAt (jSlotTrace J key domain G (A.run G)) (pr.hdrLen + 3 + 3)
      = some (A.run G).2.maskRoot.toList := hroots.2.1
  have hDm : DmJ U pr L h64 key domain hs hL (A.runLog G).2 (jSlotTrace J key domain G (A.run G))
      = Link.mDataOf U pr.S J.P.nFunctionals (acc.fs ++ acc.hostFs)
        (Link.colsM pr.tag L h64 key domain hs hL (pr.hdrLen + 3) (A.runLog G).2 (jSlotTrace J key domain G (A.run G)))
      := by
    unfold DmJ
    rw [R.rd]
  have hch : chJ pr L key domain hs hL G (A.run G)
      = jSlotTrace J key domain G (A.run G) ++ opTrace (liftH G) tM (Link.stpsOps (Link.mStps pr.S (A.run G).2.maskOpen))
        ++ [] := by
    rw [List.append_nil]
    exact R.chain
  have hcols : ∀ (j : Fin mQ)
      (hj : (Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
        (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0 < 2 ^ 12),
      Link.colsM pr.tag L h64 key domain hs hL (pr.hdrLen + 3) (A.runLog G).2 (jSlotTrace J key domain G (A.run G))
          ⟨(Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
            (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0, hj⟩
        = ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).col := by
    intro j hj
    obtain ⟨-, -, -, idx', hidx', hcl', hco'⟩ := R.mok
    have hidxe : idx' = Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
        (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64) := by
      rw [Link.runOps_mPre]
      rw [Link.challengeIndices_sqDs (liftH G) mQ mDom _ (by decide) (by decide)] at hidx'
      simp only [Option.some.injEq, Prod.mk.injEq] at hidx'
      exact hidx'.1.symm
    have hjl : (j : ℕ) < (toMO (A.run G).2.maskOpen).columns.length := by
      rw [hcl', hidxe, Link.idxOf_length, Link.sqDs_length]
      have := j.isLt
      have e : mQ = 256 := rfl
      omega
    have hjl' : (j : ℕ) < (A.run G).2.maskOpen.columns.length := by
      have e : (toMO (A.run G).2.maskOpen).columns.length = (A.run G).2.maskOpen.columns.length :=
        List.length_map _
      rw [← e]
      exact hjl
    have hc := hco' j hjl
    rw [Link.getD_toMO] at hc
    have hj1 : ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).j
        = (Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
          (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0 := by
      rw [← hidxe]
      exact hc.1
    have hcl2 : ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).col.length = 2 * pr.S + 4 := hc.2.1
    have hfitM : 8 * ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).col.length ≤ L := by
      rw [hcl2]
      exact hrowsM
    have hx := colXJ_of_col pr.tag L h64 key domain hs hL 256 12 A G hX 12 (pr.hdrLen + 3 + 3)
      (jSlotTrace J key domain G (A.run G)) habsM _ hfitM hc.2.2.1 hc.2.2.2.1
      (blockVJ_queries pr.tag L h64 256 12 A G _
        (Link.mem_colsV L 256 _ j (by have := j.isLt; have e : mQ = 256 := rfl; omega) hjl' hfitM) hc.2.2.1)
    show ((Link.colX pr.tag L h64 key domain hs hL 12 (pr.hdrLen + 3 + 3) (A.runLog G).2
      (jSlotTrace J key domain G (A.run G))
      ((Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
        (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0)).map Subtype.val).getD [] = _
    rw [← hj1]
    exact congrArg (fun o : Option (List Fp) => o.getD []) hx
  obtain ⟨r1, r2, r3⟩ := Link.mask_subSt_of_ok' U hU hbij (liftH G) pr.tag (A.run G).2.maskRoot pr.S
    (acc.fs ++ acc.hostFs) (A.run G).2.maskOpen hcs.1.2.1 tM tA R.mok pr.W
    (by rw [R.cM]; exact pr.W_r0 _ rfl)
    (by rw [Link.ctr_squeeze _ _ _ R.cM]; exact pr.W_r1 _ rfl)
    (by
      rw [Link.ctr_runOps (liftH G) ((tM.squeeze (liftH G)).2.absorb (liftH G) Block.labMaskQ
        ((A.run G).2.maskOpen.q.flatMap Fp2.toBytes)) _ (pr.cM + 1) (Link.ctr_squeeze (liftH G) tM pr.cM R.cM),
        Link.sqN_replicate]
      exact pr.W_r2 _ (by omega))
    (jSlotTrace J key domain G (A.run G)) [] R.remM J.P.nFunctionals R.nf
    (DmJ U pr L h64 key domain hs hL (A.runLog G).2) _ hDm hcols
  rw [R.len] at r1 r2 r3
  refine ⟨⟨by rw [hch]; exact r1, by rw [hch]; exact r2, hg⟩, ?_⟩
  rw [hch]
  exact r3

omit [DecidableEq K] in
/-- **`hsem` for `M` on J** (deterministic): on J's acceptance with the run's header and a canonical core of the
shape, `M`'s good predicate makes every functional `M` received true of the table `msX` reads (`hms`: the table
extracted at `M`'s root). -/
theorem jm_sem {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (hw : JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2) (hsq : Link.sqN (A.run G).1.1 = pr.hdrSq)
    (gm : GMJ U pr L (by omega) key domain hs hL A G) :
    MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs) := by
  have h64 : 64 ≤ L := by omega
  obtain ⟨tM, tA, R⟩ := run_accJ pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL G (A.run G) bga rs acc hw hcs hsq
  have hlen : (A.run G).1.1.length = pr.hdrLen := hw.1.1
  have hroots := rootsAtJ_trace (liftH G) J.srcA J.srcH (A.run G).2 (A.run G).1.1
    (fullOps J.P 0 (A.run G).2.slots) (Tr.newKeyed (liftH G) domain key)
  simp only [rootsAtJ, rootsOf, hlen, Prod.mk.injEq] at hroots
  have habsM : absAt (jSlotTrace J key domain G (A.run G)) (pr.hdrLen + 3 + 3)
      = some (A.run G).2.maskRoot.toList := hroots.2.1
  have htkM : (chJ pr L key domain hs hL G (A.run G)).take pr.aM = jSlotTrace J key domain G (A.run G) := by
    rw [R.chain, List.take_left' R.len]
  have hc' : Link.colsM pr.tag L h64 key domain hs hL (pr.hdrLen + 3) (A.runLog G).2 (jSlotTrace J key domain G (A.run G))
      = Link.colsC pr.tag L h64 (cutsOf key domain hs hL A G).2.1 (rootsOf (A.run G).2).2.1 := by
    funext j
    unfold Link.colsM Link.colsC
    rw [Link.colX_eq_colXc pr.tag L h64 key domain hs hL 12 (pr.hdrLen + 3 + 3) _ _ (A.run G).2.maskRoot habsM]
    rfl
  unfold GMJ DmJ at gm
  rw [htkM, R.rd, hc'] at gm
  intro mf hmf
  rw [hms]
  exact Link.mGood_mTrue' U pr.S _ J.P.nFunctionals R.nf _ gm mf hmf

end Alt

/-! ## The `M` term of J's block statement -/

section Bound

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **`M`'s term on J** (`εM`): `M`'s chain bound plus the extraction failure at `M`'s `256` columns of depth `12`. -/
noncomputable def jMEps (k S q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * maskEps (K := K) k S + 3 * maskEps (K := K) k S
    + collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig
    + (collBound (q + 256 * (12 + 2)) Dig
      + ((2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2)) : ℕ) : ℝ≥0∞)
        / Fintype.card Dig)

omit [DecidableEq K] in
/-- **The per-kind cover for `M` on J**: on J's acceptance (with the run's header and a canonical core of the shape),
if `M`'s functionals are false of the table `msX` reads, then `M`'s chain event holds or the extraction failure at
`M`'s columns does. -/
theorem jm_cover (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hrowsM : 8 * (2 * pr.S + 4) ≤ L)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (A : OC (QB L) Dig JOut)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hsq : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) → Link.sqN (A.run G).1.1 = pr.hdrSq) :
    ∀ G, (∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
        ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)) →
      EvMJ U hbij pr L (by omega) key domain hs hL A G ∨ EvXJ pr.tag L (by omega) key domain hs hL 256 12 A G := by
  rintro G ⟨bga, rs, acc, hw, hnm⟩
  by_cases hX : EvXJ pr.tag L (by omega) key domain hs hL 256 12 A G
  · exact Or.inr hX
  left
  have hcs := hdec G hw.1
  have hq := hsq G hw.1
  rcases jm_alt U hU hbij pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL hrowsM A G bga rs acc hw hcs hq hX with
    gm | em
  · exact absurd (jm_sem U pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL msX hms A G bga rs acc hw hcs hq gm) hnm
  · exact em

/-- **`hM` of `jblock_knowledge`, discharged** (D63 lane J6, milestone 3): the probability that J's block verifier
accepts (with its W16R2 slot run) while some functional `M` received is false of the table extracted at `M`'s root is
at most `jMEps`: `M`'s Fiat–Shamir chain bound on J's chain (`q·maskEps + 3·maskEps + coll`, `maskEps ≤ 2^-106`) and
the extraction failure at `M`'s columns. -/
theorem jM_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hrowsM : 8 * (2 * pr.S + 4) ≤ L) (hk : 0 < J.P.nFunctionals)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hsq : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) → Link.sqN (A.run G).1.1 = pr.hdrSq) :
    prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs))
      ≤ jMEps (K := K) J.P.nFunctionals pr.S q := by
  have h64 : 64 ≤ L := by omega
  have hbij := ZK60.Hiding.fp2_bijective hK2 hU seven_not_square
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add (evMJ_bound U hbij pr L h64 key domain hs hL hL64 hk q A hA)
      (extract_fail_jm pr.tag L h64 key domain hs hL 256 12 q A hA)))
  intro G hG
  rw [Set.mem_ofPred_eq] at hG
  exact jm_cover U hU hbij pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL hrowsM msX hms A hdec hsq G hG

end Bound

/-! ## One J block's knowledge statement, with `M` discharged -/

section Know

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]

/-- **One J block's knowledge statement with `M` discharged** (D63 lane J6, milestone 3): `jblock_knowledge_rl` with
`εM = jMEps` (`jM_bound`). Its remaining hypotheses: the first rung (D89), the later rungs' Fiat–Shamir lift, the IO
terminals (run level), `SlotEval`/`hpolyC`/`hdeg`, `hdec` (J's frame decoder), `hsq` (the run's header), `hPm`, `hms`,
and the instance's per-outcome algebra. -/
theorem jblock_knowledge_m [Fintype K] [DecidableEq K] {SrcC FP : Type} {ι π κ : Type} [Fintype ι] [Fintype π]
    [Fintype κ] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L)
    (J : JParams SrcC FP) (k : ℕ) (pr : JMProf J)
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
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    -- `M` on J's transcript: the run's header squeeze count, J's `maskVerify` (`protocol.rs:4552`), `M`'s rows fit,
    -- at least one functional, `msX` reads the table extracted at `M`'s root
    (hsq : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) → Link.sqN (A.run G).1.1 = pr.hdrSq)
    (hPm : J.P.maskVerify = maskField pr.tag pr.S) (hrowsM : 8 * (2 * pr.S + 4) ≤ L) (hk : 0 < J.P.nFunctionals)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (W2Good : (QB L → Dig) → Prop) (εfirst εlater εend : ℝ≥0∞)
    (hFirst : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ W2Good G ∧ ¬ TowerTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εfirst)
    (hLater : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ W2Good G) ≤ εlater)
    (hEnd : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ IOTrue U (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εend)
    -- the relations: `nR` layered define schedules (W16R2's per-outcome algebra on J's slot run)
    (nR : ℕ) (DR : ℕ → DefSched K L J.P) (dd NDd : ℕ)
    (hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < J.P.geom.slots.length)
    (hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ dd)
    (hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h))
    (hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h)
    (hNDR : ∀ i, i < nR → defND J.P (DR i).ks (DR i).dg ≤ NDd)
    (hvR : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc → ∀ i, i < nR →
      (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdR : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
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
    (hvH : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc → ∀ i, i < nH →
      (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdH : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (hbr : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL A G).1) (bga.2.2.toK U)
          Hh) :
    prH (fun G : QB L → Dig => JBlockAcc key domain J k pr.hdrLen G (A.run G)
        ∧ ¬ ZK60.Block.BlockSat Pb
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X (Lay.dPos p))
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X2 (Lay.dPos p))
          (ZK60.Layout.toWit Lay (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))))
      ≤ εfirst + εlater + jMEps (K := K) J.P.nFunctionals pr.S q + εend
        + ((((q * dmax + blockND J.P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + blockLen J.P.draws J.P.geom.slots (pr.hdrLen + 6) + 1) Dig
          + collBound (q + blockLen J.P.draws J.P.geom.slots (pr.hdrLen + 6) + 1 + 1) Dig)
        + (nR : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + defLen J.P (pr.hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (pr.hdrLen + 6) + 1 + 1) Dig)
        + ((nH : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + defLen J.P (pr.hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (pr.hdrLen + 6) + 1 + 1) Dig)
          + ((((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
              + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
            / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + (pr.hdrLen + 16) + 1) Dig + collBound (q + (pr.hdrLen + 16) + 1 + 1) Dig)) := by
  exact jblock_knowledge_rl U hU hK2 key domain hs hL hL64 (by omega) J k pr.hdrLen F csX msX hpolyC hEval hdeg dmax hdp
    hgeom hgt Pb Lay B fams hF hW h24 xtE q A hA hdec W2Good εfirst εlater _ εend hFirst hLater
    (jM_bound U hU hK2 pr L hL20 hL64 key domain hs hL k hPm hgt (fun j hj => ⟨(hgeom j hj).1, (hgeom j hj).2.2⟩)
      hrowsM hk msX hms q A hA hdec hsq) hEnd
    nR DR dd NDd hksR hdgR hdegR hΦR hNDR hvR hgdR HGd nH DH hksH hdgH hdegH hΦH hNDH hvH hgdH Alk T mlk hN hbr hhr

end Know

end ZK60.J.Blk
