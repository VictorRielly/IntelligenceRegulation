/-
D102 step 7, J7 closure B (the closure lane's FINDING 8, option (a), item 1 rest): **the header's parse under the run
rule** `CBRun.wRun`.

Under one rule for the whole run, block `k`'s header (IN-C's part and every earlier block's operations) holds earlier
blocks' WIDE runs (`M`'s `2S + 2` and `64`, the bind's draws), so the run-root windows read the header through its
parse `Zh` under the rule (`CBBR.OKR`). Here:

* **`stpOK_unique`**: two step lists with the same operations that both parse under one rule from one counter are
  equal (a parse is determined by the operations and the rule); `parseR W ops` (THE parse when one exists, else the
  single steps), **`parseR_ops`** (`stpsOps (parseR W ops) = ops`, always), **`parseR_eq`** (any parse IS `parseR`),
  `parseR_ok`;
* `BSh` (one block's operations on the run: a single-squeeze part `a`, `M`'s steps on the mask opening, the bind's
  absorbs `t1`, its `nT` draws as ONE run, the closing absorbs `t2`), `BSh.ops`, `BSh.stps`, `stps_ops`, `stps_sq`,
  `stps_len` (the parse has `2S + 63 + nT` fewer steps than operations), `BSh.pre` (a prefix in `a`);
* `pfxJ_succ`, `pfxJ_mono` (where block `j + 1`'s segment starts), **`blk_stpOK`** (block `j`'s steps parse under the
  run rule from `pfxJ j` when `a` has `gs[j]` squeezes and the bind `wT` draws), **`run_stpOK`** (the first `j`
  blocks parse, `pfxJ j` squeezes), **`hdr_stpOK`** (then a part `q` of single squeezes inside block `|bs|`'s unit
  runs), **`hdr_parse`** (`parseR` of the header IS that parse), `flatMap_stps_ops`, `flatMap_stps_len`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): under the rule "width `2` at counter `0`, else `1`" the operations
`[squeeze, squeeze]` parse as ONE step `[sq 2]` (`fxP_ok`) and `parseR` returns it (`fxP_eq`, from `parseR_eq`); failure
fixture `fxP_fail`: the single steps `[sq 1, sq 1]` of the same operations do NOT parse under that rule, so the rule
fixes the parse (the uniqueness is not vacuous). No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBRun

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr

open ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun

/-! ## 1. A parse is unique -/

section Parse

theorem stps_nil_of_ops (W : UInt64 → ℕ) : ∀ (c : UInt64) (Z : List Link.Stp), Link.StpOK W c Z →
    Link.stpsOps Z = [] → Z = []
  | _, [], _, _ => rfl
  | _, .ab l x :: Z, _, h => by simp [Link.stpsOps_cons, Link.Stp.ops] at h
  | _, .sq n :: Z, hok, h => by
    obtain ⟨-, hn, -⟩ := hok
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Link.stpsOps_cons, Link.Stp.ops, List.replicate_succ] at h

/-- **A PARSE IS DETERMINED BY THE OPERATIONS AND THE RULE.** -/
theorem stpOK_unique (W : UInt64 → ℕ) : ∀ (c : UInt64) (Z1 Z2 : List Link.Stp), Link.StpOK W c Z1 →
    Link.StpOK W c Z2 → Link.stpsOps Z1 = Link.stpsOps Z2 → Z1 = Z2
  | c, [], Z2, _, h2, he => (stps_nil_of_ops W c Z2 h2 he.symm).symm
  | c, .ab l x :: Z1, [], _, _, he => by simp [Link.stpsOps_cons, Link.stpsOps_nil, Link.Stp.ops] at he
  | c, .ab l x :: Z1, .ab l' x' :: Z2, h1, h2, he => by
    rw [Link.stpsOps_cons, Link.stpsOps_cons] at he
    simp only [Link.Stp.ops, List.singleton_append, List.cons.injEq, Op.absorb.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, he⟩ := he
    rw [stpOK_unique W c Z1 Z2 h1 h2 he]
  | c, .ab l x :: Z1, .sq m :: Z2, _, h2, he => by
    obtain ⟨-, hm, -⟩ := h2
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [Link.stpsOps_cons, Link.Stp.ops, List.replicate_succ] at he
  | c, .sq n :: Z1, [], h1, _, he => by
    obtain ⟨-, hn, -⟩ := h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [Link.stpsOps_cons, Link.stpsOps_nil, Link.Stp.ops, List.replicate_succ] at he
  | c, .sq n :: Z1, .ab l x :: Z2, h1, _, he => by
    obtain ⟨-, hn, -⟩ := h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [Link.stpsOps_cons, Link.Stp.ops, List.replicate_succ] at he
  | c, .sq n :: Z1, .sq m :: Z2, h1, h2, he => by
    obtain ⟨hn1, -, h1⟩ := h1
    obtain ⟨hm1, -, h2⟩ := h2
    have e : n = m := hn1.symm.trans hm1
    subst e
    rw [Link.stpsOps_cons, Link.stpsOps_cons] at he
    rw [stpOK_unique W _ Z1 Z2 h1 h2 (List.append_cancel_left he)]

/-- **THE parse of `ops` under `W`** (from counter `0`) when one exists, else the single steps. -/
noncomputable def parseR (W : UInt64 → ℕ) (ops : List Op) : List Link.Stp :=
  haveI := Classical.propDecidable (∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK W 0 Z)
  if h : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK W 0 Z then Classical.choose h else Link.opsStps ops

/-- **`parseR` always has the operations.** -/
theorem parseR_ops (W : UInt64 → ℕ) (ops : List Op) : Link.stpsOps (parseR W ops) = ops := by
  unfold parseR
  by_cases h : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK W 0 Z
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h).1
  · rw [dite_eq_right h]
    exact Link.stpsOps_opsStps ops

/-- **Any parse IS `parseR`.** -/
theorem parseR_eq (W : UInt64 → ℕ) (ops : List Op) (Z : List Link.Stp) (hZ : Link.stpsOps Z = ops)
    (hok : Link.StpOK W 0 Z) : parseR W ops = Z := by
  have h : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK W 0 Z := ⟨Z, hZ, hok⟩
  unfold parseR
  rw [dite_eq_left h]
  exact stpOK_unique W 0 _ _ (Classical.choose_spec h).2 hok ((Classical.choose_spec h).1.trans hZ.symm)

theorem parseR_ok (W : UInt64 → ℕ) (ops : List Op) (Z : List Link.Stp) (hZ : Link.stpsOps Z = ops)
    (hok : Link.StpOK W 0 Z) : Link.StpOK W 0 (parseR W ops) := by
  rw [parseR_eq W ops Z hZ hok]
  exact hok

end Parse

/-! ## 2. One block's operations on the run -/

/-- **One block's operations on the run**: a part `a` of single squeezes (its header part since the previous bind,
the `pb-run-*` absorbs, J's root operations, the slots), `M`'s steps on the mask opening `mo`, the bind's absorbs `t1`,
its `nT` draws (ONE run), the closing absorbs `t2`. -/
structure BSh where
  a : List Op
  mo : Block.MaskOpening
  t1 : List Op
  nT : ℕ
  t2 : List Op

namespace BSh

/-- The block's operations. -/
def ops (S : ℕ) (b : BSh) : List Op :=
  b.a ++ (Link.stpsOps (Link.mStps S b.mo) ++ (b.t1 ++ (List.replicate b.nT Op.squeeze ++ b.t2)))

/-- The block's steps under the run rule. -/
def stps (S : ℕ) (b : BSh) : List Link.Stp :=
  Link.opsStps b.a ++ (Link.mStps S b.mo ++ (Link.opsStps b.t1 ++ (Link.Stp.sq b.nT :: Link.opsStps b.t2)))

variable (S : ℕ) (b : BSh)

theorem stps_ops : Link.stpsOps (b.stps S) = b.ops S := by
  simp only [stps, ops, Link.stpsOps_append, Link.stpsOps_cons, Link.stpsOps_opsStps, Link.Stp.ops]

theorem stps_sq (h1 : Link.sqN b.t1 = 0) (h2 : Link.sqN b.t2 = 0) :
    Link.stpsSq (b.stps S) = Link.sqN b.a + (2 * S + 67) + b.nT := by
  simp only [stps, Link.stpsSq_append, Link.stpsSq_cons, Link.stpsSq_opsStps, Link.stpsSq_mStps, Link.Stp.nsq, h1, h2]
  omega

/-- **The parse has `2S + 63 + nT` fewer steps than operations.** -/
theorem stps_len : (b.stps S).length + (2 * S + 63 + b.nT) = (b.ops S).length := by
  have hm : (Link.mStps S b.mo).length = 5 := by simp [Link.mStps, Link.mPre]
  have hmo : (Link.stpsOps (Link.mStps S b.mo)).length = 2 * S + 69 := by
    simp [Link.mStps, Link.mPre, Link.stpsOps, Link.Stp.ops]
  simp only [stps, ops, List.length_append, List.length_cons, Link.opsStps, List.length_map, hm, hmo,
    List.length_replicate]
  omega

/-- A prefix of `a`. -/
def pre (p : List Op) : BSh := ⟨p ++ b.a, b.mo, b.t1, b.nT, b.t2⟩

theorem pre_ops (p : List Op) : (b.pre p).ops S = p ++ b.ops S := by
  simp only [pre, ops, List.append_assoc]

end BSh

/-! ## 3. The run's parse under the run rule -/

section Run

variable (S wT : ℕ) (gs tl : List ℕ)

theorem segJ_sum (g : ℕ) : (segJ S wT g).sum = g + (2 * S + 67) + wT := by
  simp only [segJ, List.sum_append, sum_rep_one, List.sum_cons, List.sum_nil]
  omega

/-- **Where block `j + 1`'s segment starts.** -/
theorem pfxJ_succ (j : ℕ) (hj : j < gs.length) :
    pfxJ S wT gs (j + 1) = pfxJ S wT gs j + (gs[j] + (2 * S + 67) + wT) := by
  unfold pfxJ
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.flatMap_append, List.sum_append,
    List.flatMap_singleton, segJ_sum]

theorem pfxJ_mono (j : ℕ) : ∀ k, j ≤ k → k ≤ gs.length → pfxJ S wT gs j ≤ pfxJ S wT gs k
  | 0, hk, _ => by rw [Nat.le_zero.mp hk]
  | k + 1, hk, hkl => by
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · rw [pfxJ_succ S wT gs k (by omega)]
      have := pfxJ_mono j k (by omega) (by omega)
      omega
    · rw [show j = k + 1 by omega]

/-- **BLOCK `j`'S STEPS PARSE UNDER THE RUN RULE** from `pfxJ j`, when its single part has `gs[j]` squeezes, the bind
`wT` draws and its absorbs no squeeze. -/
theorem blk_stpOK (hwT : 0 < wT) (j : ℕ) (hj : j < gs.length) (b : BSh) (ha : Link.sqN b.a = gs[j])
    (ht1 : Link.sqN b.t1 = 0) (hnT : b.nT = wT) (ht2 : Link.sqN b.t2 = 0)
    (h64 : pfxJ S wT gs (j + 1) < 2 ^ 64) :
    Link.StpOK (fun c => wRun S wT gs tl (c + 0)) (UInt64.ofNat (pfxJ S wT gs j)) (b.stps S) := by
  have hc := cMJ_eq S wT gs j hj
  have hs := pfxJ_succ S wT gs j hj
  have hpos : ∀ n ∈ [1, 2 * S + 2, 64], 0 < n := by
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    omega
  unfold BSh.stps
  refine Link.StpOK.append _ _ _ _ (Link.stpOK_opsStps _ _ _ (fun i hi => ?_)) ?_
  · show wRun S wT gs tl (UInt64.ofNat (pfxJ S wT gs j + i) + 0) = 1
    rw [UInt64.add_zero, wRun_blk S wT gs tl hwT j hj _ (by omega) (by omega) (by omega)]
    exact Link.wRuns_lt _ _ hpos _ (by omega)
  · rw [Link.stpsSq_opsStps, ha, Link.u64_ofNat_add, ← hc]
    refine Link.StpOK.append _ _ _ _ (Link.stpOK_mStps _ S _ b.mo ?_ ?_ ?_) ?_
    · show wRun S wT gs tl (UInt64.ofNat (cMJ S wT gs j) + 0) = 1
      rw [UInt64.add_zero, wRun_blk S wT gs tl hwT j hj _ (by omega) (by omega) (by omega), Link.wRuns,
        ite_eq_left rfl]
    · show wRun S wT gs tl (UInt64.ofNat (cMJ S wT gs j + 1) + 0) = 2 * S + 2
      rw [UInt64.add_zero, wRun_blk S wT gs tl hwT j hj _ (by omega) (by omega) (by omega), Link.wRuns,
        ite_eq_right (by omega), Link.wRuns, ite_eq_left rfl]
    · show wRun S wT gs tl (UInt64.ofNat (cMJ S wT gs j + 1 + (2 * S + 2)) + 0) = 64
      rw [UInt64.add_zero, wRun_blk S wT gs tl hwT j hj _ (by omega) (by omega) (by omega), Link.wRuns,
        ite_eq_right (by omega), Link.wRuns, ite_eq_right (by omega), Link.wRuns, ite_eq_left (by omega)]
    · rw [Link.stpsSq_mStps, Link.u64_ofNat_add]
      refine Link.StpOK.append _ _ _ _ (Link.stpOK_opsStps _ _ _ (fun i hi => absurd hi (by omega))) ?_
      rw [Link.stpsSq_opsStps, ht1, Link.u64_ofNat_add, Nat.add_zero]
      refine ⟨?_, by omega, ?_⟩
      · show wRun S wT gs tl (UInt64.ofNat (cMJ S wT gs j + (2 * S + 67)) + 0) = b.nT
        rw [UInt64.add_zero, wRun_bind S wT gs tl hwT j hj (by omega), hnT]
      · rw [Link.u64_ofNat_add]
        exact Link.stpOK_opsStps _ _ _ (fun i hi => absurd hi (by omega))

/-- The blocks' shape premise: block `i`'s single part has `gs[i]` squeezes, its bind `wT` draws, its absorbs none. -/
def BOk (bs : List BSh) : Prop :=
  bs.length ≤ gs.length ∧ ∀ i (hi : i < bs.length), Link.sqN bs[i].a = gs.getD i 0 ∧ Link.sqN bs[i].t1 = 0
    ∧ bs[i].nT = wT ∧ Link.sqN bs[i].t2 = 0

/-- **THE FIRST `j` BLOCKS PARSE UNDER THE RUN RULE**, with `pfxJ j` squeezes. -/
theorem run_stpOK (hwT : 0 < wT) (bs : List BSh) (hb : BOk wT gs bs) (h64 : pfxJ S wT gs bs.length < 2 ^ 64) :
    ∀ j, j ≤ bs.length → Link.StpOK (fun c => wRun S wT gs tl (c + 0)) 0 ((bs.take j).flatMap (BSh.stps S))
      ∧ Link.stpsSq ((bs.take j).flatMap (BSh.stps S)) = pfxJ S wT gs j
  | 0, _ => ⟨trivial, by simp [pfxJ, Link.stpsSq]⟩
  | j + 1, hj => by
    obtain ⟨ih1, ih2⟩ := run_stpOK hwT bs hb h64 j (by omega)
    have hjl : j < bs.length := by omega
    have hjg : j < gs.length := by have := hb.1; omega
    obtain ⟨ha, ht1, hnT, ht2⟩ := hb.2 j hjl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjg, Option.getD_some] at ha
    have htk : bs.take (j + 1) = bs.take j ++ [bs[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some]
    have hmono := pfxJ_mono S wT gs (j + 1) bs.length hj hb.1
    rw [htk, List.flatMap_append, List.flatMap_singleton]
    refine ⟨Link.StpOK.append _ _ _ _ ih1 ?_, ?_⟩
    · rw [ih2, Link.u64_zero_add]
      exact blk_stpOK S wT gs tl hwT j hjg bs[j] ha ht1 hnT ht2 (by omega)
    · rw [Link.stpsSq_append, ih2, BSh.stps_sq S bs[j] ht1 ht2, ha, hnT, pfxJ_succ S wT gs j hjg]

theorem flatMap_stps_ops (bs : List BSh) : Link.stpsOps (bs.flatMap (BSh.stps S)) = bs.flatMap (BSh.ops S) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.flatMap_cons, List.flatMap_cons, Link.stpsOps_append, BSh.stps_ops, ih]

/-- **The header's parse has `|bs|·(2S + 63 + wT)` fewer steps than operations.** -/
theorem flatMap_stps_len (bs : List BSh) (hn : ∀ b ∈ bs, b.nT = wT) :
    (bs.flatMap (BSh.stps S)).length + bs.length * (2 * S + 63 + wT) = (bs.flatMap (BSh.ops S)).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, List.length_cons,
      ← ih (fun b' hb' => hn b' (List.mem_cons_of_mem _ hb')), ← BSh.stps_len S b, hn b List.mem_cons_self]
    rw [Nat.succ_mul]
    omega

/-- **A HEADER PARSES UNDER THE RUN RULE**: the blocks `bs`, then a part `q` of single squeezes inside block
`|bs|`'s unit runs. -/
theorem hdr_stpOK (hwT : 0 < wT) (bs : List BSh) (hb : BOk wT gs bs) (hlt : bs.length < gs.length) (q : List Op)
    (hq : Link.sqN q ≤ gs[bs.length]) (h64 : pfxJ S wT gs (bs.length + 1) < 2 ^ 64) :
    Link.StpOK (fun c => wRun S wT gs tl (c + 0)) 0 (bs.flatMap (BSh.stps S) ++ Link.opsStps q) := by
  have hm := pfxJ_mono S wT gs bs.length (bs.length + 1) (by omega) hlt
  obtain ⟨h1, h2⟩ := run_stpOK S wT gs tl hwT bs hb (by omega) bs.length le_rfl
  rw [List.take_length] at h1 h2
  have hc := cMJ_eq S wT gs bs.length hlt
  have hs := pfxJ_succ S wT gs bs.length hlt
  have hpos : ∀ n ∈ [1, 2 * S + 2, 64], 0 < n := by
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    omega
  refine Link.StpOK.append _ _ _ _ h1 ?_
  rw [h2, Link.u64_zero_add]
  refine Link.stpOK_opsStps _ _ _ (fun i hi => ?_)
  show wRun S wT gs tl (UInt64.ofNat (pfxJ S wT gs bs.length + i) + 0) = 1
  rw [UInt64.add_zero, wRun_blk S wT gs tl hwT bs.length hlt _ (by omega) (by omega) (by omega)]
  exact Link.wRuns_lt _ _ hpos _ (by omega)

/-- **`parseR` OF THE HEADER IS ITS BLOCK PARSE.** -/
theorem hdr_parse (hwT : 0 < wT) (bs : List BSh) (hb : BOk wT gs bs) (hlt : bs.length < gs.length) (q : List Op)
    (hq : Link.sqN q ≤ gs[bs.length]) (h64 : pfxJ S wT gs (bs.length + 1) < 2 ^ 64) :
    parseR (fun c => wRun S wT gs tl (c + 0)) (bs.flatMap (BSh.ops S) ++ q)
      = bs.flatMap (BSh.stps S) ++ Link.opsStps q :=
  parseR_eq _ _ _ (by rw [Link.stpsOps_append, flatMap_stps_ops, Link.stpsOps_opsStps])
    (hdr_stpOK S wT gs tl hwT bs hb hlt q hq h64)

end Run

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's rule: width `2` at counter `0`, else `1`. -/
def fxPW : UInt64 → ℕ := fun k => if k = 0 then 2 else 1

/-- **Two squeezes parse as one width-`2` step under it.** -/
theorem fxP_ok : Link.StpOK fxPW 0 [Link.Stp.sq 2] := ⟨rfl, by decide, trivial⟩

theorem fxP_ops : Link.stpsOps [Link.Stp.sq 2] = [Op.squeeze, Op.squeeze] := rfl

/-- **`parseR` returns that step.** -/
theorem fxP_eq : parseR fxPW [Op.squeeze, Op.squeeze] = [Link.Stp.sq 2] :=
  parseR_eq fxPW _ _ fxP_ops fxP_ok

/-- **Failure fixture**: the single steps of the same operations do not parse under the rule. -/
theorem fxP_fail : ¬ Link.StpOK fxPW 0 [Link.Stp.sq 1, Link.Stp.sq 1] := fun h => absurd h.1 (by decide)

/-- The component's non-vacuity (gate convention): `parseR` returns the one wide step, the single steps fail. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Link.StpOK fxPW 0 [Link.Stp.sq 2]
  honestAccepts _ := parseR fxPW [Op.squeeze, Op.squeeze] = [Link.Stp.sq 2]
    ∧ ¬ Link.StpOK fxPW 0 [Link.Stp.sq 1, Link.Stp.sq 1]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxP_ok, fxP_eq, fxP_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr
