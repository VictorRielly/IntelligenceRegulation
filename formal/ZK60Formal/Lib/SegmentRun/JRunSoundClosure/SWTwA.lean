/-
Profile J v2 (D109), the coordinator's item 2b, part 1 (generic): **the tower twins' records as run shapes**, the
"every recorded op fits and parses" twin of `RDTw`'s length bound.

A record has RUN SHAPE `rs` at `L` (`ShR L rs ops`) when every operation hashes at most `L` bytes and the operations
are absorbs and positive squeeze runs whose lengths, in order, are `rs` (a step list `Z` with `stpsOps Z = ops`,
`sqLs Z = rs`). A record is a PREFIX of the shape `rs` (`PfxR L rs ops`) when it has the run shape of a prefix of `rs`:
a refused rung stops between two runs, never inside one.

* **`stpOK_sqLs`**: a step list whose runs are a prefix of `ns` is well stepped under any rule that reads `ns` from
  the counter (`Link.wRuns d ns`); with `ShR`'s lengths, `hpar` and `hfit` at the tower rule follow (part 3, at S);
* the combinators: `FullR A rs` (the twin `A` always records the whole shape `rs`), `OkR A rs P` (on a `some` value
  the record is the whole shape and the value meets `P`; on any value it is a prefix of it): `fullR_wBind`,
  `fullR_wRet`, `fullR_wLift`, `fullR_wOps`, `okR_wRetNone`, `okR_wRetSome`, `okR_wOGuard`, **`okR_bind`**,
  `okR_wOBind`, `okR_wBindF`, `okR_of_fullR`;
* the primitives: `fullR_sq` (`[1]`), `fullR_ab` (`[]`), `fullR_chFp2`, `fullR_drawField`, `okR_adv` (`[1]`),
  **`okR_fold`** (`|ms|` unit runs), **`idx_rec`** (the index loop records ONE run of `idxN` squeezes, and returns
  `rem` positions), **`okR_chIdx`** (`[idxN n n]`, `n` positions), **`draws_rec`** (with zero draws allowed: the label
  absorb, then ONE run of `1 + 2·|gens|` squeezes; every draw succeeds).

No probability bound; the constant does not move. No premise carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `[sq, ab, sq, sq]` has the run shape `[1, 2]` at `L = 64`
(`fx_shR`); failure control: at `L = 46` a squeeze does not fit (`fx_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDTw
import ZK60Formal.Lib.SegmentRun.JTowerSound.FitJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep

/-! ## 1. Run shapes -/

section Sh

/-- The squeeze-run lengths of a step list, in order. -/
def sqLs : List Link.Stp → List ℕ
  | [] => []
  | .ab _ _ :: Z => sqLs Z
  | .sq n :: Z => n :: sqLs Z

theorem sqLs_append : ∀ a b : List Link.Stp, sqLs (a ++ b) = sqLs a ++ sqLs b
  | [], _ => rfl
  | .ab _ _ :: a, b => sqLs_append a b
  | .sq n :: a, b => by
    show n :: sqLs (a ++ b) = n :: (sqLs a ++ sqLs b)
    rw [sqLs_append a b]

variable (L : ℕ)

/-- **Run shape**: every operation within `L` bytes; absorbs and positive squeeze runs of lengths `rs`, in order. -/
def ShR (rs : List ℕ) (ops : List Op) : Prop :=
  (∀ op ∈ ops, op.len ≤ L) ∧ (∀ n ∈ rs, 0 < n) ∧ ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ sqLs Z = rs

/-- **Prefix of a run shape**: the run shape of a prefix of `rs`. -/
def PfxR (rs : List ℕ) (ops : List Op) : Prop := ∃ r, r <+: rs ∧ ShR L r ops

theorem shR_nil : ShR L [] [] := ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
  [], rfl, rfl⟩

theorem shR_append {a b : List ℕ} {x y : List Op} (ha : ShR L a x) (hb : ShR L b y) : ShR L (a ++ b) (x ++ y) := by
  obtain ⟨hx, pa, Za, hZa, hsa⟩ := ha
  obtain ⟨hy, pb, Zb, hZb, hsb⟩ := hb
  refine ⟨fun op h => ?_, fun n h => ?_, Za ++ Zb, by rw [Link.stpsOps_append, hZa, hZb], by
    rw [sqLs_append, hsa, hsb]⟩
  · rcases List.mem_append.mp h with h | h
    · exact hx op h
    · exact hy op h
  · rcases List.mem_append.mp h with h | h
    · exact pa n h
    · exact pb n h

theorem shR_ab (l x : List UInt8) (h : 48 + l.length + x.length ≤ L) : ShR L [] [.absorb l x] :=
  ⟨fun op hop => by rw [List.mem_singleton.mp hop]; exact h, fun _ h => absurd h List.not_mem_nil,
    [.ab l x], rfl, rfl⟩

/-- Absorbs only, each within `L` bytes. -/
theorem shR_abs : ∀ ops : List Op, (∀ op ∈ ops, ∃ l x, op = .absorb l x) → (∀ op ∈ ops, op.len ≤ L) → ShR L [] ops
  | [], _, _ => shR_nil L
  | op :: ops, ha, hl => by
    obtain ⟨l, x, rfl⟩ := ha op List.mem_cons_self
    exact shR_append L (a := []) (b := []) (x := [.absorb l x]) (shR_ab L l x (hl _ List.mem_cons_self))
      (shR_abs ops (fun o h => ha o (List.mem_cons_of_mem _ h)) (fun o h => hl o (List.mem_cons_of_mem _ h)))

theorem shR_sq (n : ℕ) (hn : 0 < n) (hL : 47 ≤ L) : ShR L [n] (List.replicate n .squeeze) := by
  refine ⟨fun op hop => ?_, fun m hm => by rw [List.mem_singleton.mp hm]; exact hn, [.sq n], ?_, rfl⟩
  · rw [List.eq_of_mem_replicate hop]
    exact hL
  · show (List.replicate n Op.squeeze) ++ [] = _
    rw [List.append_nil]

theorem pfxR_of_shR {rs : List ℕ} {x : List Op} (h : ShR L rs x) : PfxR L rs x := ⟨rs, List.prefix_refl rs, h⟩

theorem pfxR_nil (rs : List ℕ) : PfxR L rs [] := ⟨[], List.nil_prefix, shR_nil L⟩

theorem pfxR_append {a b : List ℕ} {x y : List Op} (ha : ShR L a x) (hb : PfxR L b y) : PfxR L (a ++ b) (x ++ y) := by
  obtain ⟨r, hr, hs⟩ := hb
  exact ⟨a ++ r, (List.prefix_append_right_inj a).mpr hr, shR_append L ha hs⟩

theorem pfxR_ext {a : List ℕ} (b : List ℕ) {x : List Op} (h : PfxR L a x) : PfxR L (a ++ b) x := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨r, hr.trans (List.prefix_append a b), hs⟩

/-- The squeeze runs of a step list sum to at most its operation count. -/
theorem sqLs_sum_le : ∀ Z : List Link.Stp, (sqLs Z).sum ≤ (Link.stpsOps Z).length
  | [] => le_rfl
  | .ab _ _ :: Z => by
    rw [Link.stpsOps_cons, List.length_append]
    exact (sqLs_sum_le Z).trans (Nat.le_add_left _ _)
  | .sq n :: Z => by
    rw [Link.stpsOps_cons, List.length_append]
    show n + (sqLs Z).sum ≤ (Link.Stp.sq n).ops.length + _
    rw [show (Link.Stp.sq n).ops.length = n from List.length_replicate]
    exact Nat.add_le_add_left (sqLs_sum_le Z) n

/-- **A step list whose runs are a prefix of `ns` is well stepped under a rule that reads `ns`** from the counter
`c` (at `d` in the run list), when the rule agrees with `wRuns d ns` over the record's squeezes. -/
theorem stpOK_sqLs (W : UInt64 → ℕ) : ∀ (Z : List Link.Stp) (c d : ℕ) (ns : List ℕ), sqLs Z <+: ns →
    (∀ n ∈ sqLs Z, 0 < n) →
    (∀ i, i ≤ (sqLs Z).sum → W (UInt64.ofNat (c + i)) = Link.wRuns d ns (d + i)) →
    Link.StpOK W (UInt64.ofNat c) Z
  | [], _, _, _, _, _, _ => trivial
  | .ab _ _ :: Z, c, d, ns, hp, hpos, hW => stpOK_sqLs W Z c d ns hp hpos hW
  | .sq n :: Z, c, d, ns, hp, hpos, hW => by
    obtain ⟨t, ht⟩ := hp
    have hsq : sqLs (.sq n :: Z) = n :: sqLs Z := rfl
    rw [hsq] at ht hpos hW
    have hn : 0 < n := hpos n List.mem_cons_self
    subst ht
    refine ⟨?_, hn, ?_⟩
    · have h := hW 0 (Nat.zero_le _)
      rw [Nat.add_zero, Nat.add_zero] at h
      rw [h, List.cons_append]
      simp [Link.wRuns]
    · rw [Link.u64_ofNat_add]
      refine stpOK_sqLs W Z (c + n) (d + n) (sqLs Z ++ t) (List.prefix_append _ _)
        (fun m hm => hpos m (List.mem_cons_of_mem _ hm)) (fun i hi => ?_)
      have h := hW (n + i) (by rw [List.sum_cons]; omega)
      rw [show c + (n + i) = c + n + i by omega, List.cons_append,
        JTower.wRuns_cons_ne _ _ _ _ (by omega), show d + (n + i) = d + n + i by omega] at h
      exact h

/-- **Run shape gives the parse**: a record of the run shape of a prefix of `ns` parses under a rule that reads
`ns` from counter `0`. -/
theorem stpOK_of_pfxR (W : UInt64 → ℕ) (ns : List ℕ) (ops : List Op) (h : PfxR L ns ops)
    (hW : ∀ i, i ≤ ops.length → W (UInt64.ofNat i) = Link.wRuns 0 ns i) :
    ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK W 0 Z := by
  obtain ⟨r, hr, -, hpos, Z, hZ, hs⟩ := h
  refine ⟨Z, hZ, ?_⟩
  have := stpOK_sqLs W Z 0 0 ns (by rw [hs]; exact hr) (by rw [hs]; exact hpos) (fun i hi => by
    simp only [Nat.zero_add]
    exact hW i (hi.trans (hZ ▸ sqLs_sum_le Z)))
  exact this

end Sh

/-! ## 2. The twin combinators -/

section W

variable (L : ℕ) {α β : Type}

theorem run_wBind (A : OC (QB L) Dig (α × List Op)) (k : α → OC (QB L) Dig (β × List Op)) (G : QB L → Dig) :
    (wBind A k).run G = (((k (A.run G).1).run G).1, (A.run G).2 ++ ((k (A.run G).1).run G).2) := by
  unfold wBind
  simp only [OC.run_bind]
  rfl

/-- **The twin `A` always records the whole run shape `rs`.** -/
def FullR (A : OC (QB L) Dig (α × List Op)) (rs : List ℕ) : Prop := ∀ G : QB L → Dig, ShR L rs (A.run G).2

/-- **On a `some` value the twin recorded the whole shape and the value meets `P`; on any value a prefix of it.** -/
def OkR (A : OC (QB L) Dig (Option α × List Op)) (rs : List ℕ) (P : α → Prop) : Prop :=
  ∀ G : QB L → Dig, (∀ a, (A.run G).1 = some a → P a ∧ ShR L rs (A.run G).2) ∧ PfxR L rs (A.run G).2

theorem fullR_wBind {A : OC (QB L) Dig (α × List Op)} {k : α → OC (QB L) Dig (β × List Op)} {a b : List ℕ}
    (hA : FullR L A a) (hk : ∀ x, FullR L (k x) b) : FullR L (wBind A k) (a ++ b) := fun G => by
  rw [run_wBind]
  exact shR_append L (hA G) (hk _ G)

theorem fullR_wRet (x : α) : FullR L (wRet (I := QB L) (O := Dig) x) [] := fun _ => shR_nil L

theorem fullR_wLift (A : OC (QB L) Dig α) : FullR L (wLift A) [] := fun G => by
  unfold wLift
  rw [OC.run_bind]
  exact shR_nil L

theorem fullR_wOps (t : Tr) (ops : List Op) {rs : List ℕ} (h : ShR L rs ops) : FullR L (wOps (L := L) t ops) rs :=
  fun G => by
    unfold wOps
    rw [OC.run_bind]
    exact h

theorem okR_wRetNone (rs : List ℕ) (P : α → Prop) : OkR L (wRet (I := QB L) (O := Dig) (none : Option α)) rs P :=
  fun _ => ⟨(fun _ h => by cases h), pfxR_nil L rs⟩

theorem okR_wRetSome (x : α) (P : α → Prop) (hP : P x) : OkR L (wRet (I := QB L) (O := Dig) (some x)) [] P :=
  fun _ => ⟨fun a h => by
    cases h
    exact ⟨hP, shR_nil L⟩, pfxR_nil L []⟩

theorem okR_wOGuard (p : Prop) [Decidable p] {k : OC (QB L) Dig (Option β × List Op)} {rs : List ℕ}
    {P : β → Prop} (hk : p → OkR L k rs P) : OkR L (wOGuard p k) rs P := by
  unfold wOGuard
  split_ifs with hp
  · exact hk hp
  · exact okR_wRetNone L rs P

/-- **Sequencing at an option value** (the form of `wOBind` and of the fold's match). -/
theorem okR_bind {A : OC (QB L) Dig (Option α × List Op)} {k : Option α → OC (QB L) Dig (Option β × List Op)}
    {a b : List ℕ} {Q : α → Prop} {P : β → Prop} (hA : OkR L A a Q) (hk : ∀ x, Q x → OkR L (k (some x)) b P)
    (hn : ∀ G, (k none).run G = (none, [])) : OkR L (wBind A k) (a ++ b) P := fun G => by
  rw [run_wBind]
  obtain ⟨hs, hp⟩ := hA G
  generalize hr : A.run G = r at hs hp
  rcases r with ⟨_ | x, rec⟩
  · rw [hn G]
    refine ⟨(fun _ h => by cases h), ?_⟩
    rw [List.append_nil]
    exact pfxR_ext L b hp
  · obtain ⟨hQ, hsh⟩ := hs x rfl
    obtain ⟨hs2, hp2⟩ := hk x hQ G
    exact ⟨fun c hc => ⟨(hs2 c hc).1, shR_append L hsh (hs2 c hc).2⟩, pfxR_append L hsh hp2⟩

theorem okR_wOBind {A : OC (QB L) Dig (Option α × List Op)} {k : α → OC (QB L) Dig (Option β × List Op)}
    {a b : List ℕ} {Q : α → Prop} {P : β → Prop} (hA : OkR L A a Q) (hk : ∀ x, Q x → OkR L (k x) b P) :
    OkR L (wOBind A k) (a ++ b) P := by
  unfold wOBind
  exact okR_bind L hA (fun x hx => hk x hx) (fun _ => rfl)

theorem okR_wBindF {A : OC (QB L) Dig (α × List Op)} {k : α → OC (QB L) Dig (Option β × List Op)}
    {a b : List ℕ} {P : β → Prop} (hA : FullR L A a) (hk : ∀ x, OkR L (k x) b P) :
    OkR L (wBind A k) (a ++ b) P := fun G => by
  rw [run_wBind]
  obtain ⟨hs2, hp2⟩ := hk (A.run G).1 G
  exact ⟨fun c hc => ⟨(hs2 c hc).1, shR_append L (hA G) (hs2 c hc).2⟩, pfxR_append L (hA G) hp2⟩

theorem okR_of_fullR {A : OC (QB L) Dig (Option α × List Op)} {rs : List ℕ} {P : α → Prop} (h : FullR L A rs)
    (hP : ∀ G a, (A.run G).1 = some a → P a) : OkR L A rs P :=
  fun G => ⟨fun a ha => ⟨hP G a ha, h G⟩, pfxR_of_shR L (h G)⟩

theorem okR_congr {A : OC (QB L) Dig (Option α × List Op)} {rs rs' : List ℕ} {P : α → Prop} (h : OkR L A rs P)
    (e : rs = rs') : OkR L A rs' P := e ▸ h

theorem fullR_congr {A : OC (QB L) Dig (α × List Op)} {rs rs' : List ℕ} (h : FullR L A rs) (e : rs = rs') :
    FullR L A rs' := e ▸ h

theorem okR_weak {A : OC (QB L) Dig (Option α × List Op)} {rs : List ℕ} {P P' : α → Prop} (h : OkR L A rs P)
    (hP : ∀ a, P a → P' a) : OkR L A rs P' :=
  fun G => ⟨fun a ha => ⟨hP a ((h G).1 a ha).1, ((h G).1 a ha).2⟩, (h G).2⟩

end W

/-! ## 3. The primitives -/

section Prim

variable (L : ℕ) (hL : 65536 ≤ L)

theorem run_sq (t : Tr) (G : QB L → Dig) : (jcSqOCT (L := L) t).run G = ((jcSqOC t).run G, [.squeeze]) := by
  unfold jcSqOCT
  rw [OC.run_bind]
  rfl

include hL in
theorem fullR_sq (t : Tr) : FullR L (jcSqOCT (L := L) t) [1] := fun G => by
  rw [run_sq]
  exact shR_sq L 1 Nat.one_pos (by omega)

theorem fullR_ab (t : Tr) (l x : List UInt8) (h : 48 + l.length + x.length ≤ L) :
    FullR L (jcAbOCT (L := L) t l x) [] :=
  fullR_wOps L t _ (shR_ab L l x h)

include hL in
theorem fullR_chFp2 (t : Tr) : FullR L (jcChFp2OCT (L := L) t) [1] :=
  fullR_congr L (fullR_wBind L (b := []) (fullR_sq L hL t) (fun _ => fullR_wRet L _)) rfl

include hL in
theorem fullR_drawField (t : Tr) (z : Bool) : FullR L (jcDrawFieldOCT (L := L) t z) [1] :=
  fullR_congr L (fullR_wBind L (b := []) (fullR_sq L hL t) (fun _ => fullR_wRet L _)) rfl

/-- With zero draws allowed every field draw succeeds. -/
theorem drawField_some (t : Tr) (G : QB L → Dig) :
    ∃ v, ((jcDrawFieldOCT (L := L) t true).run G).1 = some v := by
  unfold jcDrawFieldOCT
  rw [run_wBind]
  exact ⟨_, rfl⟩

include hL in
theorem okR_adv (m : Fp2 × Fp2) (target : Fp2) (t : Tr) :
    OkR L (jcAdvanceOCT (L := L) m target t) [1] (fun _ => True) := by
  unfold jcAdvanceOCT
  split
  · refine okR_of_fullR L (fullR_congr L (fullR_wBind L (a := []) (b := [1])
      (fullR_ab L t _ _ ?_) (fun _ => fullR_congr L (fullR_wBind L (b := []) (fullR_sq L hL _)
        (fun _ => fullR_wRet L _)) rfl)) rfl) (fun _ _ _ => trivial)
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, Fp2.toBytes_length]
    rw [show (ascii "b6b-source-fold-round").length = 21 by decide +kernel]
    omega
  · exact okR_wRetNone L _ _

include hL in
/-- **The fold rounds record `|ms|` unit runs** (a refused round stops after a whole run). -/
theorem okR_fold : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2),
    OkR L (jcFoldRoundsOCT (L := L) ms pt tgt t c) (List.replicate ms.length 1) (fun _ => True)
  | [], pt, tgt, t, c => okR_wRetSome L _ (fun _ => True) trivial
  | m :: ms, pt, tgt, t, c => by
    rw [jcFoldRoundsOCT, List.length_cons, List.replicate_succ]
    refine okR_bind L (a := [1]) (okR_adv L hL m tgt t) (fun x _ => ?_) (fun _ => rfl)
    obtain ⟨x, tgt', t'⟩ := x
    exact okR_fold ms _ _ _ _

/-- The index loop's squeeze count. -/
def idxN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, rem => if rem = 0 then 0 else if rem ≤ 4 then 1 else 1 + idxN f (rem - 4)

theorem idxN_pos (n : ℕ) (hn : 0 < n) : 0 < idxN n n := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  show 0 < (if f + 1 = 0 then 0 else if f + 1 ≤ 4 then 1 else 1 + idxN f (f + 1 - 4))
  rw [if_neg (by omega)]
  split_ifs <;> omega

/-- **The index loop records ONE run of `idxN fuel rem` squeezes** and, with enough fuel, returns `rem` positions. -/
theorem idx_rec (bound : ℕ) (G : QB L → Dig) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    ((jcIdxLoopOCT (L := L) bound fuel t rem acc).run G).2 = List.replicate (idxN fuel rem) .squeeze
      ∧ (rem ≤ fuel → ((jcIdxLoopOCT (L := L) bound fuel t rem acc).run G).1.1.length = acc.length + rem)
  | 0, t, rem, acc => by
    refine ⟨rfl, fun h => ?_⟩
    have : rem = 0 := by omega
    subst this
    rfl
  | fuel + 1, t, rem, acc => by
    rw [jcIdxLoopOCT]
    by_cases h0 : rem = 0
    · subst h0
      simp only [↓reduceIte]
      exact ⟨by simp [idxN]; rfl, fun _ => rfl⟩
    · simp only [h0, ↓reduceIte]
      rw [run_wBind, run_sq]
      by_cases h4 : rem ≤ 4
      · simp only [h4, ↓reduceIte]
        refine ⟨by simp [idxN, h0, h4]; rfl, fun _ => ?_⟩
        show (acc ++ _).length = _
        simp [chunks8]
        omega
      · simp only [h4, ↓reduceIte]
        obtain ⟨ih1, ih2⟩ := idx_rec bound G fuel ((jcSqOC t).run G).2 (rem - 4)
          (acc ++ (chunks8 ((jcSqOC t).run G).1).map (fun c => leNat c &&& (bound - 1)))
        refine ⟨?_, fun hf => ?_⟩
        · rw [ih1]
          simp only [idxN, h0, h4, ↓reduceIte]
          rw [Nat.add_comm 1, List.replicate_succ]
          rfl
        · rw [ih2 (by omega)]
          simp [chunks8]
          omega

include hL in
/-- **The challenge indices record ONE run of `idxN n n` squeezes and return `n` positions** (`0 < n`). -/
theorem okR_chIdx (t : Tr) (n bound : ℕ) (hn : 0 < n) :
    OkR L (jcChIdxOCT (L := L) t n bound) [idxN n n] (fun r => r.1.length = n) := by
  unfold jcChIdxOCT
  split_ifs
  · intro G
    rw [run_wBind]
    obtain ⟨h1, h2⟩ := idx_rec L bound G n t n []
    have hs : ShR L [idxN n n] (((jcIdxLoopOCT (L := L) bound n t n []).run G).2 ++ []) := by
      rw [h1, List.append_nil]
      exact shR_sq L _ (idxN_pos n hn) (by omega)
    refine ⟨fun a ha => ⟨?_, hs⟩, pfxR_of_shR L hs⟩
    cases ha
    rw [h2 le_rfl]
    simp
  · exact okR_wRetNone L _ _

/-- One batching step with zero draws allowed: two squeezes, a `some` accumulator. -/
theorem drawStep_rec (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr) (g : ℕ × Fp2 × Fp2) (G : QB L → Dig) :
    ((jcDrawStepOCT (L := L) true (some (tg, ps, t)) g).run G).2 = List.replicate 2 .squeeze
      ∧ ∃ v, ((jcDrawStepOCT (L := L) true (some (tg, ps, t)) g).run G).1 = some v := by
  unfold jcDrawStepOCT
  rw [run_wBind]
  obtain ⟨v1, h1⟩ := drawField_some L t G
  rw [h1]
  obtain ⟨a, t1⟩ := v1
  dsimp only
  rw [run_wBind]
  obtain ⟨v2, h2⟩ := drawField_some L t1 G
  rw [h2]
  obtain ⟨u, t2⟩ := v2
  have e1 : ((jcDrawFieldOCT (L := L) t true).run G).2 = [.squeeze] := by
    unfold jcDrawFieldOCT
    rw [run_wBind, run_sq]
    rfl
  have e2 : ((jcDrawFieldOCT (L := L) t1 true).run G).2 = [.squeeze] := by
    unfold jcDrawFieldOCT
    rw [run_wBind, run_sq]
    rfl
  exact ⟨by rw [e1, e2]; rfl, _, rfl⟩

/-- The batching fold with zero draws allowed: `2·|gs|` squeezes, a `some` accumulator. -/
theorem drawFold_rec (G : QB L → Dig) : ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr),
    ((jcDrawFoldOCT (L := L) true (some (tg, ps, t)) gs).run G).2 = List.replicate (2 * gs.length) .squeeze
      ∧ ∃ v, ((jcDrawFoldOCT (L := L) true (some (tg, ps, t)) gs).run G).1 = some v
  | [], _, _, _ => ⟨rfl, _, rfl⟩
  | g :: gs, tg, ps, t => by
    rw [jcDrawFoldOCT, run_wBind]
    obtain ⟨h1, v, hv⟩ := drawStep_rec L tg ps t g G
    rw [h1]
    generalize hx : (jcDrawStepOCT (L := L) true (some (tg, ps, t)) g).run G = x at hv
    rcases x with ⟨_ | ⟨tg', ps', t'⟩, rec⟩
    · cases hv
    · dsimp only
      obtain ⟨h2, h3⟩ := drawFold_rec G gs tg' ps' t'
      refine ⟨?_, h3⟩
      rw [h2, ← List.replicate_add, List.length_cons]
      congr 1
      omega

/-- **The batching draws with zero draws allowed record the label absorb, then ONE run of `1 + 2·|gens|`
squeezes.** -/
theorem draws_rec (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (G : QB L → Dig) :
    ((jcDrawsOCT (L := L) t label target gens true).run G).2
      = .absorb label (ascii "scalar,ordered-source-and-u") :: List.replicate (1 + 2 * gens.length) .squeeze := by
  unfold jcDrawsOCT
  rw [run_wBind]
  have e0 : ((jcAbOCT (L := L) t label (ascii "scalar,ordered-source-and-u")).run G).2
      = [.absorb label (ascii "scalar,ordered-source-and-u")] := by
    unfold jcAbOCT wOps
    rw [OC.run_bind]
    rfl
  rw [e0, run_wBind]
  obtain ⟨v1, h1⟩ := drawField_some L ((jcAbOCT (L := L) t label (ascii "scalar,ordered-source-and-u")).run G).1 G
  have e1 : ((jcDrawFieldOCT (L := L) ((jcAbOCT (L := L) t label (ascii "scalar,ordered-source-and-u")).run G).1
      true).run G).2 = [.squeeze] := by
    unfold jcDrawFieldOCT
    rw [run_wBind, run_sq]
    rfl
  rw [e1, h1]
  obtain ⟨sc, t2⟩ := v1
  dsimp only
  rw [run_wBind]
  obtain ⟨h2, -⟩ := drawFold_rec L G gens (target.mul sc) [] t2
  rw [h2]
  show [_] ++ ([Op.squeeze] ++ (List.replicate (2 * gens.length) Op.squeeze ++ [])) = _
  rw [List.append_nil, Nat.add_comm, List.replicate_succ]
  rfl

include hL in
/-- **The batching draws with zero draws allowed have the run shape `[1 + 2·|gens|]`** (the label within `L`). -/
theorem okR_draws (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hl : 48 + label.length + 27 ≤ L) :
    OkR L (jcDrawsOCT (L := L) t label target gens true) [1 + 2 * gens.length] (fun _ => True) := by
  refine okR_of_fullR L (fun G => ?_) (fun _ _ _ => trivial)
  rw [draws_rec]
  have h := shR_append L (shR_ab L label (ascii "scalar,ordered-source-and-u")
    (by rw [show (ascii "scalar,ordered-source-and-u").length = 27 by decide +kernel]; exact hl))
    (shR_sq L (1 + 2 * gens.length) (by omega) (by omega))
  exact h

end Prim

/-! ## Non-vacuity -/

section NonVac

theorem fx_shR : ShR 64 [1, 2] [.squeeze, .absorb [] [], .squeeze, .squeeze] :=
  ⟨by decide, by decide, [.sq 1, .ab [] [], .sq 2], rfl, rfl⟩

/-- Failure control: at `L = 46` a squeeze (`47` bytes) does not fit, so the fit part of the shape is load-bearing. -/
theorem fx_fail : ¬ ShR 46 [1] [.squeeze] := fun h => absurd (h.1 .squeeze List.mem_cons_self) (by decide)

end NonVac

/-- Premise: the four-operation record has the run shape `[1, 2]` at `L`. Failure control: a squeeze does not fit
`L = 46`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := ShR n [1, 2] [.squeeze, .absorb [] [], .squeeze, .squeeze]
  honestAccepts _ := ¬ ShR 46 [1] [.squeeze]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(64 : ℕ), fx_shR, fx_fail⟩


end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA
