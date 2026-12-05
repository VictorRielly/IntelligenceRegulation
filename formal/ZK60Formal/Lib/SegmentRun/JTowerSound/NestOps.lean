/-
D102 step 7, lane J7 tower soundness, bridge B4 third piece (D63, profile J `w16b6j-dev-v1`): **the verifier's
operations on J's nested chain**, so that the block verifier's transcript can be read as the chain `first_fs_nest`
(`FirstNest.lean`) bounds.

`ExecSumcheckFS.lean`'s `opTrace_chainFrom` shows that a run of transcript operations (`runOps`) is the ONE-transcript
chain `chainEnc key domain`; `LinkW16Parse.lean`'s `flatMap_stpHeads` shows that the step heads of such a run, expanded
by the code's steps, are its items. Here both are restated on the NESTED chain `nestEncB` (`B6bFirstChain.lean`),
whose items carry their transcript's key, read through `toTK` (keyed labels, per-key counter offsets) and expanded by
`stepsK`:

* `keyT`, `keyE`, `toTK_std`: a `std` item of the transcript keyed `k` reads as its code item with `keyBytes k`
  before an absorb's label and the counter offset `off k` added to a squeeze's counter;
* `liftN` (`liftN_cons_fit`, `liftN_append`, `liftN_val`): the `std` items of a list of code items under one key;
* **`runOps_nest`**: for any run of operations of a transcript keyed `k` whose state is the chain's last digest, the
  transcript's state after the run is the chain's last digest after the run's `std` items, AND the chain's new
  entries, read through `toTK`, are the executable trace (`opTrace`) read through `keyE`;
* `stepsK_items_ab`, `stepsK_items_sq`, `stepsK_items_rk`, `nHeads`, **`flatMap_nHeads`**, **`nHeads_items`**: the
  step heads of a run (`Link.stpHeads`), expanded by `stepsK`, are the run's `std` items, whenever the run's widths are
  `W` read at the offset counters (`Link.StpOK (fun c => W (c + off k))`);
* **`runSteps_nest`**: the two together: hashing the expanded heads of a run IS the executable run, state and trace.

Every lemma holds for every rekey predicate `R`, offsets `off`, widths `W`, oracle `G`.

**Not here.** The block verifier's own operations (the header, J's root operations, the slots, `M`, the bind's
absorbs and draws, the hand-offs, the first rung's rounds) and their widths; the inclusion of `evFirstSrc`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstNest
import ZK60Formal.LinkW16Parse

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB keyBytes contN absorb_std squeeze_std)

/-! ## 1. Keyed code items -/

/-- **A code item of the transcript keyed `k`, as `toTK` reads it**: `keyBytes k` before an absorb's label, the offset
`off k` added to a squeeze's counter. -/
def keyT (k : Option Dig) (off : Option Dig → UInt64) : TItem → TItem
  | .absorb l x => .absorb (keyBytes k ++ l) x
  | .squeeze c => .squeeze (c + off k)

/-- A trace entry of the transcript keyed `k`, read as `toTK` reads it. -/
def keyE (k : Option Dig) (off : Option Dig → UInt64) (e : TItem × Dig) : TItem × Dig := (keyT k off e.1, e.2)

section Lift

variable (R : List UInt8 → Bool) (L : ℕ)

/-- `toTK` on a `std` item is `keyT`. -/
theorem toTK_std (off : Option Dig → UInt64) (k : Option Dig) (it : TItem) (h : NIt.Fits R L (.std k it)) :
    toTK R L off ⟨.std k it, h⟩ = keyT k off it := by
  cases it <;> rfl

/-- **The `std` items of the transcript keyed `k`** (each code item that fits; all of them on a fitting list). -/
noncomputable def liftN (k : Option Dig) : List TItem → List (NItB R L)
  | [] => []
  | it :: its =>
    haveI := Classical.propDecidable (NIt.Fits R L (.std k it))
    if h : NIt.Fits R L (.std k it) then ⟨.std k it, h⟩ :: liftN k its else liftN k its

theorem liftN_cons_fit (k : Option Dig) (it : TItem) (its : List TItem) (h : NIt.Fits R L (.std k it)) :
    liftN R L k (it :: its) = ⟨.std k it, h⟩ :: liftN R L k its := by
  rw [liftN, dif_pos h]

theorem liftN_append (k : Option Dig) : ∀ (a b : List TItem), (∀ it ∈ a, NIt.Fits R L (.std k it)) →
    liftN R L k (a ++ b) = liftN R L k a ++ liftN R L k b
  | [], _, _ => rfl
  | it :: a, b, h => by
    rw [List.cons_append, liftN_cons_fit R L k it _ (h it List.mem_cons_self),
      liftN_cons_fit R L k it _ (h it List.mem_cons_self),
      liftN_append k a b (fun i hi => h i (List.mem_cons_of_mem _ hi)), List.cons_append]

theorem liftN_val (k : Option Dig) : ∀ its : List TItem, (∀ it ∈ its, NIt.Fits R L (.std k it)) →
    (liftN R L k its).map Subtype.val = its.map (NIt.std k)
  | [], _ => rfl
  | it :: its, h => by
    rw [liftN_cons_fit R L k it its (h it List.mem_cons_self), List.map_cons, List.map_cons,
      liftN_val k its (fun i hi => h i (List.mem_cons_of_mem _ hi))]

/-- A squeeze that fits under a key fits at every counter (its length does not depend on the counter). -/
theorem fits_sq (k : Option Dig) (c c' : UInt64) (h : NIt.Fits R L (.std k (.squeeze c))) :
    NIt.Fits R L (.std k (.squeeze c')) :=
  ⟨trivial, h.2.1, fun h => h⟩

end Lift

/-! ## 2. A run of operations on the nested chain -/

section Run

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key0 : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)

/-- **A run of operations of the transcript keyed `k` is the nest chain's `std` items**: from a state that is the
chain's last digest, the run's state is the chain's last digest after the run's items, and the chain's new entries,
read through `toTK`, are the executable trace read through `keyE`. -/
theorem runOps_nest : ∀ (ops : List Op) (t : Tr) (k : Option Dig) (c : UInt64) (τ : List (NItB R L × Dig)),
    t.key = k → t.counter = c → (∀ it ∈ opItems c ops, NIt.Fits R L (.std k it)) →
    t.state = (nestEncB R key0 domain hs L hL).lastD G τ →
    (runOps (liftH G) t ops).state
        = (nestEncB R key0 domain hs L hL).lastD G
            ((nestEncB R key0 domain hs L hL).chainFrom G τ (liftN R L k (opItems c ops)))
      ∧ (((nestEncB R key0 domain hs L hL).chainFrom G τ (liftN R L k (opItems c ops))).drop τ.length).map
            (toTE (toTK R L off))
        = (opTrace (liftH G) t ops).map (keyE k off)
  | [], t, k, c, τ, _, _, _, ht => by
    refine ⟨ht, ?_⟩
    simp [ZK60.Exec.opItems, liftN, ChainEnc.chainFrom, opTrace]
  | .absorb l x :: ops, t, k, c, τ, hk, hc, hf, ht => by
    subst hk hc
    have h0 : NIt.Fits R L (.std t.key (.absorb l x)) := hf _ (by simp [ZK60.Exec.opItems])
    have h1 := absorb_std R key0 domain hs L hL G τ t ht l x h0
    obtain ⟨ih1, ih2⟩ := runOps_nest ops (t.absorb (liftH G) l x) t.key t.counter
      ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩]) rfl rfl
      (fun it hit => hf it (by simp only [ZK60.Exec.opItems]; exact List.mem_cons_of_mem _ hit)) h1
    have e : (nestEncB R key0 domain hs L hL).chainFrom G τ (liftN R L t.key (opItems t.counter (.absorb l x :: ops)))
        = (nestEncB R key0 domain hs L hL).chainFrom G ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩])
            (liftN R L t.key (opItems t.counter ops)) := by
      rw [show opItems t.counter (Op.absorb l x :: ops) = .absorb l x :: opItems t.counter ops from rfl,
        liftN_cons_fit R L t.key _ _ h0]
      rfl
    have e2 : (nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩]
        = τ ++ [(⟨_, h0⟩, G ((nestEncB R key0 domain hs L hL).link ((nestEncB R key0 domain hs L hL).lastD G τ)
          ⟨_, h0⟩))] := rfl
    have hd : (nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩]
        = τ ++ [(⟨_, h0⟩, (t.absorb (liftH G) l x).state)] := by
      rw [h1, e2, ChainEnc.lastD_snoc]
    rw [e]
    refine ⟨ih1, ?_⟩
    obtain ⟨ext, hext, -⟩ := (nestEncB R key0 domain hs L hL).chainFrom_eq_append G
      (liftN R L t.key (opItems t.counter ops)) ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩])
    rw [hext, hd] at ih2 ⊢
    rw [List.drop_left' rfl] at ih2
    rw [List.append_assoc, List.drop_left' rfl, List.singleton_append, List.map_cons, ih2]
    rfl
  | .squeeze :: ops, t, k, c, τ, hk, hc, hf, ht => by
    subst hk hc
    have h0 : NIt.Fits R L (.std t.key (.squeeze t.counter)) := hf _ (by simp [ZK60.Exec.opItems])
    have h1 := squeeze_std R key0 domain hs L hL G τ t ht h0
    obtain ⟨ih1, ih2⟩ := runOps_nest ops (t.squeeze (liftH G)).2 t.key (t.counter + 1)
      ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩]) rfl rfl
      (fun it hit => hf it (by simp only [ZK60.Exec.opItems]; exact List.mem_cons_of_mem _ hit)) h1
    have e : (nestEncB R key0 domain hs L hL).chainFrom G τ (liftN R L t.key (opItems t.counter (.squeeze :: ops)))
        = (nestEncB R key0 domain hs L hL).chainFrom G ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩])
            (liftN R L t.key (opItems (t.counter + 1) ops)) := by
      rw [show opItems t.counter (Op.squeeze :: ops) = .squeeze t.counter :: opItems (t.counter + 1) ops from rfl,
        liftN_cons_fit R L t.key _ _ h0]
      rfl
    have e2 : (nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩]
        = τ ++ [(⟨_, h0⟩, G ((nestEncB R key0 domain hs L hL).link ((nestEncB R key0 domain hs L hL).lastD G τ)
          ⟨_, h0⟩))] := rfl
    have hd : (nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩]
        = τ ++ [(⟨_, h0⟩, (t.squeeze (liftH G)).1)] := by
      rw [h1, e2, ChainEnc.lastD_snoc]
    rw [e]
    refine ⟨ih1, ?_⟩
    obtain ⟨ext, hext, -⟩ := (nestEncB R key0 domain hs L hL).chainFrom_eq_append G
      (liftN R L t.key (opItems (t.counter + 1) ops)) ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, h0⟩])
    rw [hext, hd] at ih2 ⊢
    rw [List.drop_left' rfl] at ih2
    rw [List.append_assoc, List.drop_left' rfl, List.singleton_append, List.map_cons, ih2]
    rfl

end Run

/-! ## 3. A run's step heads, expanded by `stepsK` -/

section Heads

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- An absorb's step is itself. -/
theorem stepsK_items_ab (k : Option Dig) (l x : List UInt8) (h : NIt.Fits R L (.std k (.absorb l x))) :
    (stepsK R L off W hW hW64).items ⟨.std k (.absorb l x), h⟩ = [⟨.std k (.absorb l x), h⟩] := by
  simp [Steps.items, stepsK, toTK, tWd, stepItem]

/-- A hand-off's step is itself. -/
theorem stepsK_items_rk (k : Option Dig) (prev : Dig) (l : List UInt8) (h : NIt.Fits R L (.rekey k prev l)) :
    (stepsK R L off W hW hW64).items ⟨.rekey k prev l, h⟩ = [⟨.rekey k prev l, h⟩] := by
  simp [Steps.items, stepsK, toTK, tWd, stepItem]

/-- **A squeeze's step is the run of `W (c + off k)` squeezes from `c`**, under its key. -/
theorem stepsK_items_sq (k : Option Dig) (c : UInt64) (h : NIt.Fits R L (.std k (.squeeze c))) :
    ((stepsK R L off W hW hW64).items ⟨.std k (.squeeze c), h⟩).map Subtype.val
      = (opItems c (List.replicate (W (c + off k)) Op.squeeze)).map (NIt.std k) := by
  rw [Link.opItems_replicate]
  simp only [Steps.items, stepsK, toTK, tWd, List.map_map]
  refine List.map_congr_left (fun j _ => ?_)
  cases j with
  | zero =>
    show NIt.std k (.squeeze c) = NIt.std k (.squeeze (c + UInt64.ofNat 0))
    rw [Link.u64_add_ofNat_zero]
  | succ j =>
    show NIt.std k (.squeeze (c + 1 + UInt64.ofNat j)) = NIt.std k (.squeeze (c + UInt64.ofNat (j + 1)))
    rw [Link.u64_add_succ]

/-- **The nest heads of a run of steps** of the transcript keyed `k` from counter `c`: an absorb, or a run's first
squeeze. -/
noncomputable def nHeads (k : Option Dig) (c : UInt64) (ss : List Link.Stp) : List (NItB R L) :=
  liftN R L k (Link.stpHeads c ss)

/-- **The heads, expanded by `stepsK`, are the run's items**, when each run of `n` squeezes from counter `c` has
`W (c + off k) = n`. -/
theorem flatMap_nHeads (k : Option Dig) : ∀ (c : UInt64) (ss : List Link.Stp),
    Link.StpOK (fun c' => W (c' + off k)) c ss → (∀ it ∈ Link.stpHeads c ss, NIt.Fits R L (.std k it)) →
    ((nHeads R L k c ss).flatMap (stepsK R L off W hW hW64).items).map Subtype.val
      = (opItems c (Link.stpsOps ss)).map (NIt.std k)
  | _, [], _, _ => rfl
  | c, .ab l x :: ss, hok, hfit => by
    have h0 : NIt.Fits R L (.std k (.absorb l x)) := hfit _ List.mem_cons_self
    have ih := flatMap_nHeads k c ss hok (fun it hit => hfit it (List.mem_cons_of_mem _ hit))
    unfold nHeads at ih ⊢
    rw [Link.stpHeads, liftN_cons_fit R L k _ _ h0, List.flatMap_cons, List.map_append,
      stepsK_items_ab R L off W hW hW64 k l x h0, ih, Link.stpsOps_cons]
    rfl
  | c, .sq n :: ss, hok, hfit => by
    obtain ⟨hWc, hn, hok'⟩ := hok
    have h0 : NIt.Fits R L (.std k (.squeeze c)) := hfit _ List.mem_cons_self
    have ih := flatMap_nHeads k (c + UInt64.ofNat n) ss hok' (fun it hit => hfit it (List.mem_cons_of_mem _ hit))
    unfold nHeads at ih ⊢
    rw [Link.stpHeads, liftN_cons_fit R L k _ _ h0, List.flatMap_cons, List.map_append,
      stepsK_items_sq R L off W hW hW64 k c h0, ih, Link.stpsOps_cons, opItems_append, List.map_append]
    simp only at hWc
    rw [hWc]
    show _ = (opItems c (List.replicate n Op.squeeze)).map (NIt.std k)
      ++ (opItems (opsCtr c (List.replicate n Op.squeeze)) (Link.stpsOps ss)).map (NIt.std k)
    rw [Link.opsCtr_replicate]

/-- **The expanded heads ARE the run's `std` items** (as lists of nest items), when every item of the run fits. -/
theorem nHeads_items (k : Option Dig) (c : UInt64) (ss : List Link.Stp)
    (hok : Link.StpOK (fun c' => W (c' + off k)) c ss)
    (hfit : ∀ it ∈ opItems c (Link.stpsOps ss), NIt.Fits R L (.std k it)) :
    (nHeads R L k c ss).flatMap (stepsK R L off W hW hW64).items = liftN R L k (opItems c (Link.stpsOps ss)) := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  rw [flatMap_nHeads R L off W hW hW64 k c ss hok
    (fun it hit => hfit it (Link.stpHeads_mem _ c ss hok it hit)), liftN_val R L k _ hfit]

end Heads

/-! ## 4. Hashing a run's heads is the executable run -/

section Steps

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)

/-- **Hashing the expanded step heads of a run is the executable run**: from a transcript keyed `k` at counter `c`
whose state is the chain's last digest, the chain extended by the expanded heads `nHeads k c ss` ends at the run's
state, and its new entries, read through `toTK`, are the run's trace read through `keyE`. -/
theorem runSteps_nest (ss : List Link.Stp) (t : Tr) (k : Option Dig) (c : UInt64) (τ : List (NItB R L × Dig))
    (hk : t.key = k) (hc : t.counter = c) (hok : Link.StpOK (fun c' => W (c' + off k)) c ss)
    (hfit : ∀ it ∈ opItems c (Link.stpsOps ss), NIt.Fits R L (.std k it))
    (ht : t.state = (nestEncB R key0 domain hs L hL).lastD G τ) :
    (runOps (liftH G) t (Link.stpsOps ss)).state
        = (nestEncB R key0 domain hs L hL).lastD G ((nestEncB R key0 domain hs L hL).chainFrom G τ
            ((nHeads R L k c ss).flatMap (stepsK R L off W hW hW64).items))
      ∧ (((nestEncB R key0 domain hs L hL).chainFrom G τ
            ((nHeads R L k c ss).flatMap (stepsK R L off W hW hW64).items)).drop τ.length).map (toTE (toTK R L off))
        = (opTrace (liftH G) t (Link.stpsOps ss)).map (keyE k off) := by
  rw [nHeads_items R L off W hW hW64 k c ss hok hfit]
  exact runOps_nest R L off key0 domain hs hL G (Link.stpsOps ss) t k c τ hk hc hfit ht

end Steps

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.NestOps

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's run: an absorb, then a challenge of two squeezes (`L = 64`, no rekey labels). -/
def nvSs : List Link.Stp := [.ab [1] [2], .sq 2]

/-- The fixture's widths: `2` at counter `2^40`, `1` elsewhere. -/
def nvW (c : UInt64) : ℕ := if c = 2 ^ 40 then 2 else 1

/-- The component's non-vacuity (gate convention): the premises of `flatMap_nHeads`/`runSteps_nest` (the run's widths
at the offset counters, every head fitting) HOLD for a concrete run under a keyed transcript whose offset is `2^40`;
and on it the heads are two (an absorb and the challenge's first squeeze) while the run has three operations, the
keyed reading puts `keyBytes` before the absorb's label and the offset on the squeeze. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Link.StpOK (fun c' => nvW (c' + FirstNest.nvOff (some FirstNest.nvDig))) 0 nvSs
    ∧ ∀ it ∈ Link.stpHeads 0 nvSs, ZK60.B6b.TowerExec.NIt.Fits (fun _ => false) 64 (.std (some FirstNest.nvDig) it)
  honestAccepts _ := (Link.stpHeads 0 nvSs).length = 2 ∧ (Link.stpsOps nvSs).length = 3
    ∧ keyT (some FirstNest.nvDig) FirstNest.nvOff (.squeeze 0) = .squeeze (2 ^ 40)
    ∧ keyT none FirstNest.nvOff (.absorb [1] [2]) = .absorb [0, 1] [2]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ⟨⟨by decide, by norm_num, trivial⟩, fun it hit => ?_⟩, by decide, by decide, rfl, rfl⟩
  simp only [nvSs, Link.stpHeads, List.mem_cons, List.mem_nil_iff, or_false] at hit
  rcases hit with rfl | rfl
  · exact ⟨⟨by norm_num, by norm_num⟩, by simp [TItem.len], fun h => absurd h.1 (by decide)⟩
  · exact ⟨trivial, by simp [TItem.len], fun h => h⟩

end ZK60.Lib.SegmentRun.JTowerSound.NestOps
