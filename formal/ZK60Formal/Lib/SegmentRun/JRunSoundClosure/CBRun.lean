/-
D102 step 7, J7 closure B (the closure lane's FINDING 8, option (a)): **ONE global step rule for the run's transcript**
and the agreement facts the run-root plug-ins need.

The installed verifier runs IN-C, all blocks and OUT-C on ONE transcript (one start query, one forest root, one
`Steps`), while `WinBF.bF_event`'s `hWr` pins the forest rule to block `k`'s own profile `pr.W` below
`cM + (2S + 67)`, whose header is cumulative: for two blocks these premises are jointly unsatisfiable. Here:

* runs algebra (generic): `wRuns_append_ge`, `wRuns_rep_one` (and `LaterWidths.wRuns_shift`), **`wRuns_blk`** (a
  list of runs that contains `g` unit runs then `M`'s three runs agrees with `wRuns cM [1, 2S + 2, 64]` there);
* **the run rule** `wRun S wT gs tl` := `wRuns 0 (runsJ S wT gs tl)`, `runsJ` the concatenation over the blocks of
  `segJ S wT g` (`g` unit runs, `M`'s runs `1, 2S + 2, 64`, the bind's run `wT`), then a tail `tl`; `pfxJ` (where
  block `j`'s segment starts) and `cMJ` (its `M` counter);
* **`wRun_blk`**, **`wRun_hWr`**: on block `j`'s OWN counter range `[hdrSq, cM + (2S + 67))` the run rule IS block
  `j`'s `pr.W` (when `pr.cM = cMJ j`, `pr.S = S` and block `j`'s segment starts at or below its header's squeeze
  count); **`wRun_bind`**: the width at the bind's counter is `wT`;
* **`wRun_tower`**, **`wJ_tower`**, `wJL_tower`, **`wRun_wJ`**, `wRun_wJL`: with tail `tl = replicate gO 1 ++ tw`
  (`gO` unit runs past the last block, OUT-C's single squeezes), the `K_open` offset `offT` (one constant past the
  last run) makes the run rule at `offT + c` the tower lane's `wJ` (and the later-rung lane's `wJL`) at `oJ + c`, at
  EVERY tower counter `c`, for every block (each block's tower restarts at counter `0`);
* `wRun_pos`, `wRun_le` (the rule's bounds for `stepsF`);
* **agreement from a step boundary** (generic, `WinAg`'s twin): `tRem_take_from`, `wagree_drop_le`,
  `rdAlive_agree_from`, `subSt_agree_from`, `allSt_agree_from`, **`everSt_agree_from`**: two rules whose step parses
  agree at position `a` and which agree at every squeeze counter after `a` read a schedule whose windows start at or
  after `a` the same way (the rules may differ arbitrarily before `a`, e.g. on earlier blocks' wide runs).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): two blocks at `S = 0`, gaps `[1, 1]`, `wT = 2`: inside block `1`'s own
range (counter `72`, its row-coefficient run) the run rule IS block `1`'s `pr.W`-shaped rule (`fx_in`, from
`wRun_blk`); failure fixture `fx_out`: at counter `2` (block `0`'s row run, below block `1`'s range) the run rule is
`2` while block `1`'s rule is `1`, so the range premise is load-bearing (FINDING 8's conflict, evaluated).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBF
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWidths
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun

open ZK60.Sound ZK60.Exec
open ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF (wRuns_below wRuns_app_pre)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWidths (wRuns_shift)

/-! ## 1. Runs algebra -/

section Runs

/-- **Past a prefix of positive runs**, `wRuns` reads only the rest. -/
theorem wRuns_append_ge : ∀ (c : ℕ) (A B : List ℕ) (k : ℕ), (∀ n ∈ A, 0 < n) → c + A.sum ≤ k →
    Link.wRuns c (A ++ B) k = Link.wRuns (c + A.sum) B k
  | c, [], B, k, _, _ => by simp
  | c, n :: A, B, k, hA, hk => by
    simp only [List.sum_cons] at hk
    have hn := hA n List.mem_cons_self
    rw [List.cons_append, Link.wRuns, ite_eq_right (by omega),
      wRuns_append_ge (c + n) A B k (fun m hm => hA m (List.mem_cons_of_mem _ hm)) (by omega), List.sum_cons,
      Nat.add_assoc]

/-- **Unit runs read `1`.** -/
theorem wRuns_rep_one : ∀ (c g : ℕ) (B : List ℕ) (k : ℕ), c ≤ k → k < c + g →
    Link.wRuns c (List.replicate g 1 ++ B) k = 1
  | _, 0, _, _, h1, h2 => absurd h2 (by omega)
  | c, g + 1, B, k, h1, h2 => by
    rw [List.replicate_succ, List.cons_append, Link.wRuns]
    split_ifs with h
    · rfl
    · exact wRuns_rep_one (c + 1) g B k (by omega) (by omega)

theorem rep_one_pos (g : ℕ) : ∀ n ∈ List.replicate g 1, 0 < n := by
  intro n hn
  rw [List.eq_of_mem_replicate hn]
  exact Nat.one_pos

theorem sum_rep_one (g : ℕ) : (List.replicate g 1).sum = g := by
  rw [List.sum_replicate, smul_eq_mul, mul_one]

/-- **`M`'s stretch**: after positive runs `A` and `g` unit runs, `M`'s three runs; on `[c + ΣA, cM + (2S + 67))`,
`cM = c + ΣA + g`, the list reads as `wRuns cM [1, 2S + 2, 64]`. -/
theorem wRuns_blk (c : ℕ) (A : List ℕ) (g S : ℕ) (B : List ℕ) (k : ℕ) (hA : ∀ n ∈ A, 0 < n)
    (h1 : c + A.sum ≤ k) (h2 : k < c + A.sum + g + (2 * S + 67)) :
    Link.wRuns c (A ++ (List.replicate g 1 ++ ([1, 2 * S + 2, 64] ++ B))) k
      = Link.wRuns (c + A.sum + g) [1, 2 * S + 2, 64] k := by
  rw [wRuns_append_ge c A _ k hA h1]
  by_cases hk : k < c + A.sum + g
  · rw [wRuns_rep_one _ g _ k h1 hk, wRuns_below _ _ k hk]
  · rw [wRuns_append_ge _ (List.replicate g 1) _ k (rep_one_pos g) (by rw [sum_rep_one]; omega), sum_rep_one]
    exact wRuns_app_pre _ [1, 2 * S + 2, 64] B k (by simp only [List.sum_cons, List.sum_nil]; omega)

end Runs

/-! ## 2. The run rule -/

section Rule

/-- **One block's segment on the run's transcript**: `g` unit runs (its header part since the previous bind, J's
root operations, the slots), `M`'s runs `1, 2S + 2, 64`, the bind's run `wT`. -/
def segJ (S wT g : ℕ) : List ℕ := List.replicate g 1 ++ ([1, 2 * S + 2, 64] ++ [wT])

/-- **The run's runs**: the blocks' segments (gaps `gs`), then a tail. -/
def runsJ (S wT : ℕ) (gs tl : List ℕ) : List ℕ := gs.flatMap (segJ S wT) ++ tl

/-- **THE RUN RULE**: one width function for the whole run's transcript (offset `0`) and, past the tail's unit runs,
the tower key. -/
def wRun (S wT : ℕ) (gs tl : List ℕ) : UInt64 → ℕ := fun k => Link.wRuns 0 (runsJ S wT gs tl) k.toNat

/-- Where block `j`'s segment starts. -/
def pfxJ (S wT : ℕ) (gs : List ℕ) (j : ℕ) : ℕ := ((gs.take j).flatMap (segJ S wT)).sum

/-- Block `j`'s `M` counter under the run rule. -/
def cMJ (S wT : ℕ) (gs : List ℕ) (j : ℕ) : ℕ := pfxJ S wT gs j + gs.getD j 0

variable (S wT : ℕ) (gs tl : List ℕ)

theorem segJ_pos (hwT : 0 < wT) (g : ℕ) : ∀ n ∈ segJ S wT g, 0 < n := by
  intro n hn
  simp only [segJ, List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hn
  omega

theorem flatMap_segJ_pos (hwT : 0 < wT) (hs : List ℕ) : ∀ n ∈ hs.flatMap (segJ S wT), 0 < n := by
  intro n hn
  obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp hn
  exact segJ_pos S wT hwT g n hg

/-- **Block `j`'s decomposition**: the earlier segments, `g` unit runs, `M`'s runs, then the rest. -/
theorem runsJ_split (j : ℕ) (hj : j < gs.length) :
    runsJ S wT gs tl = (gs.take j).flatMap (segJ S wT) ++ (List.replicate gs[j] 1 ++ ([1, 2 * S + 2, 64]
      ++ (wT :: ((gs.drop (j + 1)).flatMap (segJ S wT) ++ tl)))) := by
  have e : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.drop_eq_getElem_cons hj]
  unfold runsJ
  conv_lhs => rw [e]
  rw [List.flatMap_append, List.flatMap_cons]
  simp only [segJ, List.append_assoc, List.cons_append, List.nil_append]

theorem cMJ_eq (j : ℕ) (hj : j < gs.length) : cMJ S wT gs j = pfxJ S wT gs j + gs[j] := by
  unfold cMJ
  simp [List.getD_eq_getElem?_getD, hj]

/-- **ON BLOCK `j`'S STRETCH THE RUN RULE IS `M`'S RULE**: on `[pfxJ j, cMJ j + (2S + 67))`. -/
theorem wRun_blk (hwT : 0 < wT) (j : ℕ) (hj : j < gs.length) (k : ℕ) (h1 : pfxJ S wT gs j ≤ k)
    (h2 : k < cMJ S wT gs j + (2 * S + 67)) (h64 : k < 2 ^ 64) :
    wRun S wT gs tl (UInt64.ofNat k) = Link.wRuns (cMJ S wT gs j) [1, 2 * S + 2, 64] k := by
  unfold wRun
  rw [Link.u64_ofNat_toNat h64, runsJ_split S wT gs tl j hj, cMJ_eq S wT gs j hj]
  rw [cMJ_eq S wT gs j hj] at h2
  have h := wRuns_blk 0 ((gs.take j).flatMap (segJ S wT)) gs[j] S
    (wT :: ((gs.drop (j + 1)).flatMap (segJ S wT) ++ tl)) k (flatMap_segJ_pos S wT hwT _)
    (by unfold pfxJ at h1; omega) (by unfold pfxJ at h2; omega)
  rw [h, Nat.zero_add]
  rfl

/-- **The bind's width**: at `cMJ j + (2S + 67)` the run rule is `wT`. -/
theorem wRun_bind (hwT : 0 < wT) (j : ℕ) (hj : j < gs.length) (h64 : cMJ S wT gs j + (2 * S + 67) < 2 ^ 64) :
    wRun S wT gs tl (UInt64.ofNat (cMJ S wT gs j + (2 * S + 67))) = wT := by
  unfold wRun
  rw [Link.u64_ofNat_toNat h64, runsJ_split S wT gs tl j hj, cMJ_eq S wT gs j hj]
  have hA := flatMap_segJ_pos S wT hwT (gs.take j)
  rw [wRuns_append_ge 0 _ _ _ hA (by unfold pfxJ; omega),
    wRuns_append_ge _ (List.replicate gs[j] 1) _ _ (rep_one_pos _) (by rw [sum_rep_one]; unfold pfxJ; omega),
    wRuns_append_ge _ [1, 2 * S + 2, 64] _ _ (by intro n hn; simp at hn; omega)
      (by simp only [sum_rep_one, List.sum_cons, List.sum_nil]; unfold pfxJ; omega),
    Link.wRuns, ite_eq_left (by simp only [sum_rep_one, List.sum_cons, List.sum_nil]; unfold pfxJ; omega)]

/-- **THE RULE PREMISE ON BLOCK `j`'S OWN RANGE**: for a block profile whose `M` counter is `cMJ j`, whose spec count
is `S` and whose header's squeeze count is at least `pfxJ j` (its segment starts after the earlier blocks'), the run
rule at offset `0` IS `pr.W` on `[hdrSq, cM + (2S + 67))`. -/
theorem wRun_hWr {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (hwT : 0 < wT) (j : ℕ)
    (hj : j < gs.length) (hS : pr.S = S) (hcM : pr.cM = cMJ S wT gs j) (hlo : pfxJ S wT gs j ≤ pr.hdrSq) :
    ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) →
      wRun S wT gs tl (UInt64.ofNat k + 0) = pr.W (UInt64.ofNat k) := by
  intro k hk1 hk2
  have h64 : k < 2 ^ 64 := by
    have := pr.hsq
    unfold JMProf.cM at hk2
    omega
  rw [UInt64.add_zero]
  unfold JMProf.W
  rw [Link.u64_ofNat_toNat h64, wRun_blk S wT gs tl hwT j hj k (by omega) (by rw [← hcM, ← hS]; exact hk2) h64,
    ← hcM, JMProf.ns, hS]

theorem runsJ_pos (hwT : 0 < wT) (htl : ∀ n ∈ tl, 0 < n) : ∀ n ∈ runsJ S wT gs tl, 0 < n := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact flatMap_segJ_pos S wT hwT gs n h
  · exact htl n h

theorem wRun_pos (hwT : 0 < wT) (htl : ∀ n ∈ tl, 0 < n) : ∀ k, 0 < wRun S wT gs tl k :=
  fun _ => Link.wRuns_pos _ _ (runsJ_pos S wT gs tl hwT htl) _

theorem wRun_le (hS : 2 * S + 2 ≤ 2 ^ 64) (hwT : wT ≤ 2 ^ 64) (htl : ∀ n ∈ tl, n ≤ 2 ^ 64) :
    ∀ k, wRun S wT gs tl k ≤ 2 ^ 64 := by
  refine fun k => Link.wRuns_le _ _ _ (by norm_num) (fun n hn => ?_) _
  rcases List.mem_append.mp hn with h | h
  · obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp h
    simp only [segJ, List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with ⟨-, rfl⟩ | (rfl | rfl | rfl) | rfl <;> norm_num <;> omega
  · exact htl n h

end Rule

/-! ## 3. The tower key's offset -/

section Tower

variable (S wT : ℕ) (gs : List ℕ)

/-- **The `K_open` offset**: past the blocks' segments and `gO` unit runs (OUT-C's single squeezes). -/
def offT (gO : ℕ) : ℕ := (gs.flatMap (segJ S wT)).sum + gO

/-- **The run rule at the tower key**: at `offT + c` it reads the tower runs `tw` at `c`. -/
theorem wRun_tower (hwT : 0 < wT) (gO : ℕ) (tw : List ℕ) (c : ℕ) (h64 : offT S wT gs gO + c < 2 ^ 64) :
    wRun S wT gs (List.replicate gO 1 ++ tw) (UInt64.ofNat (offT S wT gs gO + c)) = Link.wRuns 0 tw c := by
  unfold wRun runsJ
  rw [Link.u64_ofNat_toNat h64]
  unfold offT
  rw [wRuns_append_ge 0 _ _ _ (flatMap_segJ_pos S wT hwT gs) (by omega),
    wRuns_append_ge _ (List.replicate gO 1) _ _ (rep_one_pos gO) (by rw [sum_rep_one]; omega), sum_rep_one,
    show (gs.flatMap (segJ S wT)).sum + gO + c = c + (0 + ((gs.flatMap (segJ S wT)).sum + gO)) by omega,
    show 0 + (gs.flatMap (segJ S wT)).sum + gO = 0 + (0 + ((gs.flatMap (segJ S wT)).sum + gO)) by omega,
    wRuns_shift]

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (g kr m2 wB : ℕ)

open ZK60.Lib.SegmentRun.JTower (cB nsJ wJ oJ nsJ_eq) in
/-- **The tower lane's rule at `oJ + c`** reads the first rung's runs at `c`. -/
theorem wJ_tower (hwT : 0 < wT) (hg : 0 < g) (c : ℕ) (h64 : oJ pr wT g + c < 2 ^ 64) :
    wJ pr wT g kr m2 wB (UInt64.ofNat (oJ pr wT g + c))
      = Link.wRuns 0 (List.replicate (kr + 1) 1 ++ [m2, wB]) c := by
  unfold wJ
  rw [Link.u64_ofNat_toNat h64, nsJ_eq]
  have hs : pr.cM + [1, 2 * pr.S + 2, 64, wT, g].sum = oJ pr wT g := by
    unfold oJ cB
    simp only [List.sum_cons, List.sum_nil]
    omega
  rw [wRuns_append_ge _ [1, 2 * pr.S + 2, 64, wT, g] _ _ (by intro n hn; simp at hn; omega) (by omega), hs,
    show oJ pr wT g + c = c + oJ pr wT g by omega]
  have h := wRuns_shift 0 (oJ pr wT g) (List.replicate (kr + 1) 1 ++ [m2, wB]) c
  rwa [Nat.zero_add] at h

open ZK60.Lib.SegmentRun.JTower (cB nsJ wJ oJ nsJ_eq) in
open ZK60.Lib.SegmentRun.JTowerSound.LaterWidths (wJL) in
/-- **The later-rung lane's rule at `oJ + c`** reads the first rung's runs and the later runs `lat` at `c`. -/
theorem wJL_tower (lat : List ℕ) (hwT : 0 < wT) (hg : 0 < g) (c : ℕ) (h64 : oJ pr wT g + c < 2 ^ 64) :
    wJL pr wT g kr m2 wB lat (UInt64.ofNat (oJ pr wT g + c))
      = Link.wRuns 0 (List.replicate (kr + 1) 1 ++ [m2, wB] ++ lat) c := by
  unfold wJL
  rw [Link.u64_ofNat_toNat h64, nsJ_eq, List.append_assoc]
  have hs : pr.cM + [1, 2 * pr.S + 2, 64, wT, g].sum = oJ pr wT g := by
    unfold oJ cB
    simp only [List.sum_cons, List.sum_nil]
    omega
  rw [wRuns_append_ge _ [1, 2 * pr.S + 2, 64, wT, g] _ _ (by intro n hn; simp at hn; omega) (by omega), hs,
    show oJ pr wT g + c = c + oJ pr wT g by omega]
  have h := wRuns_shift 0 (oJ pr wT g) (List.replicate (kr + 1) 1 ++ [m2, wB] ++ lat) c
  rw [Nat.zero_add] at h
  exact h

open ZK60.Lib.SegmentRun.JTower (cB nsJ wJ oJ nsJ_eq) in
/-- **ONE TOWER OFFSET FOR EVERY BLOCK**: with tail `replicate gO 1 ++ (replicate (kr + 1) 1 ++ [m2, wB])`, the run
rule at `offT + c` is the tower lane's `wJ` at `oJ + c` (each block's own `pr`, `oJ`), at every tower counter `c`. -/
theorem wRun_wJ (hwT : 0 < wT) (hg : 0 < g) (gO : ℕ) (c : ℕ) (h1 : offT S wT gs gO + c < 2 ^ 64)
    (h2 : oJ pr wT g + c < 2 ^ 64) :
    wRun S wT gs (List.replicate gO 1 ++ (List.replicate (kr + 1) 1 ++ [m2, wB])) (UInt64.ofNat (offT S wT gs gO + c))
      = wJ pr wT g kr m2 wB (UInt64.ofNat (oJ pr wT g + c)) := by
  rw [wRun_tower S wT gs hwT gO _ c h1, wJ_tower wT pr g kr m2 wB hwT hg c h2]

open ZK60.Lib.SegmentRun.JTower (cB nsJ wJ oJ nsJ_eq) in
open ZK60.Lib.SegmentRun.JTowerSound.LaterWidths (wJL) in
/-- **The same for the later-rung lane's `wJL`** (tail with the later runs `lat`). -/
theorem wRun_wJL (lat : List ℕ) (hwT : 0 < wT) (hg : 0 < g) (gO : ℕ) (c : ℕ) (h1 : offT S wT gs gO + c < 2 ^ 64)
    (h2 : oJ pr wT g + c < 2 ^ 64) :
    wRun S wT gs (List.replicate gO 1 ++ (List.replicate (kr + 1) 1 ++ [m2, wB] ++ lat))
        (UInt64.ofNat (offT S wT gs gO + c))
      = wJL pr wT g kr m2 wB lat (UInt64.ofNat (oJ pr wT g + c)) := by
  rw [wRun_tower S wT gs hwT gO _ c h1, wJL_tower wT pr g kr m2 wB lat hwT hg c h2]

end Tower

/-! ## 4. Agreement from a step boundary -/

section AgreeFrom

variable {D : Type} (W W' : UInt64 → ℕ)

/-- Agreement after `a` gives agreement after any `b ≥ a`. -/
theorem wagree_drop_le {τ : List (TItem × D)} {a b : ℕ} (h : WAgree W W' (τ.drop a)) (hb : a ≤ b) :
    WAgree W W' (τ.drop b) := by
  have e : τ.drop b = (τ.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [e]
  exact h.drop _

/-- **The step parses agree at every position from `a` on.** -/
theorem tRem_take_from (τ : List (TItem × D)) (a : ℕ) (htr : tRem W (τ.take a) = tRem W' (τ.take a))
    (hag : WAgree W W' (τ.drop a)) (j : ℕ) (hj : a ≤ j) : tRem W (τ.take j) = tRem W' (τ.take j) := by
  have e : τ.take j = τ.take a ++ (τ.drop a).take (j - a) := by
    rw [show j = a + (j - a) by omega, List.take_add]
    congr 2
    omega
  rw [e, tRem_append, tRem_append, htr]
  exact foldl_agree _ _ _ _ (fun x hx o => tRemStep_agree W W' o x.1 (hag x (List.mem_of_mem_take hx)))

/-- The agreement data at `a` restricts to a prefix `τ.take j`. -/
theorem agree_take (τ : List (TItem × D)) (a : ℕ) (htr : tRem W (τ.take a) = tRem W' (τ.take a))
    (hag : WAgree W W' (τ.drop a)) (j : ℕ) (hj : a ≤ j) :
    tRem W ((τ.take j).take a) = tRem W' ((τ.take j).take a) ∧ WAgree W W' ((τ.take j).drop a) := by
  rw [List.take_take, Nat.min_eq_left hj, List.drop_take]
  exact ⟨htr, hag.take _⟩

theorem rdAlive_agree_from (c : CSub D) (τ : List (TItem × D)) (a : ℕ) (hca : a ≤ c.a)
    (htr : tRem W (τ.take a) = tRem W' (τ.take a)) (hag : WAgree W W' (τ.drop a)) :
    rdAlive W c τ ↔ rdAlive W' c τ := by
  unfold rdAlive
  rw [tRem_take_from W W' τ a htr hag c.a hca, cRd_agree c.R W W' _ (wagree_drop_le W W' hag hca)]

theorem subSt_agree_from (c : CSub D) (τ : List (TItem × D)) (a : ℕ) (hca : a ≤ c.a)
    (htr : tRem W (τ.take a) = tRem W' (τ.take a)) (hag : WAgree W W' (τ.drop a)) :
    subSt W c τ ↔ subSt W' c τ := by
  unfold subSt
  rw [rdAlive_agree_from W W' c τ a hca htr hag]

theorem allSt_agree_from (cs : List (CSub D)) (τ : List (TItem × D)) (a : ℕ) (hca : ∀ c ∈ cs, a ≤ c.a)
    (htr : tRem W (τ.take a) = tRem W' (τ.take a)) (hag : WAgree W W' (τ.drop a)) :
    allSt W cs τ ↔ allSt W' cs τ := by
  unfold allSt
  exact forall_congr' (fun k => forall_congr' (fun c => imp_congr_right (fun hc =>
    subSt_agree_from W W' c τ a (hca c (List.mem_of_getElem? hc)) htr hag)))

/-- Before every window starts, the combined state holds (under any rule). -/
theorem allSt_before (W0 : UInt64 → ℕ) (cs : List (CSub D)) (τ : List (TItem × D)) (a : ℕ)
    (hca : ∀ c ∈ cs, a ≤ c.a) (hl : τ.length < a) : allSt W0 cs τ :=
  fun _ c hc => Or.inl (by have := hca c (List.mem_of_getElem? hc); omega)

/-- **THE WINDOW STATE AGREES FROM A STEP BOUNDARY**: two rules whose parses agree at `a` and which agree at every
squeeze counter after `a`, at a schedule whose windows start at or after `a`. -/
theorem everSt_agree_from (cs : List (CSub D)) (τ : List (TItem × D)) (a : ℕ) (hca : ∀ c ∈ cs, a ≤ c.a)
    (htr : tRem W (τ.take a) = tRem W' (τ.take a)) (hag : WAgree W W' (τ.drop a)) :
    everSt W cs τ ↔ everSt W' cs τ := by
  unfold everSt
  rw [allSt_agree_from W W' cs τ a hca htr hag]
  refine and_congr Iff.rfl (exists_congr (fun j => and_congr Iff.rfl ?_))
  by_cases hj : a ≤ j
  · obtain ⟨h1, h2⟩ := agree_take W W' τ a htr hag j hj
    rw [tRem_take_from W W' τ a htr hag j hj, allSt_agree_from W W' cs (τ.take j) a hca h1 h2]
  · have hl : (τ.take j).length < a := by rw [List.length_take]; omega
    constructor
    · rintro ⟨-, h⟩
      exact absurd (allSt_before W cs _ a hca hl) h
    · rintro ⟨-, h⟩
      exact absurd (allSt_before W' cs _ a hca hl) h

end AgreeFrom

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's run rule: two blocks at `S = 0`, gaps `[1, 1]`, bind width `2`, no tail. -/
def fxRule : UInt64 → ℕ := wRun 0 2 [1, 1] []

/-- Block `1`'s `M` counter there is `71`. -/
theorem fx_cM : cMJ 0 2 [1, 1] 1 = 71 := rfl

/-- **Inside block `1`'s own range** (counter `72`, its row-coefficient run) the run rule is block `1`'s rule. -/
theorem fx_in : fxRule (UInt64.ofNat 72) = Link.wRuns 71 [1, 2 * 0 + 2, 64] 72 := by
  rw [← fx_cM]
  exact wRun_blk 0 2 [1, 1] [] (by norm_num) 1 (by decide) 72 (by decide) (by decide) (by norm_num)

/-- Block `1`'s rule at counter `2` (below its segment) is `1`. -/
theorem fx_blk1_two : Link.wRuns 71 [1, 2 * 0 + 2, 64] 2 = 1 := rfl

/-- The run rule at counter `2` is block `0`'s row-coefficient run, `2`. -/
theorem fx_run_two : fxRule (UInt64.ofNat 2) = 2 := rfl

/-- **Failure fixture**: below block `1`'s range the run rule and block `1`'s rule differ (FINDING 8's conflict). -/
theorem fx_out : fxRule (UInt64.ofNat 2) ≠ Link.wRuns 71 [1, 2 * 0 + 2, 64] 2 := by
  rw [fx_run_two, fx_blk1_two]
  decide

/-- The component's non-vacuity (gate convention): inside block `1`'s range the run rule agrees with block `1`'s
`M` rule (from `wRun_blk`), outside it does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fxRule (UInt64.ofNat 72) = Link.wRuns 71 [1, 2 * 0 + 2, 64] 72
  honestAccepts _ := fxRule (UInt64.ofNat 2) ≠ Link.wRuns 71 [1, 2 * 0 + 2, 64] 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fx_in, fx_out⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun
