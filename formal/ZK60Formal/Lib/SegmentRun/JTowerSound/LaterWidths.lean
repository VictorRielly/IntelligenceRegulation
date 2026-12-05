/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L16 (record item (c)): **the
forest's single width rule extended by the later rungs' runs.**

`replay` continues on the first rung's child transcript (key `K_open`), so W2, W3 and BASE squeeze at `K_open`
counters past the first rung's: W2's `ε`, its `k₂` fold rounds (one squeeze each), its positions (`idxCnt` squeezes),
its BAT draws (`1 + 2·checks`); then W3's; then BASE's `λ` and positions. The tower lane's `wJ` (`Widths.lean`,
runs `nsJ` from `M`'s counter, read at `c + oJ` on `K_open`) ends at the first rung's BAT draws, absolute counter
`oL = oJ + kr + 1 + m2 + wB`; past it every width is `1`. `wJL` appends the later runs `lat` after `nsJ`:
it EQUALS `wJ` below `oL` (so every window the tower and closure lanes state under `wJ` reads the same), and from `oL`
on it reads `lat`.

**What is proved.**
* generic lookups: `wRuns_below`, `wRuns_app_lt` (a lookup before a prefix's end ignores what follows),
  `wRuns_shift`, `wRuns_rung` (a rung's runs: `1` on its `k + 1` unit runs, `m` at the positions, `w` at the BAT);
* generic step parses: `stpOK_rungAt` (a rung's steps `rungStps` parse under ANY rule with those lookups),
  `stpOK_runs` (the same from a run list), `lStps_rung` (a later rung's steps `LaterRd.lStps` ARE `rungStps`),
  `abOnly_cons`, `abOnly_lPre`, `stpOK_baseAt` (BASE's steps `LaterBaseRd.bStps` parse under any rule with `1` at
  `λ` and `m2B` at the positions);
* the rule: `nsLat` (W2's, W3's and BASE's runs), **`wJL`**, `oL`, `cM_sum` (`oL` is where `nsJ` ends),
  **`wJL_agree`** (`wJL = wJ` below `oL`), `wJL_pos`, `wJL_le` (the bounds `stepsK` needs), `wJL_lat` (from `oL` on,
  `wJL` reads `lat`), `wJL_at` (read at `K_open`'s offset `oJ`), `nsLat_w3`;
* **`stpOK_W2`**, **`stpOK_W3`**, **`stpOK_B`**: W2's, W3's and BASE's steps parse under `wJL` at `K_open`'s offset
  from their counters `c₀ = kr + 1 + m2 + wB`, `c₀ + d₃`, `c₀ + d_B` (`LaterRd.readAll_exec`'s and
  `LaterBaseRd.bp_alive_exec`'s `hok`). Premises: the runs' counts (`fold.rounds.length`), positivity, the total
  below `2^64`.

Witness (`nonVacuity`): at a two-run fixture rule, `wRuns_app_lt`'s premise holds and the lookup before the prefix's end
ignores the appended runs (`wRuns 0 ([1, 3] ++ [5]) 1 = 3`); failure fixture: past the prefix's end the appended run
IS read (`wRuns 0 ([1, 3] ++ [5]) 4 = 5`, while `wRuns 0 [1, 3] 4 = 1`), so the agreement bound is needed. No
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBaseRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.Widths

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterWidths

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd

/-! ## 1. Lookups -/

theorem wRuns_below : ∀ (c : ℕ) (ns : List ℕ) (k : ℕ), k < c → Link.wRuns c ns k = 1
  | _, [], _, _ => rfl
  | c, n :: ns, k, h => by
    rw [wRuns_cons_ne c n ns k (by omega)]
    exact wRuns_below (c + n) ns k (by omega)

/-- **A lookup before a prefix's end ignores what follows.** -/
theorem wRuns_app_lt : ∀ (c : ℕ) (a b : List ℕ) (k : ℕ), k < c + a.sum →
    Link.wRuns c (a ++ b) k = Link.wRuns c a k
  | c, [], b, k, h => by
    rw [List.nil_append, wRuns_below c b k (by simpa using h)]
    rfl
  | c, n :: a, b, k, h => by
    by_cases hk : k = c
    · rw [List.cons_append, wRuns_head c n _ k hk, wRuns_head c n _ k hk]
    · rw [List.cons_append, wRuns_cons_ne c n _ k hk, wRuns_cons_ne c n _ k hk]
      exact wRuns_app_lt (c + n) a b k (by simp only [List.sum_cons] at h; omega)

theorem wRuns_shift : ∀ (c d : ℕ) (ns : List ℕ) (k : ℕ), Link.wRuns (c + d) ns (k + d) = Link.wRuns c ns k
  | _, _, [], _ => rfl
  | c, d, n :: ns, k => by
    by_cases hk : k = c
    · rw [wRuns_head _ n ns _ (by omega), wRuns_head c n ns k hk]
    · rw [wRuns_cons_ne _ n ns _ (by omega), wRuns_cons_ne c n ns k hk, show c + d + n = c + n + d by omega]
      exact wRuns_shift (c + n) d ns k

/-- **A rung's runs**: `1` on the `k + 1` unit runs (`ε`, the fold rounds), `m` at the positions, `w` at the BAT. -/
theorem wRuns_rung (c k m w : ℕ) (rest : List ℕ) (hm : 0 < m) :
    (∀ j, j ≤ k → Link.wRuns c (List.replicate (k + 1) 1 ++ ([m, w] ++ rest)) (c + j) = 1)
      ∧ Link.wRuns c (List.replicate (k + 1) 1 ++ ([m, w] ++ rest)) (c + (k + 1)) = m
      ∧ Link.wRuns c (List.replicate (k + 1) 1 ++ ([m, w] ++ rest)) (c + (k + 1) + m) = w := by
  have hrep : ∀ n ∈ List.replicate (k + 1) 1, 0 < n := by
    intro n hn
    rw [List.mem_replicate] at hn
    omega
  refine ⟨fun j hj => wRuns_rep _ (k + 1) c j (by omega), ?_, ?_⟩
  · rw [wRuns_append _ _ _ _ hrep (by simp)]
    exact wRuns_head _ _ _ _ (by simp)
  · rw [wRuns_append _ _ _ _ hrep (by simp), List.cons_append, wRuns_cons_ne _ _ _ _ (by simp; omega)]
    exact wRuns_head _ _ _ _ (by simp)

/-! ## 2. Step parses under any rule -/

/-- **A rung's steps parse under any rule with the rung's lookups** (as `Widths.stpOK_rung`, at any counter). -/
theorem stpOK_rungAt (W : UInt64 → ℕ) (c : ℕ) (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8))
    (mid post : List Link.Stp) (m2 wB : ℕ) (hpre : AbOnly pre) (hmid : AbOnly mid) (hpost : AbOnly post)
    (pm2 : 0 < m2) (pwB : 0 < wB) (h0 : W (UInt64.ofNat c) = 1)
    (hf : ∀ j, j < fs.length → W (UInt64.ofNat (c + 1 + j)) = 1)
    (hm : W (UInt64.ofNat (c + 1 + fs.length)) = m2) (hb : W (UInt64.ofNat (c + 1 + fs.length + m2)) = wB) :
    Link.StpOK W (UInt64.ofNat c) (rungStps pre fs mid post m2 wB) := by
  unfold rungStps
  refine stpOK_ab _ _ pre _ hpre ⟨h0, Nat.one_pos, ?_⟩
  rw [Link.u64_ofNat_add]
  refine Link.StpOK.append _ _ _ _ (stpOK_folds W (c + 1) fs hf) ?_
  rw [stpsSq_folds, Link.u64_ofNat_add]
  refine stpOK_ab _ _ mid _ hmid ⟨hm, pm2, ?_⟩
  rw [Link.u64_ofNat_add]
  exact stpOK_ab _ _ post _ hpost ⟨hb, pwB, trivial⟩

/-- **A rung's steps parse under a rule that reads a rung's runs from the counter `c`** (at `d` in the run list). -/
theorem stpOK_runs (W : UInt64 → ℕ) (c d : ℕ) (k m w : ℕ) (rest : List ℕ) (pre : List Link.Stp)
    (fs : List (List UInt8 × List UInt8)) (mid post : List Link.Stp) (hpre : AbOnly pre) (hmid : AbOnly mid)
    (hpost : AbOnly post) (hk : fs.length = k) (hm : 0 < m) (hw : 0 < w)
    (hW : ∀ i, i ≤ k + 1 + m → W (UInt64.ofNat (c + i))
      = Link.wRuns d (List.replicate (k + 1) 1 ++ ([m, w] ++ rest)) (d + i)) :
    Link.StpOK W (UInt64.ofNat c) (rungStps pre fs mid post m w) := by
  obtain ⟨h1, h2, h3⟩ := wRuns_rung d k m w rest hm
  refine stpOK_rungAt W c pre fs mid post m w hpre hmid hpost hm hw ?_ (fun j hj => ?_) ?_ ?_
  · have h := hW 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h
    rw [h]
    simpa using h1 0 (Nat.zero_le _)
  · rw [Nat.add_assoc, hW (1 + j) (by omega)]
    rw [hk] at hj
    exact h1 (1 + j) (by omega)
  · rw [hk, Nat.add_assoc, hW (1 + k) (by omega), Nat.add_comm 1 k]
    exact h2
  · rw [hk, Nat.add_assoc, Nat.add_assoc, hW (1 + (k + m)) (by omega), show d + (1 + (k + m)) = d + (k + 1) + m by
      omega]
    exact h3

theorem abOnly_cons (l x : List UInt8) (a : List Link.Stp) (ha : AbOnly a) : AbOnly (Link.Stp.ab l x :: a) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | h
  · exact ⟨_, _, rfl⟩
  · exact ha s h

theorem abOnly_lPre (T : Trans) (root : Dig) (b : Batch) : AbOnly (lPre T root b) :=
  abOnly_cons _ _ _ (abOnly_cons _ _ _ (abOnly_cons _ _ _ (abOnly_cons _ _ _ (fun _ h => absurd h List.not_mem_nil))))

/-- **A later rung's steps are a rung's steps** (`rungStps`): `lPre` and the U-sum absorb, `ε`, the fold rounds, the
next root's absorb, the positions, `laterT3`'s absorbs and the BAT label, the BAT draws. -/
theorem lStps_rung (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (ptarget : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) :
    lStps T root b p m2 ptarget gens wB
      = rungStps (lPre T root b ++ [Link.Stp.ab (ascii "b6b-later-fold-u-sum") (fpB [p.fold.maskSum])])
        (p.fold.rounds.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2])))
        [Link.Stp.ab (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList]
        (lt3Stps ptarget gens ++ [Link.Stp.ab (ascii "b6b-later-bat-weights") (ascii "scalar,ordered-source-and-u")])
        m2 wB := by
  unfold lStps rungStps rsL rsLB
  rw [rdStps_cons, rdStps_append, fRs_stps]
  simp [rdStps, List.append_assoc]

/-- **BASE's steps parse under any rule with `1` at `λ` and `m2B` at the positions.** -/
theorem stpOK_baseAt (W : UInt64 → ℕ) (c : ℕ) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (m2B : ℕ)
    (pm : 0 < m2B) (h0 : W (UInt64.ofNat c) = 1) (h1 : W (UInt64.ofNat (c + 1)) = m2B) :
    Link.StpOK W (UInt64.ofNat c) (bStps s root b p m2B) := by
  unfold bStps bPre rsB0 bMsg rsB1
  simp only [rdStps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil]
  refine ⟨h0, Nat.one_pos, ?_⟩
  rw [Link.u64_ofNat_add]
  exact ⟨h1, pm, trivial⟩

/-! ## 3. The rule -/

section Rule

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J) (wT g kr m2 wB : ℕ)

/-- **The later rungs' runs** on `K_open` after the first rung's: W2's (`k₂ + 1` unit runs, `m₂` positions, `wB₂` BAT
draws), W3's, BASE's (`λ`, `m2B` positions). -/
def nsLat (k2 m22 wB2 k3 m23 wB3 m2B : ℕ) : List ℕ :=
  List.replicate (k2 + 1) 1 ++ ([m22, wB2] ++ (List.replicate (k3 + 1) 1 ++ ([m23, wB3] ++ [1, m2B])))

/-- **The forest's width rule with the later runs** `lat` appended to the tower lane's `nsJ`. -/
def wJL (lat : List ℕ) : UInt64 → ℕ := fun k => Link.wRuns pr.cM (nsJ pr wT g kr m2 wB ++ lat) k.toNat

/-- **Where the first rung's runs end** (absolute counter): `oJ + kr + 1 + m2 + wB`. -/
def oL : ℕ := oJ pr wT g + kr + 1 + m2 + wB

theorem cM_sum : pr.cM + (nsJ pr wT g kr m2 wB).sum = oL pr wT g kr m2 wB := by
  rw [nsJ_eq]
  unfold oL oJ cB
  simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, mul_one]
  omega

/-- **`wJL` IS `wJ` below the first rung's end.** -/
theorem wJL_agree (lat : List ℕ) (k : UInt64) (hk : k.toNat < oL pr wT g kr m2 wB) :
    wJL pr wT g kr m2 wB lat k = wJ pr wT g kr m2 wB k := by
  unfold wJL wJ
  rw [wRuns_app_lt _ _ _ _ (by rw [cM_sum]; exact hk)]

theorem wJL_pos (hwT : 0 < wT) (hg : 0 < g) (hm2 : 0 < m2) (hwB : 0 < wB) (lat : List ℕ) (hlat : ∀ n ∈ lat, 0 < n) :
    ∀ k, 0 < wJL pr wT g kr m2 wB lat k := fun _ => Link.wRuns_pos _ _ (fun n hn => by
  rcases List.mem_append.mp hn with h | h
  · exact nsJ_pos pr wT g kr m2 wB hwT hg hm2 hwB n h
  · exact hlat n h) _

theorem wJL_le (hwT : wT ≤ 2 ^ 64) (hg : g ≤ 2 ^ 64) (hm2 : m2 ≤ 2 ^ 64) (hwB : wB ≤ 2 ^ 64) (lat : List ℕ)
    (hlat : ∀ n ∈ lat, n ≤ 2 ^ 64) : ∀ k, wJL pr wT g kr m2 wB lat k ≤ 2 ^ 64 := by
  have h4 := pr.hS
  refine fun k => Link.wRuns_le _ _ _ (by norm_num) (fun n hn => ?_) _
  rcases List.mem_append.mp hn with h | h
  · rw [nsJ_eq] at h
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.mem_nil_iff, or_false] at h
    omega
  · exact hlat n h

/-- **From the first rung's end on, `wJL` reads the later runs.** -/
theorem wJL_lat (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (lat : List ℕ) (j : ℕ)
    (hj : oL pr wT g kr m2 wB + j < 2 ^ 64) :
    wJL pr wT g kr m2 wB lat (UInt64.ofNat (oL pr wT g kr m2 wB + j)) = Link.wRuns 0 lat j := by
  unfold wJL
  rw [Link.u64_ofNat_toNat hj, wRuns_append _ _ _ _ (nsJ_pos pr wT g kr m2 wB hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
    (by rw [cM_sum]; omega), cM_sum, Nat.add_comm (oL pr wT g kr m2 wB) j,
    ← wRuns_shift 0 (oL pr wT g kr m2 wB) lat j, Nat.zero_add]

/-- **`wJL` read at `K_open`'s offset** from the first rung's end. -/
theorem wJL_at (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (lat : List ℕ) (i : ℕ)
    (hi : oL pr wT g kr m2 wB + i < 2 ^ 64) :
    wJL pr wT g kr m2 wB lat (UInt64.ofNat (kr + 1 + m2 + wB + i) + UInt64.ofNat (oJ pr wT g))
      = Link.wRuns 0 lat i := by
  rw [Link.u64_ofNat_add, show kr + 1 + m2 + wB + i + oJ pr wT g = oL pr wT g kr m2 wB + i by unfold oL; omega]
  exact wJL_lat pr wT g kr m2 wB hp lat i hi

variable (k2 m22 wB2 k3 m23 wB3 m2B : ℕ)

/-- **W2's steps parse under `wJL` at `K_open`'s offset**, from the first rung's end. -/
theorem stpOK_W2 (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (hk2 : p.fold.rounds.length = k2) (hm : 0 < m22) (hw : 0 < wB2)
    (h64 : oL pr wT g kr m2 wB + (k2 + 1 + m22) < 2 ^ 64) :
    Link.StpOK (fun c => wJL pr wT g kr m2 wB (nsLat k2 m22 wB2 k3 m23 wB3 m2B) (c + UInt64.ofNat (oJ pr wT g)))
      (UInt64.ofNat (kr + 1 + m2 + wB)) (lStps T root b p m22 ptarget gens wB2) := by
  rw [lStps_rung, ← Nat.add_zero (kr + 1 + m2 + wB)]
  refine stpOK_runs _ _ 0 k2 m22 wB2 (List.replicate (k3 + 1) 1 ++ ([m23, wB3] ++ [1, m2B])) _ _ _ _
    ?_ (abOnly_cons _ _ _ (fun _ h => absurd h List.not_mem_nil)) ?_
    (by rw [List.length_map, hk2]) hm hw (fun i hi => ?_)
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact abOnly_lPre T root b s h
    · exact abOnly_cons _ _ _ (fun _ h => absurd h List.not_mem_nil) s h
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact abOnly_lt3 ptarget gens s h
    · exact abOnly_cons _ _ _ (fun _ h => absurd h List.not_mem_nil) s h
  · rw [Nat.add_zero, wJL_at pr wT g kr m2 wB hp _ i (by omega), Nat.zero_add]
    rfl

/-- W2's runs, a positive prefix of the later runs before W3's. -/
theorem nsLat_w3 : nsLat k2 m22 wB2 k3 m23 wB3 m2B
    = (List.replicate (k2 + 1) 1 ++ [m22, wB2]) ++ (List.replicate (k3 + 1) 1 ++ ([m23, wB3] ++ [1, m2B])) := by
  unfold nsLat
  simp only [List.append_assoc]

/-- **W3's steps parse under `wJL` at `K_open`'s offset**, after W2's runs (`d₃ = k₂ + 1 + m₂ + wB₂`). -/
theorem stpOK_W3 (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (hk3 : p.fold.rounds.length = k3) (hm2' : 0 < m22) (hw2 : 0 < wB2)
    (hm : 0 < m23) (hw : 0 < wB3) (h64 : oL pr wT g kr m2 wB + (k2 + 1 + m22 + wB2) + (k3 + 1 + m23) < 2 ^ 64) :
    Link.StpOK (fun c => wJL pr wT g kr m2 wB (nsLat k2 m22 wB2 k3 m23 wB3 m2B) (c + UInt64.ofNat (oJ pr wT g)))
      (UInt64.ofNat (kr + 1 + m2 + wB + (k2 + 1 + m22 + wB2))) (lStps T root b p m23 ptarget gens wB3) := by
  have hpos : ∀ n ∈ List.replicate (k2 + 1) 1 ++ [m22, wB2], 0 < n := by
    intro n hn
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hn
    omega
  have hsum : (List.replicate (k2 + 1) 1 ++ [m22, wB2]).sum = k2 + 1 + m22 + wB2 := by
    simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul, mul_one]
    omega
  rw [lStps_rung]
  refine stpOK_runs _ _ (k2 + 1 + m22 + wB2) k3 m23 wB3 [1, m2B] _ _ _ _ ?_
    (abOnly_cons _ _ _ (fun _ h => absurd h List.not_mem_nil)) ?_ (by rw [List.length_map, hk3]) hm hw
    (fun i hi => ?_)
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact abOnly_lPre T root b s h
    · exact abOnly_cons _ _ _ (fun _ h => absurd h List.not_mem_nil) s h
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact abOnly_lt3 ptarget gens s h
    · exact abOnly_cons _ _ _ (fun _ h => absurd h List.not_mem_nil) s h
  · rw [Nat.add_assoc (kr + 1 + m2 + wB), wJL_at pr wT g kr m2 wB hp _ _ (by omega), nsLat_w3,
      wRuns_append _ _ _ _ hpos (by rw [hsum]; omega), hsum, Nat.zero_add]

/-- **BASE's steps parse under `wJL` at `K_open`'s offset**, after W2's and W3's runs. -/
theorem stpOK_B (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (hm2' : 0 < m22) (hw2 : 0 < wB2) (hm3 : 0 < m23) (hw3 : 0 < wB3) (hmB : 0 < m2B)
    (h64 : oL pr wT g kr m2 wB + (k2 + 1 + m22 + wB2) + (k3 + 1 + m23 + wB3) + 1 < 2 ^ 64) :
    Link.StpOK (fun c => wJL pr wT g kr m2 wB (nsLat k2 m22 wB2 k3 m23 wB3 m2B) (c + UInt64.ofNat (oJ pr wT g)))
      (UInt64.ofNat (kr + 1 + m2 + wB + (k2 + 1 + m22 + wB2) + (k3 + 1 + m23 + wB3))) (bStps s root b p m2B) := by
  have e : nsLat k2 m22 wB2 k3 m23 wB3 m2B
      = (List.replicate (k2 + 1) 1 ++ [m22, wB2] ++ (List.replicate (k3 + 1) 1 ++ [m23, wB3])) ++ [1, m2B] := by
    unfold nsLat
    simp only [List.append_assoc]
  have hpos : ∀ n ∈ List.replicate (k2 + 1) 1 ++ [m22, wB2] ++ (List.replicate (k3 + 1) 1 ++ [m23, wB3]), 0 < n := by
    intro n hn
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hn
    omega
  have hsum : (List.replicate (k2 + 1) 1 ++ [m22, wB2] ++ (List.replicate (k3 + 1) 1 ++ [m23, wB3])).sum
      = k2 + 1 + m22 + wB2 + (k3 + 1 + m23 + wB3) := by
    simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul, mul_one]
    omega
  have hL : ∀ i, i ≤ 1 → wJL pr wT g kr m2 wB (nsLat k2 m22 wB2 k3 m23 wB3 m2B)
      (UInt64.ofNat (kr + 1 + m2 + wB + (k2 + 1 + m22 + wB2) + (k3 + 1 + m23 + wB3) + i) + UInt64.ofNat (oJ pr wT g))
      = Link.wRuns (k2 + 1 + m22 + wB2 + (k3 + 1 + m23 + wB3)) [1, m2B]
        (k2 + 1 + m22 + wB2 + (k3 + 1 + m23 + wB3) + i) := by
    intro i hi
    rw [show kr + 1 + m2 + wB + (k2 + 1 + m22 + wB2) + (k3 + 1 + m23 + wB3) + i
        = kr + 1 + m2 + wB + (k2 + 1 + m22 + wB2 + (k3 + 1 + m23 + wB3) + i) by omega,
      wJL_at pr wT g kr m2 wB hp _ _ (by omega), e, wRuns_append _ _ _ _ hpos (by rw [hsum]; omega), hsum,
      Nat.zero_add]
  refine stpOK_baseAt _ _ s root b p m2B hmB ?_ ?_
  · have h := hL 0 (Nat.zero_le _)
    rw [Nat.add_zero, Nat.add_zero] at h
    rw [h]
    exact wRuns_head _ _ _ _ rfl
  · rw [hL 1 le_rfl]
    rw [wRuns_cons_ne _ _ _ _ (by omega)]
    exact wRuns_head _ _ _ _ rfl

end Rule

end ZK60.Lib.SegmentRun.JTowerSound.LaterWidths

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterWidths

open ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `wRuns_app_lt`'s premise holds at `k = 1 < 0 + (1 + 3)` and the
lookup ignores the appended run there (`wRuns 0 ([1, 3] ++ [5]) 1 = 3 = wRuns 0 [1, 3] 1`); failure fixture: past the
prefix's end (`k = 4`) the appended run IS read (`wRuns 0 ([1, 3] ++ [5]) 4 = 5`, while `wRuns 0 [1, 3] 4 = 1`), so
the agreement bound of `wJL_agree` is needed. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 1 < 0 + ([1, 3] : List ℕ).sum ∧ ZK60.Exec.Link.wRuns 0 ([1, 3] ++ [5]) 1 = 3
    ∧ ZK60.Exec.Link.wRuns 0 [1, 3] 1 = 3
  honestAccepts _ := ZK60.Exec.Link.wRuns 0 ([1, 3] ++ [5]) 4 = 5 ∧ ZK60.Exec.Link.wRuns 0 [1, 3] 4 = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterWidths
