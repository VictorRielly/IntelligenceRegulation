/-
J100, piece 9: **the J100 step rule**: two-wide steps at every K4 challenge on J's block transcript and on the
tower's transcript (`K_open`), its agreement with the installed rules `JTower.wJ` and `LaterWidths.wJL`, and the step
parses of J's block run and of a rung under it.

The installed rules read `M`'s runs from `M`'s counter `cM` and the tower's runs after it; below `cM` (the header,
LogUp's `β, γ, α`, the slots) every width is `1`. At J100 each of LogUp's three challenges is ONE K4 value from TWO
squeezes (`Chal4.chal4`), so the block transcript's squeezes from the header's end are: LogUp's three runs of `d = 2`,
the slots' single squeezes, `M`'s runs `1, 2S + 2, mq` (`mq = 66` index squeezes at `Q_M = 261`), the bind's `d·wT`,
the gap `g`; then the first rung's `ε` and `kr` fold points (runs of `d`), positions (`m2`, unchanged), BAT `d·wB`;
then any later runs `lat` (`nsLatX`: W2, W3, BASE at width `d`).

* `wRuns_ones` (unit runs read as the default), `wRuns_repd` (inside `r` runs of width `d`), `wRuns_rungX`;
* `nsX`, `vX`, **`w4X`** (the rule with the challenge width `d` and `M`'s index count `mq` as parameters), **`wJ4`** (`d = 2`,
  `mq = 66`), `nsLatX`;
* **agreement**: `wX_one`: at `d = 1`, `mq = 64` the rule IS the installed `wJL` (every counter); `wX_one_nil`: and with no
  later runs it IS `wJ`; `nsLatX_one`: the later runs at `d = 1` ARE `nsLat`; `vX_hdr`, `vX_slot`: at J100 the header's
  and the slots' counters still have width `1` (the rule the Sc, define-draw and IO chain lemmas read, `W1`, agrees
  there: `WinAg.WAgree`);
* lookups `vX_lk` (LogUp's runs), `vX_m0`, `vX_m1`, `vX_m2`, `vX_bind`, `vX_fold`, `vX_pos`, `vX_bat`, `vX_lat`, and
  `wX_ofNat`;
* step lists `mStpsQ` (`mStpsQ_64`: at `64` it IS `Link.mStps`), `vS4` (J100's block steps up to `M`'s end; `vS4_one`: at
  `d = 1`, `mq = 64` its operations ARE the installed `vSJ`'s), `foldStpsX`, `rungStpsX` (`rungStpsX_one`: at `d = 1` it IS
  `rungStps`);
* parses: `stpOK_rep`, `stpOK_mStpsQ`, **`stpOK_vS4_bind`** (J100's block run through `M`, absorbs, the bind's `d·wT`
  draws parses under `w4X` from `0`), `stpOK_rungAtX`, **`stpOK_rungX`** (the first rung's run under `w4X` at `K_open`'s
  offset `o4X`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): LogUp's three two-squeeze runs `replicate 3 (sq 2)` parse under the rule
`wRuns 0 (replicate 3 2)` (by `stpOK_rep` and `wRuns_repd`, the lemmas `stpOK_vS4_bind` uses), and do NOT parse under
`W1` (the failure fixture: single squeezes cannot carry a K4 challenge). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWidths
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.J100.Widths4

open ZK60.Sound
open ZK60.Exec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWidths (wRuns_below nsLat wJL)

/-! ## 1. Generic lookups -/

/-- **Unit runs read as the default.** -/
theorem wRuns_ones (rest : List ℕ) : ∀ (r c k : ℕ),
    Link.wRuns c (List.replicate r 1 ++ rest) k = Link.wRuns (c + r) rest k
  | 0, c, k => by simp
  | r + 1, c, k => by
    rw [List.replicate_succ, List.cons_append]
    by_cases hk : k = c
    · rw [wRuns_head c 1 _ k hk, wRuns_below _ _ _ (by omega)]
    · rw [wRuns_cons_ne c 1 _ k hk, wRuns_ones rest r (c + 1) k, show c + 1 + r = c + (r + 1) by omega]

theorem rep_pos (r d : ℕ) (hd : 0 < d) : ∀ n ∈ List.replicate r d, 0 < n := by
  intro n hn
  rw [List.mem_replicate] at hn
  omega

/-- **Inside `r` runs of width `d ≥ 1`**, run `j` starts at `c + d·j` with width `d`. -/
theorem wRuns_repd (rest : List ℕ) (d : ℕ) (hd : 0 < d) : ∀ (r c j : ℕ), j < r →
    Link.wRuns c (List.replicate r d ++ rest) (c + d * j) = d
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, c, j, hj => by
    rw [List.replicate_succ, List.cons_append]
    rcases j with _ | j
    · exact wRuns_head c d _ _ (by simp)
    · rw [wRuns_cons_ne c d _ _ (by rw [Nat.mul_succ]; omega),
        show c + d * (j + 1) = c + d + d * j by rw [Nat.mul_succ]; omega]
      exact wRuns_repd rest d hd r (c + d) j (by omega)

/-- **A rung's runs at width `d`**: `d` at the `k + 1` challenge runs (`ε`, the fold points), `m` at the positions, `w`
at the BAT (`LaterWidths.wRuns_rung` at `d = 1`). -/
theorem wRuns_rungX (c d k m w : ℕ) (rest : List ℕ) (hd : 0 < d) (hm : 0 < m) :
    (∀ j, j ≤ k → Link.wRuns c (List.replicate (k + 1) d ++ ([m, w] ++ rest)) (c + d * j) = d)
      ∧ Link.wRuns c (List.replicate (k + 1) d ++ ([m, w] ++ rest)) (c + d * (k + 1)) = m
      ∧ Link.wRuns c (List.replicate (k + 1) d ++ ([m, w] ++ rest)) (c + d * (k + 1) + m) = w := by
  refine ⟨fun j hj => wRuns_repd _ d hd (k + 1) c j (by omega), ?_, ?_⟩
  · rw [wRuns_append _ _ _ _ (rep_pos _ d hd) (by simp only [List.sum_replicate, smul_eq_mul]; rw [Nat.mul_comm])]
    exact wRuns_head _ _ _ _ (by simp [List.sum_replicate, Nat.mul_comm])
  · rw [wRuns_append _ _ _ _ (rep_pos _ d hd)
      (by simp only [List.sum_replicate, smul_eq_mul]; rw [Nat.mul_comm]; omega), List.cons_append,
      wRuns_cons_ne _ _ _ _ (by simp [List.sum_replicate, Nat.mul_comm]; omega)]
    exact wRuns_head _ _ _ _ (by simp [List.sum_replicate, Nat.mul_comm])

/-! ## 2. The rule -/

section Rule

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **The runs from the header's last squeeze**: LogUp's three challenges (`d` squeezes each), the slots' single
squeezes, `M`'s runs `1, 2S + 2, mq`, the bind's `d·wT`, the gap `g`, the first rung's `ε` and `kr` fold points (`d`
each), its positions `m2` and BAT draws `d·wB`, then `lat`. -/
def nsX (d mq wT g kr m2 wB : ℕ) (lat : List ℕ) : List ℕ :=
  List.replicate 3 d ++ (List.replicate (Link.shapeSq J.P 0 J.P.geom.slots) 1
    ++ ([1, 2 * pr.S + 2, mq, d * wT, g] ++ (List.replicate (kr + 1) d ++ ([m2, d * wB] ++ lat))))

/-- The rule on natural counters. -/
def vX (d mq wT g kr m2 wB : ℕ) (lat : List ℕ) : ℕ → ℕ := Link.wRuns pr.hdrSq (nsX pr d mq wT g kr m2 wB lat)

/-- **The step rule with challenge width `d` and `M`'s index count `mq`.** -/
def w4X (d mq wT g kr m2 wB : ℕ) (lat : List ℕ) : UInt64 → ℕ := fun k => vX pr d mq wT g kr m2 wB lat k.toNat

/-- **The J100 step rule**: two-wide steps at every K4 challenge, `M`'s `66` index squeezes (`Q_M = 261`). -/
def wJ4 (wT g kr m2 wB : ℕ) (lat : List ℕ) : UInt64 → ℕ := w4X pr 2 66 wT g kr m2 wB lat

/-- **The later rungs' runs at width `d`**: W2's and W3's `ε` and fold points, positions, BAT; BASE's `λ` and positions. -/
def nsLatX (d k2 m22 wB2 k3 m23 wB3 m2B : ℕ) : List ℕ :=
  List.replicate (k2 + 1) d ++ ([m22, d * wB2] ++ (List.replicate (k3 + 1) d ++ ([m23, d * wB3] ++ [d, m2B])))

/-- **Agreement with the installed rule**: at `d = 1`, `mq = 64` the rule is `wJL` at every counter. -/
theorem wX_one (wT g kr m2 wB : ℕ) (lat : List ℕ) : w4X pr 1 64 wT g kr m2 wB lat = wJL pr wT g kr m2 wB lat := by
  funext k
  unfold w4X vX nsX wJL
  rw [wRuns_ones, wRuns_ones]
  congr 1
  rw [nsJ_eq]
  simp

/-- **And with no later runs it is `wJ`.** -/
theorem wX_one_nil (wT g kr m2 wB : ℕ) : w4X pr 1 64 wT g kr m2 wB [] = wJ pr wT g kr m2 wB := by
  rw [wX_one]
  funext k
  unfold wJL wJ
  rw [List.append_nil]

/-- **The later runs at `d = 1` are the installed `nsLat`.** -/
theorem nsLatX_one (k2 m22 wB2 k3 m23 wB3 m2B : ℕ) :
    nsLatX 1 k2 m22 wB2 k3 m23 wB3 m2B = nsLat k2 m22 wB2 k3 m23 wB3 m2B := by
  simp [nsLatX, nsLat]

variable (d mq wT g kr m2 wB : ℕ) (lat : List ℕ)

/-- `M`'s counter: after the header, LogUp's `3d` and the slots' squeezes. -/
def cMX : ℕ := pr.hdrSq + 3 * d + Link.shapeSq J.P 0 J.P.geom.slots

/-- The bind's counter: after `M`'s `2S + 3 + mq` squeezes. -/
def cBX : ℕ := cMX pr d + (2 * pr.S + 3) + mq

/-- The first rung's counter offset on `K_open`: after the bind's run and the gap. -/
def o4X : ℕ := cBX pr d mq + d * wT + g

/-- Where the first rung's runs end. -/
def oLX : ℕ := o4X pr d mq wT g + d * (kr + 1) + m2 + d * wB

theorem cMX_one : cMX pr 1 = pr.cM := by
  unfold cMX ZK60.J.Blk.JMProf.cM
  omega

/-- **The header's counters have width `1`.** -/
theorem vX_hdr (k : ℕ) (hk : k < pr.hdrSq) : vX pr d mq wT g kr m2 wB lat k = 1 := wRuns_below _ _ _ hk

/-- **LogUp's runs**: width `d` at `hdrSq + d·i`, `i < 3`. -/
theorem vX_lk (hd : 0 < d) (i : ℕ) (hi : i < 3) : vX pr d mq wT g kr m2 wB lat (pr.hdrSq + d * i) = d :=
  wRuns_repd _ d hd 3 _ i hi

/-- Past LogUp's runs, the rule reads the slots and the rest. -/
theorem vX_slots (hd : 0 < d) (k : ℕ) (hk : pr.hdrSq + 3 * d ≤ k) :
    vX pr d mq wT g kr m2 wB lat k = Link.wRuns (pr.hdrSq + 3 * d) (List.replicate (Link.shapeSq J.P 0 J.P.geom.slots) 1
      ++ ([1, 2 * pr.S + 2, mq, d * wT, g] ++ (List.replicate (kr + 1) d ++ ([m2, d * wB] ++ lat)))) k := by
  unfold vX nsX
  rw [wRuns_append _ _ _ _ (rep_pos 3 d hd) (by simp only [List.sum_replicate, smul_eq_mul]; omega)]
  congr 1
  simp only [List.sum_replicate, smul_eq_mul]

/-- **The slots' counters have width `1`.** -/
theorem vX_slot (hd : 0 < d) (j : ℕ) (hj : j < Link.shapeSq J.P 0 J.P.geom.slots) :
    vX pr d mq wT g kr m2 wB lat (pr.hdrSq + 3 * d + j) = 1 := by
  rw [vX_slots pr d mq wT g kr m2 wB lat hd _ (by omega), wRuns_ones, wRuns_below _ _ _ (by omega)]

/-- From `M`'s counter on. -/
theorem vX_tl (hd : 0 < d) (k : ℕ) (hk : cMX pr d ≤ k) :
    vX pr d mq wT g kr m2 wB lat k
      = Link.wRuns (cMX pr d) (1 :: (2 * pr.S + 2) :: mq :: (d * wT) :: g
          :: (List.replicate (kr + 1) d ++ ([m2, d * wB] ++ lat))) k := by
  unfold cMX at hk ⊢
  rw [vX_slots pr d mq wT g kr m2 wB lat hd _ (by omega), wRuns_ones]
  rfl

/-- `M`'s `θ` squeeze. -/
theorem vX_m0 (hd : 0 < d) : vX pr d mq wT g kr m2 wB lat (cMX pr d) = 1 := by
  rw [vX_tl pr d mq wT g kr m2 wB lat hd _ le_rfl]
  exact wRuns_head _ _ _ _ rfl

/-- `M`'s row coefficients. -/
theorem vX_m1 (hd : 0 < d) : vX pr d mq wT g kr m2 wB lat (cMX pr d + 1) = 2 * pr.S + 2 := by
  rw [vX_tl pr d mq wT g kr m2 wB lat hd _ (by omega), wRuns_cons_ne _ _ _ _ (by omega)]
  exact wRuns_head _ _ _ _ rfl

/-- `M`'s index squeezes. -/
theorem vX_m2 (hd : 0 < d) : vX pr d mq wT g kr m2 wB lat (cMX pr d + 1 + (2 * pr.S + 2)) = mq := by
  rw [vX_tl pr d mq wT g kr m2 wB lat hd _ (by omega), wRuns_cons_ne _ _ _ _ (by omega),
    wRuns_cons_ne _ _ _ _ (by omega)]
  exact wRuns_head _ _ _ _ rfl

/-- **The bind's draws**: `d·wT` squeezes at `cBX`. -/
theorem vX_bind (hd : 0 < d) (hmq : 0 < mq) : vX pr d mq wT g kr m2 wB lat (cBX pr d mq) = d * wT := by
  unfold cBX
  rw [vX_tl pr d mq wT g kr m2 wB lat hd _ (by omega), wRuns_cons_ne _ _ _ _ (by omega),
    wRuns_cons_ne _ _ _ _ (by omega), wRuns_cons_ne _ _ _ _ (by omega)]
  exact wRuns_head _ _ _ _ (by omega)

/-- From the first rung's offset on. -/
theorem vX_tl2 (hd : 0 < d) (hp : 0 < mq ∧ 0 < wT ∧ 0 < g) (k : ℕ) (hk : o4X pr d mq wT g ≤ k) :
    vX pr d mq wT g kr m2 wB lat k
      = Link.wRuns (o4X pr d mq wT g) (List.replicate (kr + 1) d ++ ([m2, d * wB] ++ lat)) k := by
  have hdw : 0 < d * wT := Nat.mul_pos hd hp.2.1
  unfold o4X cBX at hk ⊢
  rw [vX_tl pr d mq wT g kr m2 wB lat hd _ (by omega)]
  rw [show (1 :: (2 * pr.S + 2) :: mq :: (d * wT) :: g :: (List.replicate (kr + 1) d ++ ([m2, d * wB] ++ lat)))
      = [1, 2 * pr.S + 2, mq, d * wT, g] ++ (List.replicate (kr + 1) d ++ ([m2, d * wB] ++ lat)) from rfl,
    wRuns_append _ _ _ _ (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega) (by simp; omega)]
  congr 1
  simp
  omega

/-- **The first rung's `ε` and fold points**: width `d` at `o4X + d·j`, `j ≤ kr`. -/
theorem vX_fold (hd : 0 < d) (hp : 0 < mq ∧ 0 < wT ∧ 0 < g) (j : ℕ) (hj : j ≤ kr) :
    vX pr d mq wT g kr m2 wB lat (o4X pr d mq wT g + d * j) = d := by
  rw [vX_tl2 pr d mq wT g kr m2 wB lat hd hp _ (by omega)]
  exact wRuns_repd _ d hd (kr + 1) _ j (by omega)

/-- **The first rung's positions**: `m2` squeezes at `o4X + d·(kr + 1)`. -/
theorem vX_pos (hd : 0 < d) (hp : 0 < mq ∧ 0 < wT ∧ 0 < g) (hm2 : 0 < m2) :
    vX pr d mq wT g kr m2 wB lat (o4X pr d mq wT g + d * (kr + 1)) = m2 := by
  rw [vX_tl2 pr d mq wT g kr m2 wB lat hd hp _ (by omega)]
  exact (wRuns_rungX _ d kr m2 _ lat hd hm2).2.1

/-- **The first rung's BAT draws**: `d·wB` squeezes after the positions. -/
theorem vX_bat (hd : 0 < d) (hp : 0 < mq ∧ 0 < wT ∧ 0 < g) (hm2 : 0 < m2) :
    vX pr d mq wT g kr m2 wB lat (o4X pr d mq wT g + d * (kr + 1) + m2) = d * wB := by
  rw [vX_tl2 pr d mq wT g kr m2 wB lat hd hp _ (by omega)]
  exact (wRuns_rungX _ d kr m2 _ lat hd hm2).2.2

/-- **Past the first rung, the rule reads the later runs `lat`** from `oLX`. -/
theorem vX_lat (hd : 0 < d) (hp : 0 < mq ∧ 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (k : ℕ)
    (hk : oLX pr d mq wT g kr m2 wB ≤ k) :
    vX pr d mq wT g kr m2 wB lat k = Link.wRuns (oLX pr d mq wT g kr m2 wB) lat k := by
  have hdw : 0 < d * wB := Nat.mul_pos hd hp.2.2.2.2
  unfold oLX at hk ⊢
  rw [vX_tl2 pr d mq wT g kr m2 wB lat hd ⟨hp.1, hp.2.1, hp.2.2.1⟩ _ (by omega),
    wRuns_append _ _ _ _ (rep_pos _ d hd) (by simp [List.sum_replicate]; rw [Nat.mul_comm]; omega),
    wRuns_append _ _ _ _ (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega)
      (by simp [List.sum_replicate]; rw [Nat.mul_comm]; omega)]
  congr 1
  simp [List.sum_replicate]
  rw [Nat.mul_comm]
  omega

/-- The rule at a counter below `2^64`. -/
theorem wX_ofNat (k : ℕ) (hk : k < 2 ^ 64) :
    w4X pr d mq wT g kr m2 wB lat (UInt64.ofNat k) = vX pr d mq wT g kr m2 wB lat k := by
  unfold w4X
  rw [Link.u64_ofNat_toNat hk]

end Rule

/-! ## 3. Step lists and their parses -/

section Steps

/-- **`M`'s steps with `mq` index squeezes.** -/
def mStpsQ (S mq : ℕ) (mo : Block.MaskOpening) : List Link.Stp := Link.mPre S mo ++ [.sq mq]

/-- At `64` index squeezes they are the installed `Link.mStps`. -/
theorem mStpsQ_64 (S : ℕ) (mo : Block.MaskOpening) : mStpsQ S 64 mo = Link.mStps S mo := rfl

theorem stpsSq_mStpsQ (S mq : ℕ) (mo : Block.MaskOpening) : Link.stpsSq (mStpsQ S mq mo) = 2 * S + 3 + mq := by
  unfold mStpsQ
  rw [Link.stpsSq_append, Link.stpsSq_mPre]
  rfl

/-- `M`'s steps parse when the widths at its three runs are `1`, `2S + 2`, `mq`. -/
theorem stpOK_mStpsQ (W : UInt64 → ℕ) (S c mq : ℕ) (mo : Block.MaskOpening) (hmq : 0 < mq)
    (h1 : W (UInt64.ofNat c) = 1) (h2 : W (UInt64.ofNat (c + 1)) = 2 * S + 2)
    (h3 : W (UInt64.ofNat (c + 1 + (2 * S + 2))) = mq) :
    Link.StpOK W (UInt64.ofNat c) (mStpsQ S mq mo) := by
  unfold mStpsQ
  refine Link.StpOK.append W _ _ _ ⟨h1, Nat.one_pos, ?_, by omega, trivial⟩ ?_
  · rw [Link.u64_ofNat_add]
    exact h2
  · rw [Link.stpsSq_mPre, Link.u64_ofNat_add, show c + (2 * S + 3) = c + 1 + (2 * S + 2) by omega]
    exact ⟨h3, hmq, trivial⟩

/-- **`r` runs of `d` squeezes** parse where the rule reads `d` at their counters. -/
theorem stpOK_rep (W : UInt64 → ℕ) (d : ℕ) (hd : 0 < d) (rest : List Link.Stp) : ∀ (r c : ℕ),
    (∀ i, i < r → W (UInt64.ofNat (c + d * i)) = d) → Link.StpOK W (UInt64.ofNat (c + d * r)) rest →
    Link.StpOK W (UInt64.ofNat c) (List.replicate r (Link.Stp.sq d) ++ rest)
  | 0, c, _, h => by simpa using h
  | r + 1, c, hW, h => by
    rw [List.replicate_succ, List.cons_append]
    refine ⟨by simpa using hW 0 (by omega), hd, ?_⟩
    rw [Link.u64_ofNat_add]
    refine stpOK_rep W d hd rest r (c + d) (fun i hi => ?_) ?_
    · rw [show c + d + d * i = c + d * (i + 1) by rw [Nat.mul_succ]; omega]
      exact hW (i + 1) (by omega)
    · rw [show c + d + d * r = c + d * (r + 1) by rw [Nat.mul_succ]; omega]
      exact h

theorem stpsSq_rep (d r : ℕ) : Link.stpsSq (List.replicate r (Link.Stp.sq d)) = r * d := by
  induction r with
  | zero => simp [Link.stpsSq]
  | succ r ih =>
    rw [List.replicate_succ, Link.stpsSq_cons, ih]
    simp only [Link.Stp.nsq]
    rw [Nat.succ_mul]
    omega

/-- **Fold rounds at width `d`**: each one absorb and a run of `d` squeezes (one K4 fold point at `d = 2`). -/
def foldStpsX (d : ℕ) (fs : List (List UInt8 × List UInt8)) : List Link.Stp :=
  fs.flatMap (fun f => [Link.Stp.ab f.1 f.2, Link.Stp.sq d])

theorem foldStpsX_one (fs : List (List UInt8 × List UInt8)) : foldStpsX 1 fs = foldStps fs := rfl

theorem stpsSq_foldsX (d : ℕ) : ∀ fs : List (List UInt8 × List UInt8), Link.stpsSq (foldStpsX d fs) = d * fs.length
  | [] => rfl
  | f :: fs => by
    have ih := stpsSq_foldsX d fs
    simp only [foldStpsX, List.flatMap_cons] at ih ⊢
    rw [Link.stpsSq_append, ih]
    simp only [Link.stpsSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Link.Stp.nsq, List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem stpOK_foldsX (W : UInt64 → ℕ) (d : ℕ) (hd : 0 < d) : ∀ (c : ℕ) (fs : List (List UInt8 × List UInt8)),
    (∀ j, j < fs.length → W (UInt64.ofNat (c + d * j)) = d) → Link.StpOK W (UInt64.ofNat c) (foldStpsX d fs)
  | _, [], _ => trivial
  | c, f :: fs, h => by
    simp only [foldStpsX, List.flatMap_cons, List.cons_append, List.nil_append]
    refine ⟨by simpa using h 0 (by simp), hd, ?_⟩
    rw [Link.u64_ofNat_add]
    exact stpOK_foldsX W d hd (c + d) fs (fun j hj => by
      rw [show c + d + d * j = c + d * (j + 1) by rw [Nat.mul_succ]; omega]
      exact h (j + 1) (by simp only [List.length_cons]; omega))

/-- **A rung's run at width `d`**: absorbs, `ε` (`d` squeezes), the fold rounds, absorbs, the positions' `m2`
squeezes, absorbs, the BAT's `wB` squeezes. -/
def rungStpsX (d : ℕ) (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8)) (mid post : List Link.Stp)
    (m2 wB : ℕ) : List Link.Stp :=
  pre ++ (Link.Stp.sq d :: (foldStpsX d fs ++ (mid ++ (Link.Stp.sq m2 :: (post ++ [Link.Stp.sq wB])))))

/-- At `d = 1` it is the installed `rungStps`. -/
theorem rungStpsX_one (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8)) (mid post : List Link.Stp)
    (m2 wB : ℕ) : rungStpsX 1 pre fs mid post m2 wB = rungStps pre fs mid post m2 wB := rfl

/-- **A rung's steps at width `d` parse under any rule with the rung's lookups.** -/
theorem stpOK_rungAtX (W : UInt64 → ℕ) (d c : ℕ) (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8))
    (mid post : List Link.Stp) (m2 wB : ℕ) (hpre : AbOnly pre) (hmid : AbOnly mid) (hpost : AbOnly post)
    (hd : 0 < d) (pm2 : 0 < m2) (pwB : 0 < wB) (h0 : W (UInt64.ofNat c) = d)
    (hf : ∀ j, j < fs.length → W (UInt64.ofNat (c + d + d * j)) = d)
    (hm : W (UInt64.ofNat (c + d + d * fs.length)) = m2)
    (hb : W (UInt64.ofNat (c + d + d * fs.length + m2)) = wB) :
    Link.StpOK W (UInt64.ofNat c) (rungStpsX d pre fs mid post m2 wB) := by
  unfold rungStpsX
  refine stpOK_ab _ _ pre _ hpre ⟨h0, hd, ?_⟩
  rw [Link.u64_ofNat_add]
  refine Link.StpOK.append _ _ _ _ (stpOK_foldsX W d hd (c + d) fs hf) ?_
  rw [stpsSq_foldsX, Link.u64_ofNat_add]
  refine stpOK_ab _ _ mid _ hmid ⟨hm, pm2, ?_⟩
  rw [Link.u64_ofNat_add]
  exact stpOK_ab _ _ post _ hpost ⟨hb, pwB, trivial⟩

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **J100's block steps up to `M`'s end**: the header and `absorb_source(A)`, `M`'s root (single steps), LogUp's three
runs of `d` squeezes (one K4 challenge each at `d = 2`), `absorb_source(H)` and the slots (single steps), `M`'s steps
with `mq` index squeezes. -/
def vS4 (d mq : ℕ) (o : ZK60.J.Blk.JOut) : List Link.Stp :=
  Link.opsStps (o.1.1 ++ ZK60.J.Blk.jRootOpsA J.srcA o.2) ++ (List.replicate 3 (Link.Stp.sq d)
    ++ (Link.opsStps (ZK60.J.Blk.jRootOpsH J.srcH o.2 ++ Block.fullOps J.P 0 o.2.slots)
      ++ mStpsQ pr.S mq o.2.maskOpen))

/-- **At `d = 1`, `mq = 64` its operations are the installed `vSJ`'s.** -/
theorem vS4_one (o : ZK60.J.Blk.JOut) : Link.stpsOps (vS4 pr 1 64 o) = Link.stpsOps (ZK60.J.Blk.vSJ pr o) := by
  unfold vS4 ZK60.J.Blk.vSJ ZK60.J.Blk.jAllOps ZK60.J.Blk.jRootOps
  simp only [Link.stpsOps_append, Link.stpsOps_opsStps, mStpsQ_64, List.append_assoc]
  rfl

theorem jRootOpsA_sq (sA : ZK60.J.Blk.SrcShape) (core : Block.Core) : Link.sqN (ZK60.J.Blk.jRootOpsA sA core) = 0 := by
  simp [ZK60.J.Blk.jRootOpsA, ZK60.J.Blk.srcOps, Link.sqN]

theorem jRootOpsH_sq (sH : ZK60.J.Blk.SrcShape) (core : Block.Core) : Link.sqN (ZK60.J.Blk.jRootOpsH sH core) = 0 := by
  simp [ZK60.J.Blk.jRootOpsH, ZK60.J.Blk.srcOps, Link.sqN]

variable (d mq wT g kr m2 wB : ℕ) (lat : List ℕ)

/-- **J100's block run through `M`, then absorbs, then the bind's `d·wT` draws, parses under the rule** (premises as
`JTower.stpOK_vSJ_bind`: `hsq` the header's squeeze count, `hsh` the slots' squeeze count; the counters below `2^64`). -/
theorem stpOK_vS4_bind (hd : 0 < d) (hp : 0 < mq ∧ 0 < wT) (h64 : cBX pr d mq + d * wT < 2 ^ 64)
    (o : ZK60.J.Blk.JOut) (hsq : Link.sqN o.1.1 = pr.hdrSq)
    (hsh : Link.fullSq J.P 0 o.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) (ab : List Link.Stp) (hab : AbOnly ab) :
    Link.StpOK (w4X pr d mq wT g kr m2 wB lat) 0 (vS4 pr d mq o ++ (ab ++ [Link.Stp.sq (d * wT)])) := by
  have hcB : cMX pr d + (2 * pr.S + 3) + mq + d * wT < 2 ^ 64 := h64
  unfold cMX at hcB
  have hA : Link.sqN (o.1.1 ++ ZK60.J.Blk.jRootOpsA J.srcA o.2) = pr.hdrSq := by
    rw [Link.sqN_append, jRootOpsA_sq, hsq, Nat.add_zero]
  have hB : Link.sqN (ZK60.J.Blk.jRootOpsH J.srcH o.2 ++ Block.fullOps J.P 0 o.2.slots)
      = Link.shapeSq J.P 0 J.P.geom.slots := by
    rw [Link.sqN_append, jRootOpsH_sq, Link.fullOps_sq, hsh, Nat.zero_add]
  unfold vS4
  simp only [List.append_assoc]
  refine Link.StpOK.append _ (UInt64.ofNat 0) _ _ (Link.stpOK_opsStps _ 0 _ (fun j hj => by
    rw [Nat.zero_add, wX_ofNat pr d mq wT g kr m2 wB lat j (by omega)]
    exact vX_hdr pr d mq wT g kr m2 wB lat j (by omega))) ?_
  rw [Link.stpsSq_opsStps, hA, Link.u64_ofNat_add, Nat.zero_add]
  refine stpOK_rep _ d hd _ 3 pr.hdrSq (fun i hi => by
    have : d * i ≤ d * 3 := Nat.mul_le_mul_left d (by omega)
    rw [wX_ofNat pr d mq wT g kr m2 wB lat _ (by omega)]
    exact vX_lk pr d mq wT g kr m2 wB lat hd i hi) ?_
  rw [show pr.hdrSq + d * 3 = pr.hdrSq + 3 * d by rw [Nat.mul_comm]]
  refine Link.StpOK.append _ _ _ _ (Link.stpOK_opsStps _ _ _ (fun j hj => by
    rw [hB] at hj
    rw [wX_ofNat pr d mq wT g kr m2 wB lat _ (by omega)]
    exact vX_slot pr d mq wT g kr m2 wB lat hd j hj)) ?_
  rw [Link.stpsSq_opsStps, hB, Link.u64_ofNat_add]
  refine Link.StpOK.append _ _ _ _ (stpOK_mStpsQ _ pr.S _ mq _ hp.1
    (by rw [wX_ofNat pr d mq wT g kr m2 wB lat _ (by omega)]; exact vX_m0 pr d mq wT g kr m2 wB lat hd)
    (by rw [wX_ofNat pr d mq wT g kr m2 wB lat _ (by omega)]; exact vX_m1 pr d mq wT g kr m2 wB lat hd)
    (by
      rw [wX_ofNat pr d mq wT g kr m2 wB lat _ (by omega)]
      exact vX_m2 pr d mq wT g kr m2 wB lat hd)) ?_
  rw [stpsSq_mStpsQ, Link.u64_ofNat_add]
  refine stpOK_ab _ _ ab _ hab ⟨?_, Nat.mul_pos hd hp.2, trivial⟩
  rw [wX_ofNat pr d mq wT g kr m2 wB lat _ (by omega)]
  have := vX_bind pr d mq wT g kr m2 wB lat hd hp.1
  unfold cBX cMX at this
  rw [← this]
  congr 1
  omega

/-- **The first rung's run at width `d` parses under the rule read at `K_open`'s offset `o4X`.** -/
theorem stpOK_rungX (hd : 0 < d) (hp : 0 < mq ∧ 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB)
    (h64 : oLX pr d mq wT g kr m2 wB < 2 ^ 64) (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8))
    (mid post : List Link.Stp) (hpre : AbOnly pre) (hfs : fs.length = kr) (hmid : AbOnly mid) (hpost : AbOnly post) :
    Link.StpOK (fun c => w4X pr d mq wT g kr m2 wB lat (c + UInt64.ofNat (o4X pr d mq wT g))) (UInt64.ofNat 0)
      (rungStpsX d pre fs mid post m2 (d * wB)) := by
  have hp3 : 0 < mq ∧ 0 < wT ∧ 0 < g := ⟨hp.1, hp.2.1, hp.2.2.1⟩
  unfold oLX at h64
  have hW : ∀ j, j ≤ d * (kr + 1) + m2 → w4X pr d mq wT g kr m2 wB lat (UInt64.ofNat j + UInt64.ofNat (o4X pr d mq wT g))
      = vX pr d mq wT g kr m2 wB lat (o4X pr d mq wT g + j) := by
    intro j hj
    rw [Link.u64_ofNat_add, Nat.add_comm j, wX_ofNat pr d mq wT g kr m2 wB lat _ (by
      have : 0 < d * wB := Nat.mul_pos hd hp.2.2.2.2
      omega)]
  have hkr : d * kr + d = d * (kr + 1) := by rw [Nat.mul_succ]
  refine stpOK_rungAtX _ d 0 pre fs mid post m2 (d * wB) hpre hmid hpost hd hp.2.2.2.1
    (Nat.mul_pos hd hp.2.2.2.2) ?_ (fun j hj => ?_) ?_ ?_
  · rw [hW 0 (by omega), Nat.add_zero]
    have := vX_fold pr d mq wT g kr m2 wB lat hd hp3 0 (Nat.zero_le _)
    rwa [Nat.mul_zero, Nat.add_zero] at this
  · rw [hfs] at hj
    rw [hW _ (by
      have : d * j ≤ d * kr := Nat.mul_le_mul_left d (by omega)
      omega), show o4X pr d mq wT g + (0 + d + d * j) = o4X pr d mq wT g + d * (j + 1) by rw [Nat.mul_succ]; omega]
    exact vX_fold pr d mq wT g kr m2 wB lat hd hp3 (j + 1) (by omega)
  · rw [hfs, hW _ (by omega), show o4X pr d mq wT g + (0 + d + d * kr) = o4X pr d mq wT g + d * (kr + 1) by omega]
    exact vX_pos pr d mq wT g kr m2 wB lat hd hp3 hp.2.2.2.1
  · rw [hfs, hW _ (by omega),
      show o4X pr d mq wT g + (0 + d + d * kr + m2) = o4X pr d mq wT g + d * (kr + 1) + m2 by omega]
    exact vX_bat pr d mq wT g kr m2 wB lat hd hp3 hp.2.2.2.1

end Steps

/-! ## 4. Fixture -/

section Fixture

/-- The fixture's rule: LogUp's three runs of two squeezes from counter `0`. -/
def nvW4 : UInt64 → ℕ := fun c => Link.wRuns 0 (List.replicate 3 2 ++ []) c.toNat

/-- **LogUp's three K4 challenges parse under the two-wide rule.** -/
theorem nv_ok : Link.StpOK nvW4 (UInt64.ofNat 0) (List.replicate 3 (Link.Stp.sq 2) ++ []) :=
  stpOK_rep nvW4 2 (by norm_num) [] 3 0 (fun i hi => by
    unfold nvW4
    rw [Link.u64_ofNat_toNat (by omega)]
    exact wRuns_repd [] 2 (by norm_num) 3 0 i hi) trivial

/-- **Failure fixture: under single squeezes (`W1`) they do not.** -/
theorem nv_W1_fails : ¬ Link.StpOK W1 (UInt64.ofNat 0) (List.replicate 3 (Link.Stp.sq 2) ++ []) := by
  simp [Link.StpOK, W1]

/-- The component's non-vacuity (gate convention): LogUp's three two-squeeze runs parse under the two-wide rule (the
lemmas `stpOK_vS4_bind` uses) and not under `W1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (2 : ℕ) ≠ 1
  honestAccepts _ := Link.StpOK nvW4 (UInt64.ofNat 0) (List.replicate 3 (Link.Stp.sq 2) ++ [])
    ∧ ¬ Link.StpOK W1 (UInt64.ofNat 0) (List.replicate 3 (Link.Stp.sq 2) ++ [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), by show (2 : ℕ) ≠ 1; decide, nv_ok, nv_W1_fails⟩

end Fixture

end ZK60.Lib.SegmentRun.J100.Widths4
