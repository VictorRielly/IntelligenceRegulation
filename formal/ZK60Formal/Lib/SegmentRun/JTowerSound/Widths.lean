/-
D102 step 7, lane J7 tower soundness, bridge B4 seventh piece (D63, profile J `w16b6j-dev-v1`): **one width function
for J's first-rung window** (record item 3 (b), session-5 finding (iv)), with the step parse (`Link.StpOK`) of the
block transcript's run through the bind and of the first rung's run under `K_open`.

Every `new_tagged` transcript restarts its squeeze counter at `0`; `toTK` reads a squeeze at counter `c` under key `k`
as `c + off k`. J's first-rung window has two squeezing transcripts:
* the block transcript (key `key`, offset `0`): width `1` below `M`'s window `cM` (header, J's root operations, slots),
  `M`'s three runs `1, 2S + 2, 64` (`JBlockM.lean`'s `pr.ns`), then the bind's draws (`bindBlock`: four absorbs, then
  `|va| + |vh|` one-squeeze draws) as ONE run of `wT` squeezes at `cB = cM + (2S + 67)`;
* the first rung's transcript (key `K_open`, offset `oJ = cB + wT + g`): `firstT0`'s and `firstStartT`'s absorbs, `ε`
  (one squeeze), `kr` fold rounds (`advance`: one absorb, one squeeze), the W2 root's absorb, the positions
  (`challengeIndices`: `⌈checks/4⌉` squeezes, a FIXED count: `idxLoop` has no rejection), `blockT3`'s absorbs and the
  BAT label, the BAT draws (`draws`: `1 + 2·|gens|` squeezes) as one run `wB`.
The anchor and context transcripts (key `K_open` too) only absorb.

* `cB`, `nsJ` (the runs `pr.ns ++ [wT, g] ++ replicate (kr + 1) 1 ++ [m2, wB]` from `cM`), **`wJ`**, `oJ`;
* `wRuns_cons_ne`, `wRuns_head`, `wRuns_append`, `wRuns_rep` (generic `Link.wRuns` lookups);
* `wJ_pos`, `wJ_le`, `wJ_lt`, `wJ_r0`, `wJ_r1`, `wJ_r2` (as `JMProf.W` on and below `M`), `wJ_cB` (`wT` at the bind),
  `wJ_open` (`1` at `oJ + j`, `j ≤ kr`), `wJ_pos2` (`m2` at `oJ + kr + 1`), `wJ_bat` (`wB` after the positions);
* `AbOnly`, `stpOK_ab`, `stpsSq_ab`, `foldStps`, `stpOK_folds`, `stpsSq_folds`;
* **`stpOK_vSJ_bind`**: J's run through `M` (`vSJ pr o`), then any absorbs, then one run of `wT` squeezes, parses
  under `wJ` from `0` (premises `hsq`: the header has `pr.hdrSq` squeezes (Neon ruling 02:53:00Z: a NAMED premise),
  `hsh`: the slots' squeeze count is the shape's, as `JBlockM.stpOK_vSJ`);
* `rungStps`, **`stpOK_rung`**: the first rung's run (absorbs, `ε`, `kr` fold rounds, absorbs, `m2` position squeezes,
  absorbs, `wB` BAT squeezes) parses under `wJ` read at `c + oJ` from `0`;
* `offJ` (`0` on the block key, `oJ` on `K_open`), `offJ_key`, `offJ_open`.

No probability bound here. Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstAdapt

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec

section WRuns

theorem wRuns_cons_ne (c n : ℕ) (ns : List ℕ) (k : ℕ) (h : k ≠ c) :
    Link.wRuns c (n :: ns) k = Link.wRuns (c + n) ns k := by
  simp [Link.wRuns, h]

theorem wRuns_head (c n : ℕ) (ns : List ℕ) (k : ℕ) (h : k = c) : Link.wRuns c (n :: ns) k = n := by
  simp [Link.wRuns, h]

/-- Past a prefix of positive runs, the lookup reads the rest from the prefix's end. -/
theorem wRuns_append : ∀ (c : ℕ) (a b : List ℕ) (k : ℕ), (∀ n ∈ a, 0 < n) → c + a.sum ≤ k →
    Link.wRuns c (a ++ b) k = Link.wRuns (c + a.sum) b k
  | c, [], b, k, _, _ => by simp
  | c, n :: a, b, k, ha, hk => by
    have hn := ha n List.mem_cons_self
    simp only [List.sum_cons] at hk
    rw [List.cons_append, wRuns_cons_ne c n _ k (by omega),
      wRuns_append (c + n) a b k (fun m hm => ha m (List.mem_cons_of_mem _ hm)) (by omega)]
    simp only [List.sum_cons, Nat.add_assoc]

/-- Inside a block of `r` width-1 runs every lookup is `1`. -/
theorem wRuns_rep (rest : List ℕ) : ∀ (r c j : ℕ), j < r → Link.wRuns c (List.replicate r 1 ++ rest) (c + j) = 1
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, c, j, hj => by
    rw [List.replicate_succ, List.cons_append]
    rcases j with _ | j
    · exact wRuns_head c 1 _ _ (Nat.add_zero c)
    · rw [wRuns_cons_ne c 1 _ _ (by omega), show c + (j + 1) = c + 1 + j by omega]
      exact wRuns_rep rest r (c + 1) j (by omega)

end WRuns

section Steps

/-- **Steps that only absorb.** -/
def AbOnly (ss : List Link.Stp) : Prop := ∀ s ∈ ss, ∃ l x, s = Link.Stp.ab l x

theorem stpOK_ab (W : UInt64 → ℕ) (c : UInt64) : ∀ (a b : List Link.Stp), AbOnly a → Link.StpOK W c b →
    Link.StpOK W c (a ++ b)
  | [], b, _, hb => hb
  | s :: a, b, ha, hb => by
    obtain ⟨l, x, rfl⟩ := ha s List.mem_cons_self
    exact stpOK_ab W c a b (fun t ht => ha t (List.mem_cons_of_mem _ ht)) hb

theorem stpsSq_ab : ∀ (a : List Link.Stp), AbOnly a → Link.stpsSq a = 0
  | [], _ => rfl
  | s :: a, ha => by
    obtain ⟨l, x, rfl⟩ := ha s List.mem_cons_self
    rw [Link.stpsSq_cons, stpsSq_ab a (fun t ht => ha t (List.mem_cons_of_mem _ ht))]
    rfl

/-- **Fold rounds**: each one absorb (the round's message) and one squeeze (its challenge), as `advance`. -/
def foldStps (fs : List (List UInt8 × List UInt8)) : List Link.Stp :=
  fs.flatMap (fun f => [Link.Stp.ab f.1 f.2, Link.Stp.sq 1])

theorem stpsSq_folds : ∀ fs : List (List UInt8 × List UInt8), Link.stpsSq (foldStps fs) = fs.length
  | [] => rfl
  | f :: fs => by
    have ih := stpsSq_folds fs
    simp only [foldStps, List.flatMap_cons] at ih ⊢
    rw [Link.stpsSq_append, ih]
    simp only [Link.stpsSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Link.Stp.nsq, List.length_cons]
    omega

theorem stpOK_folds (W : UInt64 → ℕ) : ∀ (c : ℕ) (fs : List (List UInt8 × List UInt8)),
    (∀ j, j < fs.length → W (UInt64.ofNat (c + j)) = 1) → Link.StpOK W (UInt64.ofNat c) (foldStps fs)
  | _, [], _ => trivial
  | c, f :: fs, h => by
    simp only [foldStps, List.flatMap_cons, List.cons_append, List.nil_append]
    refine ⟨by simpa using h 0 (by simp), Nat.one_pos, ?_⟩
    rw [Link.u64_ofNat_add]
    exact stpOK_folds W (c + 1) fs (fun j hj => by
      rw [show c + 1 + j = c + (j + 1) by omega]
      exact h (j + 1) (by simp only [List.length_cons]; omega))

/-- **The first rung's run under `K_open`**: absorbs (`firstT0`, `firstStartT`), `ε`, the fold rounds, absorbs (the
W2 root), the positions' `m2` squeezes, absorbs (`blockT3`, the BAT label), the BAT's `wB` squeezes. -/
def rungStps (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8)) (mid post : List Link.Stp) (m2 wB : ℕ) :
    List Link.Stp :=
  pre ++ (Link.Stp.sq 1 :: (foldStps fs ++ (mid ++ (Link.Stp.sq m2 :: (post ++ [Link.Stp.sq wB])))))

/-- **The counter offsets**: `oJ` on the first rung's key `K_open`, `0` elsewhere. -/
def offJ (kOpen : Dig) (o : ℕ) : Option Dig → UInt64 := fun k => if k = some kOpen then UInt64.ofNat o else 0

theorem offJ_open (kOpen : Dig) (o : ℕ) : offJ kOpen o (some kOpen) = UInt64.ofNat o := by
  simp [offJ]

theorem offJ_key (kOpen : Dig) (o : ℕ) (key : Option Dig) (h : key ≠ some kOpen) : offJ kOpen o key = 0 := by
  simp [offJ, h]

end Steps

section Widths

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **The bind's counter** on the block transcript: after `M`'s `2S + 67` squeezes. -/
def cB : ℕ := pr.cM + (2 * pr.S + 67)

/-- **J's first-rung window's runs from `M`'s counter**: `M`'s three runs, the bind's `wT` draws, a gap run `g`
(the block transcript's counters end there), the `kr + 1` width-1 runs (`ε`, the fold rounds) and the positions'
`m2` and the BAT's `wB` squeezes of the first rung's transcript (read at the offset `oJ`). -/
def nsJ (wT g kr m2 wB : ℕ) : List ℕ := pr.ns ++ [wT, g] ++ List.replicate (kr + 1) 1 ++ [m2, wB]

/-- **The width function for J's first-rung window.** -/
def wJ (wT g kr m2 wB : ℕ) : UInt64 → ℕ := fun k => Link.wRuns pr.cM (nsJ pr wT g kr m2 wB) k.toNat

/-- **The first rung's counter offset**: after the bind's run and the gap. -/
def oJ (wT g : ℕ) : ℕ := cB pr + wT + g

variable (wT g kr m2 wB : ℕ)

theorem nsJ_eq : nsJ pr wT g kr m2 wB = [1, 2 * pr.S + 2, 64, wT, g] ++ (List.replicate (kr + 1) 1 ++ [m2, wB]) := by
  simp [nsJ, ZK60.J.Blk.JMProf.ns]

theorem nsJ_pos (hwT : 0 < wT) (hg : 0 < g) (hm2 : 0 < m2) (hwB : 0 < wB) : ∀ n ∈ nsJ pr wT g kr m2 wB, 0 < n := by
  intro n hn
  rw [nsJ_eq] at hn
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.mem_nil_iff, or_false] at hn
  omega

theorem wJ_pos (hwT : 0 < wT) (hg : 0 < g) (hm2 : 0 < m2) (hwB : 0 < wB) : ∀ k, 0 < wJ pr wT g kr m2 wB k :=
  fun _ => Link.wRuns_pos _ _ (nsJ_pos pr wT g kr m2 wB hwT hg hm2 hwB) _

theorem wJ_le (hwT : wT ≤ 2 ^ 64) (hg : g ≤ 2 ^ 64) (hm2 : m2 ≤ 2 ^ 64) (hwB : wB ≤ 2 ^ 64) :
    ∀ k, wJ pr wT g kr m2 wB k ≤ 2 ^ 64 := by
  have h4 := pr.hS
  refine fun k => Link.wRuns_le _ _ _ (by norm_num) (fun n hn => ?_) _
  rw [nsJ_eq] at hn
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.mem_nil_iff, or_false] at hn
  omega

variable (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (h64 : oJ pr wT g + kr + 1 + m2 + wB < 2 ^ 64)
include hp h64

theorem cM_add_lt : pr.cM + (2 * pr.S + 67) + wT + g + kr + 1 + m2 + wB < 2 ^ 64 := by
  unfold oJ cB at h64
  omega

theorem nsJ_pos' : ∀ n ∈ nsJ pr wT g kr m2 wB, 0 < n := nsJ_pos pr wT g kr m2 wB hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-- The lookup of `wJ` at a counter below `2^64`. -/
theorem wJ_ofNat (k : ℕ) (hk : k ≤ oJ pr wT g + kr + 1 + m2 + wB) :
    wJ pr wT g kr m2 wB (UInt64.ofNat k) = Link.wRuns pr.cM (nsJ pr wT g kr m2 wB) k := by
  unfold wJ
  rw [Link.u64_ofNat_toNat (by omega)]

/-- Below `M`'s window every width is `1` (as `JMProf.W_lt`). -/
theorem wJ_lt (k : ℕ) (hk : k < pr.cM) : wJ pr wT g kr m2 wB (UInt64.ofNat k) = 1 := by
  have := cM_add_lt pr wT g kr m2 wB hp h64
  rw [wJ_ofNat pr wT g kr m2 wB hp h64 k (by unfold oJ cB; omega)]
  exact Link.wRuns_lt _ _ (nsJ_pos' pr wT g kr m2 wB hp h64) k hk

/-- `M`'s `θ` squeeze. -/
theorem wJ_r0 : wJ pr wT g kr m2 wB (UInt64.ofNat pr.cM) = 1 := by
  rw [wJ_ofNat pr wT g kr m2 wB hp h64 _ (by unfold oJ cB; omega), nsJ_eq]
  exact wRuns_head _ _ _ _ rfl

/-- `M`'s row coefficients. -/
theorem wJ_r1 : wJ pr wT g kr m2 wB (UInt64.ofNat (pr.cM + 1)) = 2 * pr.S + 2 := by
  rw [wJ_ofNat pr wT g kr m2 wB hp h64 _ (by unfold oJ cB; omega), nsJ_eq, List.cons_append,
    wRuns_cons_ne _ _ _ _ (by omega), List.cons_append]
  exact wRuns_head _ _ _ _ rfl

/-- `M`'s indices. -/
theorem wJ_r2 : wJ pr wT g kr m2 wB (UInt64.ofNat (pr.cM + 1 + (2 * pr.S + 2))) = 64 := by
  rw [wJ_ofNat pr wT g kr m2 wB hp h64 _ (by unfold oJ cB; omega), nsJ_eq, List.cons_append,
    wRuns_cons_ne _ _ _ _ (by omega), List.cons_append, wRuns_cons_ne _ _ _ _ (by omega), List.cons_append]
  exact wRuns_head _ _ _ _ rfl

/-- **The bind's draws**: one run of `wT` squeezes at `cB`. -/
theorem wJ_cB : wJ pr wT g kr m2 wB (UInt64.ofNat (cB pr)) = wT := by
  rw [wJ_ofNat pr wT g kr m2 wB hp h64 _ (by unfold oJ; omega), nsJ_eq, List.cons_append,
    wRuns_cons_ne _ _ _ _ (by unfold cB; omega), List.cons_append, wRuns_cons_ne _ _ _ _ (by unfold cB; omega),
    List.cons_append, wRuns_cons_ne _ _ _ _ (by unfold cB; omega), List.cons_append]
  exact wRuns_head _ _ _ _ (by unfold cB; omega)

/-- The lookup past the block transcript's runs. -/
theorem wJ_tail (k : ℕ) (hk : oJ pr wT g ≤ k) (hk' : k ≤ oJ pr wT g + kr + 1 + m2 + wB) :
    wJ pr wT g kr m2 wB (UInt64.ofNat k) = Link.wRuns (oJ pr wT g) (List.replicate (kr + 1) 1 ++ [m2, wB]) k := by
  rw [wJ_ofNat pr wT g kr m2 wB hp h64 k hk', nsJ_eq, wRuns_append _ _ _ _ (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega) (by unfold oJ cB at hk; simp; omega)]
  congr 1
  unfold oJ cB
  simp
  omega

/-- **The first rung's `ε` and fold rounds**: width `1` at `oJ + j`, `j ≤ kr`. -/
theorem wJ_open (j : ℕ) (hj : j ≤ kr) : wJ pr wT g kr m2 wB (UInt64.ofNat (oJ pr wT g + j)) = 1 := by
  rw [wJ_tail pr wT g kr m2 wB hp h64 _ (by omega) (by omega)]
  exact wRuns_rep _ (kr + 1) _ j (by omega)

/-- **The first rung's positions**: `m2` squeezes at `oJ + kr + 1`. -/
theorem wJ_pos2 : wJ pr wT g kr m2 wB (UInt64.ofNat (oJ pr wT g + (kr + 1))) = m2 := by
  rw [wJ_tail pr wT g kr m2 wB hp h64 _ (by omega) (by omega), wRuns_append _ _ _ _ (by
    simp only [List.mem_replicate]; omega) (by simp)]
  exact wRuns_head _ _ _ _ (by simp)

/-- **The first rung's BAT draws**: `wB` squeezes after the positions. -/
theorem wJ_bat : wJ pr wT g kr m2 wB (UInt64.ofNat (oJ pr wT g + (kr + 1) + m2)) = wB := by
  rw [wJ_tail pr wT g kr m2 wB hp h64 _ (by omega) (by omega), wRuns_append _ _ _ _ (by
    simp only [List.mem_replicate]; omega) (by simp), wRuns_cons_ne _ _ _ _ (by simp; omega)]
  exact wRuns_head _ _ _ _ (by simp)

/-- **J's run through `M`, then absorbs, then the bind's `wT` draws, parses under `wJ`** (premises as
`JBlockM.stpOK_vSJ`: `hsq` the header's squeeze count, Neon's ruling 02:53:00Z; `hsh` the slots' squeeze count). -/
theorem stpOK_vSJ_bind (o : ZK60.J.Blk.JOut) (hsq : Link.sqN o.1.1 = pr.hdrSq)
    (hsh : Link.fullSq J.P 0 o.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) (ab : List Link.Stp) (hab : AbOnly ab) :
    Link.StpOK (wJ pr wT g kr m2 wB) 0 (ZK60.J.Blk.vSJ pr o ++ (ab ++ [Link.Stp.sq wT])) := by
  have hX : Link.sqN (ZK60.J.Blk.jAllOps J.P J.srcA J.srcH o) = pr.cM := by
    rw [ZK60.J.Blk.jAllOps, Link.sqN_append, Link.sqN_append, ZK60.J.Blk.jRootOps_sq, Link.fullOps_sq, hsq, hsh]
    rfl
  have hc0 : Link.StpOK (wJ pr wT g kr m2 wB) (UInt64.ofNat 0)
      (Link.opsStps (ZK60.J.Blk.jAllOps J.P J.srcA J.srcH o)) :=
    Link.stpOK_opsStps _ 0 _ (fun j hj => by rw [Nat.zero_add]; exact wJ_lt pr wT g kr m2 wB hp h64 j (by omega))
  rw [ZK60.J.Blk.vSJ, List.append_assoc]
  refine Link.StpOK.append _ 0 _ _ hc0 ?_
  rw [Link.stpsSq_opsStps, hX, Link.u64_zero_add]
  refine Link.StpOK.append _ _ _ _ (Link.stpOK_mStps _ pr.S pr.cM _ (wJ_r0 pr wT g kr m2 wB hp h64)
    (wJ_r1 pr wT g kr m2 wB hp h64) (wJ_r2 pr wT g kr m2 wB hp h64)) ?_
  rw [Link.stpsSq_mStps, Link.u64_ofNat_add]
  exact stpOK_ab _ _ ab _ hab ⟨wJ_cB pr wT g kr m2 wB hp h64, hp.1, trivial⟩

/-- **The first rung's run parses under `wJ` read at the offset `oJ`.** -/
theorem stpOK_rung (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8)) (mid post : List Link.Stp)
    (hpre : AbOnly pre) (hfs : fs.length = kr) (hmid : AbOnly mid) (hpost : AbOnly post) :
    Link.StpOK (fun c => wJ pr wT g kr m2 wB (c + UInt64.ofNat (oJ pr wT g))) (UInt64.ofNat 0)
      (rungStps pre fs mid post m2 wB) := by
  have hW : ∀ j, wJ pr wT g kr m2 wB (UInt64.ofNat j + UInt64.ofNat (oJ pr wT g))
      = wJ pr wT g kr m2 wB (UInt64.ofNat (oJ pr wT g + j)) := by
    intro j
    rw [Link.u64_ofNat_add, Nat.add_comm]
  unfold rungStps
  refine stpOK_ab _ _ pre _ hpre ⟨?_, Nat.one_pos, ?_⟩
  · beta_reduce
    rw [hW 0]
    exact wJ_open pr wT g kr m2 wB hp h64 0 (Nat.zero_le _)
  · rw [Link.u64_ofNat_add]
    refine Link.StpOK.append _ _ _ _ (stpOK_folds _ (0 + 1) fs (fun j hj => by
      rw [hW]
      exact wJ_open pr wT g kr m2 wB hp h64 (0 + 1 + j) (by omega))) ?_
    rw [stpsSq_folds, hfs, Link.u64_ofNat_add]
    refine stpOK_ab _ _ mid _ hmid ⟨?_, hp.2.2.1, ?_⟩
    · beta_reduce
      rw [hW, show oJ pr wT g + (0 + 1 + kr) = oJ pr wT g + (kr + 1) by omega]
      exact wJ_pos2 pr wT g kr m2 wB hp h64
    · rw [Link.u64_ofNat_add]
      refine stpOK_ab _ _ post _ hpost ⟨?_, hp.2.2.2, trivial⟩
      beta_reduce
      rw [hW, show oJ pr wT g + (0 + 1 + kr + m2) = oJ pr wT g + (kr + 1) + m2 by omega]
      exact wJ_bat pr wT g kr m2 wB hp h64

/-- **The block transcript's widths at offset `0`** (`key ≠ K_open`): the block run's parse premise of
`blockRun_nest` from `stpOK_vSJ_bind`. -/
theorem stpOK_vSJ_bind_off (kOpen : Dig) (key : Option Dig) (hk : key ≠ some kOpen) (o : ZK60.J.Blk.JOut)
    (hsq : Link.sqN o.1.1 = pr.hdrSq) (hsh : Link.fullSq J.P 0 o.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (ab : List Link.Stp) (hab : AbOnly ab) :
    Link.StpOK (fun c => wJ pr wT g kr m2 wB (c + offJ kOpen (oJ pr wT g) key)) 0
      (ZK60.J.Blk.vSJ pr o ++ (ab ++ [Link.Stp.sq wT])) := by
  have e : (fun c => wJ pr wT g kr m2 wB (c + offJ kOpen (oJ pr wT g) key)) = wJ pr wT g kr m2 wB := by
    funext c
    rw [offJ_key kOpen _ key hk, UInt64.add_zero]
  rw [e]
  exact stpOK_vSJ_bind pr wT g kr m2 wB hp h64 o hsq hsh ab hab

/-- **The first rung's widths at the offset of `K_open`.** -/
theorem stpOK_rung_off (kOpen : Dig) (pre : List Link.Stp) (fs : List (List UInt8 × List UInt8))
    (mid post : List Link.Stp) (hpre : AbOnly pre) (hfs : fs.length = kr) (hmid : AbOnly mid) (hpost : AbOnly post) :
    Link.StpOK (fun c => wJ pr wT g kr m2 wB (c + offJ kOpen (oJ pr wT g) (some kOpen))) (UInt64.ofNat 0)
      (rungStps pre fs mid post m2 wB) := by
  simp only [offJ_open]
  exact stpOK_rung pr wT g kr m2 wB hp h64 pre fs mid post hpre hfs hmid hpost

end Widths

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.Widths

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's widths: `ε` at `0`, one fold round at `1`, `m2 = 2` position squeezes at `2`, `wB = 3` BAT
squeezes at `4` (the layout of `nsJ`'s tail, from offset `0`). -/
def nvWj : UInt64 → ℕ := fun c => Link.wRuns 0 (List.replicate 2 1 ++ [2, 3]) c.toNat

/-- The fixture's rung: one absorb, `ε`, one fold round, the positions, the BAT. -/
def nvRung (m2 : ℕ) : List Link.Stp := rungStps [Link.Stp.ab [1] [2]] [([3], [4])] [] [] m2 3

/-- The component's non-vacuity (gate convention): the absorb-only premise holds for the fixture's prefix; the rung's
run with `m2 = 2` PARSES under the widths, and with `m2 = 3` (a positions run the widths do not announce) it does NOT. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := AbOnly [Link.Stp.ab [1] [2]]
  honestAccepts _ := Link.StpOK nvWj (UInt64.ofNat 0) (nvRung 2) ∧ ¬ Link.StpOK nvWj (UInt64.ofNat 0) (nvRung 3)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), fun s hs => ⟨[1], [2], by simpa using hs⟩, ?_, ?_⟩
  · simp (config := { decide := true }) [nvRung, rungStps, foldStps, Link.StpOK]
  · simp (config := { decide := true }) [nvRung, rungStps, foldStps, Link.StpOK]

end ZK60.Lib.SegmentRun.JTowerSound.Widths
