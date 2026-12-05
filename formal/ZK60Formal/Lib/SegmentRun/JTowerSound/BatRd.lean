/-
D102 step 7, lane J7 tower soundness, record item 2 (a-iv) (session 19): **the BAT draws the code reads are the
executable's draws.**

`firstBatchW` runs `draws` from the transcript after `blockT3`: the label absorb, the scalar draw, then two draws per
position (`drawStep`). Each accepting draw is `challenge_fp2` of one squeeze output. The code's reading
(`RdExec.beta_rd`) gives BAT draw `o` as `challengeFp2Of` of output `batOrder t o` of the same run of squeezes
(`rdB_exec`). Here:

* `psOf` (the pairs read off squeeze outputs: position index, then the two draws), `tgOf` (the batched target read
  off them), `psOf_length`, **`psOf_getElem`**;
* `drawField_val` (an accepting draw is `challenge_fp2` of the next squeeze output);
* **`foldl_drawStep_rd`** (an accepting run of `drawStep` records `psOf` of its `2·|gens|` outputs, and its target is
  `tgOf` of them);
* **`draws_rd`** (an accepting `draws`: the scalar is `challenge_fp2` of output `0`, the pairs are `psOf` of the
  outputs from `1`, the target is `tgOf` of them from `target·scalar`);
* **`beta_draws`** (on J's reading `hdRd .. ++ [BAT]` with the BAT outputs of an accepting `draws`, the code's draw
  `none` is the scalar, draw `(q, false)` is pair `q`'s `a`, draw `(q, true)` its `u`, all read in `K`).

No probability bound, no new premise. Witness `nonVacuity`: `psOf` of one position on two outputs is one pair, on one
output it is empty.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RdTgt

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (draws drawStep drawField)

section BatRd

/-- **The pairs read off squeeze outputs**: per position its index, then the draws of two consecutive outputs. -/
def psOf : List (ℕ × Fp2 × Fp2) → List Dig → List (ℕ × Fp2 × Fp2)
  | [], _ => []
  | _ :: _, [] => []
  | _ :: _, [_] => []
  | g :: gs, a :: u :: ds => (g.1, challengeFp2Of a, challengeFp2Of u) :: psOf gs ds

/-- **The batched target read off squeeze outputs**: from `s`, per position `+ a·fold + u·U` with the pair's draws. -/
def tgOf (gens : List (ℕ × Fp2 × Fp2)) (ds : List Dig) (s : Fp2) : Fp2 :=
  (gens.zip (psOf gens ds)).foldl (fun s p => (s.add (p.2.2.1.mul p.1.2.1)).add (p.2.2.2.mul p.1.2.2)) s

theorem psOf_nil (ds : List Dig) : psOf [] ds = [] := rfl

theorem tgOf_nil (ds : List Dig) (s : Fp2) : tgOf [] ds s = s := by
  rw [tgOf, List.zip_nil_left, List.foldl_nil]

theorem psOf_cons2 (g : ℕ × Fp2 × Fp2) (gs : List (ℕ × Fp2 × Fp2)) (a u : Dig) (ds : List Dig) :
    psOf (g :: gs) (a :: u :: ds) = (g.1, challengeFp2Of a, challengeFp2Of u) :: psOf gs ds := rfl

theorem tgOf_cons2 (g : ℕ × Fp2 × Fp2) (gs : List (ℕ × Fp2 × Fp2)) (a u : Dig) (ds : List Dig) (s : Fp2) :
    tgOf (g :: gs) (a :: u :: ds) s
      = tgOf gs ds ((s.add ((challengeFp2Of a).mul g.2.1)).add ((challengeFp2Of u).mul g.2.2)) := by
  rw [tgOf, psOf_cons2, List.zip_cons_cons, List.foldl_cons, tgOf]

theorem psOf_length : ∀ (gens : List (ℕ × Fp2 × Fp2)) (ds : List Dig), ds.length = 2 * gens.length →
    (psOf gens ds).length = gens.length
  | [], _, _ => by simp [psOf]
  | _ :: _, [], h => by simp at h
  | _ :: _, [_], h => by simp at h; omega
  | g :: gs, a :: u :: ds, h => by
    rw [psOf_cons2, List.length_cons, psOf_length gs ds (by simp at h; omega), List.length_cons]

/-- **Pair `q` read off the outputs**: position `q`'s index with the draws of outputs `2q` and `2q + 1`. -/
theorem psOf_getElem : ∀ (gens : List (ℕ × Fp2 × Fp2)) (ds : List Dig), ds.length = 2 * gens.length →
    ∀ (q : ℕ) (hq : q < gens.length),
    (psOf gens ds)[q]? = some ((gens[q]'hq).1, challengeFp2Of (ds.getD (2 * q) zeroDig),
      challengeFp2Of (ds.getD (2 * q + 1) zeroDig))
  | [], _, _, q, hq => absurd hq (by simp)
  | _ :: _, [], h, _, _ => by simp at h
  | _ :: _, [_], h, _, _ => by simp at h; omega
  | g :: gs, a :: u :: ds, h, 0, _ => by simp [psOf]
  | g :: gs, a :: u :: ds, h, q + 1, hq => by
    rw [psOf_cons2, List.getElem?_cons_succ,
      psOf_getElem gs ds (by simp at h; omega) q (by simp at hq; omega)]
    simp only [List.getElem_cons_succ, show 2 * (q + 1) = 2 * q + 1 + 1 by ring, List.getD_cons_succ]

variable (H : HIn → Dig)

/-- **An accepting draw is `challenge_fp2` of the next squeeze output.** -/
theorem drawField_val (t : Tr) (z : Bool) (w : Fp2) (t' : Tr) (h : drawField H t z = some (w, t')) :
    w = challengeFp2Of (t.squeeze H).1 ∧ t' = (t.squeeze H).2 := by
  unfold drawField at h
  dsimp only at h
  split_ifs at h
  have h' := (Option.some.inj h).symm
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- **An accepting run of `drawStep` records `psOf` of its `2·|gens|` squeeze outputs, its target `tgOf` of them.** -/
theorem foldl_drawStep_rd (z : Bool) : ∀ (gens : List (ℕ × Fp2 × Fp2)) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2))
    (t : Tr) (tg' : Fp2) (ps' : List (ℕ × Fp2 × Fp2)) (t' : Tr),
    gens.foldl (drawStep H z) (some (tg, ps, t)) = some (tg', ps', t') →
    ps' = ps ++ psOf gens (Link.sqDs H t (2 * gens.length)) ∧ tg' = tgOf gens (Link.sqDs H t (2 * gens.length)) tg
  | [], tg, ps, t, tg', ps', t', h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.1, psOf_nil, tgOf_nil, List.append_nil]
    exact ⟨rfl, rfl⟩
  | g :: gs, tg, ps, t, tg', ps', t', h => by
    rw [List.foldl_cons] at h
    rcases h1 : drawField H t z with _ | ⟨a, ta⟩
    · have e : drawStep H z (some (tg, ps, t)) g = none := by simp only [drawStep, h1]
      rw [e, ZK60.B6b.TowerExec.foldl_drawStep_none] at h
      cases h
    · rcases h2 : drawField H ta z with _ | ⟨u, tu⟩
      · have e : drawStep H z (some (tg, ps, t)) g = none := by simp only [drawStep, h1, h2]
        rw [e, ZK60.B6b.TowerExec.foldl_drawStep_none] at h
        cases h
      · have e : drawStep H z (some (tg, ps, t)) g
            = some ((tg.add (a.mul g.2.1)).add (u.mul g.2.2), ps ++ [(g.1, a, u)], tu) := by
          simp only [drawStep, h1, h2]
        rw [e] at h
        obtain ⟨ha, hta⟩ := drawField_val H t z a ta h1
        obtain ⟨hu, htu⟩ := drawField_val H ta z u tu h2
        obtain ⟨hp, ht⟩ := foldl_drawStep_rd z gs _ _ tu tg' ps' t' h
        have hs : Link.sqDs H t (2 * (g :: gs).length)
            = (t.squeeze H).1 :: (ta.squeeze H).1 :: Link.sqDs H tu (2 * gs.length) := by
          rw [List.length_cons, show 2 * (gs.length + 1) = 2 * gs.length + 1 + 1 by ring, Link.sqDs_succ,
            Link.sqDs_succ, ← hta, ← htu]
        rw [hs, psOf_cons2, tgOf_cons2, ← ha, ← hu, hp, ht, List.append_assoc, List.singleton_append]
        exact ⟨rfl, rfl⟩

/-- **An accepting `draws`**: the scalar is `challenge_fp2` of output `0` (after the label absorb), the pairs are
`psOf` of the outputs from `1`, the target is `tgOf` of them from `target·scalar`. -/
theorem draws_rd (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr)
    (h : draws H t label target gens z = some (sc, tg, ps, t')) :
    sc = challengeFp2Of ((Link.sqDs H (t.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).getD 0 zeroDig)
      ∧ ps = psOf gens ((Link.sqDs H (t.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).drop 1)
      ∧ tg = tgOf gens ((Link.sqDs H (t.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).drop 1) (target.mul sc) := by
  unfold draws at h
  rcases h1 : drawField H (t.absorb H label (ascii "scalar,ordered-source-and-u")) z with _ | ⟨s, ts⟩
  · rw [h1] at h
    cases h
  · rw [h1] at h
    dsimp only at h
    rcases h2 : gens.foldl (drawStep H z) (some (target.mul s, [], ts)) with _ | ⟨tg2, ps2, t2⟩
    · rw [h2] at h
      cases h
    · rw [h2] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      obtain ⟨hs, hts⟩ := drawField_val H _ z s ts h1
      obtain ⟨hp, ht⟩ := foldl_drawStep_rd H z gens _ _ ts tg2 ps2 t2 h2
      rw [show 1 + 2 * gens.length = 2 * gens.length + 1 by ring, Link.sqDs_succ, ← hts]
      exact ⟨hs, by rw [hp, List.nil_append]; rfl, by rw [ht]; rfl⟩

end BatRd

section BetaDraws

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (h kr t m2 : ℕ) (hnQ : t ≤ m2 * 4) {ν Msg M : Type} (gM : M → K) (gR : M → Msg) (gY : M → ν → K)
  (dec : List UInt8 → M)

/-- **The executable's draws in the code's order**: the scalar at `none`, pair `q`'s `a` at `(q, false)` and its `u`
at `(q, true)`. -/
def betaX (t : ℕ) (sc : Fp2) (ps : List (ℕ × Fp2 × Fp2)) : Option (Fin t × Bool) → Fp2
  | none => sc
  | some (q, false) => (ps.getD q (0, Fp2.zero, Fp2.zero)).2.1
  | some (q, true) => (ps.getD q (0, Fp2.zero, Fp2.zero)).2.2

/-- **The code's BAT draws on J's reading are the executable's draws**, in `K`: with the BAT outputs of an accepting
`draws` from `t5` (`t = |gens|` positions), the code's draw `o` is `betaX` of the executable's scalar and pairs. -/
theorem beta_draws (H : HIn → Dig) (m0 : List UInt8) (d : Dig) (ms : List (Fp2 × Fp2)) (ds : List Dig)
    (w : List UInt8) (Dp : List Dig) (mb : List UInt8) (hms : ms.length = kr) (hds : ds.length = kr)
    (t5 : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hdr : draws H t5 label target gens z = some (sc, tg, ps, t'))
    (ht : gens.length = t) (o : Option (Fin t × Bool)) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).beta
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length))])) o = (betaX t sc ps o).toK U := by
  rw [beta_rd U hbij h kr t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb _ hms hds o]
  obtain ⟨hsc, hps, -⟩ := draws_rd H t5 label target gens z sc tg ps t' hdr
  have hl : ((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)).drop 1).length
      = 2 * gens.length := by
    rw [List.length_drop, Link.sqDs_length]
    omega
  have hD : ∀ i, (Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)).getD
      (1 + i) zeroDig = ((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).drop 1).getD i zeroDig := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
  rcases o with _ | ⟨q, c⟩
  · rw [ZK60.B6b.batOrder_none, ← hsc]
    rfl
  · have hq : (q : ℕ) < gens.length := by omega
    have hg := psOf_getElem gens _ hl q hq
    rw [← hps] at hg
    have hgd : ps.getD q (0, Fp2.zero, Fp2.zero) = ((gens[(q : ℕ)]'hq).1,
        challengeFp2Of (((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u"))
          (1 + 2 * gens.length)).drop 1).getD (2 * q) zeroDig),
        challengeFp2Of (((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u"))
          (1 + 2 * gens.length)).drop 1).getD (2 * q + 1) zeroDig)) := by
      rw [List.getD_eq_getElem?_getD, hg]
      rfl
    rw [ZK60.B6b.batOrder_some]
    cases c
    · rw [show (if false = true then 1 else 0) = 0 from rfl, Nat.add_zero, hD, betaX, hgd]
    · rw [show (if true = true then 1 else 0) = 1 from rfl, Nat.add_assoc, hD, betaX, hgd]

end BetaDraws

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.BatRd

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `psOf` of one position on two squeeze outputs is one pair
(`psOf_length`'s premise `2 = 2·1` holds), and on one output it is empty (the reading needs both draws). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := [zeroDig, zeroDig].length = 2 * [((0 : ℕ), Fp2.zero, Fp2.zero)].length
  honestAccepts _ := (psOf [((0 : ℕ), Fp2.zero, Fp2.zero)] [zeroDig, zeroDig]).length = 1
    ∧ psOf [((0 : ℕ), Fp2.zero, Fp2.zero)] [zeroDig] = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.BatRd
