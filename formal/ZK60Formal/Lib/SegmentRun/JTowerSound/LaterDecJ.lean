/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L33 (record item 2, executable
part): **the accepted later chain decomposed into `LaterCovJ.ljCoverJ`'s W2, W3 and BASE facts**.

`evLaterW2` (the later rungs' event of block `k`) carries the executable's acceptance `laterChain H tags nttLog G
w2Root b2 tail = some terminal`. Here:
* **`RepParts`**: an accepting `replay`'s fold rounds (at the drawn `ε`, read off `laterT0`'s squeeze), positions and
  columns, in exactly the form of `ljCoverJ`'s `hf2`/`hpos2`/`hg2` (and `hf3`/`hpos3`/`hg3`);
* **`rep_parts`**: every accepting `replay` has them (`replay_eq_some_iff`, `LaterExec.drawField_eq`);
* **`lj_dec`**: an accepting later chain gives W2's replay on `⟨G.w2, G.w3⟩` at `w2Root` (`hR2`), W3's on
  `⟨G.w3, G.w4⟩` at `tail.second.nextRoot` (`hR3`), BASE's `verifyBase` on `G.w4` at `tail.third.nextRoot`
  (`ljCoverJ`'s `hvB`), and both replays' parts; so `ljCoverJ`'s `T2`, `T3`, `p2 := tail.second`, `p3 := tail.third`,
  `root3`, `rootB`, `pB := tail.base` and `hs2`, `hx2`, `hs3`, `hx3'` (all `rfl` at `s2 := G.w2`, `s3 := G.w3`,
  `sB := G.w4`) come from the event's own conjunct.
No premise added; no probability bound.

Witness (`nonVacuity`): an `Option` bind chain that succeeds decomposes into its steps (`ldj_ok`); failure fixture
`ldj_fail`: a chain whose first step fails returns nothing (the decomposition's first conjunct is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterCovJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ

open ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)

section Dec

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **An accepting `replay`'s parts**: its fold rounds at the drawn `ε`, its positions and its columns, in
`ljCoverJ`'s form. -/
def RepParts (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : Prop :=
  ∃ (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2)),
    foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
      b.target)) ((laterT0 H T root b p).squeeze H).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff)
    ∧ (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
        H T.src.checks T.src.domain = some (pos, t3)
    ∧ laterCols H tags T root point pos p.cols = some gens

/-- **Every accepting `replay` has its parts.** -/
theorem rep_parts (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch)
    (h : replay H tags nttLog T root b p = some b') : RepParts H tags T root b p := by
  obtain ⟨-, -, -, eps, t1, hd, -, point, ptarget, t2, coeff, hf, pos, t3, hpos, -, gens, hg, -⟩ :=
    (replay_eq_some_iff H tags nttLog T root b p b').mp h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  exact ⟨point, ptarget, t2, coeff, pos, t3, gens, hf, hpos, hg⟩

/-- **THE ACCEPTED LATER CHAIN DECOMPOSED**: W2's and W3's accepting replays with their parts, and BASE's accepting
run, at the chain's own geometry and roots. -/
theorem lj_dec (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) (t : Tr)
    (h : laterChain H tags nttLog G w2Root b2 p = some t) :
    ∃ b3 bB : Batch, replay H tags nttLog ⟨G.w2, G.w3⟩ w2Root b2 p.second = some b3
      ∧ replay H tags nttLog ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third = some bB
      ∧ verifyBase H tags G.w4 p.third.nextRoot bB p.base = some t
      ∧ RepParts H tags ⟨G.w2, G.w3⟩ w2Root b2 p.second
      ∧ RepParts H tags ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third := by
  obtain ⟨b3, bB, h2, h3, hB⟩ := (laterChain_eq_some_iff H tags nttLog G w2Root b2 p t).mp h
  exact ⟨b3, bB, h2, h3, hB, rep_parts H tags nttLog _ _ _ _ _ h2, rep_parts H tags nttLog _ _ _ _ _ h3⟩

end Dec

/-! ## Fixtures -/

/-- A succeeding bind chain decomposes into its steps. -/
theorem ldj_ok : ((some 1 : Option ℕ).bind fun a => some (a + 1)) = some 2
    ∧ ∃ a, (some 1 : Option ℕ) = some a ∧ some (a + 1) = some 2 :=
  ⟨rfl, 1, rfl, rfl⟩

/-- **Failure fixture**: a chain whose first step fails returns nothing. -/
theorem ldj_fail : ((none : Option ℕ).bind fun a => some (a + 1)) ≠ some 2 := by
  intro h
  cases h

/-- The component's non-vacuity (gate convention): `ldj_ok` (a succeeding chain decomposes), failure fixture `ldj_fail`.
No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ((none : Option ℕ).bind fun a => some (a + 1)) ≠ some 2
  honestAccepts _ := ((some 1 : Option ℕ).bind fun a => some (a + 1)) = some 2
    ∧ ∃ a, (some 1 : Option ℕ) = some a ∧ some (a + 1) = some 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ldj_fail, ldj_ok⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ
