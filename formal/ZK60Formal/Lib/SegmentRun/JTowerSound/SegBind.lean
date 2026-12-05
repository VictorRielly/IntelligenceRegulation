/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 5 (first part),
session 11: **the executable's bind, anchor and context are segment 1's transcripts** (`SegRun.lean`'s `blkTr`,
`ancTr`, `ctxTr`), with the wrapper's `prev` transcripts (`Wrap.lean`).

`bindBlock` (`B6bTowerExec.lean`) runs on the block transcript after J's verifier through `M` (`vSJ`): four absorbs and
`|va| + |vh|` draws, then the anchor `new_tagged("b6b-source-bat-outer-anchor", K_open)` absorbs the profile key
(`anchorPre`), the block state and the draw counter; `context` absorbs the anchor state into
`new_tagged("b6b-native-tower-plan", K_open)`, then W3's and W4's shapes.

* `drawFields_tr` (an accepting draw run is the run of its squeezes);
* **`bind_blk`**: an accepting bind's transcript is `blkTr` and its draws are `drawFields` from the block transcript
  after the four absorbs (`wT = |va| + |vh|`);
* **`bind_parent`**: its parent is `ancTr`'s state at `cA := anchorPre K_open pk` (the named premise `hsq`: the draw
  counter is `cnt`);
* **`context_ctx`**: `context` at that parent is `ctxTr`'s state at `cC := new_tagged("b6b-native-tower-plan", K_open)`;
* `anchorPre_key`, `anchorPre_counter` (the anchor's pre-transcript is keyed `K_open` at counter `0`, as
  `seg1_state` asks).

No probability bound. Witness `nonVacuity`: `drawFields_tr` at zero draws, and `anchorPre`'s key and counter at the
all-zero oracle.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.Wrap
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegRun
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegBat

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (bindBlock context drawFields drawField LaterGeo)

section SegBind

variable (H : HIn → Dig)

/-- **An accepting draw run is the run of its squeezes.** -/
theorem drawFields_tr : ∀ (n : ℕ) (t : Tr) (z : Bool) (ws : List Fp2) (t' : Tr),
    drawFields H t n z = some (ws, t') → t' = runOps H t (List.replicate n Op.squeeze)
  | 0, t, z, ws, t', h => by
    simp only [drawFields, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  | n + 1, t, z, ws, t', h => by
    rw [drawFields] at h
    rcases h1 : drawField H t z with _ | ⟨w, tw⟩
    · rw [h1] at h
      cases h
    · rw [h1] at h
      dsimp only at h
      rcases h2 : drawFields H tw n z with _ | ⟨ws', t2⟩
      · rw [h2] at h
        cases h
      · rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2, drawFields_tr n tw z ws' t2 h2, drawField_tr H t z w tw h1, List.replicate_succ]
        rfl

theorem anchorPre_key (kOpen pk : Dig) : (anchorPre H kOpen pk).key = some kOpen := rfl

theorem anchorPre_counter (kOpen pk : Dig) : (anchorPre H kOpen pk).counter = 0 := rfl

variable (domain : List UInt8) {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- The run through the bind's four absorbs, as the bind computes it. -/
theorem bind_ab (P : JSegP) (o : JHd) (outer : Tr)
    (houter : outer = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))) :
    ((((outer.absorb H (ascii "b6b-source-bat-a-root") o.aRoot.toList).absorb H (ascii "b6b-source-bat-h-root")
        o.hRoot.toList).absorbFp2 H (ascii "b6b-source-bat-a-values") o.va).absorbFp2 H
          (ascii "b6b-source-bat-h-values") o.vh)
      = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) := by
  rw [Link.stpsOps_append, runOps_append, ← houter]
  rfl

/-- **An accepting bind's transcript is `blkTr`**, its draws `drawFields` from the block transcript after the bind's
four absorbs (`wT = |va| + |vh|`), on the block transcript after J's verifier through `M`. -/
theorem bind_blk (P : JSegP) (o : JHd) (outer : Tr)
    (houter : outer = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (kOpen : Dig) (z : Bool) (t : Tr) (parent : Dig) (ws : List Fp2)
    (hb : bindBlock H kOpen outer o.aRoot o.hRoot o.va o.vh z = some (t, parent, ws)) :
    t = blkTr domain pr H P o
      ∧ drawFields H (runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)))
          P.wT z = some (ws, t) := by
  unfold bindBlock at hb
  rcases hk : outer.key with _ | k
  · rw [hk] at hb
    cases hb
  · rw [hk] at hb
    dsimp only at hb
    rw [bind_ab H domain pr P o outer houter, ← hwT] at hb
    rcases hd : drawFields H (runOps H (Tr.newKeyed H domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT z with _ | ⟨ws', t'⟩
    · rw [hd] at hb
      cases hb
    · rw [hd] at hb
      have hb' := Option.some.inj hb
      simp only [Prod.mk.injEq] at hb'
      obtain ⟨rfl, -, rfl⟩ := hb'
      refine ⟨?_, rfl⟩
      rw [drawFields_tr H _ _ z _ _ hd]
      unfold blkTr
      rw [← List.append_assoc, Link.stpsOps_append (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) [Link.Stp.sq P.wT],
        runOps_append, Link.stpsOps_cons, Link.stpsOps_nil, List.append_nil]
      rfl

/-- **An accepting bind's parent is `ancTr`'s state** at the anchor's pre-transcript `anchorPre K_open pk`, given the
profile key `pk` (the block transcript keyed `some pk`) and the named premise `hsq` (the draw counter is `cnt`). -/
theorem bind_parent (P : JSegP) (o : JHd) (outer : Tr)
    (houter : outer = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk) (z : Bool) (t : Tr) (parent : Dig)
    (ws : List Fp2) (hb : bindBlock H P.kOpen outer o.aRoot o.hRoot o.va o.vh z = some (t, parent, ws))
    (hsq : (blkTr domain pr H P o).counter = UInt64.ofNat P.cnt) :
    parent = (ancTr domain pr H P o (anchorPre H P.kOpen pk)).state := by
  have ht := (bind_blk H domain pr P o outer houter hwT P.kOpen z t parent ws hb).1
  have hko : outer.key = some pk := by
    rw [houter, runOps_key]
    exact hpk
  unfold bindBlock at hb
  rw [hko] at hb
  dsimp only at hb
  rw [bind_ab H domain pr P o outer houter, ← hwT] at hb
  rcases hd : drawFields H (runOps H (Tr.newKeyed H domain P.key)
    (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT z with _ | ⟨ws', t'⟩
  · rw [hd] at hb
    cases hb
  · rw [hd] at hb
    have hb' := Option.some.inj hb
    simp only [Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl, -⟩ := hb'
    unfold ancTr
    rw [ht, hsq]
    rfl

/-- **`context` at the anchor's state is `ctxTr`'s state** at `cC := new_tagged("b6b-native-tower-plan", K_open)`. -/
theorem context_ctx (P : JSegP) (o : JHd) (cA : Tr) :
    context H P.kOpen P.Gg (ancTr domain pr H P o cA).state
      = (ctxTr domain pr H P o cA (Tr.newTagged H (ascii "b6b-native-tower-plan") P.kOpen)).state := by
  unfold context ctxTr
  rfl

end SegBind

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SegBind

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (drawFields)

/-- The fixture's oracle: every query answered by the all-zero digest. -/
def nvBH : HIn → Dig := fun _ => ⟨List.replicate 32 0, rfl⟩

/-- The component's non-vacuity (gate convention): at the all-zero oracle, zero draws from the zero-keyed new
transcript accept with no draw and leave it unchanged (`drawFields_tr`'s premise holds; its conclusion is the empty
run), and the anchor's pre-transcript is keyed `K_open` at counter `0`; a one-draw run with zero draws refused does
NOT accept (the all-zero squeeze gives the zero draw). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := drawFields nvBH (Tr.newKeyed nvBH [] none) 0 false = some ([], Tr.newKeyed nvBH [] none)
  honestAccepts _ := Tr.newKeyed nvBH [] none = runOps nvBH (Tr.newKeyed nvBH [] none) (List.replicate 0 Op.squeeze)
    ∧ (anchorPre nvBH zeroDig zeroDig).key = some zeroDig ∧ (anchorPre nvBH zeroDig zeroDig).counter = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, drawFields_tr nvBH 0 _ false [] _ rfl, anchorPre_key nvBH _ _, anchorPre_counter nvBH _ _⟩

end ZK60.Lib.SegmentRun.JTowerSound.SegBind
