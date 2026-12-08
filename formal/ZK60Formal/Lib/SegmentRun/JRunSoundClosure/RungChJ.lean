/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `HcovJ.RungTr` part 1: **the three trace-back chains of a
block's terminal part at one oracle**, on J's forest (`ForestJ.forestJ`).

`RungTr` asks, for a rung window, a plan chain whose position `iP` absorbs an anchor chain's digest, an anchor chain
whose position `iA` absorbs a run chain's digest, the three chains' queries logged, their digests the values the
verifier used. Here, from the terminal part's own computations:

* generic: `liftF_full` (items that all fit lift whole), `getElem?_of_map_eq`, `chainFrom_getElem?`, **`chain_full`**
  (the chain of any items is a `Chain` with the recomputation's queries), **`absAtR_std`** / **`ctMsg_std`** (the
  reader at a plain absorb of the forest reads its data, under the keyed label);
* **`jOps_chain`** (a replay from position `m` of a run chain: state, key, queries; `VPos.jOpsOC_posOK` at one-item
  steps), **`newOps_chain`** (a fresh transcript and its operations: the chain of the root over their items);
* **`jcContextOC_chain`** (THE PLAN CHAIN, `iP = 0`): the tower plan's chain on its root has the plan digest as its
  last digest, its queries in `jcContextOC`'s log, and its position `0` absorbs the parent (the anchor's digest);
* **`jcBindBlockOC_chains`** (THE ANCHOR AND RUN CHAINS, `iA = 1`): when the bind accepts with `r`, the run chain
  continued by the bind's four absorbs and its draws ends at `r.1`'s state (queries in the log before the bind and the
  bind's), and the anchor chain on its root ends at `r.2.1`, its position `1` absorbing `r.1`'s state, its queries in
  the bind's log.

No premise carries a conclusion: the items' fit (`Fits`) and the roots' start queries are public facts of the forest.
Non-vacuity (`nonVacuitySpec`, `nonVacuity`): one-item lists lift whole when the item fits (`fxLift_ok`); failure
fixture: an item longer than the bound does not fit and lifts to `[]` (`fxLift_fail`). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPos
import ZK60Formal.Lib.SegmentRun.JTowerSound.CtInWR
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RungChJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (jOpsOC_posOK jcNewOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP jOpsOC_log_app jOpsOC_run_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTower (toTK)
open ZK60.Lib (oneSteps flatMap_oneSteps)

/-! ## 1. Generic -/

section Gen

theorem getElem?_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : xs.map f = ys.map g) (i : ℕ) (b : β) (hb : ys[i]? = some b) : ∃ a, xs[i]? = some a ∧ f a = g b := by
  have e := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, hb] at e
  rcases ha : xs[i]? with _ | a
  · rw [ha] at e
    cases e
  · rw [ha] at e
    exact ⟨a, rfl, Option.some.inj e⟩

theorem chainFrom_getElem? {It Q D : Type} (E : ChainEnc It Q D) (H : Q → D) (its : List It) (i : ℕ) (it : It)
    (h : its[i]? = some it) : ∃ d, (E.chainFrom H [] its)[i]? = some (it, d) := by
  have e : ((E.chainFrom H [] its).map Prod.fst)[i]? = some it := by
    rw [E.chainFrom_nil_map_fst H its]
    exact h
  rw [List.getElem?_map] at e
  rcases hx : (E.chainFrom H [] its)[i]? with _ | ⟨a, d⟩
  · rw [hx] at e
    cases e
  · rw [hx] at e
    cases e
    exact ⟨d, rfl⟩

/-- **The chain of any items** is a `Chain` whose queries are the recomputation's. -/
theorem chain_full {It Q D : Type} (E : ChainEnc It Q D) (H : Q → D) (its : List It) :
    E.Chain H (E.chainFrom H [] its) (OC.queries H (E.chainOC its)) := by
  have h := E.chain_chainFrom H its [] [E.start] (by exact .nil)
  unfold ChainEnc.chainOC
  rw [OC.queries_ask]
  exact h

end Gen

section Lift

variable {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks]

/-- **Items that all fit lift whole.** -/
theorem liftF_full (kS : Option Dig) (hk : Ks kS) : ∀ ts : List TItem, (∀ t ∈ ts, (NIt.std kS t).Fits R L) →
    (liftF R Ks L kS hk ts).map (fun x => x.1.1) = ts.map (NIt.std kS)
  | [], _ => rfl
  | t :: ts, h => by
    have hF : (NIt.std kS t).Fits R L := h t List.mem_cons_self
    rw [liftF, dite_eq_left_of_eq_true (eq_true hF), List.map_cons, List.map_cons,
      liftF_full kS hk ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]

variable (off : Option Dig → UInt64)

/-- **The reader at a plain absorb** reads its data as a digest. -/
theorem absAtR_std (τ : List (ItF R Ks L × Dig)) (i : ℕ) (it : ItF R Ks L) (d : Dig) (h : τ[i]? = some (it, d))
    (k : Option Dig) (l x : List UInt8) (hit : it.1.1 = NIt.std k (.absorb l x)) :
    absAtR (τ.map (toTE (toTFK R Ks L off))) i = digOf? x := by
  unfold absAtR
  rw [List.getElem?_map, h]
  simp only [Option.map_some, toTE, toTFK, toTK, hit]

/-- **The parent message at a plain absorb** at position `0`, under its keyed label. -/
theorem ctMsg_std (τ : List (ItF R Ks L × Dig)) (it : ItF R Ks L) (d : Dig) (h : τ[0]? = some (it, d))
    (k : Option Dig) (l x : List UInt8) (hit : it.1.1 = NIt.std k (.absorb l x)) :
    ctMsg (keyBytes k ++ l) (τ.map (toTE (toTFK R Ks L off))) = some x := by
  unfold ctMsg
  rw [List.getElem?_map, h]
  simp only [Option.map_some, toTE, toTFK, toTK, hit, ↓reduceIte]

end Lift

/-! ## 2. Replays on the forest -/

section Fresh

variable {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A replay from position `m` of a run chain**: afterwards the transcript is at position `m + |ops|`, its key kept,
the chain's queries so far logged. -/
theorem jOps_chain (H : QB L → Dig) (c : ι) (hds : List (ItF R Ks L)) (k : Option Dig) (ops : List Op) (t : Tr)
    (m : ℕ) (P : List (QB L × Dig)) (hk : t.key = k)
    (hs : t.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] (hds.take m)))
    (hpfx : (ZK60.Exec.opItems t.counter ops).map (NIt.std k) <+: (hds.drop m).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC (hds.take m)),
      z ∈ P.map Prod.fst) :
    ((jOpsOC t ops).run H).key = k
    ∧ ((jOpsOC t ops).run H).state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] (hds.take (m + ops.length)))
    ∧ ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC (hds.take (m + ops.length))),
        z ∈ (P ++ ((jOpsOC t ops).runLog H).2).map Prod.fst := by
  have e := flatMap_oneSteps hds
  have h := jOpsOC_posOK (hinj := hinj) (hst := hst) (oneSteps (ItF R Ks L)) H [(c, hds)] c hds
    (List.mem_singleton_self _) k ops t m P hk (by rw [e]; exact hs) (by rw [e]; exact hpfx) (by rw [e]; exact hpre)
  rw [e] at h
  exact h.2

/-- **A fresh transcript and its operations**: the chain of the root over the operations' items ends at the
transcript's state, its queries in the log. -/
theorem newOps_chain (H : QB L → Dig) (c : ι) (hds : List (ItF R Ks L)) (domain : List UInt8) (key : Option Dig)
    (hL : (startMsg domain).length ≤ L) (hcst : st c = (key, ⟨startMsg domain, hL⟩)) (ops : List Op)
    (hh : hds.map (fun x => x.1.1) = (ZK60.Exec.opItems 0 ops).map (NIt.std key)) :
    (((jcNewOC (L := L) domain key).bind fun t0 => jOpsOC t0 ops).run H).state
        = ((forestJ R Ks L st hinj hst).toEnc c).lastD H (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] hds)
    ∧ ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC hds),
        z ∈ (((jcNewOC (L := L) domain key).bind fun t0 => jOpsOC t0 ops).runLog H).2.map Prod.fst := by
  have e := flatMap_oneSteps hds
  obtain ⟨-, n2, n3, n4, n5⟩ := jcNewOC_posOK (hinj := hinj) (hst := hst) (oneSteps (ItF R Ks L)) H [(c, hds)] c
    hds domain key hL hcst []
  rw [e] at n4 n5
  have hlen : hds.length = ops.length := by
    have h1 := congrArg List.length hh
    rw [List.length_map, List.length_map, opItems_length] at h1
    exact h1
  obtain ⟨-, j2, j3⟩ := jOps_chain H c hds key ops _ 0 _ n2 n4
    (by rw [n3, List.drop_zero, hh]) n5
  rw [Nat.zero_add, ← hlen, List.take_length] at j2 j3
  refine ⟨?_, ?_⟩
  · rw [OC.run_bind]
    exact j2
  · intro z hz
    rw [OC.runLog_bind]
    have h1 := j3 z hz
    rwa [List.nil_append] at h1

/-- **THE PLAN CHAIN** (`iP = 0`): the tower plan's chain on its root `cP` (start `b6b-native-tower-plan` under
`kOpen`) over `ctxOps`' items ends at the plan digest, its queries in `jcContextOC`'s log, its position `0` absorbing
the parent; three items. -/
theorem jcContextOC_chain (off : Option Dig → UInt64) (H : QB L → Dig) (cP : ι) (hds : List (ItF R Ks L))
    (kOpen : Dig) (Gm : LaterGeo) (parent : Dig) (hL : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcst : st cP = (some kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hL⟩))
    (hh : hds.map (fun x => x.1.1) = (ZK60.Exec.opItems 0 (ctxOps Gm parent)).map (NIt.std (some kOpen))) :
    (∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cP).chainOC hds),
        z ∈ ((jcContextOC (L := L) kOpen Gm parent).runLog H).2.map Prod.fst)
    ∧ ((forestJ R Ks L st hinj hst).toEnc cP).lastD H (((forestJ R Ks L st hinj hst).toEnc cP).chainFrom H [] hds)
        = (jcContextOC (L := L) kOpen Gm parent).run H
    ∧ absAtR ((((forestJ R Ks L st hinj hst).toEnc cP).chainFrom H [] hds).map (toTE (toTFK R Ks L off))) 0
        = some parent
    ∧ (((forestJ R Ks L st hinj hst).toEnc cP).chainFrom H [] hds).length = 3 := by
  obtain ⟨h1, h2⟩ := newOps_chain (hinj := hinj) (hst := hst) H cP hds _ _ hL hcst _ hh
  have e : jcContextOC (L := L) kOpen Gm parent
      = ((jcNewOC (ascii "b6b-native-tower-plan") (some kOpen)).bind fun t0 => jOpsOC t0 (ctxOps Gm parent)).bind
          fun t3 => .ret t3.state := by
    rw [jcContextOC_eq, ocBind_assoc]
  obtain ⟨a, ha, hfa⟩ := getElem?_of_map_eq hh 0 _ rfl
  obtain ⟨d, hd⟩ := chainFrom_getElem? ((forestJ R Ks L st hinj hst).toEnc cP) H hds 0 a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [e, OC.runLog_bind, List.map_append]
    exact List.mem_append_left _ (h2 z hz)
  · rw [e, OC.run_bind, ← h1]
    rfl
  · rw [absAtR_std off _ 0 a d hd _ _ _ hfa, digOf?_toList]
  · rw [ChainEnc.chainFrom_length]
    have h3 := congrArg List.length hh
    rw [List.length_map, List.length_map, opItems_length] at h3
    rw [h3]
    rfl

/-- **THE ANCHOR AND RUN CHAINS** (`iA = 1`): from the run transcript `outer` at position `m` of a run chain on `cR`
whose next items are the bind's four absorbs and its draws, when the bind accepts with `r`: the run chain `4 + n`
items further ends at `r.1`'s state (its queries in the earlier log and the bind's), and the anchor chain on `cA`
(start `b6b-source-bat-outer-anchor` under `kOpen`) over `anchorOps`' items ends at `r.2.1`, its position `1` absorbing
`r.1`'s state, its queries in the bind's log; three items. -/
theorem jcBindBlockOC_chains (off : Option Dig → UInt64) (H : QB L → Dig) (cR cA : ι) (hdsR hdsA : List (ItF R Ks L))
    (kOpen key : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool) (m : ℕ) (P : List (QB L × Dig))
    (hk : outer.key = some key)
    (hs : outer.state = ((forestJ R Ks L st hinj hst).toEnc cR).lastD H
      (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H [] (hdsR.take m)))
    (hpfx : (ZK60.Exec.opItems outer.counter
        (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze)).map (NIt.std (some key))
      <+: (hdsR.drop m).map (fun x => x.1.1))
    (hpre : ∀ y ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cR).chainOC (hdsR.take m)), y ∈ P.map Prod.fst)
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcA : st cA = (some kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (r : Tr × Dig × List Fp2) (hr : (jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).run H = some r)
    (hhA : hdsA.map (fun x => x.1.1) = (ZK60.Exec.opItems 0 (anchorOps key r.1)).map (NIt.std (some kOpen))) :
    r.1.state = ((forestJ R Ks L st hinj hst).toEnc cR).lastD H
        (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H [] (hdsR.take (m + (4 + (va.length + vh.length)))))
    ∧ (∀ y ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cR).chainOC
          (hdsR.take (m + (4 + (va.length + vh.length))))),
        y ∈ (P ++ ((jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).runLog H).2).map Prod.fst)
    ∧ (∀ y ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cA).chainOC hdsA),
        y ∈ ((jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).runLog H).2.map Prod.fst)
    ∧ ((forestJ R Ks L st hinj hst).toEnc cA).lastD H (((forestJ R Ks L st hinj hst).toEnc cA).chainFrom H [] hdsA)
        = r.2.1
    ∧ absAtR ((((forestJ R Ks L st hinj hst).toEnc cA).chainFrom H [] hdsA).map (toTE (toTFK R Ks L off))) 1
        = some r.1.state
    ∧ (((forestJ R Ks L st hinj hst).toEnc cA).chainFrom H [] hdsA).length = 3 := by
  set n := va.length + vh.length with hn
  set t4 := (jOpsOC (L := L) outer (bindOps aRoot hRoot va vh)).run H with ht4
  have eB := jcBindBlockOC_eq (L := L) kOpen outer key hk aRoot hRoot va vh z
  rw [eB, OC.run_bind, OC.run_bind] at hr
  rw [← ht4] at hr
  rcases hD : (jcDrawFieldsOC (L := L) t4 n z).run H with _ | ⟨ws, t⟩
  · rw [hD] at hr
    cases hr
  rw [hD] at hr
  dsimp only at hr
  rw [OC.run_bind, OC.run_bind] at hr
  set a0 := (jcNewOC (L := L) (ascii "b6b-source-bat-outer-anchor") (some kOpen)).run H with ha0
  have hr' : r = (t, ((jOpsOC (L := L) a0 (anchorOps key t)).run H).state, ws) := by
    cases hr
    rfl
  subst hr'
  -- the draws replayed all their squeezes
  have hfull := (repP_drawFields (L := L) H t4 n z).full (by rw [hD]; rfl)
  rw [hD] at hfull
  obtain ⟨hlogD, hrunD⟩ := hfull
  have ht : t = (jOpsOC (L := L) outer (bindOps aRoot hRoot va vh ++ List.replicate n Op.squeeze)).run H := by
    rw [jOpsOC_run_app, ← ht4]
    exact hrunD
  have hlenOps : (bindOps aRoot hRoot va vh ++ List.replicate n Op.squeeze).length = 4 + n := by
    rw [List.length_append, List.length_replicate]
    rfl
  obtain ⟨-, r2, r3⟩ := jOps_chain H cR hdsR (some key) _ outer m P hk hs hpfx hpre
  rw [hlenOps] at r2 r3
  -- the bind's log
  have hlog : ((jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).runLog H).2
      = ((jOpsOC (L := L) outer (bindOps aRoot hRoot va vh ++ List.replicate n Op.squeeze)).runLog H).2
        ++ (((jcNewOC (L := L) (ascii "b6b-source-bat-outer-anchor") (some kOpen)).bind fun a0 =>
          jOpsOC a0 (anchorOps key t)).runLog H).2 := by
    rw [eB, OC.runLog_bind, OC.runLog_bind, ← ht4, hD]
    dsimp only
    rw [OC.runLog_bind, OC.runLog_bind, jOpsOC_log_app, ← ht4, hlogD, OC.runLog_bind]
    simp only [List.append_assoc, OC.runLog, List.append_nil]
  obtain ⟨a1, a2⟩ := newOps_chain (hinj := hinj) (hst := hst) H cA hdsA _ _ hLA hcA _ hhA
  obtain ⟨b, hb, hfb⟩ := getElem?_of_map_eq hhA 1 _ rfl
  obtain ⟨d, hd⟩ := chainFrom_getElem? ((forestJ R Ks L st hinj hst).toEnc cA) H hdsA 1 b hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]
    exact r2
  · intro y hy
    have h1 := r3 y hy
    rw [hlog, ← List.append_assoc, List.map_append]
    exact List.mem_append_left _ h1
  · intro y hy
    rw [hlog, List.map_append]
    exact List.mem_append_right _ (a2 y hy)
  · rw [← a1, OC.run_bind]
  · dsimp only
    rw [absAtR_std off _ 1 b d hd _ _ _ hfb, digOf?_toList]
  · rw [ChainEnc.chainFrom_length]
    have h3 := congrArg List.length hhA
    rw [List.length_map, List.length_map, opItems_length] at h3
    rw [h3]
    rfl

end Fresh

/-! ## Non-vacuity -/

section NonVac

/-- A one-absorb item list under no key, with no rekey label. -/
def fxTs (x : List UInt8) : List TItem := [.absorb [] x]

theorem fxLift_ok :
    ((liftF (fun _ => false) (· = none) 64 none rfl (fxTs [])).map (fun x => x.1.1))
      = (fxTs []).map (NIt.std none) :=
  liftF_full (R := fun _ => false) (Ks := (· = none)) (L := 64) none rfl _ (fun t ht => by
    rw [fxTs, List.mem_singleton] at ht
    subst ht
    refine ⟨⟨by decide, by decide⟩, by decide, ?_⟩
    · rintro ⟨h, -⟩
      cases h)

/-- **Failure fixture**: an absorb longer than the bound does not fit, so it lifts to `[]`. -/
theorem fxLift_fail : liftF (fun _ => false) (· = none) 64 none rfl (fxTs (List.replicate 100 0)) = [] := by
  have hF : ¬ (NIt.std none (.absorb [] (List.replicate 100 0))).Fits (fun _ => false) 64 := by
    rintro ⟨-, h, -⟩
    revert h
    decide
  rw [fxTs, liftF, dite_eq_right_of_eq_false (eq_false hF)]

/-- The component's non-vacuity (gate convention): a fitting one-item list lifts whole; a list whose item is too long
lifts to `[]`, so the fit premise of `liftF_full` is load-bearing. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List UInt8 × List UInt8
  premises x := x.1 = [] ∧ x.2 = List.replicate 100 0
  honestAccepts x := (liftF (fun _ => false) (· = none) 64 none rfl (fxTs x.1)).map (fun y => y.1.1)
      = (fxTs x.1).map (NIt.std none)
    ∧ liftF (fun _ => false) (· = none) 64 none rfl (fxTs x.2) = []
    ∧ (fxTs x.2).map (NIt.std none) ≠ []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], List.replicate 100 0), ⟨rfl, rfl⟩, fxLift_ok, fxLift_fail, by simp [fxTs]⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RungChJ
