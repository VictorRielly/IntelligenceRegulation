/-
D102 step 7, J7 closure, item 1 of the twenty-fifth session: **the terminal part's `PosOK` pieces** (`ChgJ`'s premise
`hpos` for the queries of `BridgeH.Base.jcTermOCH`, on J's forest `ForestJ.forestJ`).

The terminal part asks, in order: the tower wire's decode (the first rung's decode, Merkle queries under tag keys), the
block's bind (four absorbs and one squeeze per claim value on the run transcript `tM`, then the outer anchor: a fresh
transcript under `kOpen` and three absorbs), the tower plan's child digest (a fresh transcript under `kOpen` and three
absorbs), then the tower chain (the first replay and the later rungs). Here:

* generic: `ocBind_assoc`, **`posOK_bind`** / `posOK_bind0` (a bind's log: the first part's positions, the second's
  shifted), **`posOK_repP`** (a computation replaying a prefix of operations whose items are a listed chain's next items
  asks only replayed steps: `SrcSkip.RepP` with `VPos.jOpsOC_posOK`);
* the draws: `repP_drawField`, **`repP_drawFields`** (`jcDrawFieldsOC` replays a prefix of `n` squeezes; when it
  accepts, all of them);
* the fresh transcripts: `jOps_bind_cons` (nested one-absorb replays are one replay), `anchorOps`, `ctxOps`,
  `bindOps`, **`newOps_posOK`** (a fresh transcript and its operations, the items of a listed chain of that root);
* **`jcBindBlockOC_posOK`** (the bind: replayed steps of the run chain from `tM`'s position, then the anchor chain),
  **`jcContextOC_posOK`** (the tower plan's chain), **`jcDecTowerOC_allQ`** (the wire decode asks only where the first
  decode asks);
* **`jcTermOCH_posOK`**: the whole terminal part meets `PosOK` with NO counted position, given the run chain's next items
  (`bindOps`, then the draws), the anchor and plan chains listed, the first decode's queries outside `Ks`, and the
  tower chain's own `PosOK` (`TailPos`, named: the first replay and the later rungs, from their fresh root; its
  discharge is the tower chain's query-level replay, not built here).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `ForestJ.fxForest` (one root, keys `(· = none)`, `L = 64`), the fresh
transcript followed by one draw (`fxDraw`) meets `PosOK` with no counted position at every oracle, the replay chain
being the root's one-item chain (`fxDraw_ok`, through `posOK_bind0`, `posOK_repP` and `repP_drawFields`). Failure
fixture: at the zero oracle the draw's log is the start query and the squeeze query `ForestJ.fxQ none` (`fxDraw_log0`),
and that log does NOT meet `PosOK` with no counted position and no replay chain (`fxDraw_fail`): the squeeze is a link.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcSkip
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeysQ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP repP_ops repP_bind repP_map repP_nil repP_sq repP_congr
  opItems_take jOpsOC_run_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jOpsOC_append4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase (jcLaterChainOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind posOK_allQ)
open ZK60.Lib (oneSteps flatMap_oneSteps)
open Finset

/-! ## 1. Generic -/

section Gen

variable {I O α β γ : Type}

theorem ocBind_assoc (x : OC I O α) (f : α → OC I O β) (g : β → OC I O γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  induction x with
  | ret a => rfl
  | ask i c ih => simp only [OC.bind, ih]

end Gen

section GenP

variable {ι It Q D α β : Type} [DecidableEq Q] [DecidableEq D] (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D)

/-- **A bind's log**: the first part's positions, and the second's shifted by the first part's length. -/
theorem posOK_bind {rep : List (ι × List It)} {X1 X2 : Finset ℕ} {P : List (Q × D)} (x : OC Q D α)
    (f : α → OC Q D β) (h1 : PosOK C S H rep X1 P (x.runLog H).2)
    (h2 : PosOK C S H rep X2 (P ++ (x.runLog H).2) ((f (x.run H)).runLog H).2) :
    PosOK C S H rep (X1 ∪ shiftX (x.runLog H).2.length X2) P ((x.bind f).runLog H).2 := by
  rw [OC.runLog_bind]
  exact posOK_append C S H h1 h2

/-- **A bind's log, no counted position.** -/
theorem posOK_bind0 {rep : List (ι × List It)} {P : List (Q × D)} (x : OC Q D α) (f : α → OC Q D β)
    (h1 : PosOK C S H rep ∅ P (x.runLog H).2)
    (h2 : PosOK C S H rep ∅ (P ++ (x.runLog H).2) ((f (x.run H)).runLog H).2) :
    PosOK C S H rep ∅ P ((x.bind f).runLog H).2 := by
  have h := posOK_bind C S H x f h1 h2
  rwa [shiftX_empty, union_empty] at h

end GenP

/-! ## 2. Replaying a prefix on the forest; the draws -/

section Rep

variable {L : ℕ} {α : Type} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A computation replaying a prefix of `ops` from a transcript at position `m` of a listed chain whose next items are
`ops`' items asks only replayed steps** (no counted position). -/
theorem posOK_repP (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (k : Option Dig) {x : OC (QB L) Dig α} {t : Tr} {ops : List Op}
    {ok : α → Prop} {out : α → Tr} (hx : RepP H x t ops ok out) (m : ℕ) (P : List (QB L × Dig)) (hk : t.key = k)
    (hs : t.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx : (ZK60.Exec.opItems t.counter ops).map (NIt.std k)
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P (x.runLog H).2 := by
  obtain ⟨n, hn⟩ := hx.pfx
  rw [hn]
  exact (jOpsOC_posOK S H rep c hds hc k _ t m P hk hs
    (((opItems_take t.counter ops n).map _).trans hpfx) hpre).1

end Rep

section Draws

variable {L : ℕ} (H : QB L → Dig)

/-- One draw replays one squeeze; it accepts when the challenge is admissible. -/
theorem repP_drawField (t : Tr) (z : Bool) :
    RepP H (jcDrawFieldOC (L := L) t z) t [.squeeze] (fun o => o.isSome = true)
      (fun o => (o.map Prod.snd).getD t) := by
  unfold jcDrawFieldOC
  refine repP_map H (repP_sq H t)
    (fun r => if !z && (challengeFp2Of r.1).isZero then none else some (challengeFp2Of r.1, r.2)) ?_
  intro a ha
  refine ⟨trivial, ?_⟩
  by_cases hc : (!z && (challengeFp2Of a.1).isZero) = true
  · simp only [hc, ↓reduceIte] at ha
    cases ha
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **`n` draws replay a prefix of `n` squeezes; when they accept, all of them.** -/
theorem repP_drawFields : ∀ (t : Tr) (n : ℕ) (z : Bool),
    RepP H (jcDrawFieldsOC (L := L) t n z) t (List.replicate n .squeeze) (fun o => o.isSome = true)
      (fun o => (o.map Prod.snd).getD t)
  | t, 0, z => repP_nil H _ t (fun _ => rfl)
  | t, n + 1, z => by
    rw [jcDrawFieldsOC, List.replicate_succ]
    refine repP_congr H List.singleton_append (repP_bind H (repP_drawField H t z) (fun h => ?_) (fun h => ?_))
    · generalize (jcDrawFieldOC (L := L) t z).run H = o at h ⊢
      rcases o with _ | ⟨w, t'⟩
      · cases h
      · exact repP_map H (repP_drawFields t' n z) (fun r => r.map fun x => (w :: x.1, x.2))
          (ok' := fun o => o.isSome = true) (out' := fun o => (o.map Prod.snd).getD t) (fun r hr => by
          rcases r with _ | ⟨ws, t''⟩
          · cases hr
          · exact ⟨rfl, rfl⟩)
    · generalize (jcDrawFieldOC (L := L) t z).run H = o at h ⊢
      rcases o with _ | ⟨w, t'⟩
      · exact ⟨rfl, fun h' => by cases h'⟩
      · exact absurd rfl h

end Draws

/-! ## 3. The fresh transcripts and the bind's operations -/

section Ops

variable {L : ℕ}

/-- **A one-absorb replay followed by a replay is one replay.** -/
theorem jOps_bind_cons {β : Type} (t : Tr) (a : Op) (ops : List Op) (g : Tr → OC (QB L) Dig β) :
    ((jOpsOC (L := L) t [a]).bind fun t1 => (jOpsOC t1 ops).bind g) = (jOpsOC t (a :: ops)).bind g := by
  rw [show a :: ops = [a] ++ ops from rfl, jOpsOC_append4, ocBind_assoc]

/-- A replay of no operation followed by `g` is `g`. -/
theorem jOps_bind_nil {β : Type} (t : Tr) (g : Tr → OC (QB L) Dig β) : (jOpsOC (L := L) t []).bind g = g t := rfl

/-- The bind's four absorbs on the run transcript (`jTowerOps`' first four). -/
def bindOps (aRoot hRoot : Dig) (va vh : List Fp2) : List Op :=
  [.absorb (ascii "b6b-source-bat-a-root") aRoot.toList, .absorb (ascii "b6b-source-bat-h-root") hRoot.toList,
    .absorb (ascii "b6b-source-bat-a-values") (va.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-source-bat-h-values") (vh.flatMap Fp2.toBytes)]

/-- The outer anchor's three absorbs after its fresh start. -/
def anchorOps (key : Dig) (t : Tr) : List Op :=
  [.absorb (ascii "b6b-outer-profile-key") key.toList, .absorb (ascii "b6b-outer-state") t.state.toList,
    .absorb (ascii "b6b-outer-counter") (le64 t.counter)]

/-- The tower plan's three absorbs after its fresh start. -/
def ctxOps (Gm : LaterGeo) (parent : Dig) : List Op :=
  [.absorb (ascii "b6b-tower-parent") parent.toList, .absorb (ascii "b6b-tower-w3-geometry") Gm.w3.bytes,
    .absorb (ascii "b6b-tower-w4-geometry") Gm.w4.bytes]

theorem jcContextOC_eq (kOpen : Dig) (Gm : LaterGeo) (parent : Dig) :
    jcContextOC (L := L) kOpen Gm parent = (jcNewOC (ascii "b6b-native-tower-plan") (some kOpen)).bind fun t0 =>
      (jOpsOC t0 (ctxOps Gm parent)).bind fun t3 => .ret t3.state := by
  unfold jcContextOC
  simp only [jcAbOC, jOps_bind_cons, ctxOps]

/-- The bind with its key: the run part (four absorbs, the draws), then the anchor. -/
theorem jcBindBlockOC_eq (kOpen : Dig) (outer : Tr) (key : Dig) (hk : outer.key = some key) (aRoot hRoot : Dig)
    (va vh : List Fp2) (z : Bool) :
    jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z
      = (jOpsOC outer (bindOps aRoot hRoot va vh)).bind fun t4 =>
          (jcDrawFieldsOC t4 (va.length + vh.length) z).bind fun o =>
            match o with
            | none => .ret none
            | some (ws, t) =>
              (jcNewOC (ascii "b6b-source-bat-outer-anchor") (some kOpen)).bind fun a0 =>
                (jOpsOC a0 (anchorOps key t)).bind fun a3 => .ret (some (t, a3.state, ws)) := by
  unfold jcBindBlockOC
  rw [hk]
  simp only [jcAbOC, jOps_bind_cons, bindOps, anchorOps]
  rfl

end Ops

/-! ## 4. The pieces on J's forest -/

section Forest

variable {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A fresh transcript and its operations**: the start query of the root `c`, then the operations, the items of a
listed chain of `c`; any continuation asking nothing. No counted position. -/
theorem newOps_posOK {β : Type} (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (c : ι) (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (domain : List UInt8) (key : Option Dig)
    (hL : (startMsg domain).length ≤ L) (hcst : st c = (key, ⟨startMsg domain, hL⟩)) (ops : List Op)
    (hpfx : (ZK60.Exec.opItems 0 ops).map (NIt.std key) <+: (hds.flatMap S.items).map (fun x => x.1.1))
    (g : Tr → OC (QB L) Dig β) (hg : ∀ t, ((g t).runLog H).2 = []) (P : List (QB L × Dig)) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P
      (((jcNewOC (L := L) domain key).bind fun t0 => (jOpsOC t0 ops).bind g).runLog H).2 := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := jcNewOC_posOK (hinj := hinj) (hst := hst) S H rep c hds domain key hL hcst P
  refine posOK_bind0 _ S H _ _ n1 (posOK_bind0 _ S H _ _ ?_ ?_)
  · refine (jOpsOC_posOK S H rep c hds hc key ops _ 0 _ n2 n4 ?_ n5).1
    rw [n3]
    exact hpfx
  · rw [hg]
    exact posOK_nil _ S H rep ∅ _

/-- **The tower plan's child digest**: its fresh start and three absorbs, the items of a listed chain of the plan's
root. No counted position. -/
theorem jcContextOC_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (cp : ι)
    (hdsP : List (ItF R Ks L)) (hcP : (cp, hdsP) ∈ rep) (kOpen : Dig) (Gm : LaterGeo) (parent : Dig)
    (hL : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcst : st cp = (some kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hL⟩))
    (hpfx : (ZK60.Exec.opItems 0 (ctxOps Gm parent)).map (NIt.std (some kOpen))
      <+: (hdsP.flatMap S.items).map (fun x => x.1.1)) (P : List (QB L × Dig)) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P ((jcContextOC (L := L) kOpen Gm parent).runLog H).2 := by
  rw [jcContextOC_eq]
  exact newOps_posOK S H rep cp hdsP hcP _ _ hL hcst _ hpfx _ (fun _ => rfl) P

/-- **THE BLOCK'S BIND**: from the run transcript `outer` at position `m` of a listed run chain whose next items are
`bindOps` then the draws' squeezes, the four absorbs and the draws are replayed steps; then the outer anchor (fresh
start, three absorbs) is a listed chain of the anchor's root. No counted position. -/
theorem jcBindBlockOC_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (kOpen key : Dig) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (z : Bool) (m : ℕ) (P : List (QB L × Dig)) (hk : outer.key = some key)
    (hs : outer.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx1 : (ZK60.Exec.opItems outer.counter (bindOps aRoot hRoot va vh)).map (NIt.std (some key))
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpfx2 : (ZK60.Exec.opItems outer.counter (List.replicate (va.length + vh.length) .squeeze)).map
      (NIt.std (some key)) <+: ((hds.flatMap S.items).drop (m + 4)).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst)
    (ca : ι) (hdsA : List (ItF R Ks L)) (hcA : (ca, hdsA) ∈ rep)
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hpfxA : (ZK60.Exec.opItems 0 (anchorOps key (runOps (liftH H) outer
        (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) .squeeze)))).map (NIt.std (some kOpen))
      <+: (hdsA.flatMap S.items).map (fun x => x.1.1)) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P
      ((jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).runLog H).2 := by
  rw [jcBindBlockOC_eq kOpen outer key hk]
  obtain ⟨o1, o2, o3, o4⟩ := jOpsOC_posOK S H rep c hds hc (some key) (bindOps aRoot hRoot va vh) outer m P hk hs
    hpfx1 hpre
  refine posOK_bind0 _ S H _ _ o1 ?_
  set t4 := (jOpsOC (L := L) outer (bindOps aRoot hRoot va vh)).run H with ht4
  have hlen : m + (bindOps aRoot hRoot va vh).length = m + 4 := rfl
  have hctr : t4.counter = outer.counter := by
    rw [ht4, jOpsOC_run, runOps_counter]
    rfl
  have hR := repP_drawFields H t4 (va.length + vh.length) z
  refine posOK_bind0 _ S H _ _ ?_ ?_
  · refine posOK_repP S H rep c hds hc (some key) hR (m + 4) _ o2 ?_ ?_ ?_
    · rw [← hlen]
      exact o3
    · rw [hctr]
      exact hpfx2
    · rw [← hlen]
      exact o4
  · have hfull := hR.full
    generalize (jcDrawFieldsOC (L := L) t4 (va.length + vh.length) z).run H = o at hfull ⊢
    rcases o with _ | ⟨ws, t⟩
    · exact posOK_nil _ S H rep ∅ _
    · obtain ⟨-, hout⟩ := hfull rfl
      have htB : t = runOps (liftH H) outer
          (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) .squeeze) := by
        have h1 : t = (jOpsOC (L := L) t4 (List.replicate (va.length + vh.length) .squeeze)).run H := hout
        rw [h1, ht4, ← jOpsOC_run_app, jOpsOC_run]
      rw [htB]
      exact newOps_posOK S H rep ca hdsA hcA _ _ hLA hcstA _ hpfxA _ (fun _ => rfl) _

end Forest

/-! ## 5. The tower wire's decode -/

section Dec

variable {L : ℕ} {FP : Type}

/-- **The tower wire's decode asks only where the first decode asks.** -/
theorem jcDecTowerOC_allQ {p : QB L → Prop} (Gm : LaterGeo) (fdec : List UInt8 → OC (QB L) Dig (Option FP))
    (hf : ∀ x, AllQ p (fdec x)) (b : List UInt8) : AllQ p (jcDecTowerOC Gm fdec b) := by
  unfold jcDecTowerOC
  cases rdTake 8 b with
  | none => trivial
  | some q =>
    obtain ⟨m, r⟩ := q
    dsimp only
    split_ifs
    · cases ZK60.B6b.TowerExec.rdU32 r with
      | none => trivial
      | some q1 =>
        obtain ⟨n, r1⟩ := q1
        dsimp only
        cases rdTake n r1 with
        | none => trivial
        | some q2 =>
          obtain ⟨f, r2⟩ := q2
          dsimp only
          refine allQ_bind (hf f) fun o => ?_
          rcases o with _ | fp
          · trivial
          · dsimp only
            rcases rdTail Gm r2 with _ | ⟨t, _ | ⟨x, xs⟩⟩ <;> trivial
    · trivial

end Dec

/-! ## 6. The whole terminal part -/

section Term

variable {L : ℕ} {SrcC FP : Type} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **The tower chain**: the first replay, then the later rungs (`jcTermTowerOCH`'s tail after the child digest). -/
def jcTowerTailOC (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (sc : SrcC) (cx : Dig)
    (ws : List Fp2) (aRoot hRoot : Dig) (d : FP × LaterTail) : OC (QB L) Dig (Option Tr) :=
  jcOBind (F.rep sc cx ws aRoot hRoot d.1) fun b2 => jcLaterChainOC tags cfg.nttLog cfg.later (F.w2 sc d.1) b2 d.2

/-- **The tower chain's own `PosOK`** (named): at every decoded tower wire `d` and accepted bind `r`, the tower chain
from the child digest asks only non-links and replayed steps of listed chains, from the empty log prefix (it starts
its own fresh root). Its discharge is the tower chain's query-level replay (first replay, later rungs). -/
def TailPos (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOC L SrcC FP) (sc : SrcC × List Fp2 × List Fp2) (fr : Core × Option (List UInt8))
    (tM : Tr) : Prop :=
  ∀ d r, decodeTower cfg.later ((F.fH (liftH H) sc.1).decode fr.1.aRoot fr.1.hRoot) (fr.2.getD []) = some d →
    bindBlock (liftH H) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero = some r →
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ []
      ((jcTowerTailOC tags cfg F sc.1 (context (liftH H) cfg.kOpen cfg.later r.2.1) r.2.2 fr.1.aRoot fr.1.hRoot
        d).runLog H).2

/-- **THE TERMINAL PART MEETS `PosOK` WITH NO COUNTED POSITION**: from the run transcript `tM` at position `m` of a
listed run chain whose next items are the bind's absorbs and draws, with the first decode asking outside `Ks`, the
anchor chain and the plan chain listed, and the tower chain's own `PosOK` (`TailPos`). -/
theorem jcTermOCH_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) (P : List (QB L × Dig))
    (hdec : ∀ s a h b, AllQ (fun z : QB L => ¬ Ks z.1) (F.dec s a h b))
    (c : ι) (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (key : Dig) (m : ℕ) (hk : tM.key = some key)
    (hs : tM.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx1 : (ZK60.Exec.opItems tM.counter (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2)).map (NIt.std (some key))
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpfx2 : (ZK60.Exec.opItems tM.counter (List.replicate (sc.2.1.length + sc.2.2.length) .squeeze)).map
      (NIt.std (some key)) <+: ((hds.flatMap S.items).drop (m + 4)).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst)
    (ca : ι) (hdsA : List (ItF R Ks L)) (hcA : (ca, hdsA) ∈ rep)
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hpfxA : (ZK60.Exec.opItems 0 (anchorOps key (runOps (liftH H) tM
        (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate (sc.2.1.length + sc.2.2.length) .squeeze)))).map
        (NIt.std (some cfg.kOpen)) <+: (hdsA.flatMap S.items).map (fun x => x.1.1))
    (cp : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcstP : st cp = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hplan : ∀ r, bindBlock (liftH H) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero = some r →
      ∃ hdsP, (cp, hdsP) ∈ rep ∧ (ZK60.Exec.opItems 0 (ctxOps cfg.later r.2.1)).map (NIt.std (some cfg.kOpen))
        <+: (hdsP.flatMap S.items).map (fun x => x.1.1))
    (htail : TailPos (hinj := hinj) (hst := hst) S H rep tags cfg F sc fr tM) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P ((jcTermOCH tags cfg F nB j fr sc tM).runLog H).2 := by
  unfold jcTermOCH
  split_ifs with hv
  swap
  · exact posOK_nil _ S H rep ∅ P
  refine posOK_bind0 _ S H _ _ ?_ (by exact posOK_nil _ S H rep ∅ _)
  unfold jcTermTowerOCH jcOBind
  refine posOK_bind0 _ S H _ _ (posOK_allQ S H rep P
    (jcDecTowerOC_allQ cfg.later _ (hdec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD []))) ?_
  have hdr := jcDecTowerOC_run H cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])
  rw [F.dec_fun H sc.1 fr.1.aRoot fr.1.hRoot] at hdr
  generalize (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H = od at hdr ⊢
  rcases od with _ | d
  · exact posOK_nil _ S H rep ∅ _
  dsimp only
  have hpre' : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ (P ++ ((jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).runLog H).2).map
        Prod.fst := fun z hz => by
    rw [List.map_append]
    exact List.mem_append_left _ (hpre z hz)
  refine posOK_bind0 _ S H _ _ (jcBindBlockOC_posOK S H rep c hds hc cfg.kOpen key tM fr.1.aRoot fr.1.hRoot sc.2.1
    sc.2.2 cfg.allowZero m _ hk hs hpfx1 hpfx2 hpre' ca hdsA hcA hLA hcstA hpfxA) ?_
  have hbr := jcBindBlockOC_run (L := L) H cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero
  generalize (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H = orr
    at hbr ⊢
  rcases orr with _ | r
  · exact posOK_nil _ S H rep ∅ _
  dsimp only
  obtain ⟨hdsP, hcP, hpfxP⟩ := hplan r hbr.symm
  refine posOK_bind0 _ S H _ _ (jcContextOC_posOK S H rep cp hdsP hcP cfg.kOpen cfg.later r.2.1 hLP hcstP hpfxP _) ?_
  rw [jcContextOC_run]
  exact posOK_mono _ S H (fun _ h => h) (Finset.Subset.refl _) (fun _ h => by simp at h)
    (htail d r hdr.symm hbr.symm)

end Term

/-! ## Non-vacuity -/

section NonVac

/-- The fixture: the fresh transcript of the empty domain (key `none`), then one draw. -/
def fxDraw : OC (QB 64) Dig (Option (List Fp2 × Tr)) :=
  (jcNewOC (L := 64) [] none).bind fun t => jcDrawFieldsOC t 1 true

/-- **The fixture's draw meets `PosOK` with no counted position at every oracle**, the replay chain being the root's
one-item chain. -/
theorem fxDraw_ok (H : QB 64 → Dig) :
    PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxDraw.runLog H).2 := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := jcNewOC_posOK (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] [] none (by decide) rfl []
  refine posOK_bind0 fxForest (oneSteps _) H _ _ n1 ?_
  have hpfx : (ZK60.Exec.opItems ((jcNewOC (L := 64) [] none).run H).counter (List.replicate 1 Op.squeeze)).map
      (NIt.std none) <+: (([fxItV].flatMap (oneSteps _).items).drop 0).map (fun x => x.1.1) := by
    rw [n3, flatMap_oneSteps]
    exact List.prefix_refl _
  exact posOK_repP (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] List.mem_cons_self none
    (repP_drawFields H ((jcNewOC (L := 64) [] none).run H) 1 true) 0 _ n2 n4 hpfx n5

/-- **At the zero oracle the draw's log** is the start query and the squeeze query `fxQ none`. -/
theorem fxDraw_log0 :
    (fxDraw.runLog (fun _ => zeroDig)).2
      = [((none, ⟨startMsg [], by decide⟩), zeroDig), (fxQ none, zeroDig)] := by
  rfl

/-- **Failure fixture**: without the replay chain that log does NOT meet `PosOK` with no counted position (its squeeze
is a link of the forest). -/
theorem fxDraw_fail : ¬ PosOK fxForest (oneSteps _) (fun _ => zeroDig) [] ∅ [] (fxDraw.runLog (fun _ => zeroDig)).2 := by
  rw [fxDraw_log0]
  intro h
  rcases h 1 (fxQ none, zeroDig) rfl with h0 | hx | hR
  · rw [fxForest_some] at h0
    cases h0
  · simp at hx
  · obtain ⟨_, _, _, _, _, hj, _⟩ := hR
    simp at hj

/-- The component's non-vacuity (gate convention): at every oracle the fixture's draw meets `PosOK` with no counted
position; at the zero oracle, without the replay chain, it does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H := PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxDraw.runLog H).2
    ∧ ¬ PosOK fxForest (oneSteps _) (fun _ => zeroDig) [] ∅ [] (fxDraw.runLog (fun _ => zeroDig)).2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxDraw_ok _, fxDraw_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos
