/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `HcovJ.RungTr` part 2: **`RungTr` from the terminal part's
witness** (`iP = 0`, `iA = 1`, the label the parent's absorb under `kOpen`).

`TermW … k w H` names what the verifier's run at one oracle does for block `k`'s rung window `w` whose heads reach past
the start: the first item of the heads' prefix is the absorb `b6b-native-rung-parent` of the tower plan's digest
`jcContextOC kOpen Gm r.2.1` (the twin record's head, `TwHead.jcTermOCHT_hd`); the bind accepted with `r` from a run
transcript `outer` at position `m` of the run chain on `cR` (state, key, next items the bind's four absorbs and its
draws, the chain's queries so far in `A`'s log); the bind's and the plan's queries are in `A`'s log; the plan's and the
anchor's items fit; the bind's position `m + 4 + n` lies in block `k`'s span. Every clause is a fact of the verifier's
deterministic computation at one oracle, not a probability or a conclusion.

* **`rungTr_of_termW`**: `TermW` gives `HcovJ.RungTr` at `iP = 0`, `iA = 1`, `lbl = keyBytes (some kOpen) ++
  "b6b-native-rung-parent"`, the plan and anchor roots `cP`, `cA` (their start queries), any fuel `f` with `4 ≤ f` and
  `hi k ≤ f`: the plan chain from `RungChJ.jcContextOC_chain`, the anchor and run chains from
  `RungChJ.jcBindBlockOC_chains`, the parent message from `RungChJ.ctMsg_std`;
* `take_len_of_pfx`: the run chain's length is `m + 4 + n` (the bind's items are in the chain).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a window whose heads never reach past the start meets `TermW` vacuously
at every oracle (`fxTermW_ok`, heads `[]`); failure fixture: with heads `[it]` at start `0` the premise of `TermW`
is met (`fxHd_reach`), so the clause is not vacuous there. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungChJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HcovJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RungTrJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ctxOps anchorOps bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungChJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.HcovJ (RungTr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

/-! ## 1. The run chain's length -/

theorem take_len_of_pfx {α β : Type} (f : α → β) (xs : List α) (ys : List β) (m : ℕ)
    (h : ys <+: (xs.drop m).map f) (hy : 0 < ys.length) : (xs.take (m + ys.length)).length = m + ys.length := by
  have h1 := h.length_le
  rw [List.length_map, List.length_drop] at h1
  rw [List.length_take]
  omega

/-! ## 2. The terminal witness and `RungTr` -/

section Rung

variable {L : ℕ} {ι α : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (st : ι → QB L) (hinj : Function.Injective st)
  (hst : ∀ c, decodeLink (st c).2.1 = none)
  (S : Steps (ItF R Ks L)) (Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α) (A : OC (QB L) Dig α)
  (kO : Dig) (cR : ι) (lo hi : ℕ → ℕ)

/-- **The terminal part's witness** for block `k`'s rung window `w` at the oracle `H`. -/
def TermW (k : Fin ZK60.J.blocks) (w : JWin5) (H : QB L → Dig) : Prop :=
  ∀ (pre : List (ItF R Ks L)) (it : ItF R Ks L) (post : List (ItF R Ks L)),
    Wd.heads w (OC.run H A) = pre ++ it :: post → Wd.s w ≤ pre.length →
    ∃ (it0 : ItF R Ks L) (Gm : LaterGeo) (r : Tr × Dig × List Fp2) (outer : Tr) (key : Dig) (aRoot hRoot : Dig)
      (va vh : List Fp2) (z : Bool) (hdsR : List (ItF R Ks L)) (m : ℕ),
      (pre.flatMap S.items)[0]? = some it0
      ∧ it0.1.1 = NIt.std (some kO)
          (.absorb (ascii "b6b-native-rung-parent") ((jcContextOC (L := L) kO Gm r.2.1).run H).toList)
      ∧ (jcBindBlockOC (L := L) kO outer aRoot hRoot va vh z).run H = some r
      ∧ outer.key = some key
      ∧ outer.state = ((forestJ R Ks L st hinj hst).toEnc cR).lastD H
          (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H [] (hdsR.take m))
      ∧ (ZK60.Exec.opItems outer.counter
          (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze)).map (NIt.std (some key))
          <+: (hdsR.drop m).map (fun x => x.1.1)
      ∧ (∀ y ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cR).chainOC (hdsR.take m)),
          y ∈ (OC.runLog H A).2.map Prod.fst)
      ∧ (∀ y ∈ ((jcBindBlockOC (L := L) kO outer aRoot hRoot va vh z).runLog H).2.map Prod.fst,
          y ∈ (OC.runLog H A).2.map Prod.fst)
      ∧ (∀ y ∈ ((jcContextOC (L := L) kO Gm r.2.1).runLog H).2.map Prod.fst, y ∈ (OC.runLog H A).2.map Prod.fst)
      ∧ (∀ t ∈ ZK60.Exec.opItems 0 (ctxOps Gm r.2.1), (NIt.std (some kO) t).Fits R L)
      ∧ (∀ t ∈ ZK60.Exec.opItems 0 (anchorOps key r.1), (NIt.std (some kO) t).Fits R L)
      ∧ lo k.1 ≤ m + (4 + (va.length + vh.length)) ∧ m + (4 + (va.length + vh.length)) < hi k.1

/-- **`RungTr` FROM THE TERMINAL WITNESS** at `iP = 0`, `iA = 1` and the parent's keyed label. -/
theorem rungTr_of_termW (hkO : Ks (some kO)) (cT cA cP : ι)
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcP : st cP = (some kO, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcA : st cA = (some kO, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (f : ℕ) (hf4 : 4 ≤ f) (k : Fin ZK60.J.blocks) (hfk : hi k.1 ≤ f) (w : JWin5) (H : QB L → Dig)
    (hW : TermW R Ks st hinj hst S Wd A kO cR lo hi k w H) :
    RungTr R Ks off st hinj hst S Wd A 0 1 f (keyBytes (some kO) ++ ascii "b6b-native-rung-parent") cR cT cA cP lo
      hi k w H := by
  intro pre it post hh hs
  obtain ⟨it0, Gm, r, outer, key, aRoot, hRoot, va, vh, z, hdsR, m, h0, hit0, hr, hk, hsR, hpfx, hpre, hlB, hlC,
    hfP, hfA, hlo, hhi⟩ := hW pre it post hh hs
  set C := forestJ R Ks L st hinj hst with hC
  set hdsP := liftF R Ks L (some kO) hkO (ZK60.Exec.opItems 0 (ctxOps Gm r.2.1)) with hP
  set hdsA := liftF R Ks L (some kO) hkO (ZK60.Exec.opItems 0 (anchorOps key r.1)) with hA
  have hhP := liftF_full (some kO) hkO _ hfP
  have hhA := liftF_full (some kO) hkO _ hfA
  obtain ⟨p1, p2, p3, p4⟩ := jcContextOC_chain (hinj := hinj) (hst := hst) off H cP hdsP kO Gm r.2.1 hLP hcP hhP
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := jcBindBlockOC_chains (hinj := hinj) (hst := hst) off H cR cA hdsR hdsA kO key
    outer aRoot hRoot va vh z m (OC.runLog H A).2 hk hsR hpfx hpre hLA hcA r hr hhA
  have hlen : (hdsR.take (m + (4 + (va.length + vh.length)))).length = m + (4 + (va.length + vh.length)) := by
    have h1 := take_len_of_pfx (fun x : ItF R Ks L => x.1.1) hdsR _ m hpfx (by
      rw [List.length_map, opItems_length, List.length_append, List.length_replicate]
      exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 _))
    rw [List.length_map, opItems_length, List.length_append, List.length_replicate] at h1
    exact h1
  set τr := (C.toEnc cR).chainFrom H [] (hdsR.take (m + (4 + (va.length + vh.length)))) with hτr
  have hτrl : τr.length = m + (4 + (va.length + vh.length)) := by
    rw [hτr, ChainEnc.chainFrom_length, hlen, List.length_nil, Nat.zero_add]
  obtain ⟨d0, hd0⟩ := chainFrom_getElem? (C.toEnc cT) H (pre.flatMap S.items) 0 it0 h0
  refine ⟨((jcContextOC (L := L) kO Gm r.2.1).run H).toList, (C.toEnc cP).chainFrom H [] hdsP,
    (C.toEnc cA).chainFrom H [] hdsA, τr, _, _, _, ctMsg_std off _ it0 d0 hd0 _ _ _ hit0, chain_full _ H _,
    chain_full _ H _, chain_full _ H _, fun y hy => hlC y (p1 y hy), fun y hy => hlB y (a3 y hy), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h1 := a2 y hy
    rw [List.map_append] at h1
    rcases List.mem_append.mp h1 with h | h
    · exact h
    · exact hlB y h
  · rw [p3, a4]
  · rw [a5, a1]
  · rw [digOf?_toList, p2]
  · rw [p4]
    exact hf4
  · rw [a6]
    exact hf4
  · rw [hτrl]
    omega
  · rw [hτrl]
    exact hlo
  · rw [hτrl]
    exact hhi

end Rung

/-! ## Non-vacuity -/

section NonVac

/-- A one-window family on the fixture forest's items whose heads are fixed. -/
def fxWdH (hd : List (ItF (fun _ => false) (· = none) 64)) :
    Wins JWin5 Unit (ItF (fun _ => false) (· = none) 64) (QB 64) Dig Unit where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := hd
  e _ _ _ := 0

/-- **With empty heads the witness holds vacuously** at every oracle. -/
theorem fxTermW_ok (H : QB 64 → Dig) (k : Fin ZK60.J.blocks) (w : JWin5) :
    TermW (fun _ => false) (· = none) (fun _ : Unit => ((none : Option Dig), (⟨startMsg [], by decide⟩ : {l : List UInt8 // l.length ≤ 64})))
      (fun _ _ _ => rfl) (fun _ => rfl) (ZK60.Lib.oneSteps _) (fxWdH []) (.ret ()) zeroDig () (fun _ => 0)
      (fun _ => 0) k w H := by
  intro pre it post hh _
  exact absurd hh (by simp [fxWdH])

/-- **Failure fixture**: with heads `[it]` at start `0` the witness's premise is met. -/
theorem fxHd_reach (it : ItF (fun _ => false) (· = none) 64) :
    (fxWdH [it]).heads (.inl .census) (OC.run (fun _ => zeroDig) (OC.ret () : OC (QB 64) Dig Unit)) = [] ++ it :: []
    ∧ (fxWdH [it]).s (.inl .census) ≤ ([] : List (ItF (fun _ => false) (· = none) 64)).length :=
  ⟨rfl, le_refl _⟩

/-- The component's non-vacuity (gate convention): empty heads meet `TermW` at every oracle; heads `[it]` at start
`0` meet its premise, so `TermW` is not vacuous at such heads. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ItF (fun _ => false) (· = none) 64
  premises it := it.1.1 = NIt.std none (.squeeze 0)
  honestAccepts it := (∀ (H : QB 64 → Dig) (k : Fin ZK60.J.blocks) (w : JWin5),
      TermW (fun _ => false) (· = none) (fun _ : Unit => ((none : Option Dig),
        (⟨startMsg [], by decide⟩ : {l : List UInt8 // l.length ≤ 64}))) (fun _ _ _ => rfl) (fun _ => rfl)
        (ZK60.Lib.oneSteps _) (fxWdH []) (.ret ()) zeroDig () (fun _ => 0) (fun _ => 0) k w H)
    ∧ (fxWdH [it]).heads (.inl .census) (OC.run (fun _ => zeroDig) (OC.ret () : OC (QB 64) Dig Unit)) = [] ++ it :: []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨ForestJ.fxIt none, rfl⟩, rfl, fun H k w => fxTermW_ok H k w,
    (fxHd_reach _).1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RungTrJ
