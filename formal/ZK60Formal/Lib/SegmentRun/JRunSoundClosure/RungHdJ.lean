/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `HcovJ.RungTr` part 4: **the rung heads read from block `k`'s
tower record start with the plan digest's absorb** (`RungTrJ.TermW`'s head clause and its bind and plan log clauses,
at heads cut from the record's lifted step heads).

* `flatMap_items_head` (the first item of a nonempty heads list's items is its first head), **`runHd_head`** (the
  lifted step heads of operations starting with a fitting absorb start with that absorb, `CBChs.heads_lp_pfx` at the
  one-absorb parse);
* `rungHd k o := ChsJ.gHdG S sHd sEnt n m (CBChs.runHd … (some kOpen) … (o.2.getD k []))`: block `k`'s rung heads at
  the pass's output `o` (bounded and shaped by `gHdG`, a prefix of the record's lifted step heads);
* **`rungHd_recHd`**: at J's recording pass, when block `k`'s rung heads have a nonempty prefix `pre`, the first item
  of `pre`'s items is the absorb `b6b-native-rung-parent` of the plan digest `jcContextOC cfg.kOpen cfg.later r.2.1`, the
  bind accepted with `r` from the transcript `tM` after block `k`'s stage and pre-operations, and the bind's and the
  plan's queries are in the pass's log (`RungLogJ.vOCJsTG_recHd`).

Premise: the parent's absorb fits the forest's items (`Fits`: a public fact of `R` and `L`). No premise carries a
conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-absorb operation list's lifted heads start with that
absorb (`fxHd_ok`); failure fixture: the empty list's heads are empty (`fxHd_nil`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungLogJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungChJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChsJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RungHdJ

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG gHdG_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG)
open ZK60.B6b.TowerExec (NIt BlockSrc Role BlockCfg)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (parentOp FirstOCTH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub vOCJsTG_recHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungChJ (liftF_full)

/-! ## 1. Generic -/

theorem flatMap_items_head {It : Type} (S : Steps It) (a : It) (pre : List It) :
    ((a :: pre).flatMap S.items)[0]? = some a := by
  rw [List.flatMap_cons]
  have hw := S.wd_pos a
  have h0 : (S.items a)[0]? = some a := by
    unfold Steps.items
    rw [List.getElem?_map, List.getElem?_range hw]
    rfl
  rw [List.getElem?_append_left (by
    unfold Steps.items
    rw [List.length_map, List.length_range]
    exact hw), h0]

section Hd

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]

/-- **The lifted step heads of operations starting with a fitting absorb start with that absorb.** -/
theorem runHd_head (kS : Option Dig) (hk : Ks kS) (W : UInt64 → ℕ) (l x : List UInt8) (rest : List Op)
    (hF : (NIt.std kS (.absorb l x)).Fits R L) :
    ∃ it, (runHd R Ks L kS hk W (.absorb l x :: rest))[0]? = some it ∧ it.1.1 = NIt.std kS (.absorb l x) := by
  have hp := heads_lp_pfx R Ks L kS hk W (.absorb l x :: rest) [Link.Stp.ab l x] trivial ⟨rest, rfl⟩
  have e := liftF_full (R := R) (Ks := Ks) (L := L) kS hk [TItem.absorb l x] (fun t ht => by
    rw [List.mem_singleton] at ht
    subst ht
    exact hF)
  obtain ⟨u, hu⟩ := hp
  rcases hl : liftF R Ks L kS hk (Link.stpHeads 0 [Link.Stp.ab l x]) with _ | ⟨it, tl⟩
  · exfalso
    have e' : (liftF R Ks L kS hk [TItem.absorb l x]).map (fun y => y.1.1) = [NIt.std kS (.absorb l x)] := e
    have hl' : liftF R Ks L kS hk [TItem.absorb l x] = [] := hl
    rw [hl'] at e'
    cases e'
  · refine ⟨it, ?_, ?_⟩
    · rw [← hu, hl]
      rfl
    · have e' : (liftF R Ks L kS hk [TItem.absorb l x]).map (fun y => y.1.1) = [NIt.std kS (.absorb l x)] := e
      have hl' : liftF R Ks L kS hk [TItem.absorb l x] = it :: tl := hl
      rw [hl', List.map_cons] at e'
      exact (List.cons.inj e').1

/-- **No operation, no heads.** -/
theorem runHd_nil (kS : Option Dig) (hk : Ks kS) (W : UInt64 → ℕ) : runHd R Ks L kS hk W [] = [] := by
  have h1 := CBChs.lpParse_ok W []
  have h2 := CBChs.lpParse_ops W []
  rw [List.prefix_nil] at h2
  have e : CBChs.lpParse W [] = [] := by
    generalize CBChs.lpParse W [] = Z at h1 h2
    rcases Z with _ | ⟨s, Z⟩
    · rfl
    · exfalso
      rw [Link.stpsOps_cons] at h2
      cases s with
      | ab l x => simp [Link.Stp.ops] at h2
      | sq n =>
        obtain ⟨-, hn, -⟩ := h1
        have h3 := congrArg List.length h2
        rw [List.length_append, Link.Stp.ops, List.length_replicate, List.length_nil] at h3
        omega
  unfold runHd
  rw [e]
  rfl

/-- **Block `k`'s rung heads at the pass's output `o`**: the record's lifted step heads under `some kOpen`, cut by
`gHdG`. -/
noncomputable def rungHd (S : Steps (ItF R Ks L)) (kO : Dig) (hk : Ks (some kO)) (W : UInt64 → ℕ)
    (sHd sEnt n m : ℕ) {β : Type} (k : ℕ) (o : β × List (List Op)) : List (ItF R Ks L) :=
  gHdG S sHd sEnt n m (runHd R Ks L (some kO) hk W (o.2.getD k []))

end Hd

/-! ## 2. At J -/

section J

variable {L : ℕ} {PB FPj : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]

/-- **THE RUNG HEADS START WITH THE PLAN DIGEST'S ABSORB**: at J's recording pass, when block `k`'s rung heads have a
nonempty prefix `pre`, the first item of `pre`'s items is the absorb `b6b-native-rung-parent` of the plan digest, the
bind accepted with `r` from the transcript `tM` after block `k`'s stage and pre-operations, and the bind's and the
plan's queries are in the pass's log. -/
theorem rungHd_recHd (S : Steps (ItF R Ks L)) (cfgk : Dig) (hk : Ks (some cfgk)) (W : UInt64 → ℕ) (sHd sEnt n m : ℕ)
    (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (hcfg : cfg.kOpen = cfgk) (F : FirstOCTH L BlockSrc FPj) (o0 : JOut)
    (segs : List (List UInt8)) (k : ℕ) (hkb : k < blocks)
    (hF : ∀ cx : Dig, (NIt.std (some cfgk) (.absorb (ascii "b6b-native-rung-parent") cx.toList)).Fits R L)
    (pre : List (ItF R Ks L)) (it : ItF R Ks L) (post : List (ItF R Ks L))
    (hh : rungHd R Ks S cfgk hk W sHd sEnt n m k
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs).run G)
      = pre ++ it :: post)
    (hpre : pre ≠ []) :
    ∃ (it0 : ItF R Ks L) (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (t tM : Tr)
      (r : Tr × Dig × List Fp2),
      (pre.flatMap S.items)[0]? = some it0
      ∧ it0.1.1 = NIt.std (some cfgk)
          (.absorb (ascii "b6b-native-rung-parent") ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run G).toList)
      ∧ tM = (jcOpsN (nB k) ((jcOpsN 2 t (jStageOps k (V.blockDigest k))).run G) (jcPreOps J (fun _ => 23) k fr)).run G
      ∧ (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run G = some r
      ∧ Sub G (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero)
          (vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs)
      ∧ Sub G (jcContextOC (L := L) cfg.kOpen cfg.later r.2.1)
          (vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs) := by
  subst hcfg
  obtain ⟨a, pre', rfl⟩ := List.exists_cons_of_ne_nil hpre
  have hpf := gHdG_pfx S sHd sEnt n m (runHd R Ks L (some cfg.kOpen) hk W
    (((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs).run G).2.getD
      k []))
  unfold rungHd at hh
  rw [hh] at hpf
  rcases vOCJsTG_recHd G au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs k hkb with
    h0 | ⟨fr, sc, t, tM, r, rest, htM, hrec, hr, hB, hC⟩
  · exfalso
    rw [h0] at hpf
    rw [runHd_nil R Ks (some cfg.kOpen) hk W] at hpf
    exact List.cons_ne_nil _ _ (List.prefix_nil.mp hpf)
  · rw [hrec] at hpf
    obtain ⟨it1, h1, h2⟩ := runHd_head R Ks (some cfg.kOpen) hk W _ _ rest
      (hF ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run G))
    have ha : a = it1 := by
      obtain ⟨u, hu⟩ := hpf
      unfold parentOp at hu
      rw [← hu, List.cons_append, List.cons_append, List.getElem?_cons_zero] at h1
      exact Option.some.inj h1
    subst ha
    exact ⟨a, fr, sc, t, tM, r, flatMap_items_head S a pre', h2, htM, hr, hB, hC⟩

end J

/-! ## Non-vacuity -/

section NonVac

/-- **A one-absorb operation list's lifted heads start with that absorb.** -/
theorem fxHd_ok (W : UInt64 → ℕ) :
    ∃ it, (runHd (fun _ => false) (· = none) 64 none rfl W [.absorb [] []])[0]? = some it
      ∧ it.1.1 = NIt.std none (.absorb [] []) :=
  runHd_head (L := 64) (fun _ => false) (· = none) none rfl W [] [] [] ⟨⟨by decide, by decide⟩, by decide,
    fun h => by cases h.1⟩

/-- **Failure fixture**: the empty list's heads are empty. -/
theorem fxHd_nil (W : UInt64 → ℕ) : runHd (fun _ => false) (· = none) 64 none rfl W [] = [] :=
  runHd_nil (L := 64) (fun _ => false) (· = none) none rfl W

/-- The component's non-vacuity (gate convention): a one-absorb list's heads start with that absorb; the empty list's
heads are empty, so the absorb clause is load-bearing. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := ops = [.absorb [] []]
  honestAccepts ops := (∃ it, (runHd (fun _ => false) (· = none) 64 none rfl (fun _ => 1) ops)[0]? = some it
      ∧ it.1.1 = NIt.std none (.absorb [] []))
    ∧ runHd (fun _ => false) (· = none) 64 none rfl (fun _ => 1) [] = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[.absorb [] []], rfl, fxHd_ok _, fxHd_nil _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RungHdJ
