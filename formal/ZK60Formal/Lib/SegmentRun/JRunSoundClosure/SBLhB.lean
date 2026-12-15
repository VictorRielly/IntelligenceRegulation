/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlR.BlkFactsSR`), the chain field, part 1 (generic):
**the guarded heads of a whole-step record ARE its lifted heads, and their items are the record's items**, at any
entry (`sHd` heads carrying `sEnt` items), so the block `.later` window (`SolLatHeadsS.laterHeads`: entry `584` heads,
`1202` items, caps `2866`) reads the whole record of block `k` when the record parses into whole steps.

* **`liftF_app`**: lifting a list whose first part fits is the lift of the first part, then of the rest;
* **`hgE_of`**: `ChsJ.gHdG` at any `sHd` / `sEnt` over the record heads `CBChs.runHd` of the operations of a whole-step
  list `Z0 ++ Z1` (every item fitting) is the lift of `Z0 ++ Z1`'s heads, when `Z0` has `sHd` steps and `sEnt`
  operations, `m` is the step count and `n` bounds the operation count (twin of `BatHgG.hg_ofPfx`, which is the case
  `sHd = sEnt = 1`, at a prefix);
* **`items_lift`**: the items of those lifted heads, read as nest items, are the record's `std` items
  (`SBTc.forest_trace`'s `hits`).

No premise carries a conclusion: every input is a count or a parse fact of the record. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-step list's heads split as one step and one step; failure
control: the split at the wrong count is not the list.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLhB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (NIt NItB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF flatMap_stepsF_val)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

/-! ## 1. The guard at any entry from an exact whole-step record (generic) -/

section Gen

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- **Lifting splits after a fitting first part.** -/
theorem liftF_app (kS : Option Dig) (hk : Ks kS) : ∀ (a b : List TItem), (∀ t ∈ a, (NIt.std kS t).Fits R L) →
    liftF R Ks L kS hk (a ++ b) = liftF R Ks L kS hk a ++ liftF R Ks L kS hk b
  | [], _, _ => rfl
  | t :: a, b, h => by
    have hF : (NIt.std kS t).Fits R L := h t List.mem_cons_self
    rw [List.cons_append, liftF, dite_eq_left_of_eq_true (eq_true hF), liftF, dite_eq_left_of_eq_true (eq_true hF),
      liftF_app kS hk a b (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')), List.cons_append]

/-- The lift of a fitting list has its length. -/
theorem liftF_len_fit (kS : Option Dig) (hk : Ks kS) (ts : List TItem) (h : ∀ t ∈ ts, (NIt.std kS t).Fits R L) :
    (liftF R Ks L kS hk ts).length = ts.length := by
  rw [← List.length_map (f := Subtype.val), BatFstJ.liftF_valN R Ks kS hk ts h]
  exact liftN_length R L kS ts h

/-- **The expanded lifted heads of a whole-step, fitting list number its operations.** -/
theorem len_items_lift (kS : Option Dig) (hk : Ks kS) (Z : List Link.Stp)
    (hok : Link.StpOK (fun c => W (c + off kS)) 0 Z)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps Z), NIt.Fits R L (.std kS it)) :
    ((liftF R Ks L kS hk (Link.stpHeads 0 Z)).flatMap (stepsF R Ks L off W hW hW64).items).length
      = (Link.stpsOps Z).length := by
  have hfitH : ∀ t ∈ Link.stpHeads 0 Z, (NIt.std kS t).Fits R L :=
    fun t ht => hfit t (Link.stpHeads_mem _ 0 Z hok t ht)
  have e := congrArg List.length (flatMap_stepsF_val R Ks L off W hW hW64 (liftF R Ks L kS hk (Link.stpHeads 0 Z)))
  rw [List.length_map, BatFstJ.liftF_valN R Ks kS hk _ hfitH] at e
  rw [e]
  exact len_nHeads R L off W hW hW64 kS 0 Z hok hfit

/-- **The longest well-stepped parse of a whole-step list's operations is the list.** -/
theorem lpParse_exact (W' : UInt64 → ℕ) (Z : List Link.Stp) (hok : Link.StpOK W' 0 Z) :
    CBChs.lpParse W' (Link.stpsOps Z) = Z := by
  classical
  have hP : CBChs.HasP W' (Link.stpsOps Z) (Link.stpsOps Z).length := ⟨Z, by rw [List.take_length], hok⟩
  unfold CBChs.lpParse CBChs.lpN
  rw [Nat.findGreatest_eq hP, List.take_length]
  exact CBHdr.parseR_eq W' _ Z rfl hok

/-- **The record heads of a whole-step list's operations are its lifted heads.** -/
theorem runHd_exact (kS : Option Dig) (hk : Ks kS) (Z : List Link.Stp)
    (hok : Link.StpOK (fun c => W (c + off kS)) 0 Z) :
    runHd R Ks L kS hk (fun c => W (c + off kS)) (Link.stpsOps Z) = liftF R Ks L kS hk (Link.stpHeads 0 Z) := by
  unfold runHd
  rw [lpParse_exact _ Z hok]

/-- **THE GUARD AT ANY ENTRY OVER A WHOLE-STEP RECORD** (module header). -/
theorem hgE_of (kS : Option Dig) (hk : Ks kS) (Z0 Z1 : List Link.Stp)
    (hok : Link.StpOK (fun c => W (c + off kS)) 0 (Z0 ++ Z1))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (Z0 ++ Z1)), NIt.Fits R L (.std kS it)) (sHd sEnt n m : ℕ)
    (hs : Z0.length = sHd) (he : (Link.stpsOps Z0).length = sEnt) (hm : (Z0 ++ Z1).length ≤ m)
    (hn : (Link.stpsOps (Z0 ++ Z1)).length ≤ n) :
    gHdG (stepsF R Ks L off W hW hW64) sHd sEnt n m
        (runHd R Ks L kS hk (fun c => W (c + off kS)) (Link.stpsOps (Z0 ++ Z1)))
      = liftF R Ks L kS hk (Link.stpHeads 0 (Z0 ++ Z1)) := by
  classical
  have hok0 : Link.StpOK (fun c => W (c + off kS)) 0 Z0 := ZK60.ProtocolClassify.rt_stpOK_left _ 0 Z0 Z1 hok
  have hfit0 : ∀ it ∈ opItems 0 (Link.stpsOps Z0), NIt.Fits R L (.std kS it) := by
    intro it hit
    refine hfit it ?_
    rw [Link.stpsOps_append, opItems_append]
    exact List.mem_append_left _ hit
  have hfitH : ∀ t ∈ Link.stpHeads 0 (Z0 ++ Z1), (NIt.std kS t).Fits R L :=
    fun t ht => hfit t (Link.stpHeads_mem _ 0 _ hok t ht)
  have hlen : (liftF R Ks L kS hk (Link.stpHeads 0 (Z0 ++ Z1))).length ≤ m := by
    rw [liftF_len_fit R Ks L kS hk _ hfitH, stpHeads_length]
    exact hm
  have htake : (liftF R Ks L kS hk (Link.stpHeads 0 (Z0 ++ Z1))).take m
      = liftF R Ks L kS hk (Link.stpHeads 0 (Z0 ++ Z1)) := List.take_of_length_le hlen
  have hfitH0 : ∀ t ∈ Link.stpHeads 0 Z0, (NIt.std kS t).Fits R L :=
    fun t ht => hfit0 t (Link.stpHeads_mem _ 0 Z0 hok0 t ht)
  have hsplit : liftF R Ks L kS hk (Link.stpHeads 0 (Z0 ++ Z1))
      = liftF R Ks L kS hk (Link.stpHeads 0 Z0)
        ++ liftF R Ks L kS hk (Link.stpHeads (0 + UInt64.ofNat (Link.stpsSq Z0)) Z1) := by
    rw [stpHeads_append, liftF_app R Ks L kS hk _ _ hfitH0]
  have hlen0 : (liftF R Ks L kS hk (Link.stpHeads 0 Z0)).length = sHd := by
    rw [liftF_len_fit R Ks L kS hk _ hfitH0, stpHeads_length]
    exact hs
  have hfirst : (((liftF R Ks L kS hk (Link.stpHeads 0 (Z0 ++ Z1))).take sHd).flatMap
      (stepsF R Ks L off W hW hW64).items).length = sEnt := by
    rw [hsplit, List.take_append_of_le_length (le_of_eq hlen0.symm), List.take_of_length_le (le_of_eq hlen0)]
    rw [len_items_lift R Ks L off W hW hW64 kS hk Z0 hok0 hfit0]
    exact he
  have hall : ((liftF R Ks L kS hk (Link.stpHeads 0 (Z0 ++ Z1))).flatMap (stepsF R Ks L off W hW hW64).items).length
      ≤ n := by
    rw [len_items_lift R Ks L off W hW hW64 kS hk _ hok hfit]
    exact hn
  rw [runHd_exact R Ks L off W kS hk _ hok]
  unfold gHdG
  rw [htake, ite_eq_left_of_eq_true _ _ (eq_true ⟨hfirst, hall⟩)]

/-- **THE ITEMS OF THE LIFTED HEADS ARE THE RECORD'S `std` ITEMS** (module header; `SBTc.forest_trace`'s `hits`). -/
theorem items_lift (kS : Option Dig) (hk : Ks kS) (Z : List Link.Stp)
    (hok : Link.StpOK (fun c => W (c + off kS)) 0 Z)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps Z), NIt.Fits R L (.std kS it)) :
    ((liftF R Ks L kS hk (Link.stpHeads 0 Z)).flatMap (stepsF R Ks L off W hW hW64).items).map (fun y => y.1.1)
      = (opItems 0 (Link.stpsOps Z)).map (NIt.std kS) := by
  have hfitH : ∀ t ∈ Link.stpHeads 0 Z, (NIt.std kS t).Fits R L :=
    fun t ht => hfit t (Link.stpHeads_mem _ 0 Z hok t ht)
  have e := flatMap_stepsF_val R Ks L off W hW hW64 (liftF R Ks L kS hk (Link.stpHeads 0 Z))
  rw [BatFstJ.liftF_valN R Ks kS hk _ hfitH] at e
  have e2 := nHeads_items R L off W hW hW64 kS 0 Z hok hfit
  unfold nHeads at e2
  rw [e2] at e
  have e3 := congrArg (List.map Subtype.val) e
  rw [List.map_map] at e3
  rw [show (fun y : ItF R Ks L => y.1.1) = Subtype.val ∘ Subtype.val from rfl, e3, liftN_val R L kS _ hfit]

end Gen

/-! ## 2. The gated rung heads over a whole-step record, and their chain (generic) -/

section Rung

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
  {SrcC FP Oo : Type} (kO : Dig) (hk : Ks (some kO)) (sHd sEnt nH mH : ℕ) (key : Option Dig)
  (Jb : ℕ → ZK60.J.Blk.JParams SrcC FP) (nB lo hi : ℕ → ℕ) (o0 : ZK60.J.Blk.JOut) (k : ℕ)
  (out : ((List ZK60.J.Blk.JOut × Oo) × List (List Op) × List Op) × List (List Op))

/-- **THE GATED RUNG HEADS OF A WHOLE-STEP RECORD ARE ITS LIFTED HEADS** (module header): when block `k`'s gate holds
and its record is the operations of `Z0 ++ Z1` (whole steps, fitting), `Z0` with `sHd` steps and `sEnt` operations. -/
theorem rungHdG_exact (Z0 Z1 : List Link.Stp) (hgate : RungGJ.GateR (L := L) R key Jb nB lo hi o0 k out)
    (hrec : out.2.getD k [] = Link.stpsOps (Z0 ++ Z1))
    (hok : Link.StpOK (fun c => W (c + off (some kO))) 0 (Z0 ++ Z1))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (Z0 ++ Z1)), NIt.Fits R L (.std (some kO) it))
    (hs : Z0.length = sHd) (he : (Link.stpsOps Z0).length = sEnt) (hm : (Z0 ++ Z1).length ≤ mH)
    (hn : (Link.stpsOps (Z0 ++ Z1)).length ≤ nH) :
    RungGJ.rungHdG R Ks (stepsF R Ks L off W hW hW64) kO hk (fun c => W (c + off (some kO))) sHd sEnt nH mH key Jb
        nB lo hi o0 k out
      = liftF R Ks L (some kO) hk (Link.stpHeads 0 (Z0 ++ Z1)) := by
  have hT : RungGJ.rungHdG R Ks (stepsF R Ks L off W hW hW64) kO hk (fun c => W (c + off (some kO))) sHd sEnt nH mH
      key Jb nB lo hi o0 k out
      = gHdG (stepsF R Ks L off W hW hW64) sHd sEnt nH mH
        (runHd R Ks L (some kO) hk (fun c => W (c + off (some kO))) (out.2.getD k [])) := by
    unfold RungGJ.rungHdG
    rw [ite_eq_left_of_eq_true _ _ (eq_true hgate)]
    rfl
  rw [hT, hrec]
  exact hgE_of R Ks L off W hW hW64 (some kO) hk Z0 Z1 hok hfit sHd sEnt nH mH hs he hm hn

variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **THE WINDOW CHAIN OVER THE GATED RUNG HEADS IS THE TRACE OF THE RECORD, CUT AT ANY OPERATION PREFIX** (module
header; `LaterChainFactsG.hτC` / `hτR`'s shape), at a root whose start query is the keyed transcript start. -/
theorem chain_rung (domain : List UInt8) (hs0 : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (c : ι) (hc : st c = (some kO, ⟨startMsg domain, hL⟩)) (G : QB L → Dig)
    (Z0 Z1 : List Link.Stp) (hgate : RungGJ.GateR (L := L) R key Jb nB lo hi o0 k out)
    (hrec : out.2.getD k [] = Link.stpsOps (Z0 ++ Z1))
    (hok : Link.StpOK (fun c => W (c + off (some kO))) 0 (Z0 ++ Z1))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (Z0 ++ Z1)), NIt.Fits R L (.std (some kO) it))
    (hs : Z0.length = sHd) (he : (Link.stpsOps Z0).length = sEnt) (hm : (Z0 ++ Z1).length ≤ mH)
    (hn : (Link.stpsOps (Z0 ++ Z1)).length ≤ nH) (ops1 ops2 : List Op)
    (hsp : Link.stpsOps (Z0 ++ Z1) = ops1 ++ ops2) :
    (((ForestJ.forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
        ((RungGJ.rungHdG R Ks (stepsF R Ks L off W hW hW64) kO hk (fun c => W (c + off (some kO))) sHd sEnt nH mH
          key Jb nB lo hi o0 k out).flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain (some kO)) ops1).map (keyE (some kO) off)
        ++ (opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain (some kO)) ops1) ops2).map
          (keyE (some kO) off) := by
  rw [rungHdG_exact R Ks L off W hW hW64 kO hk sHd sEnt nH mH key Jb nB lo hi o0 k out Z0 Z1 hgate hrec hok hfit hs he
    hm hn]
  refine SBTc.forest_trace_split R Ks L off st hinj hst (some kO) domain hs0 hL c hc G _ ops1 ops2 ?_
  rw [items_lift R Ks L off W hW hW64 (some kO) hk _ hok hfit, hsp]

end Rung

/-! ## Non-vacuity -/

/-- A two-step list splits as one step and one step; failure control: the split at the wrong count is not the list. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Link.Stp × List Link.Stp
  premises z := z = ([Link.Stp.sq 1], [Link.Stp.sq 2])
  honestAccepts z := z.1 ++ z.2 = [Link.Stp.sq 1, Link.Stp.sq 2] ∧ z.1.length = 1
    ∧ ([] : List Link.Stp) ++ [Link.Stp.sq 1] ≠ [Link.Stp.sq 1, Link.Stp.sq 2]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([Link.Stp.sq 1], [Link.Stp.sq 2]), rfl, rfl, rfl, fun h => absurd (congrArg List.length h) (by simp)⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLhB
