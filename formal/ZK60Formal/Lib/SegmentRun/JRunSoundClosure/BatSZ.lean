/-
D108, the S bundle's window system (the J7 instance lane), piece 2: **THE BIND WINDOW AT S** (`hdB`, `hshB`, `hwB`,
`hbh`, and `FstBatS`'s bind-heads conjunct), by the bind-window design of the lane record (session 29): the bind
window's heads are the lifted step heads of the whole-step parse (`CBHdr.parseR`, under the run rule at the block
key's offset) of the operations the run prover records for the block, guarded by the window's head shape.

* **`hdBHS opB a`**: the lifted heads `liftF (stpHeads 0 (parseR (Wf · + off key) (opB a)))`, where `opB : α → List Op`
  reads the block's recorded operations (header, own part, `M`, the bind's absorbs and draws, any rest) off the run
  prover's output;
* **`GdBS sHdB e n a`**: the head shape at one output (the first `sHdB` heads give `e` entries, all heads at most `n`);
  **`hdBS`** `:= if GdBS then hdBHS else []` (the bind window's heads);
* **`hdBS_shape`** (`hshB`: `HdShape hdBS stepsF sHdB e`, by construction), **`hdBS_hhb`** (the heads bound
  `winOK_bindVS` reads at `n := hi k - 1`);
* **`hwK2_wdJT`** (`hwB`, and `hwT` at the kind `.first`: block `k`'s window of `WdAsmJ.wdJT gS g` is `IsLWinK2`
  whenever `g k j` is `WdTwJ.wK2 …` at its heads (`hdBS` for the bind); NOTE: the bounded family `HdisJ.wdB` changes `inW`, so `hcFirst` is applied at `wdJT` and moved
  to `wdB` by `CBSeg.evWin_bndW`, which does not read ranges);
* **`hdBS_split`**: on a guarded output whose recorded operations are those of a whole-step list `Z ++ Y ++ T` that
  parses under the rule, the heads are `nHeads key 0 (Z ++ Y)` followed by the rest's heads (`CBHdr.parseR_eq`);
* **`bindHdZ_ofS`** (`hbh`: `BatZB.BindHdZ` from the split), **`fstZ_ofS`** (`FstBatS`'s bind-heads conjunct at
  `Y := bindAb o ++ [.sq wT]`), and **`bindHdZ_zJS`** / **`fstZ_zJS`**: the same with `Z := parseR hdr ++ ownStps`
  (`BatZJ.zJ_ok`, ruling J7-24 (a)), so that what remains at S's run is: the guard, the split of the recorded
  operations (`vSJ`'s, then the bind's absorbs and `wT` squeezes, then absorbs), `GoodOJ`, the slots' squeeze count,
  the own-range rule `hWr`, the header parse's rule fit `hokZ`, the rule at the bind's draw counter `hw`, the fits and
  the length bound.

Premises: none carries a conclusion. The guard is part of the window's definition (the window is an analysis object;
its heads may be any function of the output). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the empty recorded operations the guard holds at `(sHdB, e, n) =
(0, 0, 0)` and the bind window's heads are the lifted heads; failure control: at `e = 1` the guard fails (`fx_bad`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBPfx
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdTwJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdAsmJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.CutJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.J (blocks)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (NIt NItB)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF liftF_val)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (liftNK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_eq parseR_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT gJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2 wK2_is isLWinK2_wdOf)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open scoped ENNReal

/-! ## 1. Lifting a fitting prefix -/

section Lift

variable (R : List UInt8 → Bool) (L : ℕ)

/-- **`liftNK` over a fitting left part** is `liftN` of it, then `liftNK` of the rest. -/
theorem liftNK_appS (k : Option Dig) : ∀ (a b : List TItem), (∀ t ∈ a, (NIt.std k t).Fits R L) →
    liftNK R L k (a ++ b) = liftN R L k a ++ liftNK R L k b
  | [], _, _ => rfl
  | t :: a, b, h => by
    have hF : (NIt.std k t).Fits R L := h t List.mem_cons_self
    rw [List.cons_append, liftNK, dite_eq_left_of_eq_true (eq_true hF), liftN_cons_fit R L k t a hF,
      liftNK_appS k a b (fun i hi => h i (List.mem_cons_of_mem _ hi)), List.cons_append]

end Lift

/-! ## 2. The bind window's heads -/

section Heads

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (off : Option Dig → UInt64)
  (key : Option Dig) (hk : Ks key) {α : Type} (opB : α → List Op)

/-- **The lifted step heads of the recorded operations' parse** under the rule at the block key's offset. -/
noncomputable def hdBHS (a : α) : List (ItF R Ks L) :=
  liftF R Ks L key hk (Link.stpHeads 0 (parseR (fun c => Wf (c + off key)) (opB a)))

/-- **The bind window's head shape at one output**: the first `sHdB` heads give `e` entries, all heads at most `n`. -/
def GdBS (sHdB e n : ℕ) (a : α) : Prop :=
  (((hdBHS R Ks L Wf off key hk opB a).take sHdB).flatMap (stepsF R Ks L off Wf hW hW64).items).length = e
    ∧ ((hdBHS R Ks L Wf off key hk opB a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n

/-- **THE BIND WINDOW'S HEADS AT S**: the lifted heads on a guarded output, none otherwise. -/
noncomputable def hdBS (sHdB e n : ℕ) (a : α) : List (ItF R Ks L) :=
  haveI := Classical.propDecidable (GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a)
  if GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a then hdBHS R Ks L Wf off key hk opB a else []

theorem hdBS_pos (sHdB e n : ℕ) (a : α) (h : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a) :
    hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a = hdBHS R Ks L Wf off key hk opB a := by
  unfold hdBS
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem hdBS_neg (sHdB e n : ℕ) (a : α) (h : ¬ GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a) :
    hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a = [] := by
  unfold hdBS
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- **`hshB`**: the bind window's heads have the head shape (by construction). -/
theorem hdBS_shape (sHdB e n : ℕ) :
    HdShape (hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n) (stepsF R Ks L off Wf hW hW64) sHdB e := by
  intro a
  by_cases h : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a
  · rw [hdBS_pos R Ks L Wf hW hW64 off key hk opB sHdB e n a h]
    exact Or.inr h.1
  · exact Or.inl (hdBS_neg R Ks L Wf hW hW64 off key hk opB sHdB e n a h)

/-- **The heads bound** (`winOK_bindVS`'s `hhb`, at `n := hi k - 1` for the bounded family's cut). -/
theorem hdBS_hhb (sHdB e n : ℕ) :
    ∀ a, ((hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a).flatMap (stepsF R Ks L off Wf hW hW64).items).length
      ≤ n := by
  intro a
  by_cases h : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a
  · rw [hdBS_pos R Ks L Wf hW hW64 off key hk opB sHdB e n a h]
    exact h.2
  · rw [hdBS_neg R Ks L Wf hW hW64 off key hk opB sHdB e n a h]
    exact Nat.zero_le _

/-- **THE SPLIT**: on a guarded output whose recorded operations are those of a whole-step list `Z ++ Y ++ T` that
parses under the rule, and whose `Z ++ Y` items fit, the heads are `nHeads key 0 (Z ++ Y)` followed by the rest's. -/
theorem hdBS_split (sHdB e n : ℕ) (a : α) (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a)
    (Z Y T : List Link.Stp) (hops : opB a = Link.stpsOps (Z ++ Y ++ T))
    (hok : Link.StpOK (fun c => Wf (c + off key)) 0 (Z ++ Y ++ T))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (Z ++ Y)), NIt.Fits R L (.std key it)) :
    ∃ rB : List (NItB R L), (hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a).map Subtype.val
      = nHeads R L key 0 (Z ++ Y) ++ rB := by
  have hfit' : ∀ t ∈ Link.stpHeads 0 (Z ++ Y), (NIt.std key t).Fits R L := fun t ht =>
    hfit t (Link.stpHeads_mem _ 0 (Z ++ Y) (stpOK_left _ 0 (Z ++ Y) T hok) t ht)
  refine ⟨liftNK R L key (Link.stpHeads (0 + UInt64.ofNat (Link.stpsSq (Z ++ Y))) T), ?_⟩
  rw [hdBS_pos R Ks L Wf hW hW64 off key hk opB sHdB e n a hg]
  unfold hdBHS
  rw [hops, parseR_eq _ _ (Z ++ Y ++ T) rfl hok, liftF_val, stpHeads_append, liftNK_appS R L key _ _ hfit']
  rfl

end Heads

/-! ## 3. `hwB` at the assembled family -/

section Win

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι α : Type}
  (st : ι → QB L) (kB : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ)
  (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞) (sHd sEnt : ℕ)
  (hd : α → List (ItF R Ks L))

/-- **`hwB` / `hwT`**: block `k`'s window of kind `j` (the bind window, or the first rung's on `c_T`) of `wdJT gS g`
is a two-start keyed window when `g k j` is the one-window family `wK2` at a root `c` starting the kind's
transcript. -/
theorem hwK2_wdJT (gS : JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α)
    (g : Fin blocks → JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (k : Fin blocks) (j : JBW8) (c : ι)
    (hg : g k j = wK2 c kB off Wf cs sk εmax sHd sEnt hd) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt (wdJT gS g) hd (.inr (k, j)) := by
  refine isLWinK2_wdOf kB off Wf cs sk εmax sHd sEnt hd (gJ gS g) (.inr (k, j)) ?_
  show IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt (g k j) hd ()
  rw [hg]
  exact wK2_is c kB off Wf cs sk εmax sHd sEnt hd st domain hL hc

end Win

/-! ## 4. `hbh` and `FstBatS`'s bind-heads conjunct -/

section Bind

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (off : Option Dig → UInt64)
  (key : Option Dig) (hk : Ks key) {α : Type} (opB : α → List Op) (sHdB e n a₁ : ℕ)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp)
variable {W ι : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig)

/-- **`hbh` FROM THE SPLIT**: `BindHdZ` at the bind window whose heads are `hdBS`, on a guarded output whose recorded
operations split as `Z ++ Y ++ T` (whole steps under the rule) with `Z` of `vSJ`'s operations. -/
theorem bindHdZ_ofS (hhd : Wd.heads wB = hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n)
    (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G)) (Z Y T : List Link.Stp)
    (hops : opB (Ar.run G) = Link.stpsOps (Z ++ Y ++ T))
    (hok : Link.StpOK (fun c => Wf (c + off key)) 0 (Z ++ Y ++ T))
    (hZ : Link.stpsOps Z = Link.stpsOps (vSJ pr (bi.A.run G)))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr (bi.A.run G) ++ Y)), NIt.Fits R L (.std key it))
    (hlen : (Link.stpsOps (vSJ pr (bi.A.run G))).length ≤ a₁) :
    BindHdZ R Ks Wf a₁ key off bi pr Wd wB Ar G := by
  have hfZ : ∀ it ∈ opItems 0 (Link.stpsOps (Z ++ Y)), NIt.Fits R L (.std key it) := by
    rw [Link.stpsOps_append, hZ, ← Link.stpsOps_append]
    exact hfit
  obtain ⟨rB, hrB⟩ := hdBS_split R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G) hg Z Y T hops hok hfZ
  refine ⟨Z, Y, rB, ?_, hZ, stpOK_left _ 0 (Z ++ Y) T hok, hfit, hlen⟩
  rw [hhd]
  exact hrB

/-- **`FstBatS`'s bind-heads conjunct FROM THE SPLIT** at `Y := bindAb o ++ [.sq wT]`. -/
theorem fstZ_ofS {J : JParams SrcC FP} (prJ : JMProf J) (o : JHd) (wT : ℕ)
    (hhd : Wd.heads wB = hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n)
    (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G)) (Z T : List Link.Stp)
    (hops : opB (Ar.run G) = Link.stpsOps (Z ++ (bindAb o ++ [.sq wT]) ++ T))
    (hok : Link.StpOK (fun c => Wf (c + off key)) 0 (Z ++ (bindAb o ++ [.sq wT]) ++ T))
    (hZ : Link.stpsOps Z = Link.stpsOps (vSJ prJ o.jo))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ prJ o.jo ++ (bindAb o ++ [.sq wT]))), NIt.Fits R L (.std key it)) :
    ∃ (Z : List Link.Stp) (rB : List (NItB R L)),
      Link.stpsOps Z = Link.stpsOps (vSJ prJ o.jo)
      ∧ Link.StpOK (fun c => Wf (c + off key)) 0 (Z ++ (bindAb o ++ [.sq wT]))
      ∧ (Wd.heads wB (Ar.run G)).map Subtype.val = nHeads R L key 0 (Z ++ (bindAb o ++ [.sq wT])) ++ rB := by
  have hfZ : ∀ it ∈ opItems 0 (Link.stpsOps (Z ++ (bindAb o ++ [.sq wT]))), NIt.Fits R L (.std key it) := by
    rw [Link.stpsOps_append, hZ, ← Link.stpsOps_append]
    exact hfit
  obtain ⟨rB, hrB⟩ := hdBS_split R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G) hg Z _ T hops hok hfZ
  refine ⟨Z, rB, hZ, stpOK_left _ 0 _ T hok, ?_⟩
  rw [hhd]
  exact hrB

/-- The whole-step parse through the bind, then absorbs: `BatZJ.zJ_ok` at the header's `parseR`, extended by `T`. -/
theorem zJT_ok {J : JParams SrcC FP} (prJ : JMProf J) (jo : JOut) (hgood : GoodOJ prJ L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, prJ.hdrSq ≤ k → k < prJ.cM + (2 * prJ.S + 67) →
      Wf (UInt64.ofNat k + off key) = prJ.W (UInt64.ofNat k))
    (hokZ : Link.StpOK (fun c => Wf (c + off key)) 0 (parseR (fun c => Wf (c + off key)) jo.1.1))
    (ab : List Link.Stp) (hab : AbOnly ab) (wT : ℕ)
    (hw : Wf (UInt64.ofNat (Link.sqN (Link.stpsOps (vSJ prJ jo))) + off key) = wT) (hw0 : 0 < wT)
    (T : List Link.Stp) (hT : AbOnly T) :
    Link.StpOK (fun c => Wf (c + off key)) 0
        ((parseR (fun c => Wf (c + off key)) jo.1.1 ++ ownStps prJ jo) ++ (ab ++ [.sq wT]) ++ T)
      ∧ Link.stpsOps (parseR (fun c => Wf (c + off key)) jo.1.1 ++ ownStps prJ jo) = Link.stpsOps (vSJ prJ jo) := by
  obtain ⟨hok1, hops1⟩ := BatZJ.zJ_ok prJ Wf (off key) jo hgood hsh hWr _ (parseR_ops _ _) hokZ ab hab wT hw hw0
  have hT' : Link.StpOK (fun c => Wf (c + off key)) (0 + UInt64.ofNat (Link.stpsSq
      ((parseR (fun c => Wf (c + off key)) jo.1.1 ++ ownStps prJ jo) ++ (ab ++ [.sq wT])))) T := by
    have h := stpOK_ab (fun c => Wf (c + off key)) (0 + UInt64.ofNat (Link.stpsSq
      ((parseR (fun c => Wf (c + off key)) jo.1.1 ++ ownStps prJ jo) ++ (ab ++ [.sq wT])))) T [] hT trivial
    rwa [List.append_nil] at h
  exact ⟨Link.StpOK.append _ 0 _ T hok1 hT', hops1⟩

/-- **`hbh` AT J'S WHOLE-STEP PARSE** (ruling J7-24 (a)): `BindHdZ` from the guard, the recorded operations' split
(`vSJ`'s operations, the bind's absorbs `ab` and `wT` squeezes, then absorbs `T`) and `BatZJ.zJ_ok`'s inputs. -/
theorem bindHdZ_zJS (hhd : Wd.heads wB = hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n)
    (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G))
    (hgood : GoodOJ pr L (bi.A.run G))
    (hsh : Link.fullSq bi.jp.P 0 (bi.A.run G).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + off key) = pr.W (UInt64.ofNat k))
    (hokZ : Link.StpOK (fun c => Wf (c + off key)) 0 (parseR (fun c => Wf (c + off key)) (bi.A.run G).1.1))
    (ab : List Link.Stp) (hab : AbOnly ab) (wT : ℕ)
    (hw : Wf (UInt64.ofNat (Link.sqN (Link.stpsOps (vSJ pr (bi.A.run G)))) + off key) = wT) (hw0 : 0 < wT)
    (T : List Link.Stp) (hT : AbOnly T)
    (hops : opB (Ar.run G)
      = Link.stpsOps (vSJ pr (bi.A.run G)) ++ Link.stpsOps (ab ++ [.sq wT]) ++ Link.stpsOps T)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr (bi.A.run G) ++ (ab ++ [.sq wT]))), NIt.Fits R L (.std key it))
    (hlen : (Link.stpsOps (vSJ pr (bi.A.run G))).length ≤ a₁) :
    BindHdZ R Ks Wf a₁ key off bi pr Wd wB Ar G := by
  obtain ⟨hok, hops1⟩ := zJT_ok Wf off key pr (bi.A.run G) hgood hsh hWr hokZ ab hab wT hw hw0 T hT
  refine bindHdZ_ofS R Ks Wf hW hW64 off key hk opB sHdB e n a₁ bi pr Wd wB Ar G hhd hg _ (ab ++ [.sq wT]) T ?_ hok
    hops1 hfit hlen
  rw [hops, ← hops1]
  simp only [Link.stpsOps_append, List.append_assoc]

/-- **`FstBatS`'s bind-heads conjunct AT J'S WHOLE-STEP PARSE** (`Y := bindAb o ++ [.sq wT]`). -/
theorem fstZ_zJS {J : JParams SrcC FP} (prJ : JMProf J) (o : JHd) (wT : ℕ)
    (hhd : Wd.heads wB = hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n)
    (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G))
    (hgood : GoodOJ prJ L o.jo) (hsh : Link.fullSq J.P 0 o.jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, prJ.hdrSq ≤ k → k < prJ.cM + (2 * prJ.S + 67) →
      Wf (UInt64.ofNat k + off key) = prJ.W (UInt64.ofNat k))
    (hokZ : Link.StpOK (fun c => Wf (c + off key)) 0 (parseR (fun c => Wf (c + off key)) o.jo.1.1))
    (hw : Wf (UInt64.ofNat (Link.sqN (Link.stpsOps (vSJ prJ o.jo))) + off key) = wT) (hw0 : 0 < wT)
    (T : List Link.Stp) (hT : AbOnly T)
    (hops : opB (Ar.run G) = Link.stpsOps (vSJ prJ o.jo) ++ Link.stpsOps (bindAb o ++ [.sq wT]) ++ Link.stpsOps T)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ prJ o.jo ++ (bindAb o ++ [.sq wT]))), NIt.Fits R L (.std key it)) :
    ∃ (Z : List Link.Stp) (rB : List (NItB R L)),
      Link.stpsOps Z = Link.stpsOps (vSJ prJ o.jo)
      ∧ Link.StpOK (fun c => Wf (c + off key)) 0 (Z ++ (bindAb o ++ [.sq wT]))
      ∧ (Wd.heads wB (Ar.run G)).map Subtype.val = nHeads R L key 0 (Z ++ (bindAb o ++ [.sq wT])) ++ rB := by
  have hab : AbOnly (bindAb o) := by
    intro s hs
    simp only [bindAb, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  obtain ⟨hok, hops1⟩ := zJT_ok Wf off key prJ o.jo hgood hsh hWr hokZ (bindAb o) hab wT hw hw0 T hT
  refine fstZ_ofS R Ks Wf hW hW64 off key hk opB sHdB e n Wd wB Ar G prJ o wT hhd hg _ T ?_ hok hops1 hfit
  rw [hops, ← hops1]
  simp only [Link.stpsOps_append, List.append_assoc]

end Bind

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's rule: unit runs. -/
def fxW : UInt64 → ℕ := fun _ => 1

theorem fxW_pos : ∀ k, 0 < fxW k := fun _ => Nat.one_pos

theorem fxW_le : ∀ k, fxW k ≤ 2 ^ 64 := fun _ => by unfold fxW; norm_num

/-- At the empty recorded operations, the lifted heads are empty. -/
theorem fx_nil : hdBHS (fun _ => false) (fun _ => True) 64 fxW (fun _ => 0) none trivial
    (fun _ : Unit => ([] : List Op)) () = [] := by
  unfold hdBHS
  rw [parseR_eq _ [] [] rfl trivial]
  rfl

/-- The guard at `(0, 0, 0)`. -/
theorem fx_ok : GdBS (fun _ => false) (fun _ => True) 64 fxW fxW_pos fxW_le (fun _ => 0) none trivial
    (fun _ : Unit => ([] : List Op)) 0 0 0 () := by
  unfold GdBS
  rw [fx_nil]
  exact ⟨rfl, le_rfl⟩

/-- **Failure control**: at `e = 1` the guard fails (no heads give one entry). -/
theorem fx_bad : ¬ GdBS (fun _ => false) (fun _ => True) 64 fxW fxW_pos fxW_le (fun _ => 0) none trivial
    (fun _ : Unit => ([] : List Op)) 0 1 0 () := by
  unfold GdBS
  rw [fx_nil]
  intro h
  exact absurd h.1 (by simp)

/-- The component's non-vacuity: the guard holds at the empty recorded operations and the bind window's heads are
the lifted heads there; failure control: at `e = 1` the guard fails. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := GdBS (fun _ => false) (fun _ => True) 64 fxW fxW_pos fxW_le (fun _ => 0) none trivial
    (fun _ : Unit => ([] : List Op)) 0 0 0 ()
  honestAccepts _ := hdBS (fun _ => false) (fun _ => True) 64 fxW fxW_pos fxW_le (fun _ => 0) none trivial
      (fun _ : Unit => ([] : List Op)) 0 0 0 ()
      = hdBHS (fun _ => false) (fun _ => True) 64 fxW (fun _ => 0) none trivial (fun _ : Unit => ([] : List Op)) ()
    ∧ ¬ GdBS (fun _ => false) (fun _ => True) 64 fxW fxW_pos fxW_le (fun _ => 0) none trivial
      (fun _ : Unit => ([] : List Op)) 0 1 0 ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fx_ok, hdBS_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ fx_ok, fx_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ
