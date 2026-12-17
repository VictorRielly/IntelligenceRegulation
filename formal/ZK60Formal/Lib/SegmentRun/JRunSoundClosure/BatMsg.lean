/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a), part 2: **`FstMsg`'s
trace-back clause from the terminal part's own computations** (generic), for a bind window that ends at the bind's
draws (the anchor point).

* **`ctMsg_take`**: the parent reader reads only the first entry, so a cut of the chain at `aT ≥ 1` does not change it;
* **`liftF_take`**: the lifted items of a fitting operation list cut at `n` are the lifted items of the cut list;
* **`hdBS_items`**: on a guarded output whose recorded operations are those of a fitting whole-step list, the bind
  window's items are the lifted items of the recorded operations;
* **`msgCore`**: `BatXOt.FstMsg`'s first conjunct at `iP = 0`, `iA = 1`, `lbl = keyBytes (some kO) ++
  "b6b-native-rung-parent"`, from: the `.first` window's first item is the absorb of the plan digest
  `jcContextOC kO Gm r.2.1` (`hF`); the bind accepted with `r` from a transcript `tM` faithful in a computation `B`
  (`RunFaJ.Fa`) after the operations `ops`, whose next operations are the bind's four absorbs and draws; the bind's and
  the plan's queries in the window run's log; the bind window's items are the run chain's first `|ops| + 4 + n` items
  (`hBi`: the window ends at the draws); the plan and anchor roots' start queries; `4 ≤ f`. The plan chain is
  `RungChJ.jcContextOC_chain`'s, the anchor chain `RungChJ.jcBindBlockOC_chains`'s, the run chain
  `RungGJ.runChain_of_fa`'s.

Named premises: facts of the verifier's deterministic computation at one oracle (the bind's run, the faithful
transcript, the log inclusions, the head) and public facts (the roots' starts, the fits under `RmPins`, `256 ≤ L`,
`4 ≤ f`); none carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the reader on a two-entry list cut at `1` reads the first entry
(`fxTake_ok`); failure control: cut at `0` it reads nothing (`fxTake_bad`), so `1 ≤ aT` is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXOt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungGJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatMsg

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (NIt NItB LaterGeo keyBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS hdBHS GdBS hdBS_pos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ctxOps anchorOps bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungChJ (liftF_full chainFrom_getElem? ctMsg_std chain_full
  jcContextOC_chain jcBindBlockOC_chains)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ (Fa)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ (RmPins ctx_fits anchor_fits)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatXOt (FstMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

/-! ## 1. Generic list facts -/

section Lst

/-- **The parent reader reads only the first entry.** -/
theorem ctMsg_take (lbl : List UInt8) (Lr : List (TItem × Dig)) (aT : ℕ) (haT : 0 < aT) :
    ctMsg lbl (Lr.take aT) = ctMsg lbl Lr := by
  unfold ctMsg
  rw [List.getElem?_take_of_lt haT]

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]

/-- Two lists of forest items with the same underlying items are equal. -/
theorem itF_ext {a b : List (ItF R Ks L)} (h : a.map (fun x => x.1.1) = b.map (fun x => x.1.1)) : a = b := by
  refine List.map_injective_iff.mpr ?_ h
  intro x y hxy
  exact Subtype.ext (Subtype.ext hxy)

/-- `opItems` of a cut list is the cut of `opItems`. -/
theorem opItems_takeB (c : UInt64) (ops : List Op) (n : ℕ) : opItems c (ops.take n) = (opItems c ops).take n := by
  have hp : opItems c (ops.take n) <+: opItems c ops := by
    conv_rhs => rw [← List.take_append_drop n ops]
    rw [opItems_append]
    exact List.prefix_append _ _
  rw [List.prefix_iff_eq_take.mp hp, opItems_length, List.length_take]
  rcases Nat.le_total n ops.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le (by rw [opItems_length]),
      List.take_of_length_le (by rw [opItems_length]; exact h)]

/-- **The lifted items of a fitting operation list cut at `n` are the lifted items of the cut list.** -/
theorem liftF_take (kS : Option Dig) (hk : Ks kS) (ops : List Op) (n : ℕ)
    (hfit : ∀ t ∈ opItems 0 ops, (NIt.std kS t).Fits R L) :
    (liftF R Ks L kS hk (opItems 0 ops)).take n = liftF R Ks L kS hk (opItems 0 (ops.take n)) := by
  have hfit' : ∀ t ∈ opItems 0 (ops.take n), (NIt.std kS t).Fits R L := by
    intro t ht
    rw [opItems_takeB] at ht
    exact hfit t (List.mem_of_mem_take ht)
  apply itF_ext R Ks
  rw [List.map_take, liftF_full kS hk _ hfit, liftF_full kS hk _ hfit', opItems_takeB, List.map_take]

variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (off : Option Dig → UInt64)
  (key : Option Dig) (hk : Ks key) {α : Type} (opB : α → List Op)

/-- **The bind window's items** on a guarded output whose recorded operations are those of a fitting whole-step
list: the lifted items of the recorded operations. -/
theorem hdBS_items (sHdB e n : ℕ) (a : α) (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a)
    (W : List Link.Stp) (hops : opB a = Link.stpsOps W) (hok : Link.StpOK (fun c => Wf (c + off key)) 0 W)
    (hfit : ∀ it ∈ opItems 0 (opB a), (NIt.std key it).Fits R L) :
    (hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a).flatMap (stepsF R Ks L off Wf hW hW64).items
      = liftF R Ks L key hk (opItems 0 (opB a)) := by
  apply itF_ext R Ks
  rw [liftF_full key hk _ hfit, hdBS_pos R Ks L Wf hW hW64 off key hk opB sHdB e n a hg]
  unfold hdBHS
  rw [hops, parseR_eq _ _ W rfl hok]
  rw [hops] at hfit
  exact RunHd.heads_items R Ks L off Wf hW hW64 key hk 0 W hok hfit

end Lst

/-! ## 2. The trace-back clause -/

section Core

variable (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64) {ι : Type}
  (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **`FstMsg`'S FIRST CONJUNCT FROM THE TERMINAL PART** (module header). -/
theorem msgCore {α : Type} (Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α) (k : Fin blocks)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF (fun _ => false) Ks L))) (f aT : ℕ) (G : QB L → Dig)
    (haT : 0 < aT) (hf : 4 ≤ f) (hL : 256 ≤ L) (kO kR : Dig) (hkO : Ks (some kO)) (hkR : Ks (some kR)) (cA cP : ι)
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcP : st cP = (some kO, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcA : st cA = (some kO, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (domain : List UInt8) (hLR : (startMsg domain).length ≤ L)
    (hcR : st (Wd.root (.inr (k, .bind))) = (some kR, ⟨startMsg domain, hLR⟩))
    (Gm : LaterGeo) (r : Tr × Dig × List Fp2) (tM : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool)
    (ops rest : List Op) {β : Type} (B : OC (QB L) Dig β)
    (hr : (jcBindBlockOC (L := L) kO tM aRoot hRoot va vh z).run G = some r)
    (hFa : Fa G domain (some kR) B (tM, ops))
    (hfitR : ∀ t ∈ opItems 0 (ops ++ ((bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze)
      ++ rest)), (NIt.std (some kR) t).Fits (fun _ => false) L)
    (hlB : ∀ y ∈ ((jcBindBlockOC (L := L) kO tM aRoot hRoot va vh z).runLog G).2.map Prod.fst,
      y ∈ ((runF (forestJ (fun _ => false) Ks L st hinj hst) (stepsF (fun _ => false) Ks L off Wf hW hW64) Ar
        chs).runLog G).2.map Prod.fst)
    (hlC : ∀ y ∈ ((jcContextOC (L := L) kO Gm r.2.1).runLog G).2.map Prod.fst,
      y ∈ ((runF (forestJ (fun _ => false) Ks L st hinj hst) (stepsF (fun _ => false) Ks L off Wf hW hW64) Ar
        chs).runLog G).2.map Prod.fst)
    (hF : ∀ it0, ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap
        (stepsF (fun _ => false) Ks L off Wf hW hW64).items)[0]? = some it0 →
      it0.1.1 = NIt.std (some kO) (.absorb (ascii "b6b-native-rung-parent") ((jcContextOC (L := L) kO Gm r.2.1).run G).toList))
    (hBi : (Wd.heads (.inr (k, .bind)) (Ar.run G)).flatMap (stepsF (fun _ => false) Ks L off Wf hW hW64).items
      = (liftF (fun _ => false) Ks L (some kR) hkR (opItems 0 (ops ++ ((bindOps aRoot hRoot va vh
          ++ List.replicate (va.length + vh.length) Op.squeeze) ++ rest)))).take (ops.length + (4 + (va.length + vh.length))))
    (hm0 : ∃ m0, ctMsg (keyBytes (some kO) ++ ascii "b6b-native-rung-parent")
      ((((ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) (Wd.root (.inr (k, .first)))).chainFrom G []
        ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap (stepsF (fun _ => false) Ks L off Wf hW hW64).items)).map
        (toTE (toTFK (fun _ => false) Ks L off))).take aT) = some m0) :
    FstMsg Ks off st hinj hst Wf hW hW64 Wd (.inr (k, .bind)) k Ar chs 0 1 f aT
      (keyBytes (some kO) ++ ascii "b6b-native-rung-parent") G := by
  refine ⟨?_, hm0⟩
  intro m hm
  set C := forestJ (fun _ => false) Ks L st hinj hst with hC
  set S := stepsF (fun _ => false) Ks L off Wf hW hW64 with hS
  rw [ctMsg_take _ _ aT haT] at hm
  -- the `.first` window's first item is the parent's absorb of the plan digest
  rcases h0 : ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap S.items)[0]? with _ | it0
  · exfalso
    have e : (((C.toEnc (Wd.root (.inr (k, .first)))).chainFrom G []
        ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap S.items)).map Prod.fst)[0]? = none := by
      rw [(C.toEnc (Wd.root (.inr (k, .first)))).chainFrom_nil_map_fst G, h0]
    rw [List.getElem?_map] at e
    unfold ctMsg at hm
    rw [List.getElem?_map] at hm
    rcases h1 : ((C.toEnc (Wd.root (.inr (k, .first)))).chainFrom G []
        ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap S.items))[0]? with _ | x
    · rw [h1] at hm
      cases hm
    · rw [h1] at e
      cases e
  obtain ⟨d, hd⟩ := chainFrom_getElem? (C.toEnc (Wd.root (.inr (k, .first)))) G _ 0 it0 h0
  have hmsg := ctMsg_std off _ it0 d hd (some kO) _ _ (hF it0 h0)
  rw [hmsg] at hm
  have hm' := Option.some.inj hm
  subst hm'
  -- the plan chain
  set hdsP := liftF (fun _ => false) Ks L (some kO) hkO (opItems 0 (ctxOps Gm r.2.1)) with hP
  set hdsA := liftF (fun _ => false) Ks L (some kO) hkO (opItems 0 (anchorOps kR r.1)) with hA
  have hhP := liftF_full (some kO) hkO _ (ctx_fits (fun _ => false) L RungFitJ.rmPins_false hL (some kO) Gm r.2.1)
  have hhA := liftF_full (some kO) hkO _ (anchor_fits (fun _ => false) L RungFitJ.rmPins_false hL (some kO) kR r.1)
  obtain ⟨p1, p2, p3, p4⟩ := jcContextOC_chain (hinj := hinj) (hst := hst) off G cP hdsP kO Gm r.2.1 hLP hcP hhP
  -- the run chain at the faithful transcript
  set tw := (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze) ++ rest with htw
  obtain ⟨c1, c2, c3, c4⟩ := RungGJ.runChain_of_fa (hinj := hinj) (hst := hst) G (Wd.root (.inr (k, .bind))) domain kR
    hkR hLR hcR ops tw hfitR tM B hFa
  have hpfx : (opItems tM.counter (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length)
      Op.squeeze)).map (NIt.std (some kR)) <+: ((liftF (fun _ => false) Ks L (some kR) hkR
        (opItems 0 (ops ++ tw))).drop ops.length).map (fun x => x.1.1) :=
    List.IsPrefix.trans (RungGJ.opItems_map_pfx _ _ _ _) c3
  obtain ⟨a1, -, a3, a4, a5, a6⟩ := jcBindBlockOC_chains (hinj := hinj) (hst := hst) off G
    (Wd.root (.inr (k, .bind))) cA (liftF (fun _ => false) Ks L (some kR) hkR (opItems 0 (ops ++ tw))) hdsA kO kR tM
    aRoot hRoot va vh z ops.length (OC.runLog G B).2 c1 c2 hpfx c4 hLA hcA r hr hhA
  refine ⟨cP, cA, (C.toEnc cP).chainFrom G [] hdsP, (C.toEnc cA).chainFrom G [] hdsA, _, _, chain_full _ G _,
    chain_full _ G _, fun y hy => hlC y (p1 y hy), fun y hy => hlB y (a3 y hy), ?_, ?_, ?_, ?_, ?_⟩
  · rw [p3, a4]
  · rw [a5, hBi, a1]
  · rw [digOf?_toList, p2]
  · rw [p4]
    omega
  · rw [a6]
    omega

end Core

/-! ## Non-vacuity -/

section NonVac

theorem fxTake_ok : ctMsg [] (([(TItem.absorb [] [1], zeroDig), (TItem.absorb [] [2], zeroDig)] : List (TItem × Dig)).take 1)
    = some [1] := by
  decide

theorem fxTake_bad : ctMsg [] (([(TItem.absorb [] [1], zeroDig), (TItem.absorb [] [2], zeroDig)] : List (TItem × Dig)).take 0)
    = none := by
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises aT := 0 < aT
  honestAccepts aT := ctMsg [] (([(TItem.absorb [] [1], zeroDig), (TItem.absorb [] [2], zeroDig)] :
      List (TItem × Dig)).take aT) = some [1]
    ∧ ctMsg [] (([(TItem.absorb [] [1], zeroDig), (TItem.absorb [] [2], zeroDig)] : List (TItem × Dig)).take 0)
      = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), Nat.one_pos, fxTake_ok, fxTake_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatMsg
