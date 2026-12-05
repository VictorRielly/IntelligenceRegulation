/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W14: **the block-root windows on J's forest**
(`ForestJ.forestJ`, steps `WinSt.stepsF`, one width rule `Wf` read at the block key's offset `o`): `M`, the slots
(`Sc`), the define draws of each relation layer (`Rel`) and LogUp (`Lk`), as plug-ins for the closure lane
(`AsmInst.IsMWin`'s shape on the forest).

Each kind's window event is already stated on block `k`'s one-key chain `chainEncB` under `pr.W` with heads `headsJ`
(`WinM.mW_end`, `WinSc.scJ_event`, `WinSq.defJ_event`, `WinSq.lkJ_event`). This file carries such an end-escape to the
forest root:

* **counters and the rule**: `opTrace_sqCtr` (the squeeze counters of a trace are `t.counter + i`, `i` below the
  squeeze count), `vSJ_sq` (J's run through `M` has `cM + (2S + 67)` squeezes), `bAgree` (the forest rule read at `o`
  agrees with `pr.W` on that trace when it does below `cM + (2S + 67)`), `bStpOK` (J's run through `M` parses under the
  forest rule), `wRuns_app_pre` / `prRule_agree` (ANY rule `wRuns cM (pr.ns ++ rest)` at offset `0`, e.g. the tower
  lane's `wJ` and the later-rung lane's `wJL`, agrees with `pr.W` there);
* **the transfer**: `bsN_event` / `bsF_event` (an end-escape under the window rule on the trace of steps
  `opsStps X ++ Y` is the window's start-not-escaped and end-escaped on the nest / forest root), `headsF`,
  `headsF_good`, **`bF_event`** (a kind's `chainEncB` end-escape under `pr.W` IS the forest window's event);
* **the generic plug-in**: **`IsBWin`** (data equations: root, range `csIn s`, state `gSt … cs …`, heads `headsF`,
  error `csE … sk εmax …`), **`bPlug_round`**, `bPlug_e`, **`bPlug_stab`**, `bPlug_cov`, **`bPlug_ev`**;
  the kinds' facts: `scFacts` / `scStab0` (slots), `sqFacts` / `sqStab0` (squeeze runs: define draws, LogUp);
* **`M`'s instance**: `mStab0`, `evMJ_good`, **`EvMJF`**, **`mFPlug_ev`** (`EvMJ` with the slots' squeeze count and
  no rekey-shaped item IS the forest window's event).

Named premises (properties of the forest rule, the offsets, the kinds' sub-protocols; none carrying a conclusion):
`hoff : off kB = o`, `hWr : ∀ k < cM + (2S + 67), Wf (ofNat k + o) = pr.W (ofNat k)` (discharged for any
`wRuns cM (pr.ns ++ rest)` at `o = 0` by `prRule_agree`), `s ≤ hdrLen + 16`, the kinds' round facts.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `wRuns_app_pre` at a two-run prefix (`wRuns 0 ([1, 3] ++ [5]) 1 = 3`), the
failure fixture past the prefix (`wRuns 0 ([1, 3] ++ [5]) 4 = 5 ≠ 1`, so the bound `k < c + Σ` is needed), and the
counter lemma on a two-squeeze trace (`opTrace_sqCtr`: its counters are `0` and `1`). The probability bound
`bPlug_round` is `WinCs.csW_round`'s (`WinCs.nonVacuity`: member at bound `≤ 1/64`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinM

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mCs mSk mW_win mW_end mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open scoped ENNReal

/-! ## 1. Counters and the rule -/

section Ctr

/-- **The squeeze counters of a trace** are the start counter plus an index below the squeeze count. -/
theorem opTrace_sqCtr (H : HIn → Dig) : ∀ (ops : List Op) (t : Tr) (e : TItem × Dig), e ∈ opTrace H t ops →
    ∀ k, e.1 = .squeeze k → ∃ i, i < Link.sqN ops ∧ k = t.counter + UInt64.ofNat i
  | [], _, e, he, _, _ => absurd he List.not_mem_nil
  | .absorb l x :: ops, t, e, he, k, hk => by
    rcases List.mem_cons.mp he with rfl | he'
    · cases hk
    · obtain ⟨i, hi, rfl⟩ := opTrace_sqCtr H ops (t.absorb H l x) e he' k hk
      exact ⟨i, by simpa [Link.sqN] using hi, rfl⟩
  | .squeeze :: ops, t, e, he, k, hk => by
    rcases List.mem_cons.mp he with rfl | he'
    · cases hk
      exact ⟨0, by simp [Link.sqN], (Link.u64_add_ofNat_zero _).symm⟩
    · obtain ⟨i, hi, rfl⟩ := opTrace_sqCtr H ops (t.squeeze H).2 e he' k hk
      refine ⟨i + 1, by simp [Link.sqN]; omega, ?_⟩
      show t.counter + 1 + UInt64.ofNat i = t.counter + UInt64.ofNat (i + 1)
      apply UInt64.toNat_inj.1
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
      omega

/-- Below a prefix's start every lookup of `wRuns` is `1`. -/
theorem wRuns_below : ∀ (c : ℕ) (ns : List ℕ) (k : ℕ), k < c → Link.wRuns c ns k = 1
  | _, [], _, _ => rfl
  | c, n :: ns, k, hk => by
    rw [Link.wRuns, ite_eq_right (by omega)]
    exact wRuns_below (c + n) ns k (by omega)

/-- **Before a prefix of runs ends, an appended list of runs is not read.** -/
theorem wRuns_app_pre : ∀ (c : ℕ) (a b : List ℕ) (k : ℕ), k < c + a.sum →
    Link.wRuns c (a ++ b) k = Link.wRuns c a k
  | c, [], b, k, hk => by
    rw [List.nil_append, wRuns_below c b k (by simpa using hk)]
    rfl
  | c, n :: a, b, k, hk => by
    simp only [List.sum_cons] at hk
    rw [List.cons_append, Link.wRuns, Link.wRuns]
    split_ifs with h
    · rfl
    · exact wRuns_app_pre (c + n) a b k (by omega)

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **Any rule extending `M`'s runs** (`wRuns cM (pr.ns ++ rest)`, e.g. `wJ`, `wJL`) at offset `0` agrees with
`pr.W` below `cM + (2S + 67)`. -/
theorem prRule_agree (rest : List ℕ) (k : ℕ) (hk : k < pr.cM + (2 * pr.S + 67)) (h64 : k < 2 ^ 64) :
    Link.wRuns pr.cM (pr.ns ++ rest) (UInt64.ofNat k + 0).toNat = pr.W (UInt64.ofNat k) := by
  rw [UInt64.add_zero]
  unfold JMProf.W
  rw [Link.u64_ofNat_toNat h64]
  exact wRuns_app_pre pr.cM pr.ns rest k (by unfold JMProf.ns; simp only [List.sum_cons, List.sum_nil]; omega)

/-- **J's run through `M` has `cM + (2S + 67)` squeezes** (the header's and the slots' squeeze counts as the
profile's). -/
theorem vSJ_sq (o : JOut) (hsq : Link.sqN o.1.1 = pr.hdrSq)
    (hsh : Link.fullSq J.P 0 o.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) :
    Link.sqN (Link.stpsOps (vSJ pr o)) = pr.cM + (2 * pr.S + 67) := by
  have hX : Link.sqN (jAllOps J.P J.srcA J.srcH o) = pr.cM := by
    rw [jAllOps, Link.sqN_append, Link.sqN_append, jRootOps_sq, Link.fullOps_sq, hsq, hsh]
    rfl
  rw [Link.sqN_stpsOps, vSJ, Link.stpsSq_append, Link.stpsSq_opsStps, hX, Link.stpsSq_mStps]

variable (Wf : UInt64 → ℕ) (o : UInt64)

/-- **The forest rule read at `o` agrees with `pr.W` on J's trace through `M`**, when it does below
`cM + (2S + 67)`. -/
theorem bAgree (H : HIn → Dig) (domain : List UInt8) (key : Option Dig) (jo : JOut)
    (hsq : Link.sqN jo.1.1 = pr.hdrSq) (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k)) :
    WAgree (fun c => Wf (c + o)) pr.W (opTrace H (Tr.newKeyed H domain key) (Link.stpsOps (vSJ pr jo))) := by
  intro e he k hk
  obtain ⟨i, hi, rfl⟩ := opTrace_sqCtr H _ _ e he k hk
  rw [vSJ_sq pr jo hsq hsh] at hi
  show Wf (0 + UInt64.ofNat i + o) = pr.W (0 + UInt64.ofNat i)
  rw [Link.u64_zero_add]
  exact hWr i hi

/-- **J's run through `M` parses under the forest rule read at `o`** (as `JBlockM.stpOK_vSJ`). -/
theorem bStpOK (jo : JOut) (hsq : Link.sqN jo.1.1 = pr.hdrSq)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k)) :
    Link.StpOK (fun c => Wf (c + o)) 0 (vSJ pr jo) := by
  have hX : Link.sqN (jAllOps J.P J.srcA J.srcH jo) = pr.cM := by
    rw [jAllOps, Link.sqN_append, Link.sqN_append, jRootOps_sq, Link.fullOps_sq, hsq, hsh]
    rfl
  have hc0 : Link.StpOK (fun c => Wf (c + o)) (UInt64.ofNat 0) (Link.opsStps (jAllOps J.P J.srcA J.srcH jo)) :=
    Link.stpOK_opsStps _ 0 _ (fun j hj => by
      rw [Nat.zero_add]
      show Wf (UInt64.ofNat j + o) = 1
      rw [hWr j (by omega)]
      exact pr.W_lt j (by omega))
  refine Link.StpOK.append _ 0 _ _ hc0 ?_
  rw [Link.stpsSq_opsStps, hX, Link.u64_zero_add]
  refine Link.stpOK_mStps _ pr.S pr.cM _ ?_ ?_ ?_
  · show Wf (UInt64.ofNat pr.cM + o) = 1
    rw [hWr _ (by omega)]
    exact pr.W_r0 _ rfl
  · show Wf (UInt64.ofNat (pr.cM + 1) + o) = 2 * pr.S + 2
    rw [hWr _ (by omega)]
    exact pr.W_r1 _ rfl
  · show Wf (UInt64.ofNat (pr.cM + 1 + (2 * pr.S + 2)) + o) = 64
    rw [hWr _ (by omega)]
    exact pr.W_r2 _ (by omega)

end Ctr

/-! ## 2. The transfer to the forest root -/

section Transfer

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}

/-- **An end-escape on the trace of `opsStps X ++ Y` is the window's event on the nest root** (as
`WinStS.stCsN_event`, for steps whose first `s` are single). -/
theorem bsN_event (hL64 : L < 2 ^ 64) (kS : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
    (o : UInt64) (hoff : off kS = o) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (cs : List (QB L × Dig) → List (CSub Dig)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (X : List Op)
    (Y : List Link.Stp) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps X ++ Y))
    (hfit : ∀ op ∈ Link.stpsOps (Link.opsStps X ++ Y), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (Link.opsStps X ++ Y)), ¬ rekeyShaped R t) (hsl : s ≤ X.length)
    (hE : everSt (fun c => Wf (c + o)) (cs RL)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (Link.stpsOps (Link.opsStps X ++ Y)))) :
    ¬ gSt (RlN R L kS) s (fun c => Wf (c + o)) cs (toTO R L off o) RL
        ((nestEncB R kS domain hs L hL).chainFrom G []
          (((liftNK R L kS (Link.stpHeads 0 (Link.opsStps X ++ Y))).take s).flatMap
            (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items))
      ∧ gSt (RlN R L kS) s (fun c => Wf (c + o)) cs (toTO R L off o) RL
        ((nestEncB R kS domain hs L hL).chainFrom G []
          ((liftNK R L kS (Link.stpHeads 0 (Link.opsStps X ++ Y))).flatMap
            (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items)) := by
  have hheads : ∀ t ∈ Link.stpHeads 0 (Link.opsStps X ++ Y), ¬ rekeyShaped R t :=
    fun t ht => hnr t (Link.stpHeads_mem _ 0 _ hok t ht)
  refine ⟨gW_start (nestEncB R kS domain hs L hL) (RlN R L kS) _ _ _ _ s hwin RL G _ ?_, ?_⟩
  · rw [liftNK_take_len R L kS off o hoff Wf hW hW64 _ hheads s]
    have hfh : ∀ it ∈ Link.stpHeads 0 (Link.opsStps X ++ Y), it.Ok ∧ it.len ≤ L :=
      fun it hit => opItems_fit L hL64 0 _ hfit it (Link.stpHeads_mem _ 0 _ hok it hit)
    exact (Link.heads_single L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _) X Y 0 s hsl hok hfh).le
  · refine ⟨⟨_, List.forall₂_take s (chainFrom_rel (chainEncB kS domain hs L hL) (nestEncB R kS domain hs L hL)
      (RlN R L kS) rfl (nest_link_rel R L kS domain hs hL) G _ _ [] [] List.Forall₂.nil
      (flatMap_rel (RlN R L kS) _ _ (stepsK_rel R L kS off o hoff Wf hW hW64)
        (liftNK_rel R L kS _ hheads)))⟩, ?_⟩
    unfold csSt
    have hc := cChainN_stps R L kS domain hs hL hL64 off o hoff Wf hW hW64 G _ hok hfit hnr
    unfold cChain at hc
    rw [hc]
    exact hE

/-- **The same on the FOREST root** (through the `Subtype.val` layer). -/
theorem bsF_event (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (cs : List (QB L × Dig) → List (CSub Dig)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (X : List Op)
    (Y : List Link.Stp) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps X ++ Y))
    (hfit : ∀ op ∈ Link.stpsOps (Link.opsStps X ++ Y), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (Link.opsStps X ++ Y)), ¬ rekeyShaped R t) (hsl : s ≤ X.length)
    (hE : everSt (fun c => Wf (c + o)) (cs RL)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (Link.stpsOps (Link.opsStps X ++ Y)))) :
    ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps X ++ Y))).take s).flatMap
            (stepsF R Ks L off Wf hW hW64).items))
      ∧ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          ((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps X ++ Y))).flatMap
            (stepsF R Ks L off Wf hW hW64).items)) := by
  have hm : ∀ hd : List (ItF R Ks L),
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hd.flatMap (stepsF R Ks L off Wf hW hW64).items)).map
          (valE R Ks L)
        = (nestEncB R kS domain hs L hL).chainFrom G []
          ((hd.map Subtype.val).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items) := by
    intro hd
    rw [forest_chain_val R Ks L st hinj hst kS domain hs hL c hc, flatMap_stepsF_val]
  obtain ⟨hA, hB⟩ := bsN_event R hL64 kS domain hs hL off o hoff Wf hW hW64 cs s hwin X Y G RL hok hfit hnr hsl hE
  rw [gSt_val R Ks L off kS, gSt_val R Ks L off kS, hm, hm, wsMapTake, liftF_val]
  exact ⟨hA, hB⟩

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **A block root's heads on the forest**: J's step heads through `M`, lifted under the block key, on an output of
the profile's shape; else none. -/
noncomputable def headsF (kB : Option Dig) (hk : Ks kB) (jo : JOut) : List (ItF R Ks L) :=
  haveI := Classical.propDecidable (GoodOJ pr L jo)
  if GoodOJ pr L jo then liftF R Ks L kB hk (Link.stpHeads 0 (vSJ pr jo)) else []

theorem headsF_good (kB : Option Dig) (hk : Ks kB) (jo : JOut) (h : GoodOJ pr L jo) :
    headsF R Ks pr kB hk jo = liftF R Ks L kB hk (Link.stpHeads 0 (vSJ pr jo)) := by
  unfold headsF
  exact ite_eq_left h

/-- **A KIND'S END-ESCAPE ON BLOCK `k`'S CHAIN IS THE FOREST WINDOW'S EVENT.** At the block root `c` of key `kB`
(offset `off kB = o`), for any schedule `cs` whose windows start after `s ≤ hdrLen + 16` entries: the end-escape of
`cs` under `pr.W` on `chainEncB`'s chain of `headsJ` (the form `WinM.mW_end`, `WinSc.scJ_event`, `WinSq.defJ_event`,
`WinSq.lkJ_event` conclude) implies the forest window (rule `Wf (· + o)`) is not escaped at the first `s` heads of
`headsF` and escaped at their end. Premises: the output's shape (`GoodOJ`), the slots' squeeze count, no
rekey-shaped item, and the rule's agreement `hWr` below `cM + (2S + 67)`. -/
theorem bF_event (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kB : Option Dig) (hk : Ks kB) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kB = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (cs : List (QB L × Dig) → List (CSub Dig)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hs16 : s ≤ pr.hdrLen + 16) (G : QB L → Dig) (RL : List (QB L × Dig)) (jo : JOut) (hgood : GoodOJ pr L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)), ¬ rekeyShaped R t)
    (hE : csSt pr.W cs (fun it : ItB L => it.1) RL
      ((chainEncB kB domain hs L hL).chainFrom G [] ((headsJ pr L jo).flatMap (stBJ pr L).items))) :
    ¬ gSt (RlF R Ks L kB) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((headsF R Ks pr kB hk jo).take s).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ gSt (RlF R Ks L kB) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          ((headsF R Ks pr kB hk jo).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  have hch : cChain (chainEncB kB domain hs L hL) (fun it => it.1) (stBJ pr L) G (headsJ pr L jo)
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain kB) (Link.stpsOps (vSJ pr jo)) := by
    rw [headsJ_good pr L jo hgood]
    exact Link.cChain_stps L pr.W pr.W_pos pr.W_le kB domain hs hL hL64 G (vSJ pr jo) hgood.2.2.1 hgood.2.2.2.1
  unfold csSt at hE
  have hE' : everSt pr.W (cs RL) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kB) (Link.stpsOps (vSJ pr jo))) := by
    rw [← hch]
    exact hE
  have hag := bAgree pr Wf o (liftH G) domain kB jo hgood.2.1 hsh hWr
  have hok := bStpOK pr Wf o jo hgood.2.1 hsh hWr
  have hsl : s ≤ (jAllOps J.P J.srcA J.srcH jo).length := by
    simp only [jAllOps, List.length_append, hgood.1, jRootOps_length]
    omega
  rw [headsF_good R Ks pr kB hk jo hgood]
  exact bsF_event R Ks hL64 st hinj hst kB hk domain hs hL c hc off o hoff Wf hW hW64 cs s hwin
    (jAllOps J.P J.srcA J.srcH jo) (Link.mStps pr.S jo.2.maskOpen) G RL hok hgood.2.2.2.1 hnr hsl
    ((everSt_agree _ pr.W _ _ hag).mpr hE')

end Transfer

/-! ## 3. The generic block-root plug-in -/

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kB : Option Dig) (hk : Ks kB) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type}

/-- **Window `w` IS a block root's window of a kind** (data equations only): schedule `cs` (at the block prover),
skeleton `sk`, cap `εmax`, start `s`, heads `headsF` of the block's output `f a`. -/
structure IsBWin (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞) (s : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (f : α → JOut) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s
  St_eq : Wd.St w = gSt (RlF R Ks L kB) s (fun c => Wf (c + o)) cs (toTF R Ks L off o)
  s_eq : Wd.s w = s
  heads_eq : Wd.heads w = fun a => headsF R Ks pr kB hk (f a)
  e_eq : Wd.e w = csE (fun c => Wf (c + o)) sk εmax (toTF R Ks L off o)

variable {R Ks pr st hinj hst kB hk domain hs hL off o Wf hW hW64}
variable {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞} {s : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {f : α → JOut} {w : W}

/-- **`hround` at a block-root window**, from the kind's round facts (`csW_round`'s premises; no release). -/
theorem bPlug_round (hsk : ∀ P, (cs P).map CSub.sk = sk) (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax) (hrel : ∀ P, ∀ c ∈ cs P, ∀ τ, ¬ c.rel τ)
    (hw : IsBWin R Ks pr st kB hk domain hL off o Wf cs sk εmax s Wd f w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact gW_round (RlF R Ks L kB) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) _ P τ
    it hin
    (fun hns' => csW_round (fun c => Wf (c + o)) (fun _ => hW _) cs sk hsk εmax hR hε
      (fun P k c _ _ _ _ hc _ _ _ _ hr => absurd hr (hrel P c (List.mem_of_getElem? hc) _))
      (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns') hns

/-- **The cap at a block-root window.** -/
theorem bPlug_e (hw : IsBWin R Ks pr st kB hk domain hL off o Wf cs sk εmax s Wd f w) :
    ∀ τ it, Wd.e w τ it ≤ εmax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at a block-root window**, from the kind's one-key stability at `s` entries of `chainEncB kB` under the
window rule. -/
theorem bPlug_stab (hoff : off kB = o) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hstab0 : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (cs P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (cs P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsBWin R Ks pr st kB hk domain hL off o Wf cs sk εmax s Wd f w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  exact gW_stab (chainEncB kB domain hs L hL) ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (RlF R Ks L kB)
    (forestJ_start kB domain hs hL (Wd.root w) hw.root_eq)
    (forest_link_rel R Ks L st hinj hst kB domain hs hL (Wd.root w))
    (toT1 := fun it : ItB L => it.1) (toTF_rel R Ks L off kB o hoff) (stepsF R Ks L off Wf hW hW64)
    (fun c => Wf (c + o)) cs s hwin hstab0 H P P' τ qs hc hin hq hpre hans

/-- **`hcov` at a block-root window** (`WinCs.csW_cov`). -/
theorem bPlug_cov (hw : IsBWin R Ks pr st kB hk domain hL off o Wf cs sk εmax s Wd f w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s (Wd.heads w a) pre it post h hsw

/-- **`hEv` at a block-root window**: the kind's end-escape on block `k`'s chain at the run log (`bF_event`). -/
theorem bPlug_ev (hL64 : L < 2 ^ 64) (hoff : off kB = o)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (hs16 : s ≤ pr.hdrLen + 16)
    (hw : IsBWin R Ks pr st kB hk domain hL off o Wf cs sk εmax s Wd f w) (Ap : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (hgood : GoodOJ pr L (f (Ap.run G)))
    (hsh : Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t)
    (hE : csSt pr.W cs (fun it : ItB L => it.1)
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
      ((chainEncB kB domain hs L hL).chainFrom G [] ((headsJ pr L (f (Ap.run G))).flatMap (stBJ pr L).items))) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  exact bF_event R Ks pr hL64 st hinj hst kB hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 hWr cs s
    hwin hs16 G _ (f (Ap.run G)) hgood hsh hnr hE

end Plug

/-! ## 4. The kinds' facts: slots and squeeze runs -/

section Kinds

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **The slots' round facts** (`csW_round`'s premises for `csAt U sched A`, as `WinSc.scW_round`). -/
theorem scFacts [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (sched : List (SlotX K L)) (dmax : ℕ) (hsl : ∀ sl ∈ sched, sl.d < gP ∧ sl.d ≤ dmax) {β : Type}
    (A : OC (QB L) Dig β) :
    (∀ P, (csAt U sched A P).map CSub.sk = WinSc.scSk U sched)
      ∧ (∀ P, ∀ c ∈ csAt U sched A P, RbrWide c.R.n c.R.w c.St c.ε)
      ∧ (∀ P, ∀ c ∈ csAt U sched A P, c.ε ≤ WinSc.scEps dmax)
      ∧ (∀ P, ∀ c ∈ csAt U sched A P, ∀ τ, ¬ c.rel τ) := by
  have hm := fun P c hc => WinStS.stCs_mem U [] sched A P c (List.mem_append_right _ hc)
  refine ⟨fun P => slotSubs_sk_at U sched (proverLog A P) [], fun P c hc => ?_, fun P c hc => ?_,
    fun P c hc τ => ?_⟩
  · rcases hm P c hc with ⟨sx, hsx, -⟩ | ⟨k, sl, hk, rfl⟩
    · cases hsx
    · exact slotSub_rbr U hbij (sl.at _) (hsl sl (List.mem_of_getElem? hk)).1 _
  · rcases hm P c hc with ⟨sx, hsx, -⟩ | ⟨k, sl, hk, rfl⟩
    · cases hsx
    · exact ENNReal.div_le_div_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (hsl sl (List.mem_of_getElem? hk)).2)) _
  · rcases hm P c hc with ⟨sx, hsx, -⟩ | ⟨k, sl, -, rfl⟩
    · cases hsx
    · exact id

/-- **The squeeze runs' round facts** (`csW_round`'s premises for `sqAt U sxs A`, as `WinSt.sqF_round`). -/
theorem sqFacts [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (sxs : List (SqX K L)) (emax : ℕ) (hR : ∀ sx ∈ sxs, sx.Rbr) (he : ∀ sx ∈ sxs, sx.e ≤ emax) {β : Type}
    (A : OC (QB L) Dig β) :
    (∀ P, (sqAt U sxs A P).map CSub.sk = sqSk sxs)
      ∧ (∀ P, ∀ c ∈ sqAt U sxs A P, RbrWide c.R.n c.R.w c.St c.ε)
      ∧ (∀ P, ∀ c ∈ sqAt U sxs A P, c.ε ≤ WinSc.scEps emax)
      ∧ (∀ P, ∀ c ∈ sqAt U sxs A P, ∀ τ, ¬ c.rel τ) := by
  refine ⟨fun P => sqAt_sk U sxs A P, fun P c hc => ?_, fun P c hc => ?_, fun P c hc τ => ?_⟩
  · rw [sqAt] at hc
    obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
    exact sqSub_rbr U hbij sx (hR sx hsx) _
  · rw [sqAt] at hc
    obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (he sx hsx))) _
  · rw [sqAt] at hc
    obtain ⟨sx, -, rfl⟩ := List.mem_map.mp hc
    exact id

/-- **The slots' one-key stability at any rule**, from each slot statement's stability (`WinSc.scW_stab`'s premise). -/
theorem scStab0 (Wr : UInt64 → ℕ) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (sched : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ)
    (hwin : ∀ k sl, sched[k]? = some sl → s < slotsLenX (sched.take k) + sl.s)
    (hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sl ∈ sched, ∀ ext : List (TItem × Dig),
        sl.stmt (proverLog A P) (τ.map entB ++ ext) = sl.stmt (proverLog A P') (τ.map entB ++ ext)) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain H τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt Wr (csAt U sched A P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt Wr (csAt U sched A P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext) := by
  intro H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext
  unfold csAt
  refine allSt_slotsAt_congr U Wr sched _ _ _ (fun k sl hsl => ?_)
  have hlt := hwin k sl hsl
  have hτl : (τ1.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl1]
  have e : (τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take (slotsLenX (sched.take k) + sl.s)
      = τ1.map (toTE (fun it : ItB L => it.1)) ++ ext.take (slotsLenX (sched.take k) + sl.s - s) := by
    rw [List.take_append, List.take_of_length_le (by omega), hτl]
  rw [e]
  exact hstab H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sl (List.mem_of_getElem? hsl) _

/-- **The squeeze runs' one-key stability at any rule**, from each run's state stability (`WinSq.sqW_stab`'s
premise). -/
theorem sqStab0 (Wr : UInt64 → ℕ) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (sxs : List (SqX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ)
    (hwin : ∀ sx ∈ sxs, s < sx.a)
    (hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sx ∈ sxs, ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext)) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain H τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt Wr (sqAt U sxs A P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt Wr (sqAt U sxs A P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext) := by
  intro H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext
  unfold sqAt
  refine allSt_sq_congr U Wr sxs _ _ _ (fun sx hsx => ?_)
  have hlt := hwin sx hsx
  have hτl : (τ1.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl1]
  have e : (τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take sx.a
      = τ1.map (toTE (fun it : ItB L => it.1)) ++ ext.take (sx.a - s) := by
    rw [List.take_append, List.take_of_length_le (by omega), hτl]
  rw [e]
  exact hstab H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx hsx _

end Kinds

/-! ## 5. `M`'s instance -/

section M

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s round facts** (`csW_round`'s premises for `mCs`, as `WinM.mW_round`). -/
theorem mFacts (hk : 0 < J.P.nFunctionals) (A : OC (QB L) Dig JOut) :
    (∀ P, (mCs U hbij pr L h64 key domain hs hL A P).map CSub.sk = mSk U hbij pr L h64 key domain hs hL)
      ∧ (∀ P, ∀ c ∈ mCs U hbij pr L h64 key domain hs hL A P, RbrWide c.R.n c.R.w c.St c.ε)
      ∧ (∀ P, ∀ c ∈ mCs U hbij pr L h64 key domain hs hL A P, c.ε ≤ maskEps (K := K) J.P.nFunctionals pr.S)
      ∧ (∀ P, ∀ c ∈ mCs U hbij pr L h64 key domain hs hL A P, ∀ τ, ¬ c.rel τ) := by
  refine ⟨fun _ => rfl, fun P c hc => ?_, fun P c hc => ?_, fun P c hc τ => ?_⟩
  · rw [WinM.mCs_mem U hbij pr L h64 key domain hs hL A P c hc]
    exact maskCSubX_rbr U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega_prim hk pr.S pr.aM _ (Equiv.refl _) _
  · rw [WinM.mCs_mem U hbij pr L h64 key domain hs hL A P c hc]
    exact le_rfl
  · rw [WinM.mCs_mem U hbij pr L h64 key domain hs hL A P c hc]
    exact id

/-- **`M`'s one-key stability at any rule** (as `WinM.mW_stab`'s, from `colsMJ_stable`). -/
theorem mStab0 (Wr : UInt64 → ℕ) (A : OC (QB L) Dig JOut) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain H τ qs → τ.length = pr.hdrLen + 8 → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
      P <+: P' → (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt Wr (mCs U hbij pr L h64 key domain hs hL A P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt Wr (mCs U hbij pr L h64 key domain hs hL A P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext) := by
  intro H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 _ ext
  unfold mCs
  rw [maskCsAt, maskCsAt, allSt_singleton, allSt_singleton]
  refine subSt_congr Wr _ _ _ rfl rfl Iff.rfl ?_
  have he : DmJ U pr L h64 key domain hs hL (proverLog A P1)
        ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM)
      = DmJ U pr L h64 key domain hs hL (proverLog A P1')
        ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM) := by
    unfold DmJ
    rw [colsMJ_stable pr L h64 key domain hs hL H τ1 qs1 hc1 hl1 P1 P1' hq1 hpre1 A ext pr.aM
      (by unfold JMProf.aM; omega)]
  simp only [maskCSubX, toCSub, he]

/-- **`M`'s event forces the profile's shape**: on an output not of the shape J's chain is empty, and `M`'s window
`aM > 0` is not reached. -/
theorem evMJ_good (A : OC (QB L) Dig JOut) (G : QB L → Dig) (hev : EvMJ U hbij pr L h64 key domain hs hL A G) :
    GoodOJ pr L (A.run G) := by
  by_contra hg
  have h0 : chJ pr L key domain hs hL G (A.run G) = [] := by
    unfold chJ headsJ
    rw [ite_eq_right hg]
    rfl
  have h1 := hev.1.1
  rw [h0] at h1
  have : pr.hdrLen + 8 < pr.aM := by unfold JMProf.aM; omega
  simp only [List.length_nil] at h1
  omega

/-- **`M`'s bad event on the forest**: `EvMJ` at the block prover, the slots' squeeze count as the shape's, and no
item of J's run through `M` rekey-shaped. -/
def EvMJF (R : List UInt8 → Bool) (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  EvMJ U hbij pr L h64 key domain hs hL A G
    ∧ Link.fullSq J.P 0 (A.run G).2.slots = Link.shapeSq J.P 0 J.P.geom.slots
    ∧ ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (A.run G))), ¬ rekeyShaped R t

/-- **`hEv` at `M`'s window on the forest**: `EvMJF` at the block prover `Ap.bind (ret ∘ f)` is the forest window's
event on the run log of `runF` (`WinM.mW_end` at the run log, then `bPlug_ev`). -/
theorem mFPlug_ev (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hL64 : L < 2 ^ 64)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} (hoff : off key = o)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWin R Ks pr st key hk domain hL off o Wf
      (mCs U hbij pr L h64 key domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSk U hbij pr L h64 key domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S) (pr.hdrLen + 8) Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvMJF U hbij pr L h64 key domain hs hL R (Ap.bind (fun a => OC.ret (f a))) G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hM, hsh, hnr⟩ := hev
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  have hgood := evMJ_good U hbij pr L h64 key domain hs hL _ G hM
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := mW_end U hbij pr L h64 key domain hs hL _ G _ hP hM
  rw [hr] at hgood hsh hnr hE
  exact bPlug_ev hL64 hoff hWr (mW_win U hbij pr L h64 key domain hs hL _) (by omega) hw Ap chs G hgood hsh hnr hE

end M

/-! ## Non-vacuity -/

section NonVac

/-- **Fixture**: before the prefix `[1, 3]` ends (counter `1 < 0 + 4`), the appended run is not read. -/
theorem bf_pre : Link.wRuns 0 ([1, 3] ++ [5]) 1 = 3 ∧ Link.wRuns 0 [1, 3] 1 = 3 :=
  ⟨wRuns_app_pre 0 [1, 3] [5] 1 (by decide), rfl⟩

/-- **Failure fixture**: past the prefix's end (counter `4`) the appended run IS read, so the bound is needed. -/
theorem bf_fail : Link.wRuns 0 ([1, 3] ++ [5]) 4 = 5 ∧ Link.wRuns 0 [1, 3] 4 = 1 := ⟨rfl, rfl⟩

/-- **The counter lemma on a two-squeeze trace**: its squeeze counters are `0` and `1`, both below `2`. -/
theorem bf_ctr (H : HIn → Dig) (t : Tr) (e : TItem × Dig) (he : e ∈ opTrace H t [.squeeze, .squeeze]) (k : UInt64)
    (hk : e.1 = .squeeze k) : ∃ i, i < 2 ∧ k = t.counter + UInt64.ofNat i :=
  opTrace_sqCtr H _ t e he k hk

/-- The component's non-vacuity (gate convention): `wRuns_app_pre` at a two-run prefix, its failure past the prefix,
and the counter lemma's bound on a two-squeeze trace. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (1 : ℕ) < 0 + [1, 3].sum
  honestAccepts _ := (Link.wRuns 0 ([1, 3] ++ [5]) 1 = Link.wRuns 0 [1, 3] 1)
    ∧ Link.wRuns 0 ([1, 3] ++ [5]) 4 ≠ Link.wRuns 0 [1, 3] 4
    ∧ ∀ (H : HIn → Dig) (t : Tr) (e : TItem × Dig), e ∈ opTrace H t [.squeeze, .squeeze] →
      ∀ k, e.1 = .squeeze k → ∃ i, i < 2 ∧ k = t.counter + UInt64.ofNat i

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), by show (1 : ℕ) < 0 + [1, 3].sum; decide, by rw [bf_pre.1, bf_pre.2], by rw [bf_fail.1, bf_fail.2]; decide, bf_ctr⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
