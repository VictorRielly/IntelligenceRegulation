/-
D102 step 7, J7 closure B (the closure lane's FINDING 8, option (a)): **the block-root plug-in under ONE run rule**,
the twin of `WinBF`'s plug-in (`bF_event`, `IsBWin`, `bPlug_*`) whose rule premise covers only the block's OWN counter
range `[hdrSq, cM + (2S + 67))` (`CBRun.wRun_hWr` discharges it for the run rule `CBRun.wRun`).

Under one rule for the whole run the block's header (every earlier block's operations) holds earlier blocks' WIDE runs,
so the window's heads are the run rule's step heads of `Zh ++ ownStps` (`Zh` the header's parse under the rule) and
the window's start is counted twice: `sH` heads, `sI` items (`sI ≥ hdrLen`; with `pr.W` both were `s`).

* `ownStps` (the block's own steps after its header: J's root operations and the slots single, then `M`'s),
  `vSJ_split` (`vSJ = opsStps hdr ++ ownStps`), **`ownOK`** (the own steps parse under any rule that is `pr.W` on the
  own range);
* **`bR_everSt`**: J's trace through `M` is read the same way by `pr.W` and by the rule (`CBRun.everSt_agree_from` at
  the header's end `hdrLen`, both parses whole there), for schedules after the header;
* **`bR_event`** (the twin of `bF_event`): a kind's end-escape on block `k`'s chain under `pr.W` IS the forest window's
  event under the rule, at the guard `sI` and the start `sH` heads, given the header's parse `Zh` (`stpsOps Zh = hdr`,
  `StpOK rule 0 Zh`) and the start count (the first `sH` heads carry at most `sI` items);
* **`OKR`** (an output's shape, the header's parse, the start count EXACTLY `sI`), `headsR` (the rule's lifted heads on
  `OKR` outputs, else none), **`IsBWinR`** (data equations), **`bR_round`**, `bR_e`, **`bR_stab`**, **`bR_cov`**,
  **`bR_ev`**: the plug-in's five facts for `RunFS` / `ChgJ`.

Named premises (none carries a conclusion): `hoff : off kB = o`, the OWN-RANGE rule premise
`hWr : ∀ k, hdrSq ≤ k → k < cM + (2S + 67) → Wf (ofNat k + o) = pr.W (ofNat k)`, `hdrLen ≤ sI`, the schedules after
`sI`, at the event the output's `OKR` (shape, header parse, start count), the slots' squeeze count, no rekey-shaped
item; the kinds' round facts and one-key stability (as `WinBF`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `everSt_agree_from`'s premises at a one-squeeze trace past a boundary
under two rules that DIFFER at the counter before it (`fxA_tr`, `fxA_ag`: the rules agree after position `1`, their
parses agree at `1`), and the failure fixture `fxA_fail`: on the trace `[squeeze 0]` itself the two rules' parses
differ (`some 0` against `some 1`), so the boundary premise is needed. The probability bound `bR_round` is
`WinCs.csW_round`'s (`WinCs.nonVacuity`: member at bound `≤ 1/64`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBRun

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun (everSt_agree_from)
open scoped ENNReal

/-! ## 1. The block's own steps -/

section Own

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The block's own steps after its header**: J's root operations and the slots as single steps, then `M`'s. -/
def ownStps (jo : JOut) : List Link.Stp :=
  Link.opsStps (jRootOps J.srcA J.srcH jo.2 ++ Block.fullOps J.P 0 jo.2.slots) ++ Link.mStps pr.S jo.2.maskOpen

theorem vSJ_split (jo : JOut) : vSJ pr jo = Link.opsStps jo.1.1 ++ ownStps pr jo := by
  simp only [vSJ, ownStps, jAllOps, Link.opsStps_append, List.append_assoc]

theorem own_sq (jo : JOut) (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) :
    Link.sqN (jRootOps J.srcA J.srcH jo.2 ++ Block.fullOps J.P 0 jo.2.slots) = pr.cM - pr.hdrSq := by
  rw [Link.sqN_append, jRootOps_sq, Link.fullOps_sq, hsh]
  unfold JMProf.cM
  omega

theorem stpsSq_own (jo : JOut) (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) :
    Link.stpsSq (ownStps pr jo) = pr.cM - pr.hdrSq + (2 * pr.S + 67) := by
  rw [ownStps, Link.stpsSq_append, Link.stpsSq_opsStps, own_sq pr jo hsh, Link.stpsSq_mStps]

variable (Wf : UInt64 → ℕ) (o : UInt64)

/-- **The own steps parse under any rule that is `pr.W` on the own range.** -/
theorem ownOK (jo : JOut) (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k)) :
    Link.StpOK (fun c => Wf (c + o)) (UInt64.ofNat pr.hdrSq) (ownStps pr jo) := by
  have hc : pr.hdrSq + 3 ≤ pr.cM := by unfold JMProf.cM; omega
  have hX := own_sq pr jo hsh
  refine Link.StpOK.append _ _ _ _ (Link.stpOK_opsStps _ pr.hdrSq _ (fun j hj => ?_)) ?_
  · show Wf (UInt64.ofNat (pr.hdrSq + j) + o) = 1
    rw [hX] at hj
    rw [hWr _ (by omega) (by omega)]
    exact pr.W_lt _ (by omega)
  · rw [Link.stpsSq_opsStps, hX, Link.u64_ofNat_add, show pr.hdrSq + (pr.cM - pr.hdrSq) = pr.cM by omega]
    refine Link.stpOK_mStps _ pr.S pr.cM _ ?_ ?_ ?_
    · show Wf (UInt64.ofNat pr.cM + o) = 1
      rw [hWr _ (by omega) (by omega)]
      exact pr.W_r0 _ rfl
    · show Wf (UInt64.ofNat (pr.cM + 1) + o) = 2 * pr.S + 2
      rw [hWr _ (by omega) (by omega)]
      exact pr.W_r1 _ rfl
    · show Wf (UInt64.ofNat (pr.cM + 1 + (2 * pr.S + 2)) + o) = 64
      rw [hWr _ (by omega) (by omega)]
      exact pr.W_r2 _ (by omega)

/-- **`pr.W` AND THE RULE READ J'S TRACE THROUGH `M` THE SAME WAY** (schedules after the header): both parses are
whole at the header's end, and past it the rule is `pr.W` (own range). -/
theorem bR_everSt (L : ℕ) (H : HIn → Dig) (domain : List UInt8) (key : Option Dig) (jo : JOut)
    (hgood : GoodOJ pr L jo) (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 Zh)
    (cs : List (CSub Dig)) (hca : ∀ c ∈ cs, pr.hdrLen ≤ c.a) :
    everSt pr.W cs (opTrace H (Tr.newKeyed H domain key) (Link.stpsOps (vSJ pr jo)))
      ↔ everSt (fun c => Wf (c + o)) cs (opTrace H (Tr.newKeyed H domain key) (Link.stpsOps (vSJ pr jo))) := by
  set t0 := Tr.newKeyed H domain key with ht0
  have hT : opTrace H t0 (Link.stpsOps (vSJ pr jo))
      = opTrace H t0 jo.1.1 ++ opTrace H (runOps H t0 jo.1.1) (Link.stpsOps (ownStps pr jo)) := by
    rw [vSJ_split, Link.stpsOps_append, Link.stpsOps_opsStps, opTrace_append]
  have hlen : (opTrace H t0 jo.1.1).length = pr.hdrLen := by rw [opTrace_length, hgood.1]
  have htake : (opTrace H t0 (Link.stpsOps (vSJ pr jo))).take pr.hdrLen = opTrace H t0 jo.1.1 := by
    rw [hT, ← hlen, List.take_left]
  have hdrop : (opTrace H t0 (Link.stpsOps (vSJ pr jo))).drop pr.hdrLen
      = opTrace H (runOps H t0 jo.1.1) (Link.stpsOps (ownStps pr jo)) := by
    rw [hT, ← hlen, List.drop_left]
  refine everSt_agree_from pr.W (fun c => Wf (c + o)) cs _ pr.hdrLen hca ?_ ?_
  · rw [htake]
    have h1 : tRem pr.W (opTrace H t0 jo.1.1) = some 0 := by
      have hok : Link.StpOK pr.W t0.counter (Link.opsStps jo.1.1) :=
        Link.stpOK_opsStps _ 0 _ (fun j hj => by
          rw [Nat.zero_add]
          rw [hgood.2.1] at hj
          exact pr.W_lt j (by unfold JMProf.cM; omega))
      have := Link.tRem_opTrace_stps_nil pr.W H (Link.opsStps jo.1.1) t0 hok
      rwa [Link.stpsOps_opsStps] at this
    have h2 : tRem (fun c => Wf (c + o)) (opTrace H t0 jo.1.1) = some 0 := by
      have := Link.tRem_opTrace_stps_nil (fun c => Wf (c + o)) H Zh t0 hokZ
      rwa [hZh] at this
    rw [h1, h2]
  · rw [hdrop]
    intro e he k hk
    obtain ⟨i, hi, rfl⟩ := opTrace_sqCtr H _ _ e he k hk
    rw [Link.sqN_stpsOps, stpsSq_own pr jo hsh] at hi
    have hc0 : (runOps H t0 jo.1.1).counter = UInt64.ofNat pr.hdrSq := by
      rw [runOps_counter, Link.opsCtr_eq, hgood.2.1]
      exact Link.u64_zero_add _
    have hc : pr.hdrSq + 3 ≤ pr.cM := by unfold JMProf.cM; omega
    rw [hc0, Link.u64_ofNat_add]
    exact (hWr _ (by omega) (by omega)).symm

end Own

/-! ## 2. The transfer to the forest root under the run rule -/

section Transfer

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- Every step has at least one item: a list of heads has at most as many heads as items. -/
theorem heads_le_items {It : Type} (S : Steps It) (hd : List It) : hd.length ≤ (hd.flatMap S.items).length := by
  induction hd with
  | nil => exact Nat.zero_le _
  | cons a hd ih =>
    rw [List.flatMap_cons, List.length_append, S.items_length, List.length_cons]
    have := S.wd_pos a
    omega

/-- **A KIND'S END-ESCAPE ON BLOCK `k`'S CHAIN IS THE FOREST WINDOW'S EVENT UNDER THE RUN RULE** (twin of
`WinBF.bF_event`, rule premise on the block's OWN range): the forest window (rule `Wf (· + o)`, guard `sI`) is not
escaped at the first `sH` heads of the rule's parse `Zh ++ ownStps` and escaped at their end. -/
theorem bR_event (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kB : Option Dig) (hk : Ks kB) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kB = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (cs : List (QB L × Dig) → List (CSub Dig)) (sI sH : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, sI < c.a)
    (hsI : pr.hdrLen ≤ sI) (G : QB L → Dig) (RL : List (QB L × Dig)) (jo : JOut) (hgood : GoodOJ pr L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 Zh)
    (hcnt : (((liftF R Ks L kB hk (Link.stpHeads 0 (Zh ++ ownStps pr jo))).take sH).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length ≤ sI)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)), ¬ rekeyShaped R t)
    (hE : csSt pr.W cs (fun it : ItB L => it.1) RL
      ((chainEncB kB domain hs L hL).chainFrom G [] ((headsJ pr L jo).flatMap (stBJ pr L).items))) :
    ¬ gSt (RlF R Ks L kB) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((liftF R Ks L kB hk (Link.stpHeads 0 (Zh ++ ownStps pr jo))).take sH).flatMap
            (stepsF R Ks L off Wf hW hW64).items))
      ∧ gSt (RlF R Ks L kB) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          ((liftF R Ks L kB hk (Link.stpHeads 0 (Zh ++ ownStps pr jo))).flatMap
            (stepsF R Ks L off Wf hW hW64).items)) := by
  set Z := Zh ++ ownStps pr jo with hZdef
  have hops : Link.stpsOps Z = Link.stpsOps (vSJ pr jo) := by
    rw [hZdef, vSJ_split, Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_opsStps, hZh]
  have hokZ' : Link.StpOK (fun c => Wf (c + o)) 0 Z := by
    refine Link.StpOK.append _ 0 Zh _ hokZ ?_
    rw [← Link.sqN_stpsOps, hZh, hgood.2.1, Link.u64_zero_add]
    exact ownOK pr Wf o jo hsh hWr
  have hfit : ∀ op ∈ Link.stpsOps ([] ++ Z), op.len ≤ L := by
    rw [List.nil_append, hops]
    exact hgood.2.2.2.1
  have hnrZ : ∀ t ∈ opItems 0 (Link.stpsOps (Link.opsStps [] ++ Z)), ¬ rekeyShaped R t := by
    show ∀ t ∈ opItems 0 (Link.stpsOps Z), ¬ rekeyShaped R t
    rw [hops]
    exact hnr
  -- the end-escape under `pr.W`, on J's trace
  have hch : cChain (chainEncB kB domain hs L hL) (fun it => it.1) (stBJ pr L) G (headsJ pr L jo)
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain kB) (Link.stpsOps (vSJ pr jo)) := by
    rw [headsJ_good pr L jo hgood]
    exact Link.cChain_stps L pr.W pr.W_pos pr.W_le kB domain hs hL hL64 G (vSJ pr jo) hgood.2.2.1 hgood.2.2.2.1
  unfold csSt at hE
  have hE' : everSt pr.W (cs RL) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kB) (Link.stpsOps (vSJ pr jo))) := by
    rw [← hch]
    exact hE
  have hE'' : everSt (fun c => Wf (c + o)) (cs RL)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kB) (Link.stpsOps (Link.opsStps [] ++ Z))) := by
    show everSt (fun c => Wf (c + o)) (cs RL) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kB) (Link.stpsOps Z))
    rw [hops]
    exact (bR_everSt pr Wf o L (liftH G) domain kB jo hgood hsh hWr Zh hZh hokZ (cs RL)
      (fun c' hc' => by have := hwin RL c' hc'; omega)).mp hE'
  -- the end-escape on the forest root, guard `0` (`WinBF.bsF_event` at `X = []`)
  have h0 := (bsF_event R Ks hL64 st hinj hst kB hk domain hs hL c hc off o hoff Wf hW hW64 cs 0
    (fun P c' hc' => by have := hwin P c' hc'; omega) [] Z G RL hokZ' hfit hnrZ (Nat.zero_le _) hE'').2
  have hm : ∀ hd : List (ItF R Ks L),
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hd.flatMap (stepsF R Ks L off Wf hW hW64).items)).map
          (valE R Ks L)
        = (nestEncB R kB domain hs L hL).chainFrom G []
          ((hd.map Subtype.val).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items) := by
    intro hd
    rw [forest_chain_val R Ks L st hinj hst kB domain hs hL c hc, flatMap_stepsF_val]
  have hheads : ∀ t ∈ Link.stpHeads 0 Z, ¬ rekeyShaped R t :=
    fun t ht => hnrZ t (Link.stpHeads_mem _ 0 _ hokZ' t ht)
  refine ⟨fun h => ?_, ?_⟩
  · -- the start: the first `sH` heads carry at most `sI` items
    have hl : ((liftF R Ks L kB hk (Link.stpHeads 0 Z)).take sH).length ≤ sI :=
      (heads_le_items _ _).trans hcnt
    have htk : (((liftF R Ks L kB hk (Link.stpHeads 0 Z)).take sH).take sI)
        = (liftF R Ks L kB hk (Link.stpHeads 0 Z)).take sH := List.take_of_length_le hl
    refine csW_start_heads (fun c => Wf (c + o)) cs (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64)
      ((forestJ R Ks L st hinj hst).toEnc c) sI hwin RL G ((liftF R Ks L kB hk (Link.stpHeads 0 Z)).take sH)
      (by rw [htk]; exact hcnt) ?_
    rw [htk]
    exact h.2
  · -- the end: the guard at `sI` (the whole chain is related) and the escape
    rw [gSt_val R Ks L off kB, hm, liftF_val]
    have h0' := h0
    rw [gSt_val R Ks L off kB, hm, liftF_val] at h0'
    exact ⟨⟨_, List.forall₂_take sI (chainFrom_rel (chainEncB kB domain hs L hL) (nestEncB R kB domain hs L hL)
      (RlN R L kB) rfl (nest_link_rel R L kB domain hs hL) G _ _ [] [] List.Forall₂.nil
      (flatMap_rel (RlN R L kB) _ _ (stepsK_rel R L kB off o hoff Wf hW hW64)
        (liftNK_rel R L kB _ hheads)))⟩, h0'.2⟩

end Transfer

/-! ## 3. The block-root plug-in under the run rule -/

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI : ℕ)

/-- **The run-rule window's output guard**: the profile's shape, `Zh` parses the header under the rule, and the
first `sH` lifted heads carry exactly `sI` items. -/
def OKR (jo : JOut) : Prop :=
  GoodOJ pr L jo ∧ Link.stpsOps (Zh jo) = jo.1.1 ∧ Link.StpOK (fun c => Wf (c + o)) 0 (Zh jo)
    ∧ (((liftF R Ks L kB hk (Link.stpHeads 0 (Zh jo ++ ownStps pr jo))).take sH).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length = sI

/-- **A block root's heads under the run rule**: the rule's step heads of the header's parse and the own steps,
lifted under the block key, on an `OKR` output; else none. -/
noncomputable def headsR (jo : JOut) : List (ItF R Ks L) :=
  haveI := Classical.propDecidable (OKR (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI jo)
  if OKR (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI jo then
    liftF R Ks L kB hk (Link.stpHeads 0 (Zh jo ++ ownStps pr jo))
  else []

theorem headsR_ok (jo : JOut) (h : OKR (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI jo) :
    headsR R Ks pr kB hk off o Wf hW hW64 Zh sH sI jo
      = liftF R Ks L kB hk (Link.stpHeads 0 (Zh jo ++ ownStps pr jo)) := by
  unfold headsR
  exact ite_eq_left h

variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {W α : Type}

/-- **Window `w` IS a block root's window under the run rule** (data equations only): schedule `cs`, skeleton `sk`,
cap `εmax`, guard `sI` items, start `sH` heads, heads `headsR` of the block's output `f a`. -/
structure IsBWinR (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (f : α → JOut) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn sI
  St_eq : Wd.St w = gSt (RlF R Ks L kB) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o)
  s_eq : Wd.s w = sH
  heads_eq : Wd.heads w = fun a => headsR R Ks pr kB hk off o Wf hW hW64 Zh sH sI (f a)
  e_eq : Wd.e w = csE (fun c => Wf (c + o)) sk εmax (toTF R Ks L off o)

variable {R Ks pr kB hk off o Wf hW hW64 Zh sH sI st hinj hst domain hs hL}
variable {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {f : α → JOut} {w : W}

/-- **`hround` at a run-rule block window**, from the kind's round facts (`csW_round`'s premises; no release). -/
theorem bR_round (hsk : ∀ P, (cs P).map CSub.sk = sk) (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax) (hrel : ∀ P, ∀ c ∈ cs P, ∀ τ, ¬ c.rel τ)
    (hw : IsBWinR R Ks pr kB hk off o Wf hW hW64 Zh sH sI st domain hL cs sk εmax Wd f w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact gW_round (RlF R Ks L kB) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) _ P
    τ it hin
    (fun hns' => csW_round (fun c => Wf (c + o)) (fun _ => hW _) cs sk hsk εmax hR hε
      (fun P k c _ _ _ _ hc _ _ _ _ hr => absurd hr (hrel P c (List.mem_of_getElem? hc) _))
      (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns') hns

/-- **The cap at a run-rule block window.** -/
theorem bR_e (hw : IsBWinR R Ks pr kB hk off o Wf hW hW64 Zh sH sI st domain hL cs sk εmax Wd f w) :
    ∀ τ it, Wd.e w τ it ≤ εmax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at a run-rule block window**, from the kind's one-key stability at `sI` entries of `chainEncB kB`
under the rule. -/
theorem bR_stab (hoff : off kB = o) (hwin : ∀ P, ∀ c ∈ cs P, sI < c.a)
    (hstab0 : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = sI → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (cs P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (cs P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsBWinR R Ks pr kB hk off o Wf hW hW64 Zh sH sI st domain hL cs sk εmax Wd f w) :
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
    (fun c => Wf (c + o)) cs sI hwin hstab0 H P P' τ qs hc hin hq hpre hans

/-- **`hcov` at a run-rule block window**: past the first `sH` heads the chain has at least `sI` items (`OKR`'s
count). -/
theorem bR_cov (hw : IsBWinR R Ks pr kB hk off o Wf hW hW64 Zh sH sI st domain hL cs sk εmax Wd f w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  rw [hw.heads_eq] at h
  dsimp only at h
  have hok : OKR (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI (f a) := by
    by_contra hn
    have h' := h
    simp only [headsR, hn, ↓reduceIte] at h'
    exact absurd h'.symm (by simp)
  rw [headsR_ok R Ks pr kB hk off o Wf hW hW64 Zh sH sI (f a) hok] at h
  have hcnt := hok.2.2.2
  rw [h, List.take_append_of_le_length hsw] at hcnt
  unfold csIn
  rw [← hcnt]
  conv_rhs => rw [← List.take_append_drop sH pre]
  rw [List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **`hEv` at a run-rule block window**: the kind's end-escape on block `k`'s chain at the run log (`bR_event`). -/
theorem bR_ev (hL64 : L < 2 ^ 64) (hoff : off kB = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hwin : ∀ P, ∀ c ∈ cs P, sI < c.a) (hsI : pr.hdrLen ≤ sI)
    (hw : IsBWinR R Ks pr kB hk off o Wf hW hW64 Zh sH sI st domain hL cs sk εmax Wd f w) (Ap : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : OKR (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI (f (Ap.run G)))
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
  dsimp only
  rw [headsR_ok R Ks pr kB hk off o Wf hW hW64 Zh sH sI _ hok]
  exact bR_event R Ks pr hL64 st hinj hst kB hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 hWr cs sI
    sH hwin hsI G _ (f (Ap.run G)) hok.1 hsh (Zh (f (Ap.run G))) hok.2.1 hok.2.2.1 hok.2.2.2.le hnr hE

end Plug

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's trace: one absorb, then the squeeze at counter `1`, with `Fin 2` digests. -/
def fxAT : List (TItem × Fin 2) := [(.absorb [] [], 0), (.squeeze 1, 0)]

/-- Rule `A`: width `2` at counter `0`, else `1`. -/
def fxWA : UInt64 → ℕ := fun k => if k = 0 then 2 else 1

/-- Rule `B`: every width `1`. -/
def fxWB : UInt64 → ℕ := fun _ => 1

/-- **The parses agree at position `1`** (after the absorb, before any squeeze). -/
theorem fxA_tr : tRem fxWA (fxAT.take 1) = tRem fxWB (fxAT.take 1) := rfl

/-- **The rules agree after position `1`** (counter `1`). -/
theorem fxA_ag : WAgree fxWA fxWB (fxAT.drop 1) := by
  intro e he k hk
  simp only [fxAT, List.drop_succ_cons, List.drop_zero, List.mem_singleton] at he
  subst he
  cases hk
  rfl

theorem fxA_tA : tRem fxWA [((TItem.squeeze 0), (0 : Fin 2))] = some 1 := rfl

theorem fxA_tB : tRem fxWB [((TItem.squeeze 0), (0 : Fin 2))] = some 0 := rfl

/-- **Failure fixture**: on `[squeeze 0]` the two rules' parses differ (no common boundary after the squeeze). -/
theorem fxA_fail : tRem fxWA [((TItem.squeeze 0), (0 : Fin 2))] ≠ tRem fxWB [((TItem.squeeze 0), (0 : Fin 2))] := by
  rw [fxA_tA, fxA_tB]
  decide

/-- The component's non-vacuity (gate convention): `everSt_agree_from`'s premises hold at `fxAT` from position `1`
for two rules that differ at counter `0`, and fail on `[squeeze 0]`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tRem fxWA (fxAT.take 1) = tRem fxWB (fxAT.take 1) ∧ WAgree fxWA fxWB (fxAT.drop 1)
  honestAccepts _ := fxWA 0 ≠ fxWB 0
    ∧ tRem fxWA [((TItem.squeeze 0), (0 : Fin 2))] ≠ tRem fxWB [((TItem.squeeze 0), (0 : Fin 2))]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fxA_tr, fxA_ag⟩, by decide, fxA_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR
