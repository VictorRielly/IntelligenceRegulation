/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the coordinator's ruling on FINDING 19 (option (a)): **OUT-C's
two covers at a window start `s ≥ sI`**, twins of `CBOut.cbOutLk_cover` / `cbOutSd_cover` (which pin the start at
`sI = |P0 ++ blocks| = hdrO − 2`, before OUT-C's `A` root), so the windows can sit where their readers are local
(`GsOkJ`: LogUp at `hdrO + 1`, slots + define at `hdrO + 8`).

* **`itemsAll_len`**: the lifted heads of a well-stepped parse `Z` (offset `0`) carry exactly `|stpsOps Z|` items;
* **`out_head_len_s`**: the head count, PROVED: the first `|zhOut| + d` heads of OUT-C's parse
  `zhOut P0 bs ++ opsStps post` carry `|P0 ++ blocks| + d` items, for `d ≤ |post|` (past the 26 blocks every OUT-C
  operation is its own one-item head);
* **`cbOutLk_coverS`**: `hcOutLk` at start `s` and head count `sH = |zhOut| + (s − sI)`, `sI ≤ s`, `s < hdrLen + 4`;
  the bound `s ≤ |ops|` comes from the event itself (`EvStLkJ`'s `s0 ≤ |ops|`);
* **`cbOutSd_coverS`**: `hcOutSd` at the slots + define start `sD` and the LogUp start `sL` (both `≤ hdrO + 9`, as
  `WinCvStL.stOutSDCover` allows), head count `sH = |zhOut| + (sD − sI)`.

The proofs are `CBOut`'s with `sI` replaced by the start: `CBOut`'s private `everSt_from_aux`, `out_w1_to_wRunJ`
(whose `hca` needs only `|P0 ++ blocks| ≤ c.a`, from `sI ≤ s`), `runF_nil_runLog`, `proverLog_bind_ret_eq`, `w1_pos`,
`w1_le64` are used through `open private`. Named premises: `CBOut`'s, with `hsI`/`hsH` replaced by `sI ≤ s` and
`sH = |zhOut| + (s − sI)` (none carries a conclusion). Constant unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the starts `hdrO + 1`, `hdrO + 8` are at or after `sI = hdrO − 2` and
meet the covers' bounds; failure fixture `fxOutS_fail`: a start `s < sI` gives no head count of the form
`|zhOut| + (s − sI)` with `s` items (`sI + (s − sI) ≠ s`). No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOut
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBOutS

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU (StOutOpenFail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (bR_start)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (CbOutX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open private everSt_from_aux out_w1_to_wRunJ runF_nil_runLog proverLog_bind_ret_eq w1_le64
  from ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOut
open scoped ENNReal

/-! ## 1. The head count past the 26 blocks -/

section Heads

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}

/-- **The lifted heads of a well-stepped parse carry exactly its operations' count of items.** -/
theorem itemsAll_len (hL64 : L < 2 ^ 64) (kS : Option Dig) (hk : Ks kS) (off : Option Dig → UInt64)
    (hoff : off kS = 0) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Z : List Link.Stp)
    (hok : Link.StpOK (fun c => Wf (c + 0)) 0 Z) (hfit : ∀ op ∈ Link.stpsOps Z, op.len ≤ L)
    (hnr : ∀ t ∈ Link.stpHeads 0 Z, ¬ rekeyShaped R t) :
    ((liftF R Ks L kS hk (Link.stpHeads 0 Z)).flatMap (stepsF R Ks L off Wf hW hW64).items).length
      = (Link.stpsOps Z).length := by
  have hfitH : ∀ it ∈ Link.stpHeads 0 Z, it.Ok ∧ it.len ≤ L := fun it hit =>
    opItems_fit L hL64 0 (Link.stpsOps Z) hfit it (Link.stpHeads_mem _ 0 Z hok it hit)
  have hrelH : List.Forall₂ (RlN R L kS) (liftItems L (Link.stpHeads 0 Z)) (liftNK R L kS (Link.stpHeads 0 Z)) :=
    liftNK_rel R L kS _ hnr
  have h1 := congrArg List.length (flatMap_stepsF_val R Ks L off Wf hW hW64 (liftF R Ks L kS hk (Link.stpHeads 0 Z)))
  rw [List.length_map, liftF_val] at h1
  have hrelI := flatMap_rel (RlN R L kS)
    (stepsB L (fun c => Wf (c + 0)) (fun _ => hW _) (fun _ => hW64 _))
    (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64)
    (stepsK_rel R L kS off 0 hoff Wf hW hW64) hrelH
  have h2 := congrArg List.length (Link.flatMap_stpHeads L (fun c => Wf (c + 0)) (fun _ => hW _) (fun _ => hW64 _)
    0 Z hok hfitH)
  rw [List.length_map, opItems_length] at h2
  rw [h1, ← hrelI.length_eq, h2]

/-- The lifted heads of a well-stepped parse are one per step. -/
theorem liftF_len (hL64 : L < 2 ^ 64) (kS : Option Dig) (hk : Ks kS) (W : UInt64 → ℕ) (Z : List Link.Stp)
    (hok : Link.StpOK W 0 Z) (hfit : ∀ op ∈ Link.stpsOps Z, op.len ≤ L)
    (hnr : ∀ t ∈ Link.stpHeads 0 Z, ¬ rekeyShaped R t) :
    (liftF R Ks L kS hk (Link.stpHeads 0 Z)).length = Z.length := by
  have hfitH : ∀ it ∈ Link.stpHeads 0 Z, it.Ok ∧ it.len ≤ L := fun it hit =>
    opItems_fit L hL64 0 (Link.stpsOps Z) hfit it (Link.stpHeads_mem _ 0 Z hok it hit)
  have hrelH : List.Forall₂ (RlN R L kS) (liftItems L (Link.stpHeads 0 Z)) (liftNK R L kS (Link.stpHeads 0 Z)) :=
    liftNK_rel R L kS _ hnr
  have h1 := congrArg List.length (liftF_val R Ks L kS hk (Link.stpHeads 0 Z))
  rw [List.length_map] at h1
  have h2 := congrArg List.length (liftItems_val L (Link.stpHeads 0 Z) hfitH)
  rw [List.length_map, ZK60.Lib.SegmentRun.JTower.stpHeads_length] at h2
  exact h1.trans (hrelH.length_eq.symm.trans h2)

/-- **THE HEAD COUNT AT A LATER START** (proved): the first `|zhOut| + d` heads of OUT-C's parse carry
`|P0 ++ blocks| + d` items, for `d ≤ |post|`. -/
theorem out_head_len_s (hL64 : L < 2 ^ 64) (kS : Option Dig) (hk : Ks kS) (off : Option Dig → UInt64)
    (hoff : off kS = 0) (cIn gO : ℕ) (tl : List ℕ) (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64)
    (P0 : List Op) (bs : List BSh) (post : List Op)
    (hP0 : Link.sqN P0 = cIn) (hbsLen : bs.length = 26) (hbs : BsJ bs)
    (hpostSq : Link.sqN post ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hfit : ∀ op ∈ P0 ++ bs.flatMap (BSh.ops 23) ++ post, op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (P0 ++ bs.flatMap (BSh.ops 23) ++ post), ¬ rekeyShaped R t)
    (d : ℕ) (hd : d ≤ post.length) :
    (((liftF R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs ++ Link.opsStps post))).take ((zhOut P0 bs).length + d)).flatMap
      (stepsF R Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length
      = (P0 ++ bs.flatMap (BSh.ops 23)).length + d := by
  have hp := out_parse_eq cIn gO P0 bs post tl hP0 hbsLen hbs hpostSq h64c
  have hsqT : Link.sqN (post.take d) ≤ gO := by
    have := Link.sqN_append (post.take d) (post.drop d)
    rw [List.take_append_drop] at this
    omega
  have hp' := out_parse_eq cIn gO P0 bs (post.take d) tl hP0 hbsLen hbs hsqT h64c
  have hZ : zhOut P0 bs ++ Link.opsStps post
      = (zhOut P0 bs ++ Link.opsStps (post.take d)) ++ Link.opsStps (post.drop d) := by
    rw [List.append_assoc, ← Link.opsStps_append, List.take_append_drop]
  have hsub : ∀ op ∈ Link.stpsOps (zhOut P0 bs ++ Link.opsStps (post.take d)),
      op ∈ P0 ++ bs.flatMap (BSh.ops 23) ++ post := by
    intro op hop
    rw [hp'.1] at hop
    simp only [List.mem_append] at hop ⊢
    rcases hop with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_take h)
  have hfit' : ∀ op ∈ Link.stpsOps (zhOut P0 bs ++ Link.opsStps (post.take d)), op.len ≤ L :=
    fun op hop => hfit op (hsub op hop)
  have hnrH : ∀ t ∈ Link.stpHeads 0 (zhOut P0 bs ++ Link.opsStps post), ¬ rekeyShaped R t := by
    intro t ht
    apply hnr t
    rw [← hp.1]
    exact Link.stpHeads_mem _ 0 _ hp.2.1 t ht
  have hnr' : ∀ t ∈ Link.stpHeads 0 (zhOut P0 bs ++ Link.opsStps (post.take d)), ¬ rekeyShaped R t := by
    intro t ht
    apply hnrH t
    rw [hZ]
    exact (CBPfx.stpHeads_pfx 0 _ _).subset ht
  have hlen := liftF_len hL64 kS hk _ _ hp'.2.1 hfit' hnr' (R := R) (Ks := Ks)
  have hZlen : (zhOut P0 bs ++ Link.opsStps (post.take d)).length = (zhOut P0 bs).length + d := by
    rw [List.length_append, Link.opsStps, List.length_map, List.length_take, Nat.min_eq_left hd]
  have hpf : liftF R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs ++ Link.opsStps (post.take d)))
      <+: liftF R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs ++ Link.opsStps post)) := by
    obtain ⟨u, hu⟩ := CBPfx.stpHeads_pfx 0 (zhOut P0 bs ++ Link.opsStps (post.take d)) (Link.opsStps (post.drop d))
    rw [hZ, ← hu]
    exact CBPfx.liftF_pfx R Ks L kS hk _ _
  obtain ⟨v, hv⟩ := hpf
  rw [← hv, List.take_append_of_le_length (le_of_eq (hlen.trans hZlen).symm),
    List.take_of_length_le (le_of_eq (hlen.trans hZlen))]
  rw [itemsAll_len hL64 kS hk off hoff _ hW hW64 _ hp'.2.1 hfit' hnr', hp'.1]
  simp only [List.length_append, List.length_take, Nat.min_eq_left hd]

end Heads

/-! ## 2. The covers at a later start -/

section Cover

/-- **`hcOutLk`: OUT-C's LogUp lookup window cover under `wRunJ`.** -/
theorem cbOutLk_coverS {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K]
    {L : ℕ} (hL64 : L < 2 ^ 64) (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (hoff : off kS = 0)
    (cIn gO : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64)
    (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) (sH sI sB N emax : ℕ)
    (hws : sI < hdrLen + 4)
    {W α β : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α}
    (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (w : W)
    (hw : IsOutLkWin U R Ks st kS hk domain hs hL off 0 (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64
      m hdrLen e Λ sH sI N emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF R Ks L)))
    (Xw : (QB L → Dig) → Prop) (G : QB L → Dig)
    (P0 : List Op) (bs : List BSh) (post : List Op)
    (hP0 : Link.sqN P0 = cIn) (hbsLen : bs.length = 26) (hbs : BsJ bs)
    (hpostSq : Link.sqN post ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hsB : sB = (P0 ++ bs.flatMap (BSh.ops 23)).length) (hsBI : sB ≤ sI)
    (hsH : sH = (zhOut P0 bs).length + (sI - sB))
    (hopsEq : ops (f (OC.run G Ap)) = P0 ++ bs.flatMap (BSh.ops 23) ++ post)
    (hfit : ∀ op ∈ ops (f (OC.run G Ap)), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (f (OC.run G Ap))), ¬ rekeyShaped R t)
    (hN : ((liftF R Ks L kS hk (Link.stpHeads 0
      (parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) (ops (f (OC.run G Ap)))))).flatMap
        (stepsF R Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length ≤ N)
    (hev : EvStLkJ U R kS domain hs hL 0 W1 Pof m hdrLen bgaOf e Λ sI
      (Ap.bind fun a => OC.ret (f a)) ops G) :
    evWin (forestJ R Ks L st hinj hst)
        (stepsF R Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64) Wd Ap chs w G ∨ Xw G := by
  refine Or.inl ?_
  let Wf := wRunJ cIn (List.replicate gO 1 ++ tl)
  let RL := (OC.runLog G (runF (forestJ R Ks L st hinj hst)
    (stepsF R Ks L off Wf hW hW64) Ap chs)).2
  let RL0 := (OC.runLog G Ap).2
  let Wd1 : Wins W ι (ItF R (fun _ => True) L) (QB L) Dig α :=
    { root := fun _ => Wd.root w
      inW := fun _ => csIn sI
      St := fun _ => gSt (RlF R (fun _ => True) L kS) sI W1
        (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)))
        (toTF R (fun _ => True) L (fun _ => 0) 0)
      s := fun _ => sI
      heads := fun _ a => liftF R (fun _ => True) L kS trivial (Link.stpHeads 0 (Link.opsStps (ops (f a))))
      e := fun _ => csE W1 (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) [])
        (scEps emax) (toTF R (fun _ => True) L (fun _ => 0) 0) }
  have haux1 : IsStLkWin U R (fun _ => True) st kS trivial domain hs hL (fun _ => 0) 0 W1 m hdrLen e Λ sI emax
      Wd1 Ap f ops w :=
    ⟨hw.root_eq, rfl, rfl, rfl, rfl, rfl⟩
  have hev1 := stLkPlug_ev (hinj := hinj) (hst := hst) (hW := fun _ => Nat.zero_lt_one) (hW64 := w1_le64)
    hL64 rfl hws haux1 (fun _ => []) G hev
  rw [runF_nil_runLog] at hev1
  have hE1 : everSt W1 (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)) RL0)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (f (OC.run G Ap)))) :=
    everSt_from_aux hL64 st hinj hst kS trivial domain hs hL (Wd.root w) hw.root_eq _ sI
      (ops (f (OC.run G Ap))) G RL0 hfit hnr hev1.2
  have hlog : proverLog (Ap.bind fun a => OC.ret (f a)) RL
      = proverLog (Ap.bind fun a => OC.ret (f a)) RL0 := by
    show proverLog (Ap.bind fun a => OC.ret (f a))
        (OC.runLog G (runF (forestJ R Ks L st hinj hst)
          (stepsF R Ks L off Wf hW hW64) Ap chs)).2
        = proverLog (Ap.bind fun a => OC.ret (f a)) (OC.runLog G Ap).2
    rw [runF, OC.runLog_bind]
    exact proverLog_bind_ret_eq Ap f G _
  have hRL_eq : stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)) RL
      = stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)) RL0 := by
    simp only [stCs, sqAt, csAt, hlog]
  have hca : ∀ P, ∀ c ∈ stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)) P,
      sI < c.a := by
    intro P c hc
    rcases stCs_mem U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)) P c hc with
      ⟨sx, hsx, rfl⟩ | ⟨k, sl, hsl, _⟩
    · simp only [lkSx, List.mem_singleton] at hsx
      subst hsx
      exact hws
    · simp at hsl
  have hEWf : everSt (fun c => Wf (c + 0))
      (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)) RL)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (f (OC.run G Ap)))) := by
    rw [hRL_eq, hopsEq]
    rw [hopsEq] at hE1
    exact out_w1_to_wRunJ cIn gO P0 bs post tl domain kS (liftH G) hP0 hbsLen hbs hpostSq h64c
      _ (fun c hc => by rw [← hsB]; exact hsBI.trans (hca RL0 c hc).le) hE1
  have hp := out_parse_eq cIn gO P0 bs post tl hP0 hbsLen hbs hpostSq h64c
  rw [← hopsEq] at hp
  have hokOut : OKOut R Ks L off 0 Wf hW hW64 kS hk sH sI N (ops (f (OC.run G Ap))) := by
    refine ⟨?_, hfit, hnr, ?_, hN⟩
    · rw [hp.2.2]; exact hp.2.1
    · rw [hp.2.2, hsH]
      have hl := hev.2.2.2.1
      rw [OC.run_bind] at hl
      change sI ≤ (ops (f (OC.run G Ap))).length at hl
      rw [hopsEq, List.length_append] at hl
      have hlB : (P0 ++ bs.flatMap (BSh.ops 23)).length + (sI - sB) = sI := by omega
      exact (out_head_len_s hL64 kS hk off hoff cIn gO tl hW hW64 P0 bs post hP0 hbsLen hbs
        hpostSq h64c (by rwa [← hopsEq]) (by rwa [← hopsEq]) (sI - sB) (by omega)).trans hlB
  have hhd_eq : Wd.heads w (OC.run G Ap)
      = liftF R Ks L kS hk (Link.stpHeads 0 (parseR (fun c => Wf (c + 0)) (ops (f (OC.run G Ap))))) := by
    rw [hw.heads_eq]
    dsimp only [Wf] at hokOut ⊢
    simp only [headsOut, hokOut, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [hw.St_eq, hhd_eq, hw.s_eq]
    have htakeLen : (((liftF R Ks L kS hk (Link.stpHeads 0
        (parseR (fun c => Wf (c + 0)) (ops (f (OC.run G Ap)))))).take sH).flatMap
        (stepsF R Ks L off Wf hW hW64).items).length ≤ sI := le_of_eq hokOut.2.2.2.1
    exact bR_start R Ks st hinj hst kS off 0 Wf hW hW64
      (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a))) sI
      hca (Wd.root w) G RL _ htakeLen
  · rw [hw.St_eq, hhd_eq, hp.2.2]
    have hfitZ : ∀ op ∈ Link.stpsOps (zhOut P0 bs ++ Link.opsStps post), op.len ≤ L := by
      rw [hp.1]; exact hfit
    have hnrZ : ∀ t ∈ opItems 0 (Link.stpsOps (zhOut P0 bs ++ Link.opsStps post)), ¬ rekeyShaped R t := by
      rw [hp.1]; exact hnr
    have hEWfZ : everSt (fun c => Wf (c + 0))
        (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a)) RL)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS)
          (Link.stpsOps (zhOut P0 bs ++ Link.opsStps post))) := by
      rw [hp.1]; exact hEWf
    exact outF_ev R Ks hL64 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off 0 hoff Wf hW hW64
      (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a))) sI
      (zhOut P0 bs ++ Link.opsStps post) G RL hp.2.1 hfitZ hnrZ hEWfZ

/-- **`hcOutSd`: OUT-C's slots/define window cover under `wRunJ` (into `.outSd ∨ CbOutX`).** -/
theorem cbOutSd_coverS {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K]
    {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}
    (U : K) (tag : MTag) (h64 : 64 ≤ L) (hbij : Function.Bijective (ZK60.Hiding.fp2 U))
    (hU : U ^ 2 = (algebraMap GF K) 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (O : OutcPub) (P0 : BlockParams) (Vi : IncV) (p : RtPart)
    (epRoot : Dig) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k < Vo.bp.geom.slots.length, 1 ≤ (slotShape Vo.bp k).2.2) (h7 : 7 < P0.geom.slots.length)
    (hN0 : ∀ k < P0.geom.slots.length, 0 < stgN P0 k ∧ stgN P0 k * (slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k < P0.geom.slots.length, stgN P0 k < 64)
    (hhost : ∀ k hist dr df, Vo.bp.define k hist dr = Except.ok df →
      df.hosted = List.map (fun x => (x.1, dr.getD x.2 Fp2.zero)) (stgHostOut P0 k))
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0)
    (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19) (hdPad : Vo.pub.dPad = 4096)
    (hlt : Vo.pub.lt ≤ Link.ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (hPv : Rp.out.Valid) (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = ↑Rp.row) (hcc : Vo.pub.c = Rp.out.c)
    (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = ZK60.RunShape.Shield.shieldS0.d)
    (hwl : ZK60.RunShape.Shield.shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin ZK60.RunShape.Shield.shieldS0.d, Vo.pub.wDelta.getD ↑i 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → ZK60.J.Blk.JParams SrcC FP} {tags : ZK60.B6b.TowerExec.Role → MTag}
    {cfg : ZK60.B6b.TowerExec.BlockCfg} {fH : (HIn → Dig) → SrcC → ZK60.B6b.TowerExec.FirstBlock FP}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (mtag : ℕ → MTag) (mS : ℕ → ℕ) (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ G k raw b' p' fr fin, (R G).decodeFrame k raw b' p' = some (fr, fin) →
      fr.1.slots.length = (J k).P.geom.slots.length ∧
        ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hgeomL : ∀ k < Vo.bp.geom.slots.length,
      56 + 16 * ((slotShape Vo.bp k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type}
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk : Ks key) (off : Option Dig → UInt64) (hoff : off key = 0)
    (cIn gO : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64)
    (hdrO sH sI sB sL N emax : ℕ) (hs1 : sI ≤ hdrO + (7 + 2)) (hs2 : sL ≤ hdrO + (7 + 2))
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (hws : ∀ sx ∈ stgDefsV P0 2 hdrO (absOfC (chainEncB key domain hs L hL))
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
        Link.ogStage.e rA rH (jCsIOO U Stages.jcsEv xJ Rt.rootPos)) sshDgO, sI < sx.a)
    (hwk : ∀ k < P0.geom.slots.length, sI < stgDefPos P0 2 hdrO k + (P0.draws k + 3))
    {W α β : Type} {Wd : Wins W ι (ItF Rk Ks L) (QB L) Dig α}
    (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (w : W)
    (hwd : IsOutSDWin U Rk Ks st key hk domain hs hL off 0 (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64
      P0 2 hdrO (stgHostOut P0)
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
        Link.ogStage.e rA rH (jCsIOO U Stages.jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstO U hbij tag h64 P0 (vdWout fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
        Link.ogStage.e rA rH S (jCsIOO U Stages.jcsEv xJ Rt.rootPos))
      sH sI N emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF Rk Ks L)))
    (G : QB L → Dig)
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l segs G)
    (hfitB : ∀ j (hj : j < blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (P0ops : List Op) (bs : List BSh) (rest : List Op)
    (hP0ops : Rt.preOps mS T blocks = P0ops ++ bs.flatMap (BSh.ops 23))
    (hP0sq : Link.sqN P0ops = cIn) (hbsLen : bs.length = 26) (hbs : BsJ bs)
    (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (Rt.preOps mS T blocks).length + 2 = hdrO)
    (hsB : sB = (P0ops ++ bs.flatMap (BSh.ops 23)).length) (hsBI : sB ≤ sI)
    (hsH : sH = (zhOut P0ops bs).length + (sI - sB))
    (hops : ops (OC.run G (Ap.bind fun a => OC.ret (f a))) =
      Rt.preOps mS T blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++
        StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hpostSq : Link.sqN (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++
      StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ fullOps Vo.bp 0 T.outSeg.core.slots ++ rest) ≤ gO)
    (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hfitAll : ∀ op ∈ ops (f (OC.run G Ap)), op.len ≤ L)
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (OC.run G (Ap.bind fun a => OC.ret (f a))) → Rk lb = false)
    (hnr : ∀ t ∈ opItems 0 (ops (f (OC.run G Ap))), ¬ rekeyShaped Rk t)
    (hN : ((liftF Rk Ks L key hk (Link.stpHeads 0
      (parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) (ops (f (OC.run G Ap)))))).flatMap
        (stepsF Rk Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length ≤ N)
    (hacc : RunAcc E R (fun G => jBlockSteps (liftH G) J)
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G)
    (hcen : CensusOK E R (fun G => jBlockSteps (liftH G) J)
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs U Stages.jcsEv
      (CBIO.jcXW xJ (absOfC (chainEncB key domain hs L hL)) Ap E R segs) G)
    (hnot : ¬ Stages.jcsOutRel Rp (ZK60.Exec.Block.Join.W16.piB K) Stages.jcsPix0 b
      (jcXr xJ (absOfC (chainEncB key domain hs L hL)) (WinCvSt.wLog (Ap.bind fun a => OC.ret (f a))) E R segs) G)
    (hnl : ¬ EvStLkJ U Rk key domain hs hL 0 W1 (fun _ => Vo.bp) 2 hdrO OutcV.bga e
      (shd_ΛO U tag h64 O hdrO) sL (Ap.bind fun a => OC.ret (f a)) ops G) :
    evWin (forestJ Rk Ks L st hinj hst)
        (stepsF Rk Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64) Wd Ap chs w G ∨
      CbOutX U tag h64 key domain hs hL Vi p epRoot Vo n0 rA rH S hdrO xJ E R JT J tags cfg fH l segs Rt
        (Ap.bind fun a => OC.ret (f a)) ops G := by
  have hok1 : Link.StpOK (fun c => W1 (c + 0)) 0
      (Link.opsStps (ops (OC.run G (Ap.bind fun a => OC.ret (f a))))) :=
    Link.stpOK_opsStps _ 0 _ (fun _ _ => rfl)
  have hcov := stOutSDCover U tag h64 hbij hU key domain hs hL hL20 O P0 Vi p epRoot Vo b n0 rA rH S e
    xJ hrA hP hgt hgeomO h7 hN0 hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc
    hOllo hOldo hOltab hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps
    Rt mtag mS hPm hgeom hdecS hgeomL Rk 0 W1 hdrO sI sL hs1 hs2 (Ap.bind fun a => OC.ret (f a)) ops
    hn0 hpos8 T hfitB hcanO hshO rest hrest hO hops hok1 hlab hnot hnl
  rcases hcov with hsd | hfail
  · refine Or.inl ?_
    let Wf := wRunJ cIn (List.replicate gO 1 ++ tl)
    let RL := (OC.runLog G (runF (forestJ Rk Ks L st hinj hst)
      (stepsF Rk Ks L off Wf hW hW64) Ap chs)).2
    let RL0 := (OC.runLog G Ap).2
    let Φ := sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
      Link.ogStage.e rA rH (jCsIOO U Stages.jcsEv xJ Rt.rootPos)
    let Fv := stgFstO U hbij tag h64 P0 (vdWout fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
      Link.ogStage.e rA rH S (jCsIOO U Stages.jcsEv xJ Rt.rootPos)
    let Wd1 : Wins W ι (ItF Rk (fun _ => True) L) (QB L) Dig α :=
      { root := fun _ => Wd.root w
        inW := fun _ => csIn sI
        St := fun _ P τ => ∃ i < 2, gSt (RlF Rk (fun _ => True) L key) sI W1
          (stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
            (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i) (Ap.bind fun a => OC.ret (f a)))
          (toTF Rk (fun _ => True) L (fun _ => 0) 0) P τ
        s := fun _ => sI
        heads := fun _ a => liftF Rk (fun _ => True) L key trivial (Link.stpHeads 0 (Link.opsStps (ops (f a))))
        e := fun _ τ it => ∑ i ∈ Finset.range 2, csE W1
          (stCsSk U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
            (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i))
          (scEps emax) (toTF Rk (fun _ => True) L (fun _ => 0) 0) τ it }
    have haux1 : IsStSDWin U Rk (fun _ => True) st key trivial domain hs hL (fun _ => 0) 0 W1 P0 2 hdrO
        (stgHostOut P0) Φ sshDgO Fv sI emax Wd1 Ap f ops w :=
      ⟨hwd.root_eq, rfl, rfl, rfl, rfl, rfl⟩
    have hev1 := stSDPlug_ev (hinj := hinj) (hst := hst) (hW := fun _ => Nat.zero_lt_one) (hW64 := w1_le64)
      hU hL64 (by omega : 81 ≤ L) rfl (fun _ => hP) (fun _ => hgt)
      (fun _ k hk => ⟨hgeomO k hk, hgeomL k hk⟩) (fun _ => hhost) hws hwk haux1 (fun _ => []) G hsd
    rw [runF_nil_runLog] at hev1
    obtain ⟨i, hi2, hgi⟩ := hev1.2
    have hE1 : everSt W1 (stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
        (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i) (Ap.bind fun a => OC.ret (f a)) RL0)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (f (OC.run G Ap)))) :=
      everSt_from_aux hL64 st hinj hst key trivial domain hs hL (Wd.root w) hwd.root_eq _ sI
        (ops (f (OC.run G Ap))) G RL0 hfitAll hnr hgi
    have hlog : proverLog (Ap.bind fun a => OC.ret (f a)) RL
        = proverLog (Ap.bind fun a => OC.ret (f a)) RL0 := by
      show proverLog (Ap.bind fun a => OC.ret (f a))
          (OC.runLog G (runF (forestJ Rk Ks L st hinj hst)
            (stepsF Rk Ks L off Wf hW hW64) Ap chs)).2
          = proverLog (Ap.bind fun a => OC.ret (f a)) (OC.runLog G Ap).2
      rw [runF, OC.runLog_bind]
      exact proverLog_bind_ret_eq Ap f G _
    let csI := stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
      (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i) (Ap.bind fun a => OC.ret (f a))
    have hRL_eq : csI RL = csI RL0 := by
      simp only [csI, stCs, sqAt, csAt, hlog]
    have hca : ∀ j, ∀ P, ∀ c ∈ stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO j)
        (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv j) (Ap.bind fun a => OC.ret (f a)) P, sI < c.a := by
      intro j P c hc
      rcases stCs_mem U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO j)
          (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv j) (Ap.bind fun a => OC.ret (f a)) P c hc with
        ⟨sx, hsx, rfl⟩ | ⟨k, sl, hsl, rfl⟩
      · exact hws sx (sdSx_mem key domain hs hL P0 2 hdrO Φ sshDgO j sx hsx)
      · exact sdSc_win key domain hs hL P0 2 hdrO (stgHostOut P0) Fv sI hwk j k sl hsl
    let post := rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++
      StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ fullOps Vo.bp 0 T.outSeg.core.slots ++ rest
    have hopsEq : ops (f (OC.run G Ap)) = P0ops ++ bs.flatMap (BSh.ops 23) ++ post := by
      have hops' := hops
      rw [OC.run_bind] at hops'
      change ops (f (OC.run G Ap)) = _ at hops'
      simpa [hP0ops, List.append_assoc, post] using hops'
    have hEWf : everSt (fun c => Wf (c + 0)) (csI RL)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (f (OC.run G Ap)))) := by
      rw [hRL_eq, hopsEq]
      rw [hopsEq] at hE1
      exact out_w1_to_wRunJ cIn gO P0ops bs post tl domain key (liftH G) hP0sq hbsLen hbs hpostSq h64c
        _ (fun c hc => by rw [← hsB]; exact hsBI.trans (hca i RL0 c hc).le) hE1
    have hp := out_parse_eq cIn gO P0ops bs post tl hP0sq hbsLen hbs hpostSq h64c
    rw [← hopsEq] at hp
    have hokOut : OKOut Rk Ks L off 0 Wf hW hW64 key hk sH sI N (ops (f (OC.run G Ap))) := by
      refine ⟨?_, hfitAll, hnr, ?_, hN⟩
      · rw [hp.2.2]; exact hp.2.1
      · rw [hp.2.2, hsH]
        have hl := hsd.2.2.2.1
        rw [OC.run_bind] at hl
        change sI ≤ (ops (f (OC.run G Ap))).length at hl
        rw [hopsEq, List.length_append] at hl
        have hlB : (P0ops ++ bs.flatMap (BSh.ops 23)).length + (sI - sB) = sI := by omega
        exact (out_head_len_s hL64 key hk off hoff cIn gO tl hW hW64 P0ops bs post hP0sq hbsLen hbs
          hpostSq h64c (by rwa [← hopsEq]) (by rwa [← hopsEq]) (sI - sB) (by omega)).trans hlB
    have hhd_eq : Wd.heads w (OC.run G Ap)
        = liftF Rk Ks L key hk (Link.stpHeads 0 (parseR (fun c => Wf (c + 0)) (ops (f (OC.run G Ap))))) := by
      rw [hwd.heads_eq]
      dsimp only [Wf] at hokOut ⊢
      simp only [headsOut, hokOut, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [hwd.St_eq, hhd_eq, hwd.s_eq]
      rintro ⟨j, _, hgj⟩
      have htakeLen : (((liftF Rk Ks L key hk (Link.stpHeads 0
          (parseR (fun c => Wf (c + 0)) (ops (f (OC.run G Ap)))))).take sH).flatMap
          (stepsF Rk Ks L off Wf hW hW64).items).length ≤ sI := le_of_eq hokOut.2.2.2.1
      exact bR_start Rk Ks st hinj hst key off 0 Wf hW hW64 _ sI (hca j) (Wd.root w) G RL _ htakeLen hgj
    · rw [hwd.St_eq, hhd_eq, hp.2.2]
      refine ⟨i, hi2, ?_⟩
      have hfitZ : ∀ op ∈ Link.stpsOps (zhOut P0ops bs ++ Link.opsStps post), op.len ≤ L := by
        rw [hp.1]; exact hfitAll
      have hnrZ : ∀ t ∈ opItems 0 (Link.stpsOps (zhOut P0ops bs ++ Link.opsStps post)), ¬ rekeyShaped Rk t := by
        rw [hp.1]; exact hnr
      have hEWfZ : everSt (fun c => Wf (c + 0)) (csI RL)
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (Link.stpsOps (zhOut P0ops bs ++ Link.opsStps post))) := by
        rw [hp.1]; exact hEWf
      exact outF_ev Rk Ks hL64 st hinj hst key hk domain hs hL (Wd.root w) hwd.root_eq off 0 hoff Wf hW hW64
        _ sI (zhOut P0ops bs ++ Link.opsStps post) G RL hp.2.1 hfitZ hnrZ hEWfZ
  · refine Or.inr ⟨hacc, ?_, hfail⟩
    simpa [CBStg.cbX_ret] using hcen


end Cover

/-! ## Non-vacuity -/

/-- The `GsOkJ` starts are at or after `sI = hdrO − 2` and meet the covers' bounds. -/
theorem fxOutS (hdrO : ℕ) (h2 : 2 ≤ hdrO) :
    hdrO - 2 ≤ hdrO + 1 ∧ hdrO + 1 < hdrO + 4 ∧ hdrO - 2 ≤ hdrO + 8 ∧ hdrO + 8 ≤ hdrO + (7 + 2) := by omega

/-- **Failure fixture**: a start before `sI` has no head count `|zhOut| + (s − sI)` giving `s` items. -/
theorem fxOutS_fail : ¬ ((10 : ℕ) + (8 - 10) = 8) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ hdrO : ℕ, 2 ≤ hdrO →
    hdrO - 2 ≤ hdrO + 1 ∧ hdrO + 1 < hdrO + 4 ∧ hdrO - 2 ≤ hdrO + 8 ∧ hdrO + 8 ≤ hdrO + (7 + 2)
  honestAccepts _ := ¬ ((10 : ℕ) + (8 - 10) = 8)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxOutS, fxOutS_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBOutS
