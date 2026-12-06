/-
D102 step 7, lane J7 closure (bridge B6 / Closure B): **stage OUT-C's two windows (`outLk`, `outSd`) on J's forest
under the global run rule `wRunJ`**, mirroring `CBStg.lean` for OUT-C.

Stage OUT-C runs after the run prefix, IN-C, and all 26 blocks (`Rt.preOps mS T 26`, which has `cIn + 28366`
squeezes and 26 wide blocks of `BSh.stps 23`). Thus:
* unlike IN-C (`sqN ≤ cIn + 822`), OUT-C's operations `ops` contain 26 wide blocks before `rtOutcFrame`, so
  `opsStps ops` is NOT well stepped under `wRunJ` (`parseR (wRunJ ...) ops` parses the 26 blocks with `zhOut` of
  length `|(Rt.preOps mS T 26)| - 6890` and OUT-C's own operations past `cIn + 28366` with width-1 `opsStps`);
* `WinCvStL.stOutSDCover` and `EvStLkJ` are invoked at the constant width-1 rule `W1 := fun _ => 1` (`o := 0`),
  yielding `everSt W1 (cs RL) τ`;
* `CBRun.everSt_agree_from` transports `everSt W1` at the stage boundary `sI = |(Rt.preOps mS T 26)|` (`= hdrO - 2`)
  to `everSt (wRunJ cIn (replicate gO 1 ++ tl))`, using `tRem = 0` on `zhOut` and `wRunJ = 1` on
  `[cIn + 28366, cIn + 28366 + gO)`.

This file provides:
* `zhOut`, `zhOut_ops`, `zhOut_len`, `zhOut_ok`, `wRunJ_tail_one`, `out_parse_eq`: header parse past all
  26 blocks under `wRunJ`;
* `OKOut`, `headsOut`, `headsOut_hh`, `headsOut_cov`, `headsOut_pfx`: guarded `parseR` heads for OUT-C (prefix of
  `CBChs.runHd`);
* `IsOutLkWin`, `IsOutSDWin`, `winOK_outLk`, `winOK_outSd`: the `CBWd.WinOK` bundles for `.outLk` and `.outSd`;
* `outF_ev`, `cbOutLk_cover` (`hcOutLk`), `cbOutSd_cover` (`hcOutSd`): the OUT-C covers under `wRunJ`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `wRunJ_tail_one` at `cIn = 0, gO = 5, c = 28368` gives width `1` past
the 26 blocks and `OKOut` holds for `[Op.squeeze, Op.squeeze]` at `sH = 1, sI = 1, N = 2`, while the negative control
shows `OKOut` fails when `N = 1` (the entry cap is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOpen
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBChs

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open scoped ENNReal

/-! ## 1. OUT-C header parse past 26 blocks under `wRunJ` -/

section Parse

/-- **The parsed step list for the prefix through block 25** (`P0` plus all 26 blocks). -/
def zhOut (P0 : List Op) (bs : List BSh) : List Link.Stp :=
  (pfxBs P0 bs).flatMap (BSh.stps 23)

private theorem pfxBs_length (P0 : List Op) : ∀ bs : List BSh, (pfxBs P0 bs).length = bs.length
  | [] => rfl
  | _ :: bs => by simp [pfxBs]

theorem zhOut_ops (P0 : List Op) : ∀ bs : List BSh, bs ≠ [] →
    Link.stpsOps (zhOut P0 bs) = P0 ++ bs.flatMap (BSh.ops 23)
  | [], h => absurd rfl h
  | b :: bs, _ => by
    have h0 := flatMap_stps_ops 23 [b.pre P0]
    simp only [List.flatMap_singleton] at h0
    simp only [zhOut, pfxBs, List.flatMap_cons, Link.stpsOps_append, h0, flatMap_stps_ops,
      BSh.pre_ops, List.append_assoc]

private theorem pfxBs_bOk (cIn : ℕ) (P0 : List Op) (hP0 : Link.sqN P0 = cIn) :
    ∀ bs : List BSh, bs.length ≤ 26 → BsJ bs → BOk 156 (gsJ cIn) (pfxBs P0 bs)
  | [], _, _ => ⟨by simp [pfxBs], fun i hi => by simp [pfxBs] at hi⟩
  | b :: bs, hk, hb => by
    have hb0 : BShJ b := hb b List.mem_cons_self
    have hbs : BsJ bs := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    refine ⟨by simpa [pfxBs, gsJ] using hk, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [pfxBs, List.getElem_cons_zero, gsJ, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some]
      have ha : Link.sqN (b.pre P0).a = Link.sqN P0 + Link.sqN b.a := by
        cases b; simp [BSh.pre, Link.sqN_append]
      refine ⟨by rw [ha, hP0, hb0.1], hb0.2.1, hb0.2.2.1, hb0.2.2.2⟩
    | succ j =>
      simp only [pfxBs, List.getElem_cons_succ, gsJ, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ]
      have hj : j < bs.length := by simpa [pfxBs_length] using Nat.lt_of_succ_lt_succ hi
      have hbj := hbs bs[j] (List.getElem_mem hj)
      have hj25 : j < 25 := by simp only [List.length_cons] at hk; omega
      simp only [List.getElem?_replicate, hj25, ↓reduceIte, Option.getD_some]
      exact ⟨hbj.1, hbj.2.1, hbj.2.2.1, hbj.2.2.2⟩

private theorem pfxBs_nT (P0 : List Op) : ∀ bs : List BSh, BsJ bs → ∀ b ∈ pfxBs P0 bs, b.nT = 156
  | [], _, _, h => by simp [pfxBs] at h
  | b :: bs, hb, x, hx => by
    simp only [pfxBs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (hb b List.mem_cons_self).2.2.1
    · exact (hb x (List.mem_cons_of_mem _ hx)).2.2.1

theorem zhOut_len (P0 : List Op) (bs : List BSh) (hk : bs.length = 26) (hb : BsJ bs) :
    (zhOut P0 bs).length + 6890 = (P0 ++ bs.flatMap (BSh.ops 23)).length := by
  have h1 := flatMap_stps_len 23 156 (pfxBs P0 bs) (pfxBs_nT P0 bs hb)
  rw [pfxBs_length, hk] at h1
  have hne : bs ≠ [] := by intro h; simp [h] at hk
  rw [← flatMap_stps_ops 23 (pfxBs P0 bs)] at h1
  change (zhOut P0 bs).length + 26 * (2 * 23 + 63 + 156) = (Link.stpsOps (zhOut P0 bs)).length at h1
  rw [zhOut_ops P0 bs hne] at h1
  omega

private theorem stpOK_append : ∀ (W : UInt64 → ℕ) (c : UInt64) (s1 s2 : List Link.Stp),
    Link.StpOK W c s1 → Link.StpOK W (c + UInt64.ofNat (Link.stpsSq s1)) s2 →
    Link.StpOK W c (s1 ++ s2)
  | _, c, [], s2, _, h2 => by simpa [Link.stpsSq] using h2
  | W, c, .ab l x :: s1, s2, h1, h2 => by
    rw [List.cons_append, Link.StpOK]
    exact stpOK_append W c s1 s2 h1 (by simpa [Link.stpsSq, Link.Stp.nsq] using h2)
  | W, c, .sq n :: s1, s2, h1, h2 => by
    rw [List.cons_append, Link.StpOK]
    refine ⟨h1.1, h1.2.1, ?_⟩
    apply stpOK_append W (c + UInt64.ofNat n) s1 s2 h1.2.2
    have hadd : c + UInt64.ofNat n + UInt64.ofNat (Link.stpsSq s1)
        = c + UInt64.ofNat (Link.stpsSq (Link.Stp.sq n :: s1)) := by
      simp only [Link.stpsSq, List.map_cons, Link.Stp.nsq, List.sum_cons]
      apply UInt64.toNat_inj.1
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
      omega
    rwa [hadd]

theorem zhOut_ok (cIn : ℕ) (P0 : List Op) (bs : List BSh) (tl : List ℕ)
    (hP0 : Link.sqN P0 = cIn) (hk : bs.length = 26) (hb : BsJ bs) (h64 : cIn + 28366 < 2 ^ 64) :
    Link.StpOK (fun c => wRunJ cIn tl (c + 0)) 0 (zhOut P0 bs) ∧ Link.stpsSq (zhOut P0 bs) = cIn + 28366 := by
  have hBOk := pfxBs_bOk cIn P0 hP0 bs (le_of_eq hk) hb
  have hpfx : pfxJ 23 156 (gsJ cIn) (pfxBs P0 bs).length < 2 ^ 64 := by
    rw [pfxBs_length, hk, pfxJ_J cIn 26 (le_refl 26)]
    simpa using h64
  have hrun := run_stpOK 23 156 (gsJ cIn) tl (by decide) (pfxBs P0 bs) hBOk hpfx 26 (by rw [pfxBs_length, hk])
  rw [List.take_of_length_le (by rw [pfxBs_length, hk]), pfxJ_J cIn 26 (le_refl 26)] at hrun
  simpa [zhOut, wRunJ] using hrun

private theorem gsJ_seg_pos (cIn : ℕ) : ∀ n ∈ (gsJ cIn).flatMap (segJ 23 156), 0 < n := by
  intro n hn
  obtain ⟨g, _, hng⟩ := List.mem_flatMap.mp hn
  simp only [segJ, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hng
  rcases hng with ⟨_, rfl⟩ | hng | rfl
  · exact Nat.zero_lt_one
  · rcases hng with rfl | rfl | rfl <;> omega
  · omega

private theorem gsJ_seg_sum (cIn : ℕ) : ((gsJ cIn).flatMap (segJ 23 156)).sum = cIn + 28366 := by
  have h1 : ∀ g, (segJ 23 156 g).sum = g + 269 := fun g => by
    simp [segJ]
  simp only [gsJ, List.flatMap_cons, List.sum_append, h1, List.flatMap_replicate,
    List.sum_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  omega

theorem wRunJ_tail_one (cIn gO : ℕ) (tl : List ℕ) (c : ℕ) (h1 : cIn + 28366 ≤ c) (h2 : c < cIn + 28366 + gO) :
    wRunJ cIn (List.replicate gO 1 ++ tl) (UInt64.ofNat c) =
      if c < 2 ^ 64 then 1 else wRunJ cIn (List.replicate gO 1 ++ tl) (UInt64.ofNat c) := by
  split_ifs with h64
  · show wRun 23 156 (gsJ cIn) (List.replicate gO 1 ++ tl) (UInt64.ofNat c) = 1
    rw [wRun, runsJ, Link.u64_ofNat_toNat h64]
    rw [wRuns_append_ge 0 ((gsJ cIn).flatMap (segJ 23 156)) (List.replicate gO 1 ++ tl) c
      (gsJ_seg_pos cIn) (by rw [Nat.zero_add, gsJ_seg_sum]; omega)]
    rw [Nat.zero_add, gsJ_seg_sum]
    exact wRuns_rep_one (cIn + 28366) gO tl c h1 h2
  · rfl

theorem out_parse_eq (cIn gO : ℕ) (P0 : List Op) (bs : List BSh) (post : List Op) (tl : List ℕ)
    (hP0 : Link.sqN P0 = cIn) (hk : bs.length = 26) (hb : BsJ bs)
    (hsq : Link.sqN post ≤ gO) (h64 : cIn + 28366 + gO < 2 ^ 64) :
    let ops := P0 ++ bs.flatMap (BSh.ops 23) ++ post
    let Z := zhOut P0 bs ++ Link.opsStps post
    Link.stpsOps Z = ops
      ∧ Link.StpOK (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) 0 Z
      ∧ parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) ops = Z := by
  intro ops Z
  have hne : bs ≠ [] := by intro h; simp [h] at hk
  have hzOps : Link.stpsOps Z = ops := by
    simp only [Z, Link.stpsOps_append, zhOut_ops P0 bs hne, Link.stpsOps_opsStps, ops]
  have hZ := zhOut_ok cIn P0 bs (List.replicate gO 1 ++ tl) hP0 hk hb (by omega)
  have hpost : Link.StpOK (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0))
      (UInt64.ofNat (cIn + 28366)) (Link.opsStps post) := by
    refine Link.stpOK_opsStps _ _ post (fun j hj => ?_)
    have hj64 : cIn + 28366 + j < 2 ^ 64 := by omega
    rw [UInt64.add_zero]
    have ht := wRunJ_tail_one cIn gO tl (cIn + 28366 + j) (by omega) (by omega)
    rwa [ite_eq_left hj64] at ht
  have hokZ : Link.StpOK (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) 0 Z := by
    refine stpOK_append _ 0 (zhOut P0 bs) (Link.opsStps post) hZ.1 ?_
    rwa [UInt64.zero_add, hZ.2]
  exact ⟨hzOps, hokZ, parseR_eq _ ops Z hzOps hokZ⟩

end Parse

/-! ## 2. Guarded OUT-C heads (`OKOut`, `headsOut`, `headsOut_pfx`) -/

section Heads

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (kS : Option Dig) (hk : Ks kS)

/-- **Guard for OUT-C's `parseR` heads**: the full operation list parses under `Wf (· + o)` with all ops fitting `L`,
no rekey-shaped items, `sH` heads producing exactly `sI` items, and total items at most `N`. -/
def OKOut (sH sI N : ℕ) (ops : List Op) : Prop :=
  Link.StpOK (fun c => Wf (c + o)) 0 (parseR (fun c => Wf (c + o)) ops)
    ∧ (∀ op ∈ ops, op.len ≤ L)
    ∧ (∀ t ∈ opItems 0 ops, ¬ rekeyShaped R t)
    ∧ (((liftF R Ks L kS hk (Link.stpHeads 0 (parseR (fun c => Wf (c + o)) ops))).take sH).flatMap
        (stepsF R Ks L off Wf hW hW64).items).length = sI
    ∧ ((liftF R Ks L kS hk (Link.stpHeads 0 (parseR (fun c => Wf (c + o)) ops))).flatMap
        (stepsF R Ks L off Wf hW hW64).items).length ≤ N

open Classical in
/-- **Guarded OUT-C heads**: `liftF kS (stpHeads 0 (parseR (Wf (· + o)) ops))` when `OKOut` holds, else `[]`. -/
noncomputable def headsOut (sH sI N : ℕ) (ops : List Op) : List (ItF R Ks L) :=
  if OKOut R Ks L off o Wf hW hW64 kS hk sH sI N ops then
    liftF R Ks L kS hk (Link.stpHeads 0 (parseR (fun c => Wf (c + o)) ops))
  else []

theorem headsOut_hh (sH sI N : ℕ) (ops : List Op) :
    ((headsOut R Ks L off o Wf hW hW64 kS hk sH sI N ops).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length ≤ N := by
  classical
  unfold headsOut
  split_ifs with h
  · exact h.2.2.2.2
  · simp

theorem headsOut_cov (sH sI N : ℕ) (ops : List Op) (pre : List (ItF R Ks L)) (it : ItF R Ks L)
    (post : List (ItF R Ks L))
    (h : headsOut R Ks L off o Wf hW hW64 kS hk sH sI N ops = pre ++ it :: post) (hs : sH ≤ pre.length) :
    csIn sI (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  classical
  have hne : headsOut R Ks L off o Wf hW hW64 kS hk sH sI N ops ≠ [] := by
    rw [h]; simp
  have hok : OKOut R Ks L off o Wf hW hW64 kS hk sH sI N ops := by
    by_contra hno
    apply hne
    simp [headsOut, hno]
  have heq : liftF R Ks L kS hk (Link.stpHeads 0 (parseR (fun c => Wf (c + o)) ops)) = pre ++ it :: post := by
    rwa [headsOut, ite_eq_left hok] at h
  have htake : (liftF R Ks L kS hk (Link.stpHeads 0 (parseR (fun c => Wf (c + o)) ops))).take sH <+: pre := by
    rw [heq, List.take_append_of_le_length hs]
    exact List.take_prefix _ _
  have hsub := CBPfx.items_pfx (stepsF R Ks L off Wf hW hW64) htake
  unfold csIn
  have hle := hsub.length_le
  rw [hok.2.2.2.1] at hle
  exact hle

theorem headsOut_pfx (sH sI N : ℕ) (ops allOps : List Op) (hp : ops <+: allOps)
    (hok : OKOut R Ks L off o Wf hW hW64 kS hk sH sI N ops) :
    headsOut R Ks L off o Wf hW hW64 kS hk sH sI N ops <+: runHd R Ks L kS hk (fun c => Wf (c + o)) allOps := by
  classical
  rw [headsOut, ite_eq_left hok]
  refine heads_lp_pfx R Ks L kS hk _ allOps _ hok.1 ?_
  rwa [parseR_ops]

end Heads

/-! ## 3. OUT-C windows (`IsOutLkWin`, `IsOutSDWin`) and `WinOK` -/

section Windows

variable {K : Type} [Field K] [Algebra GF K]
variable (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **Window `w` IS OUT-C's LogUp lookup window** with guarded `parseR` heads `headsOut`. -/
structure IsOutLkWin (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (sH sI N emax : ℕ) {W α β : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α)
    (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kS, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn sI
  St_eq : Wd.St w = gSt (RlF R Ks L kS) sI (fun c => Wf (c + o))
    (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a))) (toTF R Ks L off o)
  s_eq : Wd.s w = sH
  heads_eq : Wd.heads w = fun a => headsOut R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a))
  e_eq : Wd.e w = csE (fun c => Wf (c + o)) (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) [])
    (scEps emax) (toTF R Ks L off o)

/-- **Window `w` IS OUT-C's slots/define window** with guarded `parseR` heads `headsOut`. -/
structure IsOutSDWin (P0 : BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
    (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (sH sI N emax : ℕ) {W α β : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α)
    (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kS, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn sI
  St_eq : Wd.St w = fun P τ => ∃ i < 2,
    gSt (RlF R Ks L kS) sI (fun c => Wf (c + o))
      (stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i)
        (Ap.bind fun a => OC.ret (f a)))
      (toTF R Ks L off o) P τ
  s_eq : Wd.s w = sH
  heads_eq : Wd.heads w = fun a => headsOut R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a))
  e_eq : Wd.e w = fun τ it => ∑ i ∈ Finset.range 2,
    csE (fun c => Wf (c + o))
      (stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i))
      (scEps emax) (toTF R Ks L off o) τ it

private noncomputable def auxLkWd {W α β : Type} (sI : ℕ) (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α)
    (f : α → β) (ops : β → List Op) : Wins W ι (ItF R Ks L) (QB L) Dig α where
  root := Wd.root
  inW := Wd.inW
  St := Wd.St
  s _ := sI
  heads _ a := liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e := Wd.e

private theorem auxLk_isSt {m hdrLen e sH sI N emax : ℕ} {Λ : StgVw L → List (List UInt8 × K) → Prop}
    {W α β : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → β} {ops : β → List Op} {w : W}
    (hw : IsOutLkWin U R Ks st kS hk domain hs hL off o Wf hW hW64 m hdrLen e Λ sH sI N emax Wd Ap f ops w) :
    IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ sI emax
      (auxLkWd R Ks kS hk sI Wd f ops) Ap f ops w :=
  ⟨hw.root_eq, hw.inW_eq, hw.St_eq, rfl, rfl, hw.e_eq⟩

private theorem auxSD_isSt {P0 : BlockParams} {m hdrLen sH sI N emax : ℕ} {hostOf : ℕ → List (ℕ × ℕ)}
    {Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K}
    {dg : ℕ → ℕ} {F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K}
    {W α β : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → β} {ops : β → List Op} {w : W}
    (hw : IsOutSDWin U R Ks st kS hk domain hs hL off o Wf hW hW64 P0 m hdrLen hostOf Φ dg F sH sI N emax
      Wd Ap f ops w) :
    IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F sI emax
      (auxLkWd R Ks kS hk sI Wd f ops) Ap f ops w :=
  ⟨hw.root_eq, hw.inW_eq, hw.St_eq, rfl, rfl, hw.e_eq⟩

/-- **`WinOK` for OUT-C's LogUp lookup window.** -/
theorem winOK_outLk [Fintype K] [DecidableEq K] (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) {m hdrLen e : ℕ}
    {Λ : StgVw L → List (List UInt8 × K) → Prop} (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : (stgLkSqV (K := K) m hdrLen e (absOfC (chainEncB kS domain hs L hL)) Λ).Rbr)
    {sH sI N emax : ℕ} (he : e ≤ emax) (hoff : off kS = o) (hΛ : VwLoc sI Λ) (hws : sI < hdrLen + 4)
    {W α β : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → β} {ops : β → List Op} {w : W}
    (hw : IsOutLkWin U R Ks st kS hk domain hs hL off o Wf hW hW64 m hdrLen e Λ sH sI N emax Wd Ap f ops w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd (scEps emax) N w := by
  have haux := auxLk_isSt U R Ks st kS hk domain hs hL off o Wf hW hW64 hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact stLkPlug_round (Wd := auxLkWd R Ks kS hk sI Wd f ops) (hW := hW) (hW64 := hW64) hbij hR he haux
  · exact stLkPlug_stab (Wd := auxLkWd R Ks kS hk sI Wd f ops) (hinj := hinj) (hst := hst)
      (hW := hW) (hW64 := hW64) hoff hΛ hws haux
  · intro a pre it post hhd hlen
    rw [hw.inW_eq]
    rw [hw.heads_eq] at hhd
    rw [hw.s_eq] at hlen
    exact headsOut_cov R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a)) pre it post hhd hlen
  · exact stLkPlug_e (Wd := auxLkWd R Ks kS hk sI Wd f ops) haux
  · intro a
    rw [hw.heads_eq]
    exact headsOut_hh R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a))

/-- **`WinOK` for OUT-C's slots/define window.** -/
theorem winOK_outSd [Fintype K] [DecidableEq K] (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) {P0 : BlockParams} {m hdrLen sH sI N emax : ℕ}
    {hostOf : ℕ → List (ℕ × ℕ)}
    {Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K}
    {dg : ℕ → ℕ} {F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K}
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stgDefsV P0 m hdrLen (absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.Rbr)
    (he : ∀ sx ∈ stgDefsV P0 m hdrLen (absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.e ≤ emax)
    (hd : ∀ k < P0.geom.slots.length, (slotShape P0 k).2.2 < gP ∧ (slotShape P0 k).2.2 ≤ emax)
    (hoff : off kS = o)
    (hΦ : ∀ k h, VwLoc sI (fun v => Φ v k h)) (hF : ∀ k sn, VwLoc sI (fun v => F v k sn))
    (hws : ∀ sx ∈ stgDefsV P0 m hdrLen (absOfC (chainEncB kS domain hs L hL)) Φ dg, sI < sx.a)
    (hwk : ∀ k < P0.geom.slots.length, sI < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    {W α β : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → β} {ops : β → List Op} {w : W}
    (hw : IsOutSDWin U R Ks st kS hk domain hs hL off o Wf hW hW64 P0 m hdrLen hostOf Φ dg F sH sI N emax
      Wd Ap f ops w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd (2 * scEps emax) N w := by
  have haux := auxSD_isSt U R Ks st kS hk domain hs hL off o Wf hW hW64 hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact stSDPlug_round (Wd := auxLkWd R Ks kS hk sI Wd f ops) (hW := hW) (hW64 := hW64) hbij hR he hd haux
  · exact stSDPlug_stab (Wd := auxLkWd R Ks kS hk sI Wd f ops) (hinj := hinj) (hst := hst)
      (hW := hW) (hW64 := hW64) hoff hΦ hF hws hwk haux
  · intro a pre it post hhd hlen
    rw [hw.inW_eq]
    rw [hw.heads_eq] at hhd
    rw [hw.s_eq] at hlen
    exact headsOut_cov R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a)) pre it post hhd hlen
  · exact stSDPlug_e (Wd := auxLkWd R Ks kS hk sI Wd f ops) haux
  · intro a
    rw [hw.heads_eq]
    exact headsOut_hh R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a))

end Windows

/-! ## 4. Bridging `everSt W1` to `gSt (wRunJ ...)` and the OUT-C covers (`hcOutLk`, `hcOutSd`) -/

section Cover

/-- **Transferring `everSt` of a step list `Z` to `gSt` on the forest chain** (for any `StpOK` parse `Z`). -/
theorem outF_ev (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (hL64 : L < 2 ^ 64)
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (c : ι) (hc : st c = (kS, ⟨startMsg domain, hL⟩))
    (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (cs : List (QB L × Dig) → List (CSub Dig)) (sI : ℕ)
    (Z : List Link.Stp) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 Z)
    (hfit : ∀ op ∈ Link.stpsOps Z, op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps Z), ¬ rekeyShaped R t)
    (hE : everSt (fun c => Wf (c + o)) (cs RL) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (Link.stpsOps Z))) :
    gSt (RlF R Ks L kS) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
        ((liftF R Ks L kS hk (Link.stpHeads 0 Z)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  let hdF := liftF R Ks L kS hk (Link.stpHeads 0 Z)
  let hdN := liftNK R L kS (Link.stpHeads 0 Z)
  let hdB := liftItems L (Link.stpHeads 0 Z)
  let τF := ((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hdF.flatMap (stepsF R Ks L off Wf hW hW64).items)
  let τN := (nestEncB R kS domain hs L hL).chainFrom G [] (hdN.flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items)
  let τB := (chainEncB kS domain hs L hL).chainFrom G [] (hdB.flatMap (stepsB L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _)).items)
  have hnr' : ∀ t ∈ Link.stpHeads 0 Z, ¬ rekeyShaped R t := fun t ht =>
    hnr t (Link.stpHeads_mem (fun c => Wf (c + o)) 0 Z hok t ht)
  have hrelH : List.Forall₂ (RlN R L kS) hdB hdN := liftNK_rel R L kS (Link.stpHeads 0 Z) hnr'
  have hrelC : List.Forall₂ (RlE (RlN R L kS)) τB τN :=
    chainFrom_rel (chainEncB kS domain hs L hL) (nestEncB R kS domain hs L hL) (RlN R L kS)
      rfl (nest_link_rel R L kS domain hs hL) G _ _ [] [] List.Forall₂.nil
      (flatMap_rel (RlN R L kS) _ _ (stepsK_rel R L kS off o hoff Wf hW hW64) hrelH)
  have hτF_val : τF.map (valE R Ks L) = τN := by
    change List.map (valE R Ks L)
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (hdF.flatMap (stepsF R Ks L off Wf hW hW64).items)) = _
    rw [forest_chain_val R Ks L st hinj hst kS domain hs hL c hc G]
    rw [flatMap_stepsF_val]
    congr 2
    exact liftF_val R Ks L kS hk _
  have hτB_eq : cChain (chainEncB kS domain hs L hL) (fun it => it.1)
      (stepsB L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _)) G hdB
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (Link.stpsOps Z) :=
    Link.cChain_stps L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _) kS domain hs hL hL64 G Z hok hfit
  rw [gSt_val R Ks L off kS sI (fun c => Wf (c + o)) cs o RL τF, hτF_val]
  refine ⟨⟨τB.take sI, List.forall₂_take sI hrelC⟩, ?_⟩
  unfold csSt
  change everSt (fun c => Wf (c + o)) (cs RL)
    (cChain (nestEncB R kS domain hs L hL) (toTO R L off o)
      (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64) G hdN)
  rw [cChain_rel (chainEncB kS domain hs L hL) (nestEncB R kS domain hs L hL) (RlN R L kS)
    rfl (nest_link_rel R L kS domain hs hL) (toTO_rel R L kS off o hoff)
    (stepsB L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _))
    (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64)
    (stepsK_rel R L kS off o hoff Wf hW hW64) G hrelH]
  change everSt (fun c => Wf (c + o)) (cs RL) (cChain (chainEncB kS domain hs L hL) (fun it => it.1)
    (stepsB L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _)) G hdB)
  rw [hτB_eq]
  exact hE

private theorem opTrace_append (H : HIn → Dig) : ∀ (ops1 ops2 : List Op) (tr : Tr),
    opTrace H tr (ops1 ++ ops2) = opTrace H tr ops1 ++ opTrace H (runOps H tr ops1) ops2
  | [], ops2, tr => rfl
  | .absorb l x :: ops1, ops2, tr => by
    simp only [List.cons_append, opTrace, runOps]
    rw [opTrace_append H ops1 ops2 (tr.absorb H l x)]
  | .squeeze :: ops1, ops2, tr => by
    simp only [List.cons_append, opTrace, runOps]
    rw [opTrace_append H ops1 ops2 (tr.squeeze H).2]

private theorem opTrace_length (H : HIn → Dig) : ∀ (ops : List Op) (tr : Tr),
    (opTrace H tr ops).length = ops.length
  | [], _ => rfl
  | .absorb _ _ :: ops, tr => by simp [opTrace, opTrace_length H ops (tr.absorb H _ _)]
  | .squeeze :: ops, tr => by simp [opTrace, opTrace_length H ops (tr.squeeze H).2]

private theorem runOps_sqN_counter (H : HIn → Dig) : ∀ (ops : List Op) (tr : Tr),
    (runOps H tr ops).counter = tr.counter + UInt64.ofNat (Link.sqN ops)
  | [], tr => by simp [runOps, Link.sqN]
  | .absorb l x :: ops, tr => by
    simp only [runOps, Link.sqN]
    exact runOps_sqN_counter H ops (tr.absorb H l x)
  | .squeeze :: ops, tr => by
    simp only [runOps, Link.sqN]
    rw [runOps_sqN_counter H ops (tr.squeeze H).2]
    show (tr.squeeze H).2.counter + UInt64.ofNat (Link.sqN ops) = tr.counter + UInt64.ofNat (Link.sqN ops + 1)
    have hsq : (tr.squeeze H).2.counter = tr.counter + 1 := rfl
    rw [hsq]
    apply UInt64.toNat_inj.1
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
    omega

private theorem foldl_tRemStep_rem (W : UInt64 → ℕ) (H : HIn → Dig) : ∀ (k : ℕ) (tr : Tr),
    List.foldl (fun o (e : TItem × Dig) => tRemStep W o e.1) (some k) (opTrace H tr (List.replicate k Op.squeeze))
      = some 0
  | 0, _ => rfl
  | k + 1, tr => by
    simp only [List.replicate_succ, opTrace, List.foldl_cons, tRemStep]
    exact foldl_tRemStep_rem W H k (tr.squeeze H).2

private theorem foldl_tRemStep_stpOK (W : UInt64 → ℕ) (H : HIn → Dig) : ∀ (Z : List Link.Stp) (tr : Tr),
    Link.StpOK W tr.counter Z →
    List.foldl (fun o (e : TItem × Dig) => tRemStep W o e.1) (some 0) (opTrace H tr (Link.stpsOps Z)) = some 0
  | [], _, _ => rfl
  | .ab l x :: Z, tr, hok => by
    simp only [Link.stpsOps_cons, Link.Stp.ops, List.singleton_append, opTrace, List.foldl_cons, tRemStep]
    exact foldl_tRemStep_stpOK W H Z (tr.absorb H l x) hok
  | .sq n :: Z, tr, hok => by
    obtain ⟨h1, h2, hrest⟩ := hok
    cases n with
    | zero => simp at h2
    | succ m =>
      have hsplit : Link.stpsOps (Link.Stp.sq (m + 1) :: Z)
          = (Op.squeeze :: List.replicate m Op.squeeze) ++ Link.stpsOps Z := by
        simp [Link.stpsOps_cons, Link.Stp.ops, List.replicate_succ]
      rw [hsplit, opTrace_append, List.foldl_append]
      simp only [opTrace, List.foldl_cons]
      have hsub : W tr.counter - 1 = m := by omega
      change List.foldl (fun o (e : TItem × Dig) => tRemStep W o e.1)
        (List.foldl (fun o (e : TItem × Dig) => tRemStep W o e.1)
          (tRemStep W (some 0) (.squeeze tr.counter))
          (opTrace H (tr.squeeze H).2 (List.replicate m Op.squeeze)))
        (opTrace H (runOps H tr (Op.squeeze :: List.replicate m Op.squeeze)) (Link.stpsOps Z)) = some 0
      rw [tRemStep, hsub, foldl_tRemStep_rem W H m (tr.squeeze H).2]
      have hctr : (runOps H tr (Op.squeeze :: List.replicate m Op.squeeze)).counter
          = tr.counter + UInt64.ofNat (m + 1) := by
        rw [runOps_sqN_counter]
        simp [Link.sqN, Link.sqN_replicate]
      rw [← hctr] at hrest
      exact foldl_tRemStep_stpOK W H Z _ hrest

private theorem tRem_stpOK_zero (W : UInt64 → ℕ) (H : HIn → Dig) (domain : List UInt8) (kS : Option Dig)
    (Z : List Link.Stp) (hok : Link.StpOK W 0 Z) :
    tRem W (opTrace H (Tr.newKeyed H domain kS) (Link.stpsOps Z)) = some 0 :=
  foldl_tRemStep_stpOK W H Z (Tr.newKeyed H domain kS) hok

private theorem take_opTrace_append (H : HIn → Dig) (tr : Tr) (ops1 ops2 : List Op) :
    (opTrace H tr (ops1 ++ ops2)).take ops1.length = opTrace H tr ops1 := by
  rw [opTrace_append, List.take_append_of_le_length (by rw [opTrace_length]),
    List.take_of_length_le (by rw [opTrace_length])]

private theorem drop_opTrace_append (H : HIn → Dig) (tr : Tr) (ops1 ops2 : List Op) :
    (opTrace H tr (ops1 ++ ops2)).drop ops1.length = opTrace H (runOps H tr ops1) ops2 := by
  rw [opTrace_append, List.drop_append_of_le_length (by rw [opTrace_length]),
    List.drop_of_length_le (by rw [opTrace_length]), List.nil_append]

private theorem runF_nil_runLog {ι It Q D α : Type} (C : RunFS.ChainEncF ι It Q D) (S : Steps It)
    (Ap : OC Q D α) (G : Q → D) :
    (OC.runLog G (runF C S Ap (fun _ => []))).2 = (OC.runLog G Ap).2 := by
  rw [runF, OC.runLog_bind]
  simp [forestOC, OC.runLog]

private theorem proverLog_bind_ret_eq {Q D α β : Type} (Ap : OC Q D α) (f : α → β) (G : Q → D)
    (R : List (Q × D)) :
    proverLog (Ap.bind fun a => OC.ret (f a)) ((OC.runLog G Ap).2 ++ R)
      = proverLog (Ap.bind fun a => OC.ret (f a)) (OC.runLog G Ap).2 := by
  have h1 : (OC.runLog G (Ap.bind fun a => OC.ret (f a))).2 = (OC.runLog G Ap).2 := by
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hL := proverLog_runLog (Ap.bind fun a => OC.ret (f a)) G R
  have hR := proverLog_runLog (Ap.bind fun a => OC.ret (f a)) G []
  rw [h1] at hL hR
  simpa using hL.trans hR.symm

private theorem w1_pos (k : UInt64) : 0 < W1 k := Nat.zero_lt_one
private theorem w1_le64 (k : UInt64) : W1 k ≤ 2 ^ 64 := by simp [W1]

private theorem everSt_from_aux {L : ℕ} (hL64 : L < 2 ^ 64)
    {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (c : ι) (hc : st c = (kS, ⟨startMsg domain, hL⟩))
    (cs : List (QB L × Dig) → List (CSub Dig)) (sI : ℕ)
    (ops : List Op) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hfit : ∀ op ∈ ops, op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 ops, ¬ rekeyShaped R t)
    (hst' : gSt (RlF R Ks L kS) sI W1 cs (toTF R Ks L (fun _ => 0) 0) RL
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
        ((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps ops))).flatMap
          (stepsF R Ks L (fun _ => 0) W1 w1_pos w1_le64).items))) :
    everSt W1 (cs RL) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) ops) := by
  have hok1 : Link.StpOK (fun k => W1 (k + 0)) 0 (Link.opsStps ops) :=
    Link.stpOK_opsStps _ 0 ops (fun _ _ => rfl)
  have hfit1 : ∀ op ∈ Link.stpsOps (Link.opsStps ops), op.len ≤ L := by
    simpa [Link.stpsOps_opsStps] using hfit
  have hnr' : ∀ t ∈ Link.stpHeads 0 (Link.opsStps ops), ¬ rekeyShaped R t := fun t ht =>
    hnr t (by simpa [Link.stpsOps_opsStps] using Link.stpHeads_mem _ 0 _ hok1 t ht)
  let hdF := liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps ops))
  let hdN := liftNK R L kS (Link.stpHeads 0 (Link.opsStps ops))
  let hdB := liftItems L (Link.stpHeads 0 (Link.opsStps ops))
  let τF := ((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
    (hdF.flatMap (stepsF R Ks L (fun _ => 0) W1 w1_pos w1_le64).items)
  have hrelH : List.Forall₂ (RlN R L kS) hdB hdN := liftNK_rel R L kS _ hnr'
  have hτF_val : τF.map (valE R Ks L)
      = (nestEncB R kS domain hs L hL).chainFrom G []
          (hdN.flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L (fun _ => 0) W1
            w1_pos w1_le64).items) := by
    change List.map (valE R Ks L)
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (hdF.flatMap (stepsF R Ks L (fun _ => 0) W1 w1_pos w1_le64).items)) = _
    rw [forest_chain_val R Ks L st hinj hst kS domain hs hL c hc G]
    rw [flatMap_stepsF_val]
    congr 2
    exact liftF_val R Ks L kS hk _
  have hτB_eq : cChain (chainEncB kS domain hs L hL) (fun it => it.1)
      (stepsB L W1 w1_pos w1_le64) G hdB
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) ops := by
    simpa [Link.stpsOps_opsStps] using
      Link.cChain_stps L W1 w1_pos w1_le64 kS domain hs hL
        hL64 G (Link.opsStps ops) hok1 hfit1
  have hcs := hst'.2
  unfold csSt at hcs
  have hmap : τF.map (toTE (toTF R Ks L (fun _ => 0) 0))
      = ((nestEncB R kS domain hs L hL).chainFrom G []
          (hdN.flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L (fun _ => 0) W1
            w1_pos w1_le64).items)).map (toTE (toTO R L (fun _ => 0) 0)) := by
    have h1 : τF.map (toTE (toTF R Ks L (fun _ => 0) 0))
        = (τF.map (valE R Ks L)).map (toTE (toTO R L (fun _ => 0) 0)) := by
      simp [List.map_map, Function.comp_def, toTE, valE, toTF]
    rw [h1, hτF_val]
  rw [hmap] at hcs
  change everSt W1 (cs RL)
    (cChain (nestEncB R kS domain hs L hL) (toTO R L (fun _ => 0) 0)
      (ZK60.Lib.SegmentRun.JTower.stepsK R L (fun _ => 0) W1 w1_pos w1_le64) G hdN) at hcs
  rw [cChain_rel (chainEncB kS domain hs L hL) (nestEncB R kS domain hs L hL) (RlN R L kS)
    rfl (nest_link_rel R L kS domain hs hL) (toTO_rel R L kS (fun _ => 0) 0 rfl)
    (stepsB L W1 w1_pos w1_le64)
    (ZK60.Lib.SegmentRun.JTower.stepsK R L (fun _ => 0) W1 w1_pos w1_le64)
    (stepsK_rel R L kS (fun _ => 0) 0 rfl W1 w1_pos w1_le64) G hrelH] at hcs
  change everSt W1 (cs RL) (cChain (chainEncB kS domain hs L hL) (fun it => it.1)
    (stepsB L W1 w1_pos w1_le64) G hdB) at hcs
  rw [hτB_eq] at hcs
  exact hcs

private theorem out_w1_to_wRunJ (cIn gO : ℕ) (P0 : List Op) (bs : List BSh) (post : List Op)
    (tl : List ℕ) (domain : List UInt8) (kS : Option Dig) (H : HIn → Dig)
    (hP0 : Link.sqN P0 = cIn) (hbsLen : bs.length = 26) (hbs : BsJ bs)
    (hpostSq : Link.sqN post ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (cs : List (CSub Dig)) (hca : ∀ c ∈ cs, (P0 ++ bs.flatMap (BSh.ops 23)).length ≤ c.a)
    (hE1 : everSt W1 cs (opTrace H (Tr.newKeyed H domain kS) (P0 ++ bs.flatMap (BSh.ops 23) ++ post))) :
    everSt (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) cs
      (opTrace H (Tr.newKeyed H domain kS) (P0 ++ bs.flatMap (BSh.ops 23) ++ post)) := by
  let Wf' : UInt64 → ℕ := fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)
  let pre := P0 ++ bs.flatMap (BSh.ops 23)
  let τ := opTrace H (Tr.newKeyed H domain kS) (pre ++ post)
  have hne : bs ≠ [] := by intro h; simp [h] at hbsLen
  have hpreOps : pre = Link.stpsOps (zhOut P0 bs) := (zhOut_ops P0 bs hne).symm
  have hZ := zhOut_ok cIn P0 bs (List.replicate gO 1 ++ tl) hP0 hbsLen hbs (by omega)
  have htake : τ.take pre.length = opTrace H (Tr.newKeyed H domain kS) (Link.stpsOps (zhOut P0 bs)) := by
    simpa [τ, hpreOps] using take_opTrace_append H (Tr.newKeyed H domain kS) pre post
  have htr : tRem W1 (τ.take pre.length) = tRem Wf' (τ.take pre.length) := by
    rw [htake]
    have h1 := tRem_stpOK_zero W1 H domain kS (Link.opsStps pre)
      (Link.stpOK_opsStps W1 0 pre (fun _ _ => rfl))
    rw [Link.stpsOps_opsStps, hpreOps] at h1
    have h2 := tRem_stpOK_zero Wf' H domain kS (zhOut P0 bs) hZ.1
    exact h1.trans h2.symm
  have hag : WAgree W1 Wf' (τ.drop pre.length) := by
    intro e he k hk
    rw [drop_opTrace_append] at he
    obtain ⟨i, hi, rfl⟩ := WinBF.opTrace_sqCtr H post (runOps H (Tr.newKeyed H domain kS) pre) e he k hk
    have hctr : (runOps H (Tr.newKeyed H domain kS) pre).counter = UInt64.ofNat (cIn + 28366) := by
      rw [runOps_sqN_counter]
      have hnew : (Tr.newKeyed H domain kS).counter = 0 := rfl
      have hsq : Link.sqN pre = cIn + 28366 := by
        rw [hpreOps, Link.sqN_stpsOps]
        exact hZ.2
      rw [hnew, UInt64.zero_add, hsq]
    have hsum : UInt64.ofNat (cIn + 28366) + UInt64.ofNat i = UInt64.ofNat (cIn + 28366 + i) := by
      apply UInt64.toNat_inj.1
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
      omega
    rw [hctr, hsum]
    show 1 = wRunJ cIn (List.replicate gO 1 ++ tl) (UInt64.ofNat (cIn + 28366 + i) + 0)
    rw [UInt64.add_zero]
    have ht := wRunJ_tail_one cIn gO tl (cIn + 28366 + i) (by omega) (by omega)
    rw [ite_eq_left (by omega : cIn + 28366 + i < 2 ^ 64)] at ht
    exact ht.symm
  exact (everSt_agree_from W1 Wf' cs τ pre.length hca htr hag).mp hE1

private theorem out_ok_head_len {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks]
    {L : ℕ} (hL64 : L < 2 ^ 64) (kS : Option Dig) (hk : Ks kS)
    (off : Option Dig → UInt64) (hoff : off kS = 0)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (cIn gO : ℕ) (tl : List ℕ) (hWf : Wf = wRunJ cIn (List.replicate gO 1 ++ tl))
    (P0 : List Op) (bs : List BSh) (post : List Op)
    (hP0 : Link.sqN P0 = cIn) (hbsLen : bs.length = 26) (hbs : BsJ bs)
    (hpostSq : Link.sqN post ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hfit : ∀ op ∈ P0 ++ bs.flatMap (BSh.ops 23) ++ post, op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (P0 ++ bs.flatMap (BSh.ops 23) ++ post), ¬ rekeyShaped R t) :
    let Z := zhOut P0 bs ++ Link.opsStps post
    (((liftF R Ks L kS hk (Link.stpHeads 0 Z)).take (zhOut P0 bs).length).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length = (P0 ++ bs.flatMap (BSh.ops 23)).length := by
  intro Z
  subst hWf
  have hp := out_parse_eq cIn gO P0 bs post tl hP0 hbsLen hbs hpostSq h64c
  have hne : bs ≠ [] := by intro h; simp [h] at hbsLen
  have hzOps : Link.stpsOps (zhOut P0 bs) = P0 ++ bs.flatMap (BSh.ops 23) := zhOut_ops P0 bs hne
  have hzOk : Link.StpOK (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) 0 (zhOut P0 bs) :=
    (zhOut_ok cIn P0 bs (List.replicate gO 1 ++ tl) hP0 hbsLen hbs (by omega)).1
  have hfitZ : ∀ op ∈ Link.stpsOps Z, op.len ≤ L := by rwa [hp.1]
  have hfitZH : ∀ it ∈ Link.stpHeads 0 (zhOut P0 bs), it.Ok ∧ it.len ≤ L := by
    intro it hit
    exact opItems_fit L hL64 0 (Link.stpsOps Z) hfitZ it
      (by
        obtain ⟨u, hu⟩ := CBPfx.stpHeads_pfx 0 (zhOut P0 bs) (Link.opsStps post)
        exact Link.stpHeads_mem _ 0 Z hp.2.1 it (by rw [← hu]; exact List.mem_append_left _ hit))
  have hnrZH : ∀ t ∈ Link.stpHeads 0 (zhOut P0 bs), ¬ rekeyShaped R t := by
    intro t ht
    apply hnr t
    rw [← hp.1]
    obtain ⟨u, hu⟩ := CBPfx.stpHeads_pfx 0 (zhOut P0 bs) (Link.opsStps post)
    exact Link.stpHeads_mem _ 0 Z hp.2.1 t (by rw [← hu]; exact List.mem_append_left _ ht)
  have hrelH : List.Forall₂ (RlN R L kS) (liftItems L (Link.stpHeads 0 (zhOut P0 bs)))
      (liftNK R L kS (Link.stpHeads 0 (zhOut P0 bs))) :=
    liftNK_rel R L kS _ hnrZH
  obtain ⟨u, hu⟩ := CBPfx.stpHeads_pfx 0 (zhOut P0 bs) (Link.opsStps post)
  have hlenH : (liftF R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs))).length = (zhOut P0 bs).length := by
    have h1 := congrArg List.length (liftF_val R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs)))
    rw [List.length_map] at h1
    have h2 := congrArg List.length (liftItems_val L (Link.stpHeads 0 (zhOut P0 bs)) hfitZH)
    rw [List.length_map, ZK60.Lib.SegmentRun.JTower.stpHeads_length] at h2
    exact h1.trans (hrelH.length_eq.symm.trans h2)
  have htake : (liftF R Ks L kS hk (Link.stpHeads 0 Z)).take (zhOut P0 bs).length
      = liftF R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs)) := by
    have hpf : liftF R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs))
        <+: liftF R Ks L kS hk (Link.stpHeads 0 Z) := by
      rw [← hu]
      exact CBPfx.liftF_pfx R Ks L kS hk _ _
    obtain ⟨v, hv⟩ := hpf
    rw [← hv, List.take_append_of_le_length (le_of_eq hlenH.symm),
      List.take_of_length_le (le_of_eq hlenH)]
  rw [htake]
  have h1 := congrArg List.length (flatMap_stepsF_val R Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl))
    hW hW64 (liftF R Ks L kS hk (Link.stpHeads 0 (zhOut P0 bs))))
  rw [List.length_map, liftF_val] at h1
  have hrelI := flatMap_rel (RlN R L kS)
    (stepsB L (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) (fun _ => hW _) (fun _ => hW64 _))
    (ZK60.Lib.SegmentRun.JTower.stepsK R L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64)
    (stepsK_rel R L kS off 0 hoff (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64) hrelH
  have h2 := congrArg List.length (Link.flatMap_stpHeads L
    (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) (fun _ => hW _) (fun _ => hW64 _)
    0 (zhOut P0 bs) hzOk hfitZH)
  rw [List.length_map, opItems_length, hzOps] at h2
  rw [h1, ← hrelI.length_eq, h2]

/-- **`hcOutLk`: OUT-C's LogUp lookup window cover under `wRunJ`.** -/
theorem cbOutLk_cover {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K]
    {L : ℕ} (hL64 : L < 2 ^ 64) (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (hoff : off kS = 0)
    (cIn gO : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64)
    (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) (sH sI N emax : ℕ)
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
    (hsI : sI = (P0 ++ bs.flatMap (BSh.ops 23)).length)
    (hsH : sH = (zhOut P0 bs).length)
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
  have hev1 := stLkPlug_ev (hinj := hinj) (hst := hst) (hW := w1_pos) (hW64 := w1_le64)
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
      _ (fun c hc => by rw [← hsI]; exact (hca RL0 c hc).le) hE1
  have hp := out_parse_eq cIn gO P0 bs post tl hP0 hbsLen hbs hpostSq h64c
  rw [← hopsEq] at hp
  have hokOut : OKOut R Ks L off 0 Wf hW hW64 kS hk sH sI N (ops (f (OC.run G Ap))) := by
    refine ⟨?_, hfit, hnr, ?_, hN⟩
    · rw [hp.2.2]; exact hp.2.1
    · rw [hp.2.2, hsH, hsI]
      exact out_ok_head_len hL64 kS hk off hoff Wf hW hW64 cIn gO tl rfl P0 bs post hP0 hbsLen hbs
        hpostSq h64c (by rwa [← hopsEq]) (by rwa [← hopsEq])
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
theorem cbOutSd_cover {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K]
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
    (hdrO sH sI N emax : ℕ) (hs1 : sI ≤ hdrO + (7 + 2))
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
    (hsI : sI = (P0ops ++ bs.flatMap (BSh.ops 23)).length)
    (hsH : sH = (zhOut P0ops bs).length)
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
      (shd_ΛO U tag h64 O hdrO) sI (Ap.bind fun a => OC.ret (f a)) ops G) :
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
    Rt mtag mS hPm hgeom hdecS hgeomL Rk 0 W1 hdrO sI sI hs1 hs1 (Ap.bind fun a => OC.ret (f a)) ops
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
    have hev1 := stSDPlug_ev (hinj := hinj) (hst := hst) (hW := w1_pos) (hW64 := w1_le64)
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
        _ (fun c hc => by rw [← hsI]; exact (hca i RL0 c hc).le) hE1
    have hp := out_parse_eq cIn gO P0ops bs post tl hP0sq hbsLen hbs hpostSq h64c
    rw [← hopsEq] at hp
    have hokOut : OKOut Rk Ks L off 0 Wf hW hW64 key hk sH sI N (ops (f (OC.run G Ap))) := by
      refine ⟨?_, hfitAll, hnr, ?_, hN⟩
      · rw [hp.2.2]; exact hp.2.1
      · rw [hp.2.2, hsH, hsI]
        exact out_ok_head_len hL64 key hk off hoff Wf hW hW64 cIn gO tl rfl P0ops bs post hP0sq hbsLen hbs
          hpostSq h64c (by rwa [← hopsEq]) (by rwa [← hopsEq])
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

section NonVac

private theorem fxOut_step_len (ss : List Link.Stp)
    (hok : Link.StpOK (fun c => W1 (c + 0)) 0 ss)
    (hfit : ∀ it ∈ Link.stpHeads 0 ss, it.Ok ∧ it.len ≤ 64)
    (hnr : ∀ t ∈ Link.stpHeads 0 ss, ¬ rekeyShaped (fun _ => false) t) :
    ((liftF (fun _ => false) (fun _ => True) 64 none trivial (Link.stpHeads 0 ss)).flatMap
      (stepsF (fun _ => false) (fun _ => True) 64 (fun _ => 0) W1 w1_pos w1_le64).items).length
      = (Link.stpsOps ss).length := by
  have h1 := congrArg List.length (flatMap_stepsF_val (fun _ => false) (fun _ => True) 64 (fun _ => 0) W1
    w1_pos w1_le64 (liftF (fun _ => false) (fun _ => True) 64 none trivial (Link.stpHeads 0 ss)))
  rw [List.length_map] at h1
  rw [liftF_val (fun _ => false) (fun _ => True) 64 none trivial _] at h1
  have hrelH : List.Forall₂ (RlN (fun _ => false) 64 none) (liftItems 64 (Link.stpHeads 0 ss))
      (liftNK (fun _ => false) 64 none (Link.stpHeads 0 ss)) := liftNK_rel _ 64 none _ hnr
  have hrelI := flatMap_rel (RlN (fun _ => false) 64 none)
    (stepsB 64 (fun c => W1 (c + 0)) (fun _ => w1_pos _) (fun _ => w1_le64 _))
    (ZK60.Lib.SegmentRun.JTower.stepsK (fun _ => false) 64 (fun _ => 0) W1 w1_pos w1_le64)
    (stepsK_rel (fun _ => false) 64 none (fun _ => 0) 0 rfl W1 w1_pos w1_le64) hrelH
  have h2 := congrArg List.length (Link.flatMap_stpHeads 64 (fun c => W1 (c + 0))
    (fun _ => w1_pos _) (fun _ => w1_le64 _) 0 ss hok hfit)
  rw [List.length_map, opItems_length] at h2
  rw [h1, ← hrelI.length_eq, h2]

/-- **Positive control**: past the 26 blocks (`cIn + 28366`), `wRunJ` with `replicate 5 1` has width `1`, and `OKOut`
holds for `[Op.squeeze, Op.squeeze]` at `sH = 1, sI = 1, N = 2`. -/
theorem fxOut_ok :
    wRunJ 0 (List.replicate 5 1) (UInt64.ofNat 28368) = 1
      ∧ OKOut (fun _ => false) (fun _ => True) 64 (fun _ => 0) 0 W1 w1_pos w1_le64
          none trivial 1 1 2 [Op.squeeze, Op.squeeze] := by
  refine ⟨?_, ?_⟩
  · have ht := wRunJ_tail_one 0 5 [] 28368 (by omega) (by omega)
    simpa using ht
  · have hok : Link.StpOK (fun c => W1 (c + 0)) 0 [Link.Stp.sq 1, Link.Stp.sq 1] :=
      ⟨rfl, by decide, rfl, by decide, trivial⟩
    have hparse : parseR (fun c => W1 (c + 0)) [Op.squeeze, Op.squeeze] = [Link.Stp.sq 1, Link.Stp.sq 1] :=
      parseR_eq _ _ _ rfl hok
    have hfit2 : ∀ it ∈ Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1], it.Ok ∧ it.len ≤ 64 := by
      intro it hit
      simp only [Link.stpHeads, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> exact ⟨trivial, by decide⟩
    have hnr2 : ∀ t ∈ Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1], ¬ rekeyShaped (fun _ => false) t := by
      intro t ht
      simp only [Link.stpHeads, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [rekeyShaped]
    have hlen2 : ((liftF (fun _ => false) (fun _ => True) 64 none trivial
        (Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1])).flatMap
        (stepsF (fun _ => false) (fun _ => True) 64 (fun _ => 0) W1 w1_pos w1_le64).items).length = 2 :=
      (fxOut_step_len [Link.Stp.sq 1, Link.Stp.sq 1] hok hfit2 hnr2).trans rfl
    have hfit1 : ∀ it ∈ Link.stpHeads 0 [Link.Stp.sq 1], it.Ok ∧ it.len ≤ 64 := by
      intro it hit
      simp only [Link.stpHeads, List.mem_singleton] at hit
      subst hit; exact ⟨trivial, by decide⟩
    have hnr1 : ∀ t ∈ Link.stpHeads 0 [Link.Stp.sq 1], ¬ rekeyShaped (fun _ => false) t := by
      intro t ht
      simp only [Link.stpHeads, List.mem_singleton] at ht
      subst ht; simp [rekeyShaped]
    have hok1 : Link.StpOK (fun c => W1 (c + 0)) 0 [Link.Stp.sq 1] := ⟨rfl, by decide, trivial⟩
    have hlen1 : ((liftF (fun _ => false) (fun _ => True) 64 none trivial
        (Link.stpHeads 0 [Link.Stp.sq 1])).flatMap
        (stepsF (fun _ => false) (fun _ => True) 64 (fun _ => 0) W1 w1_pos w1_le64).items).length = 1 :=
      (fxOut_step_len [Link.Stp.sq 1] hok1 hfit1 hnr1).trans rfl
    have htake1 : (liftF (fun _ => false) (fun _ => True) 64 none trivial
        (Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1])).take 1
        = liftF (fun _ => false) (fun _ => True) 64 none trivial (Link.stpHeads 0 [Link.Stp.sq 1]) := by
      have hlen : (liftF (fun _ => false) (fun _ => True) 64 none trivial (Link.stpHeads 0 [Link.Stp.sq 1])).length = 1 := by
        have hv1 := congrArg List.length (liftF_val (fun _ => false) (fun _ => True) 64 none trivial
          (Link.stpHeads 0 [Link.Stp.sq 1]))
        rw [List.length_map] at hv1
        have hrel1 := liftNK_rel (fun _ => false) 64 none (Link.stpHeads 0 [Link.Stp.sq 1]) hnr1
        have hv2 := congrArg List.length (liftItems_val 64 (Link.stpHeads 0 [Link.Stp.sq 1]) hfit1)
        rw [List.length_map] at hv2
        exact hv1.trans (hrel1.length_eq.symm.trans hv2)
      obtain ⟨u, hu⟩ := CBPfx.stpHeads_pfx 0 [Link.Stp.sq 1] [Link.Stp.sq 1]
      have hp : liftF (fun _ => false) (fun _ => True) 64 none trivial (Link.stpHeads 0 [Link.Stp.sq 1])
          <+: liftF (fun _ => false) (fun _ => True) 64 none trivial (Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1]) := by
        rw [show ([Link.Stp.sq 1, Link.Stp.sq 1] : List Link.Stp) = [Link.Stp.sq 1] ++ [Link.Stp.sq 1] from rfl, ← hu]
        exact CBPfx.liftF_pfx _ _ _ _ _ _ _
      obtain ⟨v, hv⟩ := hp
      rw [← hv, List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
    refine ⟨by rw [hparse]; exact hok, fun op hop => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl <;> decide,
      fun t ht => by
        simp only [Exec.opItems, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [rekeyShaped],
      by rw [hparse, htake1, hlen1], by rw [hparse, hlen2]⟩

/-- **Negative control**: at the same two-squeeze sequence, `OKOut` fails when the entry cap `N` is tightened to `1`. -/
theorem fxOut_fail :
    ¬ OKOut (fun _ => false) (fun _ => True) 64 (fun _ => 0) 0 W1 w1_pos w1_le64
        none trivial 1 1 1 [Op.squeeze, Op.squeeze] := by
  intro h
  have hok : Link.StpOK (fun c => W1 (c + 0)) 0 [Link.Stp.sq 1, Link.Stp.sq 1] :=
    ⟨rfl, by decide, rfl, by decide, trivial⟩
  have hparse : parseR (fun c => W1 (c + 0)) [Op.squeeze, Op.squeeze] = [Link.Stp.sq 1, Link.Stp.sq 1] :=
    parseR_eq _ _ _ rfl hok
  have hfit2 : ∀ it ∈ Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1], it.Ok ∧ it.len ≤ 64 := by
    intro it hit
    simp only [Link.stpHeads, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> exact ⟨trivial, by decide⟩
  have hnr2 : ∀ t ∈ Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1], ¬ rekeyShaped (fun _ => false) t := by
    intro t ht
    simp only [Link.stpHeads, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [rekeyShaped]
  have hlen2 : ((liftF (fun _ => false) (fun _ => True) 64 none trivial
      (Link.stpHeads 0 [Link.Stp.sq 1, Link.Stp.sq 1])).flatMap
      (stepsF (fun _ => false) (fun _ => True) 64 (fun _ => 0) W1 w1_pos w1_le64).items).length = 2 :=
    (fxOut_step_len [Link.Stp.sq 1, Link.Stp.sq 1] hok hfit2 hnr2).trans rfl
  have hlen := h.2.2.2.2
  rw [hparse, hlen2] at hlen
  omega

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := wRunJ 0 (List.replicate 5 1) (UInt64.ofNat 28368) = 1
    ∧ OKOut (fun _ => false) (fun _ => True) 64 (fun _ => 0) 0 W1 w1_pos w1_le64
        none trivial 1 1 2 [Op.squeeze, Op.squeeze]
  honestAccepts _ :=
    ¬ OKOut (fun _ => false) (fun _ => True) 64 (fun _ => 0) 0 W1 w1_pos w1_le64
        none trivial 1 1 1 [Op.squeeze, Op.squeeze]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxOut_ok, fxOut_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut
