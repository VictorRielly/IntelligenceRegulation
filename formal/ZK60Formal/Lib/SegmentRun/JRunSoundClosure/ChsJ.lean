/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), item 1: **the bundle's chain listing `chs := CBFor2.chsW Wd`
and its `hpfx` against ONE run chain per run**, at the family `HdisJ.wdB gS g hi`.

`chsW` lists one chain per window, so `hwin`, `hℓ`, `hnV` are `CBFor2.chsW_hwin` / `chsW_hℓ` / `chsW_fLen`. `hpfx`
needs every run-root window's heads to be a prefix of the one run chain `hR_hd G`, every tower window's of a tower chain
`hT_hd G k`, and `hℓr` needs those chains within `ℓ`. Here:

* `trI S ℓ h` (the longest prefix of `h` within `ℓ` items), `trI_pfx`, `trI_items`, **`pfx_trI`** (every prefix of
  `h` within `ℓ` items is a prefix of `trI S ℓ h`): the replay chains are the run and tower chains cut at `ℓ`;
* `gHdG` (a guarded head prefix: the first `m` heads when their shape and bound hold, else none), `gHdG_pfx`,
  **`gHdG_shape`** (`BindEvJ.HdShape`), `gHdG_bnd`: the bind and tower windows' heads (`GtJ`'s `hdB`, `hdF`, `hdL`);
* `gSq` (IN-C's operations kept only within `cIn + 822` squeezes), **`inHd_run`** (IN-C's single-step heads are a
  prefix of the run chain, `CBStg.cbIn_hok`), **`outHd_run`** (OUT-C's guarded heads are a prefix of the run chain of
  the same operations);
* **`gSJ_pfx`** (every stage component's heads below one bound, from IN-C's and OUT-C's), **`gRunJ_pfx`** (every
  run-root block kind but the bind, from `headsRB`'s);
* **`wdB_hpfx`**: the bundle's `hpfx` form for `chsW (wdB gS g hi)` at the replay listing `repJ`, from the run-root
  windows' heads below `H` and the tower windows' below `hT k`; **`repJ_hℓ`** (`hℓr` from the chains' bounds).

Named premises (none carrying a conclusion): per component, its heads below the run or tower chain.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at one-item steps, `trI` of three heads within two items is their first
two, and the first head is a prefix of it (`fxTr_pfx`); failure fixture `fxTr_fail`: all three heads are not (the cut
is load-bearing). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunHdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdOkJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBFor2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.StageV
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps gL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (OKOut headsOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (headsRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ repJ_memR repJ_memT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB ubJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT gJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wdOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GsJ (gSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdBlkJ (gRunJ)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open scoped ENNReal

/-! ## 1. Cut chains and guarded head prefixes -/

section Cut

variable {It : Type} (S : Steps It)

open Classical in
/-- The longest prefix length within `ℓ` items. -/
noncomputable def trN (ℓ : ℕ) (h : List It) : ℕ :=
  Nat.findGreatest (fun m => ((h.take m).flatMap S.items).length ≤ ℓ) h.length

/-- **The chain cut at `ℓ` items.** -/
noncomputable def trI (ℓ : ℕ) (h : List It) : List It := h.take (trN S ℓ h)

theorem trI_pfx (ℓ : ℕ) (h : List It) : trI S ℓ h <+: h := List.take_prefix _ _

theorem trI_items (ℓ : ℕ) (h : List It) : ((trI S ℓ h).flatMap S.items).length ≤ ℓ := by
  classical
  unfold trI trN
  exact Nat.findGreatest_spec (P := fun m => ((h.take m).flatMap S.items).length ≤ ℓ) (Nat.zero_le _)
    (by simp)

/-- **Every prefix within `ℓ` items is a prefix of the cut chain.** -/
theorem pfx_trI (ℓ : ℕ) {a h : List It} (hp : a <+: h) (hi : (a.flatMap S.items).length ≤ ℓ) :
    a <+: trI S ℓ h := by
  classical
  have ha : h.take a.length = a := (List.prefix_iff_eq_take.mp hp).symm
  have hle : a.length ≤ trN S ℓ h := by
    unfold trN
    exact Nat.le_findGreatest hp.length_le (by show ((h.take a.length).flatMap S.items).length ≤ ℓ; rw [ha]; exact hi)
  have h3 : (h.take (trN S ℓ h)).take a.length = h.take a.length := by
    rw [List.take_take, Nat.min_eq_left hle]
  unfold trI
  rw [← ha, ← h3]
  exact List.take_prefix _ _

open Classical in
/-- **A guarded head prefix**: the first `m` heads when their first `sHd` carry exactly `sEnt` items and all at most
`n`, else none. -/
noncomputable def gHdG (sHd sEnt n m : ℕ) (h : List It) : List It :=
  if (((h.take m).take sHd).flatMap S.items).length = sEnt ∧ ((h.take m).flatMap S.items).length ≤ n then h.take m
  else []

theorem gHdG_pfx (sHd sEnt n m : ℕ) (h : List It) : gHdG S sHd sEnt n m h <+: h := by
  classical
  unfold gHdG
  split_ifs
  · exact List.take_prefix _ _
  · exact List.nil_prefix

theorem gHdG_shape {α : Type} (sHd sEnt n m : ℕ) (hd : α → List It) :
    HdShape (fun a => gHdG S sHd sEnt n m (hd a)) S sHd sEnt := by
  classical
  intro a
  show gHdG S sHd sEnt n m (hd a) = [] ∨ (((gHdG S sHd sEnt n m (hd a)).take sHd).flatMap S.items).length = sEnt
  unfold gHdG
  split_ifs with h
  · exact Or.inr h.1
  · exact Or.inl rfl

theorem gHdG_bnd (sHd sEnt n m : ℕ) (h : List It) : ((gHdG S sHd sEnt n m h).flatMap S.items).length ≤ n := by
  classical
  unfold gHdG
  split_ifs with hh
  · exact hh.2
  · simp

end Cut

/-! ## 2. IN-C's and OUT-C's heads on the run chain -/

section Stg

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (kS : Option Dig) (hk : Ks kS)

open Classical in
/-- **IN-C's operations kept within `cIn + 822` squeezes** (else none). -/
noncomputable def gSq (cIn : ℕ) (l : List Op) : List Op := if Link.sqN l ≤ cIn + 822 then l else []

theorem gSq_pfx (cIn : ℕ) (l : List Op) : gSq cIn l <+: l := by
  classical
  unfold gSq
  split_ifs
  · exact List.prefix_refl _
  · exact List.nil_prefix

theorem gSq_sq (cIn : ℕ) (l : List Op) : Link.sqN (gSq cIn l) ≤ cIn + 822 := by
  classical
  unfold gSq
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem sqN_pfx_le {a b : List Op} (h : a <+: b) : Link.sqN a ≤ Link.sqN b := by
  obtain ⟨t, rfl⟩ := h
  rw [Link.sqN_append]
  omega

/-- **IN-C's single-step heads are a prefix of the run chain** (operations within `cIn + 822` squeezes, a prefix of the
run's). -/
theorem inHd_run (cIn : ℕ) (tl : List ℕ) (h64c : cIn + 1091 < 2 ^ 64) (q ops : List Op) (hq : q <+: ops)
    (hsq : Link.sqN q ≤ cIn + 822) :
    liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps q))
      <+: runHd R Ks L kS hk (fun c => wRunJ cIn tl (c + 0)) ops :=
  heads_lp_pfx R Ks L kS hk _ ops _ (CBStg.cbIn_hok cIn tl q hsq h64c) (by rw [Link.stpsOps_opsStps]; exact hq)

/-- **IN-C's guarded heads at `gSq`** are a prefix of the run chain whenever the kept operations are a prefix of the
run's. -/
theorem inHd_gOps (cIn : ℕ) (tl : List ℕ) (h64c : cIn + 1091 < 2 ^ 64) (off : Option Dig → UInt64)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64) (N : ℕ) {β : Type} (h0 : β → List Op)
    (b : β) (ops : List Op) (hp : h0 b <+: ops) :
    liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps
        (gOps R Ks L off (wRunJ cIn tl) hW hW64 kS hk N (fun x => gSq cIn (h0 x)) b)))
      <+: runHd R Ks L kS hk (fun c => wRunJ cIn tl (c + 0)) ops := by
  have h1 : gOps R Ks L off (wRunJ cIn tl) hW hW64 kS hk N (fun x => gSq cIn (h0 x)) b <+: gSq cIn (h0 b) :=
    CBPfx.gL_pfx _ N _
  exact inHd_run R Ks L kS hk cIn tl h64c _ ops (h1.trans ((gSq_pfx cIn _).trans hp))
    ((sqN_pfx_le h1).trans (gSq_sq cIn _))

/-- **OUT-C's guarded heads are a prefix of the run chain of the same operations.** -/
theorem outHd_run (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (sH sI N : ℕ) (ops : List Op) :
    headsOut R Ks L off o Wf hW hW64 kS hk sH sI N ops <+: runHd R Ks L kS hk (fun c => Wf (c + o)) ops := by
  classical
  unfold headsOut
  split_ifs with h
  · exact heads_lp_pfx R Ks L kS hk _ ops _ h.1 (by rw [parseR_ops])
  · exact List.nil_prefix

end Stg

/-! ## 3. The components -/

section GS

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {ι α βI βO : Type} (c : ι) (Ap : OC (QB L) Dig α) (fI : α → βI) (opsI : βI → List Op) (fO : α → βO)
  (opsO : βO → List Op) (N : ℕ)
variable (hdrI : ℕ) (ΛI : StgVw L → List (List UInt8 × K) → Prop) (s0I : ℕ)
  (P0I : Block.BlockParams) (hostI : ℕ → List (ℕ × ℕ))
  (ΦI : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0I.draws k) → K) → K)
  (FI : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0I k) → K) → K) (s1I : ℕ)
variable (hdrOL : ℕ) (ΛO : StgVw L → List (List UInt8 × K) → Prop) (sHL sIL : ℕ)
  (P0O : Block.BlockParams) (mO hdrOD : ℕ) (hostO : ℕ → List (ℕ × ℕ))
  (ΦO : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0O.draws k) → K) → K)
  (FO : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0O k) → K) → K) (sHD sID : ℕ)

/-- **Every stage component's heads below one bound** `X`, from IN-C's guarded heads and OUT-C's. -/
theorem gSJ_pfx (X : α → List (ItF R Ks L))
    (hIn : ∀ a, liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (gOps R Ks L off Wf hW hW64 kS hk N opsI (fI a))))
      <+: X a)
    (hOut : ∀ sH sI a, headsOut R Ks L off o Wf hW hW64 kS hk sH sI N (opsO (fO a)) <+: X a) :
    ∀ s a, (gSJ U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fI opsI fO opsO N hdrI ΛI s0I P0I hostI ΦI FI s1I
      hdrOL ΛO sHL sIL P0O mO hdrOD hostO ΦO FO sHD sID s).heads () a <+: X a
  | .census, _ => List.nil_prefix
  | .inLk, a => hIn a
  | .inSd, a => hIn a
  | .outLk, a => hOut _ _ a
  | .outSd, a => hOut _ _ a

end GS

section Blk

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (h64 : 64 ≤ L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH eI : ℕ)
variable {ι α : Type} (c : ι) (f : α → JOut) (Ap : OC (QB L) Dig α)
variable (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable (Alk : List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : TbIxU1 → Tup K)
  (mlk : List (QB L × Dig) → TbIxU1 → K)
variable (jpos : ℕ)
  (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
    (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
variable (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (J.P.draws k))
  (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (J.P.draws k))
variable (m : ℕ) (h21 : m ≤ J.P.draws 21) (h22 : m ≤ J.P.draws 22)
  (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin m → Bool) → K)
variable (gT : JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α)

/-- **Every run-root block kind but the bind below one bound** `X`, from the bounded block windows' heads. -/
theorem gRunJ_pfx (X : α → List (ItF R Ks L))
    (hRB : ∀ sI a, headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f a) <+: X a) :
    ∀ j, onT j = false → j ≠ .bind → ∀ a, (gRunJ U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs
      hL Alk T mlk jpos F4 spR spH m h21 h22 aIn aOut bIn bOut gT j).heads () a <+: X a
  | .m, _, _, a => hRB _ a
  | .lk, _, _, a => hRB _ a
  | .sc, _, _, a => hRB _ a
  | .rel, _, _, a => hRB _ a
  | .io, _, _, a => hRB _ a
  | .first, h, _, _ => absurd h (by decide)
  | .bind, _, h, _ => absurd rfl h
  | .later, h, _, _ => absurd h (by decide)

end Blk

/-! ## 4. `hpfx` and `hℓr` for the listing -/

section Fam

variable {ι It Q D α : Type} (gS : JStW4 → Wins Unit ι It Q D α) (g : Fin blocks → JBW8 → Wins Unit ι It Q D α)
  (hi : ℕ → ℕ) (S : Steps It)

/-- **`hpfx` FOR THE PER-WINDOW LISTING**: every listed chain's items are a prefix of a replay chain's at its root,
when the run-root windows' heads are below `H` and block `k`'s tower windows' below `hT k`. -/
theorem wdB_hpfx (cR cT cA cP : ι) (H : List It) (hT hA hP : ℕ → List It) (o : α)
    (hroot : ∀ w, (wdB gS g hi).root w = rtJ cR cT w)
    (hS : ∀ s, (gS s).heads () o <+: H)
    (hB : ∀ (k : Fin blocks) j, onT j = false → (g k j).heads () o <+: H)
    (hBT : ∀ (k : Fin blocks) j, onT j = true → (g k j).heads () o <+: hT k.1) :
    ∀ q ∈ chsW (wdB gS g hi) o, ∃ r ∈ repJ cR cT cA cP H hT hA hP blocks,
      r.1 = q.1 ∧ q.2.flatMap S.items <+: r.2.flatMap S.items := by
  intro q hq
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hq
  rw [hroot w]
  rcases w with s | ⟨k, j⟩
  · exact ⟨(cR, H), repJ_memR _ _ _ _ _ _ _ _ _, rfl, CBPfx.items_pfx S (hS s)⟩
  · cases hj : onT j
    · refine ⟨(cR, H), repJ_memR _ _ _ _ _ _ _ _ _, by simp [rtJ, hj], CBPfx.items_pfx S ?_⟩
      exact hB k j hj
    · refine ⟨(cT, hT k.1), repJ_memT _ _ _ _ _ _ _ _ _ k.2, by simp [rtJ, hj], CBPfx.items_pfx S ?_⟩
      exact hBT k j hj

/-- **`hℓr`** from the replay chains' bounds. -/
theorem repJ_hℓ (cR cT cA cP : ι) (H : List It) (hT hA hP : ℕ → List It) (nb ℓ : ℕ)
    (hH : (H.flatMap S.items).length ≤ ℓ) (hTb : ∀ k, ((hT k).flatMap S.items).length ≤ ℓ)
    (hAb : ∀ k, ((hA k).flatMap S.items).length ≤ ℓ) (hPb : ∀ k, ((hP k).flatMap S.items).length ≤ ℓ) :
    ∀ q ∈ repJ cR cT cA cP H hT hA hP nb, (q.2.flatMap S.items).length ≤ ℓ := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hH
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact hTb k
    · exact hAb k
    · exact hPb k

end Fam

/-! ## Non-vacuity -/

section NonVac

/-- One-item steps over `ℕ`. -/
def fxSc : Steps ℕ := ZK60.Lib.oneSteps ℕ

/-- **Within two items, the first head is a prefix of the cut chain.** -/
theorem fxTr_pfx : [7] <+: trI fxSc 2 [7, 8, 9] :=
  pfx_trI fxSc 2 ⟨[8, 9], rfl⟩ (by simp [fxSc, ZK60.Lib.oneSteps_items])

/-- **Failure fixture**: the whole chain is not (the cut is load-bearing). -/
theorem fxTr_fail : ¬ [7, 8, 9] <+: trI fxSc 2 [7, 8, 9] := by
  intro h
  have h1 := (trI_items fxSc 2 [7, 8, 9])
  have h2 := (CBPfx.items_pfx fxSc h).length_le
  have e : ([7, 8, 9].flatMap fxSc.items).length = 3 := rfl
  omega

/-- The component's non-vacuity (gate convention): the cut keeps a short prefix and refuses the whole chain. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := [7] <+: trI fxSc 2 [7, 8, 9] ∧ ¬ [7, 8, 9] <+: trI fxSc 2 [7, 8, 9]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fxTr_pfx, fxTr_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ
