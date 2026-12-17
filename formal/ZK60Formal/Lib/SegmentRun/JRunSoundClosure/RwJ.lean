/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the replay charges, part 3 (`hRw`): **every run-root window's
charge on the replay listing is at most its closed potential `RbudJ.bRJ`**, carried through the family wrappers.

* **`EPot Wd w b`**: window `w`'s error is a finite sum of skeleton charges `Σ_{i<n} csE Wr (sk i) εmax toT` whose
  round potentials total at most `b`; `ePot_one` (one skeleton), `ePot_zero` (error `0`), `ePot_mono`;
* **`cW_le_ePot`** (`ChgPotJ.cW_le_potU`): such a window's charge on any listed chain is at most `b`;
  **`hRw_of_ePot`**: the bundle's `hRw` from `EPot` at every run-root window;
* the wrappers: `ePot_wdOf`, **`ePot_wdB`** (`HdisJ.wdB`, the bundle's `Wd`: the stage components and the block
  windows; `bndW` only cuts ranges, `wdOf` reads each component at `()`);
* the run-root block kinds at J (`WdBlkJ.gRunJ`): `ePot_wM` (`3·3245831` units), `ePot_wLk` (`scEps(3·35422208)`,
  the exact count `WdRunJ.lkE_u1J`), `ePot_wSc` (`scEps 1850`), `ePot_wRel` (`scEps 170400`), `ePot_wIO`
  (`scEps 38`), and **`gRunJ_ePot`** (every block window on the run root, the bind window's potential given);
* the bind window: **`ePot_bindK2`** (`WdTwJ.wK2` with the bind's one-entry skeleton at any `JFirst` at J: one round
  at `errB ≤ 2·2^-128`, `CapFbJ.errB_le_bind`);
* the stage windows (`WdStgJ`): `ePot_wCen` (`0`), `ePot_wStLk` / `ePot_wOutLk` (`scEps (m·e)`), `ePot_wStSD` /
  `ePot_wOutSD` (`scEps Nd` from the two schedules' counts);
* **`gBJ_ePot`**: at J's block windows (`WdJ.gBJ`), every run-root kind, the pins `hP` giving `34` functionals,
  J's slot list and draw schedule; **`hRwJ`**: the bundle's `hRw` for `wdB gS (gBJ …) hi` at `bR := bRJ NdI NdO`.

Premises (public instance facts; none carries a conclusion): `|K| = p²`, the pins `hP`; per stage component, its
`EPot` at `bRJ` (the stage windows' lemmas above give them at IN-C's `15·2^19`, OUT-C's `2·2^16` and the counts
`NdI`, `NdO`); per block, the bind window's `EPot` at `2·uJ` (`ePot_bindK2`) and the tower kinds `first` / `later`
off the run root.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `hRw` at a one-window fixture with error `csE` of a one-round skeleton
(`fxRw`); failure fixture `fxRw_fail`: the same chain-free potential at error `1` is not below `0` (the potential
bound is load-bearing). No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RbudJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdisJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CapFbJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.ProtocolClassify (StgVw stgN)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps scSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS (stCsSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (lkSx sdSx sdSc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgPotJ (potSk cW_le_potU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ potM_J potLk_J potSc_J potRel_J potIO_J potStLk potStSD
  potSk_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wdOf wM wLk wSc wDef defSx scSx lkSxB lkE_u1J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdBlkJ (gRunJ ioDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ (wCen wStLk wStSD wOutLk wOutSD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapJ (w16r2RelH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ (gBJ drwJ prB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open ZK60.Exec.Block.Join.W16U1.Help (spHU1)
open scoped ENNReal

/-! ## 1. Windows with a bounded round potential -/

section Gen

variable {W ι It Q D α : Type}

/-- **Window `w`'s error is a finite sum of skeleton charges whose round potentials total at most `b`.** -/
def EPot (Wd : Wins W ι It Q D α) (w : W) (b : ℝ≥0∞) : Prop :=
  ∃ (Wr : UInt64 → ℕ) (n : ℕ) (sk : ℕ → List CSk) (εmax : ℝ≥0∞) (toT : It → TItem),
    (∀ τ it, Wd.e w τ it = ∑ i ∈ Finset.range n, csE Wr (sk i) εmax toT τ it) ∧
      ∑ i ∈ Finset.range n, potSk (sk i) ≤ b

theorem ePot_mono {Wd : Wins W ι It Q D α} {w : W} {b b' : ℝ≥0∞} (h : EPot Wd w b) (hb : b ≤ b') :
    EPot Wd w b' := by
  obtain ⟨Wr, n, sk, εmax, toT, he, hp⟩ := h
  exact ⟨Wr, n, sk, εmax, toT, he, hp.trans hb⟩

/-- **One skeleton.** -/
theorem ePot_one {Wd : Wins W ι It Q D α} {w : W} {b : ℝ≥0∞} (Wr : UInt64 → ℕ) (sk : List CSk) (εmax : ℝ≥0∞)
    (toT : It → TItem) (he : ∀ τ it, Wd.e w τ it = csE Wr sk εmax toT τ it) (hb : potSk sk ≤ b) : EPot Wd w b :=
  ⟨Wr, 1, fun _ => sk, εmax, toT, fun τ it => by rw [he, Finset.sum_range_one],
    by rw [Finset.sum_range_one]; exact hb⟩

/-- **Error `0`.** -/
theorem ePot_zero {Wd : Wins W ι It Q D α} {w : W} (he : ∀ τ it, Wd.e w τ it = 0) (b : ℝ≥0∞) : EPot Wd w b :=
  ⟨fun _ => 1, 0, fun _ => [], 0, fun _ => TItem.squeeze 0, fun τ it => by rw [he, Finset.sum_range_zero],
    by rw [Finset.sum_range_zero]; exact zero_le⟩

/-- **Each component's `EPot` is the assembled family's.** -/
theorem ePot_wdOf (g : W → Wins Unit ι It Q D α) (w : W) {b : ℝ≥0∞} (h : EPot (g w) () b) : EPot (wdOf g) w b := h

/-- **`EPot` of the bundle's family `wdB`** from its components (the stage windows and the block windows). -/
theorem ePot_wdB (gS : JStW4 → Wins Unit ι It Q D α) (g : Fin blocks → JBW8 → Wins Unit ι It Q D α) (hi : ℕ → ℕ)
    (cR : ι) (bR : JWin5 → ℝ≥0∞) (hS : ∀ s, (gS s).root () = cR → EPot (gS s) () (bR (.inl s)))
    (hB : ∀ k j, (g k j).root () = cR → EPot (g k j) () (bR (.inr (k, j)))) :
    ∀ w, (wdB gS g hi).root w = cR → EPot (wdB gS g hi) w (bR w)
  | .inl s, h => hS s h
  | .inr (k, j), h => hB k j h

variable [Fintype W] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **A window's charge on any listed chain is at most its potential bound.** -/
theorem cW_le_ePot (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (w : W)
    (p : ι × List It) {b : ℝ≥0∞} (h : EPot Wd w b) : cW C S Wd H w p ≤ b := by
  obtain ⟨Wr, n, sk, εmax, toT, he, hb⟩ := h
  exact (cW_le_potU C S Wd H w p Wr n sk εmax toT he).trans hb

/-- **The bundle's `hRw`** from `EPot` at every run-root window. -/
theorem hRw_of_ePot (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (cR : ι)
    (hd : (Q → D) → List It) (bR : W → ℝ≥0∞) (h : ∀ w, Wd.root w = cR → EPot Wd w (bR w)) :
    ∀ G w, Wd.root w = cR → cW C S Wd G w (cR, hd G) ≤ bR w :=
  fun G w hw => cW_le_ePot C S Wd G w _ (h w hw)

end Gen

/-! ## 2. The run-root block kinds at J -/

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

/-- **`M`**: three rounds at `maskEps 34 23`. -/
theorem ePot_wM (hK : Fintype.card K = gP ^ 2) (hnF : J.P.nFunctionals = 34) (hS : pr.S = 23) :
    EPot (wM U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL) ()
      (((3 * 3245831 : ℕ) : ℝ≥0∞) * uJ) :=
  ePot_one _ (ZK60.Lib.SegmentRun.JRunSoundClosure.WinM.mSk U hbij pr L h64 kB domain hs hL) _ _
    (fun _ _ => rfl) (potM_J U hbij h64 pr kB domain hs hL hK hnF hS)

/-- **`Lk`**: LogUp's three squeezes at the exact escape count `lkE_u1J`. -/
theorem ePot_wLk :
    EPot (wLk U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk 35422208) ()
      (scEps (3 * 35422208)) :=
  ePot_one _ (sqSk (lkSxB pr kB domain hs hL Alk T mlk)) _ _ (fun _ _ => rfl)
    (potLk_J pr kB domain hs hL Alk T mlk (lkE_u1J T))

/-- **`Sc`**: J's slot list (degree-weighted rounds at most `1850`). -/
theorem ePot_wSc (hsl : J.P.geom.slots = W16R2.shieldSlots) :
    EPot (wSc U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 5) () (scEps 1850) :=
  ePot_one _ (scSk U (scSx pr kB domain hs hL jpos F4)) _ _ (fun _ _ => rfl)
    (potSc_J U pr kB domain hs hL jpos F4 hsl)

/-- **`Rel` with the helper layer**: J's draw schedule (at most `170400` draw-escapes). -/
theorem ePot_wRel (hdr : J.P.draws = W16R2.shieldDraws) :
    EPot (wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 (w16r2RelH J.P spR spH) 80) ()
      (scEps 170400) :=
  ⟨_, 5, fun i => sqSk (defSx pr kB domain hs hL (w16r2RelH J.P spR spH i)), _, _, fun _ _ => rfl,
    potRel_J pr kB domain hs hL spR spH hdr⟩

/-- **`IO`**: slots `21`, `22`'s draws. -/
theorem ePot_wIO (hdr : J.P.draws = W16R2.shieldDraws) :
    EPot (wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 1 (ioDS m h21 h22 aIn aOut bIn bOut) 1) ()
      (scEps 38) :=
  ⟨_, 1, fun i => sqSk (defSx pr kB domain hs hL (ioDS m h21 h22 aIn aOut bIn bOut i)), _, _, fun _ _ => rfl,
    potIO_J pr kB domain hs hL m h21 h22 aIn aOut bIn bOut hdr⟩

/-- **Every window of block `k` on the run root is within its closed potential** `bRJ` (the bind window's given; the
tower kinds `first`, `later` off the run root). -/
theorem gRunJ_ePot (hK : Fintype.card K = gP ^ 2) (hnF : J.P.nFunctionals = 34) (hS : pr.S = 23)
    (hsl : J.P.geom.slots = W16R2.shieldSlots) (hdr : J.P.draws = W16R2.shieldDraws) (NdI NdO : ℕ) (k : Fin blocks)
    (hTf : (gT .first).root () ≠ c) (hTl : (gT .later).root () ≠ c)
    (hTb : EPot (gT .bind) () (((2 : ℕ) : ℝ≥0∞) * uJ)) :
    ∀ j, (gRunJ U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 spR spH m
      h21 h22 aIn aOut bIn bOut gT j).root () = c →
      EPot (gRunJ U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 spR spH m
        h21 h22 aIn aOut bIn bOut gT j) () (bRJ NdI NdO (.inr (k, j)))
  | .m, _ => ePot_wM U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL hK hnF hS
  | .lk, _ => ePot_wLk U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk
  | .sc, _ => ePot_wSc U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 hsl
  | .rel, _ => ePot_wRel U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL spR spH hdr
  | .io, _ => ePot_wIO U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL m h21 h22 aIn aOut bIn bOut hdr
  | .bind, _ => hTb
  | .first, h => absurd h hTf
  | .later, h => absurd h hTl

end Blk

/-! ## 3. The bind window -/

section Bind

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
variable {ι α : Type} (c : ι) (kB : Option Dig) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ)
  (cs : List (QB L × Dig) → List (CSub Dig)) (εmax : ℝ≥0∞) (sHd sEnt : ℕ) (hd : α → List (ItF R Ks L))

/-- **A two-start keyed window** is within its skeleton's potential. -/
theorem ePot_wK2 (sk : List CSk) {b : ℝ≥0∞} (hb : potSk sk ≤ b) :
    EPot (wK2 c kB off Wf cs sk εmax sHd sEnt hd) () b :=
  ePot_one _ sk _ _ (fun _ _ => rfl) hb

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **The bind window at J**: one round at `errB ≤ 2·2^-128` (any `JFirst` at `p`, `|F| = p²`, `wT ≤ 2^60`). -/
theorem ePot_bindK2 (Jf : JFirst F μ ν Qc M₁ M₂ Sx Q) (hp : Jf.p = gP) (hF : Fintype.card F = gP ^ 2)
    (hw : Jf.wT ≤ 2 ^ 60) (k : Fin blocks) (a : ℕ) :
    EPot (wK2 c kB off Wf cs [⟨a, Jf.R₁, Jf.errB⟩] εmax sHd sEnt hd) () (((2 : ℕ) : ℝ≥0∞) * uJ) := by
  refine ePot_wK2 c kB off Wf cs εmax sHd sEnt hd _ ?_
  rw [potSk_one]
  show ((1 : ℕ) : ℝ≥0∞) * Jf.errB ≤ _
  rw [Nat.cast_one, one_mul]
  exact CapFbJ.errB_le_bind Jf hp hF hw k

end Bind

/-! ## 4. The stage windows -/

section Stg

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {ι α β : Type} (c : ι) (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op)

theorem ePot_wCen (b : ℝ≥0∞) : EPot (wCen (It := ItF R Ks L) (Q := QB L) (D := Dig) (α := α) c) () b :=
  ePot_zero (fun _ _ => rfl) b

/-- **IN-C's LogUp window**: `m` squeezes at escape count `e`. -/
theorem ePot_wStLk (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) (s0 emax : ℕ) :
    EPot (wStLk U R Ks kS hk domain hs hL off o Wf c Ap f ops m hdrLen e Λ s0 emax) () (scEps (m * e)) :=
  ePot_one _ (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) []) _ _ (fun _ _ => rfl)
    (le_of_eq (potStLk U kS domain hs hL m hdrLen e Λ))

/-- **OUT-C's LogUp window**: `m` squeezes at escape count `e`. -/
theorem ePot_wOutLk (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) (sH sI N emax : ℕ) :
    EPot (wOutLk U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops m hdrLen e Λ sH sI N emax) ()
      (scEps (m * e)) :=
  ePot_one _ (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) []) _ _ (fun _ _ => rfl)
    (le_of_eq (potStLk U kS domain hs hL m hdrLen e Λ))

variable (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
  (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (Nd : ℕ)

/-- **IN-C's slots and define window**: at most `scEps Nd` from the two schedules' counts. -/
theorem ePot_wStSD (s0 emax : ℕ)
    (hNd : ∑ i ∈ Finset.range 2, (sqND (sdSx kS domain hs hL P0 m hdrLen Φ dg i)
      + slotsND (sdSc kS domain hs hL P0 m hdrLen hostOf F i)) ≤ Nd) :
    EPot (wStSD U R Ks kS hk domain hs hL off o Wf c Ap f ops P0 m hdrLen hostOf Φ dg F s0 emax) () (scEps Nd) :=
  ⟨_, 2, fun i => stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i),
    _, _, fun _ _ => rfl, potStSD U kS domain hs hL P0 m hdrLen hostOf Φ dg F Nd hNd⟩

/-- **OUT-C's slots and define window**: at most `scEps Nd` from the two schedules' counts. -/
theorem ePot_wOutSD (sH sI N emax : ℕ)
    (hNd : ∑ i ∈ Finset.range 2, (sqND (sdSx kS domain hs hL P0 m hdrLen Φ dg i)
      + slotsND (sdSc kS domain hs hL P0 m hdrLen hostOf F i)) ≤ Nd) :
    EPot (wOutSD U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops P0 m hdrLen hostOf Φ dg F sH sI N emax) ()
      (scEps Nd) :=
  ⟨_, 2, fun i => stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i),
    _, _, fun _ _ => rfl, potStSD U kS domain hs hL P0 m hdrLen hostOf Φ dg F Nd hNd⟩

end Stg

/-! ## 5. J's block windows and the bundle's `hRw` -/

section J

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hcard : 78 < Fintype.card K)
variable (Rm : List UInt8 → Bool) {L : ℕ} (h64 : 64 ≤ L)
variable (key : Option Dig) (kO : Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)
variable (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (hP : ∀ k, (b4 k).jp.P = jPk tag ioIn ioOut checkOpening Rp k)
variable (hdrSq : ℕ → ℕ) (h1 : ∀ k, (b4 k).hdrLen + 1389 ≤ 2 ^ 20) (h2 : ∀ k, hdrSq k + 935 < 2 ^ 64)
variable {α : Type} (fK : ℕ → α → JOut) (Ap : OC (QB L) Dig α)
variable (Zh : ℕ → JOut → List Link.Stp) (sH eI : ℕ → ℕ)
variable (Alk : ℕ → List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : ℕ → TbIxU1 → Tup K)
  (mlk : ℕ → List (QB L × Dig) → TbIxU1 → K)
variable (sh : (k : ℕ) → AlgShape (b4 k).jp.P) (dt : (k : ℕ) → AlgData K L (sh k))
  (Dof : (k : ℕ) → Cuts3 L → RootsO → CmData K (b4 k).jp.P) (nG : ℕ → ℕ)
variable (m : ℕ → ℕ) (h21 : ∀ k, m k ≤ (b4 k).jp.P.draws 21) (h22 : ∀ k, m k ≤ (b4 k).jp.P.draws 22)
  (aIn aOut bIn bOut : (k : ℕ) → Cuts3 L → RootsO → (Fin (m k) → Bool) → K)
variable (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α)

/-- **J's block windows on the run root are within `bRJ`** (the pins `hP`: `34` functionals, J's slot list and draw
schedule; `S = 23` by `prB`). -/
theorem gBJ_ePot (hK : Fintype.card K = gP ^ 2) (NdI NdO : ℕ)
    (hTf : ∀ k, (gT k .first).root () ≠ JRootT.run) (hTl : ∀ k, (gT k .later).root () ≠ JRootT.run)
    (hTb : ∀ k, EPot (gT k .bind) () (((2 : ℕ) : ℝ≥0∞) * uJ)) :
    ∀ k j, (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT k j).root () = JRootT.run →
      EPot (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT k j) () (bRJ NdI NdO (.inr (k, j))) := by
  intro k
  have hnF : (b4 k.1).jp.P.nFunctionals = 34 := by
    rw [hP k.1]
    exact InstGeo.jPk_nFun tag ioIn ioOut checkOpening Rp k.1
  have hsl : (b4 k.1).jp.P.geom.slots = W16R2.shieldSlots := by
    rw [hP k.1]
    exact jPk_slots tag ioIn ioOut checkOpening Rp k.1
  exact gRunJ_ePot U hbij Rm (KsT key kO) h64 _ key (Or.inl rfl) off (off key) Wf hW hW64 (Zh k.1) (sH k.1)
    (eI k.1) JRootT.run (fK k.1) Ap domain hs hL (Alk k.1) (T k.1) (mlk k.1) _ _ _ _ (m k.1) (h21 k.1) (h22 k.1)
    _ _ _ _ (gT k) hK hnF rfl hsl (drwJ b4 tag ioIn ioOut checkOpening Rp hP k.1) NdI NdO k (hTf k) (hTl k) (hTb k)

/-- **THE BUNDLE'S `hRw` AT J**: for the bundle's family `wdB gS (gBJ …) hi`, every run-root window's charge on the
replay listing is at most `bRJ NdI NdO`. -/
theorem hRwJ (hK : Fintype.card K = gP ^ 2) (NdI NdO : ℕ) (hi : ℕ → ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α)
    (hS : ∀ s, (gS s).root () = JRootT.run → EPot (gS s) () (bRJ NdI NdO (.inl s)))
    (hTf : ∀ k, (gT k .first).root () ≠ JRootT.run) (hTl : ∀ k, (gT k .later).root () ≠ JRootT.run)
    (hTb : ∀ k, EPot (gT k .bind) () (((2 : ℕ) : ℝ≥0∞) * uJ))
    (C : ChainEncF JRootT (ItF Rm (KsT key kO) L) (QB L) Dig) (Stp : Steps (ItF Rm (KsT key kO) L))
    (hd : (QB L → Dig) → List (ItF Rm (KsT key kO) L)) :
    ∀ G w, (wdB gS (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP
      hdrSq h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT) hi).root w = JRootT.run →
      cW C Stp (wdB gS (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP
        hdrSq h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT) hi) G w (JRootT.run, hd G)
        ≤ bRJ NdI NdO w :=
  hRw_of_ePot C Stp _ JRootT.run hd (bRJ NdI NdO)
    (ePot_wdB gS _ hi JRootT.run (bRJ NdI NdO) hS
      (gBJ_ePot U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT hK NdI NdO hTf hTl hTb))

end J

/-! ## Non-vacuity -/

section NonVac

/-- A one-window fixture: error `csE` of a one-entry, three-round skeleton. -/
noncomputable def fxRwW (R : Rounds) (ε : ℝ≥0∞) : Wins Unit Unit Unit Unit Unit Unit where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ := csE (fun _ => 1) [⟨0, R, ε⟩] ε (fun _ => TItem.squeeze 0)

theorem fxRw (R : Rounds) (ε : ℝ≥0∞) : EPot (fxRwW R ε) () ((R.n : ℝ≥0∞) * ε) :=
  ePot_one _ [⟨0, R, ε⟩] _ _ (fun _ _ => rfl) (le_of_eq (potSk_one 0 R ε))

/-- **Failure fixture**: a potential at error `1` is not below `0`. -/
theorem fxRw_fail : ¬ (((1 : ℕ) : ℝ≥0∞) * 1 ≤ 0) := by norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (R : Rounds) (ε : ℝ≥0∞), EPot (fxRwW R ε) () ((R.n : ℝ≥0∞) * ε)
  honestAccepts _ := ¬ (((1 : ℕ) : ℝ≥0∞) * 1 ≤ 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxRw, fxRw_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ
