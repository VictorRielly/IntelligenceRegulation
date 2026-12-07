/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), item 2 of session 18: **the `HpfxJ` twin**, the bundle's `hpfx`
at `wdBJ` when the rung windows' heads read the pass's output (`RungGJ.rungHdG`, FINDING 21's twin record).

`HpfxJ.wdBJ_hpfx` lists block `k`'s tower chain as a FIXED `hTf k`; the gated rung heads are a prefix of the lifted step
heads of block `k`'s record in the output, so the tower chain listed at the output `a` is `hTfA a k`:

* **`rungHdG_pfx`** (the gated rung heads are a prefix of the record's lifted step heads), **`rungHdG_shape`**
  (`BindEvJ.HdShape`: `GtJ.gTJ_first_ok`'s `hsh`), **`rungHdG_bnd`** (the heads' items within `nH`: its `hhb`);
* **`wdBJ_hpfxT`**: `HpfxJ.wdBJ_hpfx` with the tower chains `hTfA a k` read from the output (same proof, the listing
  taken at the output `a`).

Named premises: those of `HpfxJ.wdBJ_hpfx`, with `hTt` at `hTfA a`. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the
gated rung heads of the empty output at a failing gate are `[]` (`fxHdG_nil`), and `[]` is a prefix of every list;
failure fixture: a one-item list is not a prefix of `[]` (`fxPfx_fail`), so the prefix fact is not trivial. No
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HpfxJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungGJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HpfxTJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Exec.Link (ogStage)
open ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ (gBJ prB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GsOkJ (gSJc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ (wdBJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (RecOK joAt recOK_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (trI pfx_trI wdB_hpfx outHd_run)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.HpfxJ (headsRB_runG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG gHdG_pfx gHdG_shape gHdG_bnd)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungHdJ (rungHd)


/-! ## 1. The gated rung heads -/

section Gen

variable {L : ℕ} {SrcC FP Oo : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (S : Steps (ItF R Ks L)) (kO : Dig) (hk : Ks (some kO)) (W : UInt64 → ℕ) (sHd sEnt nH mH : ℕ) (key : Option Dig)
  (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (lo hi : ℕ → ℕ) (o0 : JOut) (k : ℕ)

/-- **The gated rung heads are a prefix of the record's lifted step heads.** -/
theorem rungHdG_pfx (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) :
    rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o <+: runHd R Ks L (some kO) hk W (o.2.getD k []) := by
  unfold rungHdG
  by_cases hg : GateR (L := L) R key J nB lo hi o0 k o
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
    exact gHdG_pfx S sHd sEnt nH mH _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
    exact List.nil_prefix

/-- **The gated rung heads have `HdShape`.** -/
theorem rungHdG_shape :
    HdShape (fun o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op) =>
      rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o) S sHd sEnt := by
  intro o
  show rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o = []
    ∨ (((rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o).take sHd).flatMap S.items).length = sEnt
  unfold rungHdG
  by_cases hg : GateR (L := L) R key J nB lo hi o0 k o
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
    exact gHdG_shape S sHd sEnt nH mH (fun o' : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op) =>
      runHd R Ks L (some kO) hk W (o'.2.getD k [])) o
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
    exact Or.inl rfl

/-- **The gated rung heads' items are within `nH`.** -/
theorem rungHdG_bnd (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) :
    ((rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o).flatMap S.items).length ≤ nH := by
  unfold rungHdG
  by_cases hg : GateR (L := L) R key J nB lo hi o0 k o
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
    exact gHdG_bnd S sHd sEnt nH mH _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
    simp

end Gen

/-! ## 2. `hpfx` at `wdBJ` with the tower chains read from the output -/

section Asm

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
variable (tagS : MTag) {βI βO : Type} (ApS : OC (QB L) Dig α) (fI : α → βI) (opsI : βI → List Op) (fO : α → βO)
  (opsO : βO → List Op) (N : ℕ)
variable (Vi : IncV) (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
  (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos H : ℕ) (P0I : Block.BlockParams) (n0I rAI rHI SI : ℕ)
variable (O : OutcPub) (hdrO sHL sHD : ℕ) (P0O : Block.BlockParams) (Vo : OutcV) (n0O rAO rHO SO : ℕ)
variable (hi : ℕ → ℕ)

/-- J's bounded window family (`WdOkJ.wdBJ`). -/
local notation "wdc" => wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp
  hP hdrSq h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
  Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi

/-- **THE BUNDLE'S `hpfx` AT `wdBJ`, TOWER CHAINS READ FROM THE OUTPUT**: `HpfxJ.wdBJ_hpfx` with block `k`'s tower
chain `hTfA a k` a function of the output `a` (the rung heads read the pass's record). -/
theorem wdBJ_hpfxT (Stp : Steps (ItF Rm (KsT key kO) L)) (ℓ : ℕ) (cA cP : JRootT)
    (hA hP' : ℕ → List (ItF Rm (KsT key kO) L)) (hTfA : α → ℕ → List (ItF Rm (KsT key kO) L)) {FPj : Type} (Jb : ℕ → JParams BlockSrc FPj) (o0 : JOut)
    (js : α → List JOut) (rops : α → List Op)
    (hfK : ∀ k a, fK k a = joAt o0 (js a) k)
    (hrec : ∀ a, RecOK (fun i c => jcPreOps Jb (fun _ => 23) i (c, none)) o0 (js a) (rops a))
    (ho0 : ∀ k : Fin blocks, o0.1.1.length ≠ (b4 k.1).hdrLen)
    (hJA : ∀ k : Fin blocks, (b4 k.1).jp.srcA = (Jb k.1).srcA) (hJH : ∀ k : Fin blocks, (b4 k.1).jp.srcH = (Jb k.1).srcH)
    (hJP : ∀ k : Fin blocks, (b4 k.1).jp.P = (Jb k.1).P)
    (hWr : ∀ k : Fin blocks, ∀ c, (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrSq ≤ c →
      c < (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).cM
        + (2 * (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).S + 67) →
      Wf (UInt64.ofNat c + off key) = (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).W (UInt64.ofNat c))
    (hoff : off key = 0)
    (hInOk : ∀ a, Link.StpOK (fun c => Wf (c + 0)) 0 (Link.opsStps (opsI (fI a))))
    (hInP : ∀ a, opsI (fI a) <+: rops a)
    (hOutE : ∀ a, opsO (fO a) = rops a)
    (hTb : ∀ (k : Fin blocks) a, (gT k .bind).heads () a
      <+: runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a))
    (hTt : ∀ (k : Fin blocks) j a, onT j = true → (gT k j).heads () a <+: hTfA a k.1)
    (hroot : ∀ w, (wdc).root w = rtJ JRootT.run JRootT.tower w)
    (hn : ∀ w a, (((wdc).heads w a).flatMap Stp.items).length ≤ ℓ) :
    ∀ a, ∀ q ∈ chsW (wdc) a, ∃ r ∈ repJ JRootT.run JRootT.tower cA cP
        (trI Stp ℓ (runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a)))
        (fun k => trI Stp ℓ (hTfA a k)) hA hP' blocks,
      r.1 = q.1 ∧ q.2.flatMap Stp.items <+: r.2.flatMap Stp.items := by
  intro a
  -- IN-C's guarded single steps and OUT-C's heads, below the run chain at offset `0`
  have key0 : ∀ a' (Q : List Op), Link.StpOK (fun c => Wf (c + 0)) 0 (Link.opsStps Q) → Q <+: rops a' →
      liftF Rm (KsT key kO) L key (Or.inl rfl) (Link.stpHeads 0 (Link.opsStps Q))
        <+: runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a') :=
    fun a' Q h1 h2 => heads_lp_pfx Rm (KsT key kO) L key (Or.inl rfl) _ (rops a') _ h1
      (by rw [Link.stpsOps_opsStps]; exact h2)
  have hIn : ∀ a', liftF Rm (KsT key kO) L key (Or.inl rfl)
      (Link.stpHeads 0 (Link.opsStps (gOps Rm (KsT key kO) L off Wf hW hW64 key (Or.inl rfl) N opsI (fI a'))))
      <+: runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a') := by
    intro a'
    unfold gOps CBGrd.gL
    split_ifs
    · exact key0 a' _ (hInOk a') (hInP a')
    · exact key0 a' [] trivial List.nil_prefix
  have hOut : ∀ sH' sI' a', ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut.headsOut Rm (KsT key kO) L off 0 Wf hW hW64
      key (Or.inl rfl) sH' sI' N (opsO (fO a'))
      <+: runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a') := by
    intro sH' sI' a'
    rw [hOutE]
    exact outHd_run Rm (KsT key kO) L key (Or.inl rfl) off 0 Wf hW hW64 sH' sI' N (rops a')
  -- the run-root block kinds
  have hRun : ∀ (k : Fin blocks) j, onT j = false → j ≠ .bind →
      ((gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT) k j).heads () a
      <+: runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a) := by
    intro k j hj hb
    have e : runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + off key)) (rops a)
        = runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a) := by
      rw [hoff]
    have hRB : ∀ sI, ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB.headsRB Rm (KsT key kO)
        (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1) key (Or.inl rfl) off (off key) Wf hW hW64 (Zh k.1)
        (sH k.1) sI (eI k.1) (fK k.1 a)
        <+: runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a) := by
      intro sI
      rw [← e, hfK]
      exact headsRB_runG Rm (KsT key kO) (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1) key (Or.inl rfl)
        off (off key) Wf hW hW64 (Zh k.1) (sH k.1) sI (eI k.1) Jb k.1 o0 (js a) (rops a) (hrec a) (ho0 k) rfl
        (hJA k) (hJH k) (hJP k) (hWr k)
    rcases j with _ | _ | _ | _ | _ | _ | _ | _
    all_goals first
      | exact absurd hj (by decide)
      | exact absurd rfl hb
      | exact hRB _
  refine wdB_hpfx _ _ hi Stp JRootT.run JRootT.tower cA cP _ (fun k => trI Stp ℓ (hTfA a k)) hA hP' a hroot
    (fun s => pfx_trI Stp ℓ (ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ.gSJ_pfx U Rm (KsT key kO) key (Or.inl rfl)
      domain hs hL off 0 Wf hW hW64 JRootT.run ApS fI opsI fO opsO N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun a' => runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a')) hIn hOut s a)
      (hn (.inl s) a)) (fun k j hj => ?_) (fun k j hj => ?_)
  · by_cases hb : j = .bind
    · subst hb
      exact pfx_trI Stp ℓ (hTb k a) (hn (.inr (k, .bind)) a)
    · exact pfx_trI Stp ℓ (hRun k j hj hb) (hn (.inr (k, j)) a)
  · refine pfx_trI Stp ℓ ?_ (hn (.inr (k, j)) a)
    rcases j with _ | _ | _ | _ | _ | _ | _ | _
    all_goals first
      | exact absurd hj (by decide)
      | exact hTt k _ a hj

end Asm

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: the empty list is a prefix of every list (the gated heads at a failing gate). -/
theorem fxHdG_nil (l : List Op) : ([] : List Op) <+: l := List.nil_prefix

/-- **Failure fixture**: a one-item list is not a prefix of `[]`. -/
theorem fxPfx_fail : ¬ ([Op.squeeze] <+: ([] : List Op)) := by
  intro h
  exact List.cons_ne_nil _ _ (List.prefix_nil.mp h)

/-- The component's non-vacuity (gate convention): the empty heads are a prefix of the record's; a one-item list is
not a prefix of the empty record, so the prefix fact is load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises l := l = [Op.squeeze]
  honestAccepts l := ([] : List Op) <+: l ∧ ¬ (l <+: ([] : List Op))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.squeeze], rfl, fxHdG_nil _, fxPfx_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HpfxTJ
