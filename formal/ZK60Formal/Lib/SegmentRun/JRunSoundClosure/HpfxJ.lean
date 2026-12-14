/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), item 1: **the bundle's `hpfx` at `wdBJ`**, every listed chain of
`CBFor2.chsW wdBJ` an item prefix of the replay listing `repJ` with the run chain `CBChs.runHd` of the run's operations
cut at `ℓ` (`ChsJ.trI`), and the tower chains `hTf k` cut at `ℓ`.

* `gRec` (the recorded `JOut`s kept when `RunOpsJ.RecOK` holds, else none), `gRec_ok` (it always holds for the kept
  record), `gRec_eq` (on an output with the property, the record itself): the block windows read
  `fKJ k a := joAt o0 (gRec … a) k`, so the property is true of EVERY output and the window lemmas need no run;
* **`wdBJ_hpfx`**: for every output `a`, every chain of `chsW wdBJ a` has its items a prefix of a replay chain's at its
  root: the stage windows (IN-C's guarded single steps, `ChsJ.inHd_run`; OUT-C's, `ChsJ.outHd_run`; census none),
  the run-root block kinds (`RunHdJ.headsRB_run`), the bind (`hTb`), the rungs (`hTt`), each within `ℓ` items.

At `vOCJsF`'s outputs `gRec … a = a.1.1` (`RunOpsJ.vOCJsF_rec`, `gRec_eq`), so the block windows read the pass's own
`JOut`s; the bundle's `hR_hd G` is `trI S ℓ (runHd … ((Adv.bind vOCJsF …).run G).2.2)`.

Named premises (none carrying a conclusion): the record property `RecOK` at the kept record (by `gRec_ok`), `o0`'s
header length not the block's, the profile's sources and block parameters those of the pass's `J k`, `S = 23`, the
own-range rule premise `hWr` (`CBRun.wRun_hWr` at J), `off key = 0`, IN-C's operations a well-stepped prefix of the
run's (`ChsJ.gSq` with `CBStg.cbIn_hok` at J), OUT-C's operations the run's, the bind's heads below the run chain
(`ChsJ.gHdG`), the rungs' heads below `hTf k`, the roots (`WdOkJ.wdBJ_root`) and the heads within `ℓ` (`WinOK.hh`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `gRec` keeps a record with the property (`fxRec_keep`); failure fixture
`fxRec_drop`: a record without it is dropped to none. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChsJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HpfxJ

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

/-! ## 1. The kept record -/

section Rec

open Classical in
/-- **The kept record**: the recorded `JOut`s when `RecOK` holds against the run's operations, else none. -/
noncomputable def gRec (P : ℕ → Core → List Op) (o0 : JOut) (js : List JOut) (ops : List Op) : List JOut :=
  if RecOK P o0 js ops then js else []

theorem gRec_ok (P : ℕ → Core → List Op) (o0 : JOut) (js : List JOut) (ops : List Op) :
    RecOK P o0 (gRec P o0 js ops) ops := by
  classical
  unfold gRec
  split_ifs with h
  · exact h
  · exact recOK_nil ops

theorem gRec_eq (P : ℕ → Core → List Op) (o0 : JOut) (js : List JOut) (ops : List Op) (h : RecOK P o0 js ops) :
    gRec P o0 js ops = js := by
  classical
  unfold gRec
  exact ite_eq_left h

end Rec

/-! ## 2. The block windows at another source type -/

section Gen

open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (headsRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (recOK_at)

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP SrcC' FP' : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI eI : ℕ)

/-- `RunHdJ.own_ops_pre` with the pass's parameters at another source type. -/
theorem own_ops_preG (J' : ℕ → JParams SrcC' FP') (k : ℕ) (jo : JOut)
    (hZ : Link.stpsOps (Zh jo) = jo.1.1) (hS23 : pr.S = 23) (hA : J.srcA = (J' k).srcA) (hH : J.srcH = (J' k).srcH)
    (hP : J.P = (J' k).P) :
    Link.stpsOps (Zh jo ++ ownStps pr jo) = jo.1.1 ++ jcPreOps J' (fun _ => 23) k (jo.2, none) := by
  rw [Link.stpsOps_append, hZ, ownStps, Link.stpsOps_append, Link.stpsOps_opsStps, hA, hH, hP, hS23]
  unfold jcPreOps
  simp only [List.append_assoc]

/-- `RunHdJ.headsRB_run` with the pass's parameters at another source type. -/
theorem headsRB_runG (J' : ℕ → JParams SrcC' FP') (k : ℕ) (o0 : JOut) (js : List JOut) (ops : List Op)
    (hrec : RecOK (fun i c => jcPreOps J' (fun _ => 23) i (c, none)) o0 js ops)
    (ho0 : o0.1.1.length ≠ pr.hdrLen) (hS23 : pr.S = 23) (hA : J.srcA = (J' k).srcA) (hH : J.srcH = (J' k).srcH)
    (hP : J.P = (J' k).P)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k)) :
    headsRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (joAt o0 js k)
      <+: runHd R Ks L kB hk (fun c => Wf (c + o)) ops := by
  classical
  unfold headsRB
  split_ifs with h
  · obtain ⟨⟨hG, hZ, hokZ, -⟩, -⟩ := h
    have hok := ZK60.Lib.SegmentRun.JRunSoundClosure.RunHdJ.okR_hok pr Wf o Zh _ hG hZ hokZ
      (by rw [hS23]; norm_num) hWr
    rcases recOK_at hrec k with e | e
    · exact absurd (by rw [← e]; exact hG.1) ho0
    · refine heads_lp_pfx R Ks L kB hk _ ops _ hok ?_
      rw [own_ops_preG pr Zh J' k _ hZ hS23 hA hH hP]
      exact e
  · exact List.nil_prefix

end Gen

/-! ## 3. `hpfx` at `wdBJ` -/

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

/-- **THE BUNDLE'S `hpfx` AT `wdBJ`**: every listed chain's items are a prefix of a replay chain's at its root, the run
chain being `runHd` of the run's operations cut at `ℓ`. -/
theorem wdBJ_hpfx (Stp : Steps (ItF Rm (KsT key kO) L)) (ℓ : ℕ) (cA cP : JRootT)
    (hA hP' hTf : ℕ → List (ItF Rm (KsT key kO) L)) {FPj : Type} (Jb : ℕ → JParams BlockSrc FPj) (o0 : JOut)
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
    (hTt : ∀ (k : Fin blocks) j a, onT j = true → (gT k j).heads () a <+: hTf k.1)
    (hroot : ∀ w, (wdc).root w = rtJ JRootT.run JRootT.tower w)
    (hn : ∀ w a, (((wdc).heads w a).flatMap Stp.items).length ≤ ℓ) :
    ∀ a, ∀ q ∈ chsW (wdc) a, ∃ r ∈ repJ JRootT.run JRootT.tower cA cP
        (trI Stp ℓ (runHd Rm (KsT key kO) L key (Or.inl rfl) (fun c => Wf (c + 0)) (rops a)))
        (fun k => trI Stp ℓ (hTf k)) hA hP' blocks,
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
  refine wdB_hpfx _ _ hi Stp JRootT.run JRootT.tower cA cP _ (fun k => trI Stp ℓ (hTf k)) hA hP' a hroot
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

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (fxJo fxRec_ok fxRec_fail)

/-- **`gRec` keeps a record with the property.** -/
theorem fxRec_keep : gRec (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo]
    [Op.squeeze, Op.squeeze, Op.squeeze] = [fxJo] :=
  gRec_eq _ _ _ _ fxRec_ok

/-- **Failure fixture**: a record without the property is dropped. -/
theorem fxRec_drop : gRec (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo] [Op.squeeze] = [] := by
  classical
  unfold gRec
  exact ite_eq_right fxRec_fail

/-- The component's non-vacuity (gate convention): the kept record is the pass's when the property holds, none
otherwise. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := ops = [Op.squeeze, Op.squeeze, Op.squeeze]
  honestAccepts ops := gRec (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo] ops = [fxJo]
    ∧ gRec (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo] [Op.squeeze] = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.squeeze, Op.squeeze, Op.squeeze], rfl, fxRec_keep, fxRec_drop⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HpfxJ
