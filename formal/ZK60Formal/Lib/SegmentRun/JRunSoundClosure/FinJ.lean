/-
D102 step 7, lane J7 closure, the FINAL ASSEMBLY SKELETON: **J's run soundness at the installed receipt verifier as an
instance of `CBBind.jrun_rel_inst5` (213 windows)**, with every gated plug-in that does not read the combined window
family plugged in, and every input still owned by another piece of work a NAMED premise in the exact shape its owner
discharges.

Plugged in here (gated):

* the oracle replay `vOC := vOCJs …` (`VInJ.vOCJ` at the installed components, block computation `VInJ.blkOCJ`), its
  budget `hv := VInJ.vOCJ_bounded` (`bV := bVJ …`, the explicit count);
* `Xp` / `nX := 56` / `hX` / `hpos` from ONE named premise `hposN` (`VSing.PosN` with `56` counted positions at every
  oracle) by `VSing.hpos_of_posN` (`Xp := VSing.XpOf …`; `56 = 2·(26 + 2)`, `VSing.nX_J`);
* `εmax := max (CBForest.sumRB ε) (CBForest.sumT ε)` and `hF := CBForest.hF_JB` (ruling (b) on FINDING 9; the roots
  `CBForest.rtJ cR cT`, per-window caps `ε`, run-root segment disjointness `hdis` stay named);
* the event family `Ev := BindEvJ.evWin C Stp Wd (runP Adv vOC) chs` and `hEv := BindEvJ.evWin_hEv`;
* the split predicate `bnd := BindEvJ.bndOf Ev`, and `hacc` at every bind window by `BindEvJ.bindJ_cover`;
* `hacc` at every other window REDUCED to its window's own failure (`CBStW.cb4_lk_cover` / `cb4_sd_cover` for the stage
  windows, `CBBind.cb5_first_cover` for the first rung, J6's block events for the block kinds): the named cover
  premises `hcCen`, `hcInLk`, `hcInSd`, `hcOutLk`, `hcOutSd`, `hcFirst`, `hcLater`, `hcM`, `hcSc`, `hcRel`, `hcLk`,
  `hcIO` below (`haccJ`).

**`jrun_J`**: `Pr[verifyReceipt accepts ∧ ¬ JRelD] ≤ qa·εJ + 56·εJ + Bv + collBound (qa + bVJ + nV) Dig +
collBound (qa + bVJ + nV + 1) Dig + Σ_w Pr[Xw w]` with `εJ = max (sumRB ε) (sumT ε)`.

The named premises (none carries a conclusion: each is an input of `jrun_rel_inst5` or a per-window cover, in the form
its owner proves; the complete list with owners is in the lane record):
* forest data: `C`, `Stp`, `Wd`, `cR`, `cT`, `hRT`, `hroot`, `ε`, `he`, `hdis`, `hround`, `hstab`, `hcov`, `chs`,
  `hwin`, `ℓ`, `hℓ`, `nV`, `hnV`, `Bv`, `hB`;
* the replay listing: `rep`, `hℓr`, `hposN`, `hrep`;
* the bridge `hBr` (FINDING 10) and the IO claims `hcsIO`;
* the twelve per-kind covers.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `Fintype.card JWin5 = 213`, `2·(26 + 2) = 56`, the bound's engine at
`RelInstR`'s fixture (an event member at `RunFS.tfH`, evaluated bound `19/64 < 1`, as `CBBind`), and the split
predicate `bndOf` at the family "the window is block `0`'s bind window" holds at block `0` (`fxBnd0`); failure fixture
`fxBnd1`: it fails at block `1`, so block `1`'s first-rung window is NOT covered by block `0`'s bind event (its own
cover premise `hcFirst` is needed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBForest
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VInJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindEvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock Role BlockCfg)
open ZK60.ProtocolClassify (RtPart RtInc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (wvW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP InstAcc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iE iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (fxEvR fxCoverR_member fxCoverR_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5 jwGood5 jwin5_card jrun_rel_inst5 cb5_first_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ sgJ sumRB sumT hF_JB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JcCsIOD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC jcTermBH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (inB outB gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (vOCJ blkOCJ vOCJ_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin evWin_hEv bndOf bindJ_cover)
open scoped ENNReal

/-! ## 1. The oracle replay and its budget at the installed record -/

section Def

variable {L : ℕ} {PB FPj : Type}

/-- **J's oracle replay** as a function of the adversary's output (`VInJ.vOCJ` with the installed block computation
`VInJ.blkOCJ`). -/
noncomputable def vOCJs (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart)
    (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut) :
    List (List UInt8) → OC (QB L) Dig (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) :=
  fun segs => vOCJ domain key hdr Vi p cx0 V (blkOCJ J V.blockDigest nB d0 tags cfg F) o0 segs

/-- **`bV` at J**: `VInJ.vOCJ_bounded`'s count. -/
def bVJ (hdr : List Op) (p : RtPart) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) : ℕ :=
  1 + (hdr.length + (2 + ((∑ j ∈ Finset.range 4, inB (gIn V) j) + ((2 + (jIncPart p).len)
    + (∑ j ∈ Finset.range blocks, (2 + ((2 + (V.blocksAt j).P.geom.maskPath) * (V.blocksAt j).P.geom.maskChecks
      + (2 + ((16 + jcSlotsB (J j).P 0 (nB j)) + (nB j + (jcTermBH cfg F nB j + (nB j + 0)))))))
    + (2 + ((∑ j ∈ Finset.range 3, outB (gOut V) j) + 0)))))))

theorem vOCJs_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart)
    (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) :
    (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).Bounded (bVJ hdr p V J nB cfg F) :=
  vOCJ_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs

end Def

/-! ## 2. The final assembly -/

section Inst

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **THE COVERS AT J**: `jrun_rel_inst5`'s `hacc` at `bnd := bndOf Ev`, from the bind windows' cover
(`BindEvJ.bindJ_cover`) and twelve per-kind covers, each at its window's own failure. -/
theorem haccJ (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ CensusOK (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      Ev (.inl .census) G ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, InstAcc V Ic (Adv.run G) G → lkIn G → Ev (.inl .inLk) G ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G → Ev (.inl .inSd) G ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, InstAcc V Ic (Adv.run G) G → lkOut G → Ev (.inl .outLk) G ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G → Ev (.inl .outSd) G ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G → ¬ bndOf Ev k.1 G →
      Ev (.inr (k, .first)) G ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evLater key domain k.1 (jcAtH (bi k.1) fH G) G → Ev (.inr (k, .later)) G ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G → Ev (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evSc U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G → Ev (.inr (k, .sc)) G ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G) →
      Ev (.inr (k, .rel)) G ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G → ¬ hlp k.1 G →
      Ev (.inr (k, .lk)) G ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (bi k.1) fH G) (X G) G → Ev (.inr (k, .io)) G ∨ Xw (.inr (k, .io)) G) :
    ∀ w G, InstAcc V Ic (Adv.run G) G →
      ¬ jwGood5 U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) w G → Ev w G ∨ Xw w G := by
  intro w G hA hg
  rcases w with s | ⟨k, j⟩
  · cases s with
    | census =>
      have h' := Classical.not_imp.mp hg
      exact hcCen G hA h'.1 h'.2
    | inLk => exact hcInLk G hA (not_not.mp hg).2
    | inSd =>
      have h' := not_not.mp hg
      exact hcInSd G hA h'.1.1 h'.1.2.1 h'.1.2.2 h'.2
    | outLk => exact hcOutLk G hA (not_not.mp hg).2
    | outSd =>
      have h' := not_not.mp hg
      exact hcOutSd G hA h'.1.1 h'.1.2.1 h'.1.2.2 h'.2
  · cases j with
    | first =>
      have h' := cb5_first_cover U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) G k hg
      exact hcFirst k G hA h'.1 h'.2
    | bind =>
      exact bindJ_cover U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut Ev Xw G k hg
    | later => exact hcLater k G hA (not_not.mp hg)
    | m => exact hcM k G hA (not_not.mp hg)
    | sc => exact hcSc k G hA (not_not.mp hg)
    | rel => exact hcRel k G hA hg
    | lk =>
      have h' := not_not.mp hg
      exact hcLk k G hA h'.1 h'.2
    | io =>
      have h' := Classical.not_imp.mp hg
      exact hcIO k G hA h'.1 (not_not.mp h'.2)

/-- **J'S RUN SOUNDNESS AT THE INSTALLED RECEIPT VERIFIER, the final assembly skeleton**: `CBBind.jrun_rel_inst5` at
J's oracle replay `vOCJs` (budget `bVJ`), `56` counted positions from `hposN`, `εmax := max (sumRB ε) (sumT ε)`
(`CBForest.hF_JB`), the event family `evWin`, the split `bndOf`, the covers `haccJ`. Every remaining input is named. -/
theorem jrun_J (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    -- the installed record's oracle-replay components
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    -- the forest data
    {ι It : Type} [DecidableEq ι] (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Wd : Wins JWin5 ι It (QB L) Dig (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (cR cT : ι) (hRT : cR ≠ cT) (hroot : ∀ w, Wd.root w = rtJ cR cT w) (ε : JWin5 → ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ ε w)
    (hdis : ∀ (τ : List (It × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJ w = some a →
      sgJ w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List Dig),
          (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)))
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap Stp.items))
    (chs : (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap Stp.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen Stp (chs o) ≤ nV)
    -- the adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    -- the replay listing
    (rep : (QB L → Dig) → List (ι × List It)) (hℓr : ∀ G, ∀ q ∈ rep G, (q.2.flatMap Stp.items).length ≤ ℓ)
    (hposN : ∀ G, PosN C Stp G (rep G) 56 (Adv.runLog G).2
      ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2
        ++ ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (Bv : ℝ≥0∞) (hB : ∀ G : QB L → Dig,
      vTotF C Stp Wd G [] (rep G ++ chs ((Adv.bind (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G))
        ≤ Bv)
    -- J's relation's data
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    -- the bridge and the IO claims
    (hBr : JcBrH key domain (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    -- the side events and the per-kind covers (at `Ev := evWin C Stp Wd (runP Adv vOCJs …) chs`)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ CensusOK (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .census) G
        ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, InstAcc V Ic (Adv.run G) G → lkIn G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, InstAcc V Ic (Adv.run G) G → lkOut G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G →
      ¬ bndOf (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evLater key domain k.1 (jcAtH (bi k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evSc U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G → ¬ hlp k.1 G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, InstAcc V Ic (Adv.run G) G →
      RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (bi k.1) fH G) (X G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * max (sumRB ε) (sumT ε) + ((56 : ℕ) : ℝ≥0∞) * max (sumRB ε) (sumT ε) + Bv
        + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
        + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig + ∑ w, prH (Xw w) :=
  jrun_rel_inst5 U hU key domain hs hL V Ic C Stp Wd (max (sumRB ε) (sumT ε))
    (hF_JB Wd cR cT hRT hroot ε he hdis) hround hstab hcov chs hwin ℓ hℓ nV hnV Adv qa hA
    (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) (bVJ hdr p V J nB cfg F)
    (vOCJs_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) rep hℓr
    (XpOf C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN) 56
    (hpos_of_posN C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN).1
    (hpos_of_posN C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN).2
    hrep Bv hB ev X fams hFm hW h24 bi fH InSat OutSat π ix hlp lkIn lkOut
    (bndOf (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)) hBr hcsIO
    (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
    (fun w G h => evWin_hEv C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs w G h)
    (haccJ U key domain hs hL V Ic Adv ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
      (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
      hcCen hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO)

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The bind-window family of block `0`. -/
def fxEv0 : JWin5 → (QB 64 → Dig) → Prop := fun w _ => w = .inr (⟨0, by decide⟩, .bind)

/-- **The split predicate holds at block `0`** for block `0`'s bind-window family. -/
theorem fxBnd0 (G : QB 64 → Dig) : bndOf fxEv0 0 G := ⟨by decide, rfl⟩

/-- **Failure fixture**: the same family's split predicate FAILS at block `1`, so block `1`'s first-rung window is not
covered by block `0`'s bind event (its own cover `hcFirst` is needed). -/
theorem fxBnd1 (G : QB 64 → Dig) : ¬ bndOf fxEv0 1 G := by
  rintro ⟨_, h⟩
  exact Nat.one_ne_zero (congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).1)

/-- The component's non-vacuity (gate convention): the 213 windows, the 56 counted positions, the split predicate at
block `0` and its failure at block `1`, the bound's engine at `RelInstR`'s fixture (an event member at `RunFS.tfH`,
evaluated bound `19/64 < 1`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := Fintype.card JWin5 = 213 ∧ 2 * (blocks + 2) = 56
    ∧ (∀ G : QB 64 → Dig, bndOf fxEv0 0 G ∧ ¬ bndOf fxEv0 1 G)
    ∧ (True ∧ ¬ ∀ w, ¬ fxEvR w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, WinRun.wv_hF, jwin5_card, rfl, fun G => ⟨fxBnd0 G, fxBnd1 G⟩, fxCoverR_member, fxCoverR_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ
