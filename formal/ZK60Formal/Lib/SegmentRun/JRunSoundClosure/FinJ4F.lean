/-
D102 step 7, lane J7 closure (coordinator ruling 12:40:27Z on closure B's FINDING 14): **`FinJ4.jrun_JH4`'s twin with
the run prover over the twin single pass `VSingF.vOCJsF`**, whose output also carries every block's final operations and
the operations after the last block, so OUT-C's windows can read them. `FinJ4.lean` stays as gated.

* port lemmas (generic): `posN_port`, `hrep_port` (`hposN` / `hrep` stated at one replay's log hold at any replay with
  the same log at every oracle); `wF` (a window family on outputs `α` read on outputs `β` through `f : β → α`),
  `runF_proj`, **`evWin_port`** (`evWin` at `A.bind (ret ∘ f)` with `Wd`, `chs` IS `evWin` at `A` with `wF f Wd`,
  `chs ∘ f`), **`evWin_portJ`** (at J: every window event stated at `runP Adv vOCJs` with windows on `vOCJs`'s
  outputs is the event at `runP Adv vOCJsF` with those windows read through `Prod.fst`);
* **`jrun_JH4F`**: THE J STATEMENT with run prover `runP Adv vOCJsF` and the window family `Wd` / listing `chs` on the
  extended outputs; `hposN` and `hrep` stay stated at `vOCJs`'s log (ported by `VLogF.vOCJsF_log`), the bound is
  `FinJ4.jrun_JH4`'s with `bVJ` (`VLogF.vOCJsF_bounded`).

No premise carries a conclusion; against `jrun_JH4` only the output type of `Wd` / `chs` and the run prover in the
window events change. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `wF` keeps a window's heads under the projection
(`fxWF_heads`); failure fixture `fxWF_ne`: a window reading the second component sees a different list.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VLogF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock Role BlockCfg)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt prH_mono)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (wvW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv (jcProver)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD jwGood iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstB (jwGood_of_goodB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (run_sound_coverR fxEvR fxCoverR_member fxCoverR_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4 jwGoodB_of_good4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5 jwGood5 jwin5_card cb5_first_cover jwGood4_of_good5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ sgJ sumRB sumT hF_JB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JChainD jcEvB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW cbHcsIOW cbW_runLog cbW_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs bVJ vOCJs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH verifyReceiptH_adapt fxAt_some
  fxConst_fail fxStmtW)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin evWin_hEv bndOf bindJ_cover)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4 haccJH4 jrun_rel_inst5H4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_assoc vOCJsF_log vOCJsF_bounded runPF_proj runPF_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH)

/-! ## 1. Ports through the log equality -/

section Port

variable {ι It W α β : Type} {L : ℕ}

/-- **`hposN` ports to any replay with the same log at every oracle.** -/
theorem posN_port (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (rep : (QB L → Dig) → List (ι × List It)) (n : ℕ)
    (Adv : OC (QB L) Dig (List (List UInt8))) (vOC : List (List UInt8) → OC (QB L) Dig α)
    (vOCF : List (List UInt8) → OC (QB L) Dig β)
    (hlog : ∀ G segs, ((vOCF segs).runLog G).2 = ((vOC segs).runLog G).2)
    (h : ∀ G, PosN C Stp G (rep G) n (Adv.runLog G).2 ((vOC (Adv.run G)).runLog G).2) :
    ∀ G, PosN C Stp G (rep G) n (Adv.runLog G).2 ((vOCF (Adv.run G)).runLog G).2 := fun G => by
  rw [hlog]
  exact h G

/-- **`hrep` ports to any replay with the same log at every oracle.** -/
theorem hrep_port (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (rep : (QB L → Dig) → List (ι × List It))
    (Adv : OC (QB L) Dig (List (List UInt8))) (vOC : List (List UInt8) → OC (QB L) Dig α)
    (vOCF : List (List UInt8) → OC (QB L) Dig β)
    (hlog : ∀ G segs, ((vOCF segs).runLog G).2 = ((vOC segs).runLog G).2)
    (h : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst) :
    ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOCF (Adv.run G)).runLog G).2).map Prod.fst := fun G => by
  rw [hlog]
  exact h G

/-- **A window family read through `f`**: the same roots, ranges, states, starts and errors; the heads of `f o`. -/
def wF {Q D : Type} (f : β → α) (Wd : Wins W ι It Q D α) : Wins W ι It Q D β where
  root := Wd.root
  inW := Wd.inW
  St := Wd.St
  s := Wd.s
  heads w o := Wd.heads w (f o)
  e := Wd.e

/-- The run with the forest after a projected prover is the run with the projected listing. -/
theorem runF_proj {Q D : Type} (C : ChainEncF ι It Q D) (Stp : Steps It) (A : OC Q D β) (f : β → α)
    (chs : α → List (ι × List It)) :
    runF C Stp (A.bind fun o => OC.ret (f o)) chs = runF C Stp A (fun o => chs (f o)) := by
  unfold runF
  rw [ocBind_assoc]
  rfl

/-- **THE WINDOW EVENT PORTS THROUGH A PROJECTION**: at `A.bind (ret ∘ f)` with `Wd`, `chs` it IS the event at `A`
with `wF f Wd`, `chs ∘ f`. -/
theorem evWin_port {Q D : Type} (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (A : OC Q D β)
    (f : β → α) (chs : α → List (ι × List It)) (w : W) (G : Q → D) :
    evWin C Stp Wd (A.bind fun o => OC.ret (f o)) chs w G ↔ evWin C Stp (wF f Wd) A (fun o => chs (f o)) w G := by
  unfold evWin
  rw [runF_proj, OC.run_bind]
  exact Iff.rfl

end Port

/-! ## 2. The twin at `vOCJsF` -/

section Inst

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **Every window event at `runP Adv vOCJs` is the event at `runP Adv vOCJsF` with the windows read through
`Prod.fst`** (closure B's, the tower lane's and the later lane's gated covers port by this rewrite). -/
theorem evWin_portJ {ι It : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (cx0 : IncCtx)
    (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) (o0 : JOut)
    (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Wd : Wins JWin5 ι It (QB L) Dig (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (chs : (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) → List (ι × List It))
    (Adv : OC (QB L) Dig (List (List UInt8))) (w : JWin5) (G : QB L → Dig) :
    evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs w G
      ↔ evWin C Stp (wF Prod.fst Wd) (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))
        (fun o => chs o.1) w G := by
  rw [← runPF_proj]
  exact evWin_port C Stp Wd _ Prod.fst chs w G

/-- **J'S RUN SOUNDNESS OVER THE TWIN SINGLE PASS** (`FinJ4.jrun_JH4`'s twin, ruling 12:40:27Z): run prover
`runP Adv vOCJsF`, the window family and listing on its extended outputs; `hposN`, `hrep` at `vOCJs`'s log. -/
theorem jrun_JH4F (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    -- the installed record's oracle-replay components
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    -- the forest data
    {ι It : Type} [DecidableEq ι] (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Wd : Wins JWin5 ι It (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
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
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List It))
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
      vTotF C Stp Wd G [] (rep G ++ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G))
        ≤ Bv)
    -- J's relation's data: the four-cut family
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    -- the bridge (at the base) and the IO claims (at the oracle)
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) ev X b4)
    -- the side events and the per-kind covers (at `Ev := evWin C Stp Wd (runP Adv vOCJs …) chs`)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .census) G
        ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * max (sumRB ε) (sumT ε) + ((56 : ℕ) : ℝ≥0∞) * max (sumRB ε) (sumT ε) + Bv
        + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
        + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig + ∑ w, prH (Xw w) := by
  have hposF := posN_port C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (fun G segs => vOCJsF_log domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 G segs) hposN
  have hrepF := hrep_port C Stp rep Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (fun G segs => vOCJsF_log domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 G segs) hrep
  exact
    jrun_rel_inst5H4 U hU key domain hs hL V (entryAt base domain key hw s) Ic C Stp Wd (max (sumRB ε) (sumT ε))
      (hF_JB Wd cR cT hRT hroot ε he hdis) hround hstab hcov chs hwin ℓ hℓ nV hnV Adv qa hA
      (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) (bVJ hdr p V J nB cfg F)
      (vOCJsF_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) rep hℓr
      (XpOf C Stp rep 56 Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposF) 56
      (hpos_of_posN C Stp rep 56 Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposF).1
      (hpos_of_posN C Stp rep 56 Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposF).2
      hrepF Bv hB ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
      (bndOf (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)) hBr hcsIO
      (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
      (fun w G h => evWin_hEv C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs w G h)
      (haccJH4 U key domain hs hL V (entryAt base domain key hw s) Ic Adv ev X fams b4 fH InSat OutSat π ix hlp lkIn
        lkOut (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
        hcCen hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO)

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's window family on pairs of lists: heads the first list. -/
def fxWd2 : Wins Unit Unit Bool Unit Unit (List Bool) where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ o := o
  e _ _ _ := 0

/-- **Witness**: read through `Prod.fst`, the window's heads are the first component's. -/
theorem fxWF_heads : (wF Prod.fst fxWd2).heads () ([true], [false]) = [true] := rfl

/-- **Failure fixture**: read through `Prod.snd`, the heads differ. -/
theorem fxWF_ne : (wF Prod.snd fxWd2).heads () ([true], [false]) ≠ [true] := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (wF Prod.fst fxWd2).heads () ([true], [false]) = [true]
    ∧ (wF Prod.snd fxWd2).heads () ([true], [false]) ≠ [true]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fxWF_heads, fxWF_ne⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F
