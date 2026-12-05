/-
D102 step 7, lane J7 closure, the FINAL ASSEMBLY OVER A FOUR-CUT FAMILY (FINDING 12, ruled option (a)): `FinJH.jrun_JH`'s
twin with the blocks given as a `BlkInst4` family read at the oracle (`atG`). `FinJH.lean` stays as gated.

`FinJH.jrun_JH` reads the slots' event `evSc` at a G-independent `BlkInst`, while the slots' cover (`WinCvS.scCover`,
`CBKindJ.cbSc_cover4`) holds at the four-cut instance `(jcAt4H b4 fH G).atG … G`, whose `F` reads the fourth cut of
`G`'s log. Here every per-block event that reads `F` or `csX` is taken at `jb4At … G := fun k => (b4 k).atG … G`;
`BSat`, `BIO`, `BAcc`, the bridge and J's relation read neither, so they are taken at the G-independent `jb4Base b4 :=
fun k => (b4 k).base` (`jrelD_b4_iff`, `jcBrHAt_of_base`: definitional at every oracle).

* the composition at ONE oracle (`JcBrHAt`, `JcCsIODAt`, `jcNoEndAt`, `jcCovBAt`, `jcCovIAt`, `jrelD_of_goodAt`,
  `jrelD_of_good5At`): `RelInst.jrelD_of_good` / `CBBind.jrelD_of_good5` with the bridge and the IO claims read at the
  oracle in question only, so the block family may depend on it;
* **`jrun_rel_inst5H4`**: `FinJH.jrun_rel_inst5H` over the four-cut family: windows good at `jb4At … G`, the relation
  and the bridge at `jb4Base`, `hcsIO` the IO claims at `jb4At … G` on accepted runs (the form `CBIO.cbHcsIOW` gives:
  item (E)); **`jcCsIO4_run`**: that form from `CBIO.cbHcsIOW` with block `k`'s prover the run prover projected by `f k`
  (`hlogA` discharged by `CBIO.cbW_runLog`);
* **`haccJH4`**: the covers with ONE acceptance premise each (the duplicate `RunAcc` of `FinJH.haccJH` dropped), the
  slots' cover `hcSc` in `CBKindJ.cbSc_cover4`'s event form;
* **`jrun_JH4`**: THE J STATEMENT at `verifyReceiptH` / `entryAt`, over the four-cut family;
* `cbA_assoc`, `cbA_jcProver`: the run prover projected to block `k` (`(runP Adv vOC).bind (ret ∘ f)`, closure B's
  `hrun` / `hlog` immediate) IS `BrVJ.jcBrV`'s `jcProver Adv (fun segs => (vOC segs).bind (ret ∘ f))` (`hbiA`).

No premise carries a conclusion; against `FinJH.jrun_JH` the family `bi` becomes `b4`, `hcsIO` is read at the oracle,
`hcSc` at the four-cut instance, and the four duplicate acceptance premises are dropped. Non-vacuity
(`nonVacuitySpec`, `nonVacuity`): `cbA_assoc` evaluated at a one-query computation (`fxAssoc`), the 213 windows, the
deployed entry at every oracle (`WireVerifyH.fxAt_some`), the bound's engine at `RelInstR`'s fixture (an event member at
`RunFS.tfH`, evaluated bound `19/64 < 1`); failure fixtures: no constant transcript is the deployed start at every oracle
(`WireVerifyH.fxConst_fail`), and the run prover's log is the adversary's log followed by the replay's, not the
adversary's alone (`fxAssoc_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBIO

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4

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

/-! ## 1. The run prover projected to a block is `BrVJ`'s block prover -/

section Assoc

/-- **Associativity of `OC.bind` against a projection**: the run prover `A.bind v` projected by `f` is `A` followed by
the projected replay. -/
theorem cbA_assoc {I O β α γ : Type} (A : OC I O β) (v : β → OC I O α) (f : α → γ) :
    (A.bind v).bind (fun o => OC.ret (f o)) = A.bind (fun s => (v s).bind (fun o => OC.ret (f o))) := by
  induction A with
  | ret a => rfl
  | ask i c ih => exact congrArg (OC.ask i) (funext ih)

/-- **The twin's block prover is `BrVJ.jcBrV`'s** (its premise `hbiA`): `(runP Adv vOC).bind (ret ∘ f)` is
`jcProver Adv (fun segs => (vOC segs).bind (ret ∘ f))`. -/
theorem cbA_jcProver {L : ℕ} {α γ : Type} (Adv : OC (QB L) Dig (List (List UInt8)))
    (vOC : List (List UInt8) → OC (QB L) Dig α) (f : α → γ) :
    (runP Adv vOC).bind (fun o => OC.ret (f o)) = jcProver Adv (fun segs => (vOC segs).bind (fun o => OC.ret (f o))) :=
  cbA_assoc Adv vOC f

end Assoc

/-! ## 2. The composition at one oracle -/

section At

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)

/-- **The run–block bridge at one oracle** (`BridgeH.Run.JcBrH` is this at every oracle). -/
def JcBrHAt (G : QB L → Dig) : Prop :=
  ∀ (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) k (hk : k < blocks),
    BAcc key domain k (jcAtH (bi k) fH G) G ∧ ∀ ios t', jBlockVerify (liftH G) (jcAtH (bi k) fH G).jp k
      ((bi k).A.run G).2 ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((bi k).A.run G).1.1) = some (ios, t') → ios = (T.blk k hk).recs

/-- **The blocks' IO claims at one oracle** (`BridgeH.Run.JcCsIOD` is this at every oracle). -/
def JcCsIODAt (G : QB L → Dig) : Prop :=
  RunAcc E R B I BT JT l segs G → ∀ k < blocks, ∀ c,
    (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
      ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c

include hU in
/-- `BridgeH.Run.jcNoEndH` at one oracle. -/
theorem jcNoEndAt (G : QB L → Dig) (hBr : JcBrHAt key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G)
    (hacc : RunAcc E R B I BT JT l segs G) (hc : CensusOK E R B I BT JT l segs U ev X G) (k : ℕ) (hk : k < blocks) :
    ¬ evEnd U key domain hs hL k (jcAtH (bi k) fH G) G := by
  intro h1
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨-, hios⟩ := hBr T k hk
  obtain ⟨bga, rs, acc, hw, hnio⟩ := h1
  obtain ⟨ios, t', hv, hin, hout⟩ := jAccW_io key domain (jcAtH (bi k) fH G).jp k (bi k).hdrLen G _ bga rs acc hw
  have hrecs := hios ios t' hv
  obtain ⟨-, -, -, -, hblk⟩ := T.census_spec
  obtain ⟨ti, tO, hrk, hmi, hmo⟩ := hblk k hk
  have hcs := hcsIO hacc k hk
  exact hnio (ioTrue_of_recs U hU ev (X G) (bi k).jp.P k _ (fun c => (hcs c).1) (fun c => (hcs c).2) ti tO
    (hc T _ hmi) (hc T _ hmo) acc ios (hrecs.trans hrk) hin hout)

include hU in
/-- `BridgeH.Run.jcCovB` at one oracle. -/
theorem jcCovBAt (G : QB L → Dig) (hBr : JcBrHAt key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G) (fams : List (ℕ × ℕ))
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (hacc : RunAcc E R B I BT JT l segs G) (hc : CensusOK E R B I BT JT l segs U ev X G) (k : ℕ) (hk : k < blocks)
    (hns : ¬ BSat key domain hs hL (bi k) G) : jcEvB U key domain hs hL fams bi fH k G := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨hba, -⟩ := hBr T k hk
  rcases jblock_cover U key domain hs hL fams hF (hW k) (h24 k) k (jcAtH (bi k) fH G) G hba hns with
    h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact absurd h1 (jcNoEndAt U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO hacc hc k hk)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))

include hU in
/-- `BridgeH.Run.jcCovI` at one oracle. -/
theorem jcCovIAt (G : QB L → Dig) (hBr : JcBrHAt key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G) (fams : List (ℕ × ℕ)) (π : K → GF)
    (ix : Ct × Cw → ℕ) (hacc : RunAcc E R B I BT JT l segs G) (hc : CensusOK E R B I BT JT l segs U ev X G)
    (k : ℕ) (hk : k < blocks) (hnb : ¬ BIO key domain hs hL π ix k (bi k) (X G) G) :
    jcEvB U key domain hs hL fams bi fH k G ∨ evIO U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨hba, -⟩ := hBr T k hk
  rcases jblock_cover_io U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G hba hnb with
    h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (Or.inl h1))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
  · exact absurd h1 (jcNoEndAt U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO hacc hc k hk)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr h1

include hU in
/-- **THE COMPOSITION AT ONE ORACLE** (`RelInst.jrelD_of_good` with the bridge and the IO claims at `G` only). -/
theorem jrelD_of_goodAt (fams : List (ℕ × ℕ)) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (G : QB L → Dig) (hBr : JcBrHAt key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G := by
  have hc : CensusOK E R B I BT JT l segs U ev X G := hg (.inl .census) hacc
  refine ⟨hc, hg (.inl .inS) hacc hc, hg (.inl .outS) hacc hc, fun k hk => ?_, fun k hk => ?_⟩
  · by_contra hns
    rcases jcCovBAt U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO fams hF hW h24 hacc hc k hk hns
      with h | h | h | h | h | h
    · exact (hg (.inr (⟨k, hk⟩, .first))) h
    · exact (hg (.inr (⟨k, hk⟩, .later))) h
    · exact (hg (.inr (⟨k, hk⟩, .m))) h
    · exact (hg (.inr (⟨k, hk⟩, .sc))) h
    · exact (hg (.inr (⟨k, hk⟩, .rel))) h
    · exact (hg (.inr (⟨k, hk⟩, .lk))) h
  · by_contra hnb
    rcases jcCovIAt U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO fams π ix hacc hc k hk hnb
      with (h | h | h | h | h | h) | h
    · exact (hg (.inr (⟨k, hk⟩, .first))) h
    · exact (hg (.inr (⟨k, hk⟩, .later))) h
    · exact (hg (.inr (⟨k, hk⟩, .m))) h
    · exact (hg (.inr (⟨k, hk⟩, .sc))) h
    · exact (hg (.inr (⟨k, hk⟩, .rel))) h
    · exact (hg (.inr (⟨k, hk⟩, .lk))) h
    · exact (hg (.inr (⟨k, hk⟩, .io))) hacc h

include hU in
/-- **The 213 windows' composition at one oracle** (`CBBind.jrelD_of_good5` with the bridge and the IO claims at `G`
only). -/
theorem jrelD_of_good5At (fams : List (ℕ × ℕ)) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop) (lkIn lkOut : (QB L → Dig) → Prop)
    (bnd : ℕ → (QB L → Dig) → Prop) (G : QB L → Dig) (hBr : JcBrHAt key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G :=
  jrelD_of_goodAt U hU key domain hs hL E R B I BT JT l segs ev X bi fH fams InSat OutSat π ix G hBr hcsIO hF hW h24
    hacc (jwGood_of_goodB U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp G
      (jwGoodB_of_good4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut G
        (jwGood4_of_good5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
          G hg)))

end At

/-! ## 3. The four-cut family -/

section Fam

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **The four-cut family at oracle `G`**: block `k` at its fourth cut and J's root bytes read off `G`. -/
def jb4At (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (G : QB L → Dig) :
    (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k) :=
  fun k => (b4 k).atG key domain hs hL G

/-- **The four-cut family's base** (G-independent): for what reads neither `F` nor `csX`. -/
def jb4Base (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k) :=
  fun k => (b4 k).base

variable {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)

/-- **The bridge at the base gives the bridge at the family read at every oracle** (the bridge reads `jp`, `hdrLen`,
`A` only: definitional). -/
theorem jcBrHAt_of_base (hBr : JcBrH key domain E R B I BT JT l segs (jb4Base b4) fH) (G : QB L → Dig) :
    JcBrHAt key domain E R B I BT JT l segs (jb4At key domain hs hL b4 G) fH G :=
  fun T k hk => hBr G T k hk

/-- **J's relation at the family read at `G` is J's relation at the base** (`BSat`, `BIO` read `A`, `Pb`, `Bp`,
`xtE` only: definitional). -/
theorem jrelD_b4_iff (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (G : QB L → Dig) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X (jb4At key domain hs hL b4 G) InSat OutSat π ix G
      ↔ JRelD U key domain hs hL E R B I BT JT l segs ev X (jb4Base b4) InSat OutSat π ix G :=
  Iff.rfl

/-- **The IO claims over the four-cut family** (`hcsIO` of the twin; the form `CBIO.cbHcsIOW` concludes): on every
accepted run, block `k`'s IO claims at its fourth cut read off `G` are `ioSem` of `X G`. -/
def JcCsIO4 : Prop :=
  ∀ G, JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X (jb4At key domain hs hL b4 G) G


/-- **Item (E): the twin's `hcsIO` from closure B's `CBIO.cbHcsIOW`**, with block `k`'s prover the window prover `W`
(at assembly `runP Adv vOCJs`) projected by `f k` (so `cbHcsIOW`'s `hlogA` holds by `cbW_runLog`, and its `hopsA` is
about the projection of `W`'s result). Remaining premises: `hA` (the instance's prover, a definition), `hopsA`,
`hjpos`, `hcs` (instance data). -/
theorem jcCsIO4_run {SrcC' FP' InSeg OutSeg Blk WideClaims JointProof : Type} {key : Option Dig}
    {domain : List UInt8}
    {E : (QB L → Dig) → Entry (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC' × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC' FP'} {tags : Role → MTag} {cfg : BlockCfg} {fH' : (HIn → Dig) → SrcC' → FirstBlock FP'}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {α : Type} (W : OC (QB L) Dig α)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (f : ℕ → α → JOut)
    (hA : ∀ k, (b4 k).A = W.bind (fun o => OC.ret (f k o)))
    (hopsA : ∀ G (T : JTrace E R I JT J tags cfg (fH' (liftH G)) l segs G), ∀ k < ZK60.J.blocks,
      ∃ rest : List Op, (f k (W.run G)).1.1 = Rt.preOps mS T k ++ rest)
    (hjpos : ∀ k, (b4 k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (b4 k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ)) :
    JcCsIO4 U key domain hs hL E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH' (liftH G))) JT l segs ev
      (jcXW xJ (absOfC (chainEncB key domain hs L hL)) W E R segs) b4 :=
  cbHcsIOW U ev xJ hs hL Rt mS W b4 (fun k G => by rw [hA k]; exact cbW_runLog W (f k) G)
    (fun G T k hk => by
      obtain ⟨rest, h⟩ := hopsA G T k hk
      exact ⟨rest, by rw [hA k, cbW_run]; exact h⟩)
    hjpos csAH4 hcs

end Fam

/-! ## 4. The engine over the four-cut family, at the deployed verifier -/

section Inst

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's run soundness at an entry computed at the oracle, over a four-cut family** (`FinJH.jrun_rel_inst5H`'s twin):
windows good at `jb4At … G`, the relation and the bridge at `jb4Base b4`, the IO claims read at the oracle. -/
theorem jrun_rel_inst5H4 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB)) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    {ι It α : Type} (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (Wd : Wins JWin5 ι It (QB L) Dig α)
    (εmax : ℝ≥0∞) (hF : ∀ c τ it, eF Wd c τ it ≤ εmax)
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
    (chs : α → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap Stp.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen Stp (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (vOC : List (List UInt8) → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    (rep : (QB L → Dig) → List (ι × List It)) (hℓr : ∀ G, ∀ q ∈ rep G, (q.2.flatMap Stp.items).length ≤ ℓ)
    (Xp : (QB L → Dig) → Finset ℕ) (nX : ℕ) (hX : ∀ G, (Xp G).card ≤ nX)
    (hpos : ∀ G t e, ((vOC (Adv.run G)).runLog G).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ Xp G
      ∨ RepAt C Stp G (rep G) ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2.take t) e.1)
    (hrep : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst)
    (Bv : ℝ≥0∞) (hB : ∀ G : QB L → Dig, vTotF C Stp Wd G [] (rep G ++ chs ((Adv.bind vOC).run G)) ≤ Bv)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (bnd : ℕ → (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G)
      (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X b4)
    (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G → Ev w G ∨ Xw w G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V eH (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) :=
  (RelInst.prH_rel_le (fun G : QB L → Dig => verifyReceiptH (liftH G) V eH (Adv.run G) = some ())
      (JRelD U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        (jb4Base b4) InSat OutSat π ix)
      (fun w G => jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G)
      (fun G hv hg => (jrelD_b4_iff U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X b4 InSat OutSat π ix G).mp
        (jrelD_of_good5At U hU key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
          (fun G => Adv.run G) ev X (jb4At key domain hs hL b4 G) fH fams InSat OutSat π ix hlp lkIn lkOut bnd G
          (jcBrHAt_of_base key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
            (fun G => Adv.run G) b4 fH hBr G)
          (hcsIO G) hFm hW h24 (verifyReceiptH_adapt V eH Ic (fun G => Adv.run G) G hv) hg))).trans
    (run_sound_coverR C Stp Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX
      hpos hrep Bv hB (fun G => verifyReceiptH (liftH G) V eH (Adv.run G) = some ())
      (fun w G => jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G)
      Ev Xw hEv
      (fun w G h hg => hacc w G (verifyReceiptH_adapt V eH Ic (fun G => Adv.run G) G h) hg))

/-- **THE COVERS AT J OVER THE FOUR-CUT FAMILY, entry computed at the oracle** (`FinJH.haccJH`'s twin): one acceptance
premise per cover (audit note N1: the duplicate `RunAcc` dropped); block events at `jcAtH (jb4At … G k) fH G`, the
slots' event at `(jcAt4H (b4 k) fH G).atG … G` (`CBKindJ.cbSc_cover4`'s form, the same instance by `rfl`). -/
theorem haccJH4 (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB)) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ CensusOK (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      Ev (.inl .census) G ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G → lkIn G →
      Ev (.inl .inLk) G ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G → Ev (.inl .inSd) G ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G → lkOut G →
      Ev (.inl .outLk) G ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G → Ev (.inl .outSd) G ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G,
      RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ bndOf Ev k.1 G →
      Ev (.inr (k, .first)) G ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G,
      RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      Ev (.inr (k, .later)) G ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      Ev (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      Ev (.inr (k, .sc)) G ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G,
      RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      Ev (.inr (k, .rel)) G ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      Ev (.inr (k, .lk)) G ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      Ev (.inr (k, .io)) G ∨ Xw (.inr (k, .io)) G) :
    ∀ w G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) w G → Ev w G ∨ Xw w G := by
  intro w G hA hg
  rcases w with s | ⟨k, j⟩
  · cases s with
    | census => exact hcCen G hA (Classical.not_imp.mp hg).2
    | inLk => exact hcInLk G hA (not_not.mp hg).2
    | inSd =>
      have h' := not_not.mp hg
      exact hcInSd G hA h'.1.2.1 h'.1.2.2 h'.2
    | outLk => exact hcOutLk G hA (not_not.mp hg).2
    | outSd =>
      have h' := not_not.mp hg
      exact hcOutSd G hA h'.1.2.1 h'.1.2.2 h'.2
  · cases j with
    | first =>
      have h' := cb5_first_cover U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) G k
        hg
      exact hcFirst k G hA h'.1 h'.2
    | bind =>
      exact bindJ_cover U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut Ev Xw G k hg
    | later => exact hcLater k G hA (not_not.mp hg)
    | m => exact hcM k G hA (not_not.mp hg)
    | sc => exact hcSc k G hA (not_not.mp hg)
    | rel => exact hcRel k G hA hg
    | lk =>
      have h' := not_not.mp hg
      exact hcLk k G hA h'.1 h'.2
    | io =>
      have h' := Classical.not_imp.mp hg
      exact hcIO k G hA (not_not.mp h'.2)

/-- **J'S RUN SOUNDNESS AT THE DEPLOYED RECEIPT VERIFIER OVER THE FOUR-CUT FAMILY** (`verifyReceiptH` at `entryAt base
domain key hw s`; `FinJH.jrun_JH`'s twin, FINDING 12 option (a)): `jrun_rel_inst5H4` at J's oracle replay `vOCJs`
(budget `bVJ`), `56` counted positions from `hposN`, `εmax := max (sumRB ε) (sumT ε)` (`CBForest.hF_JB`), the event
family `evWin`, the split `bndOf`, the covers `haccJH4`. Every remaining input is named. -/
theorem jrun_JH4 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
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
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .census) G
        ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * max (sumRB ε) (sumT ε) + ((56 : ℕ) : ℝ≥0∞) * max (sumRB ε) (sumT ε) + Bv
        + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
        + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig + ∑ w, prH (Xw w) :=
  jrun_rel_inst5H4 U hU key domain hs hL V (entryAt base domain key hw s) Ic C Stp Wd (max (sumRB ε) (sumT ε))
    (hF_JB Wd cR cT hRT hroot ε he hdis) hround hstab hcov chs hwin ℓ hℓ nV hnV Adv qa hA
    (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) (bVJ hdr p V J nB cfg F)
    (vOCJs_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) rep hℓr
    (XpOf C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN) 56
    (hpos_of_posN C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN).1
    (hpos_of_posN C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN).2
    hrep Bv hB ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
    (bndOf (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)) hBr hcsIO
    (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
    (fun w G h => evWin_hEv C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs w G h)
    (haccJH4 U key domain hs hL V (entryAt base domain key hw s) Ic Adv ev X fams b4 fH InSat OutSat π ix hlp lkIn
      lkOut (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
      hcCen hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO)

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- **The associativity at a one-query computation**: the projected run prover and the projected replay agree, and
both ask the one query and return the projection of the answer. -/
theorem fxAssoc :
    (((OC.ask () (fun b : Bool => OC.ret b)).bind (fun b => OC.ret !b)).bind (fun o => OC.ret (o && true))).runLog
        (fun _ => true)
      = (false, [((), true)])
    ∧ ((OC.ask () (fun b : Bool => OC.ret b)).bind (fun b => OC.ret !b)).bind (fun o => OC.ret (o && true))
      = (OC.ask () (fun b : Bool => OC.ret b)).bind (fun s => (OC.ret !s).bind (fun o => OC.ret (o && true))) :=
  ⟨rfl, cbA_assoc _ _ _⟩

/-- **Failure fixture**: the run prover's log is the adversary's log FOLLOWED by the replay's; with a replay that asks
once more, it is not the adversary's log alone (closure B's `hlog` is about the run prover, not the adversary). -/
theorem fxAssoc_fail :
    (((OC.ask () (fun b : Bool => OC.ret b)).bind (fun _ => OC.ask () (fun b : Bool => OC.ret b))).runLog
        (fun _ => true)).2
      ≠ ((OC.ask () (fun b : Bool => OC.ret b)).runLog (fun _ => true)).2 := by
  decide

/-- The component's non-vacuity (gate convention): the associativity at a one-query computation and its failure
fixture; the 213 windows; the entry computed at the oracle carries the deployed start at every oracle and no constant
transcript does (`WireVerifyH`'s fixtures); the bound's engine at `RelInstR`'s fixture (an event member at
`RunFS.tfH`, evaluated bound `19/64 < 1`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := Fintype.card JWin5 = 213
    ∧ ((((OC.ask () (fun b : Bool => OC.ret b)).bind (fun b => OC.ret !b)).bind (fun o => OC.ret (o && true))).runLog
        (fun _ => true) = (false, [((), true)]))
    ∧ (((OC.ask () (fun b : Bool => OC.ret b)).bind (fun _ => OC.ask () (fun b : Bool => OC.ret b))).runLog
        (fun _ => true)).2 ≠ ((OC.ask () (fun b : Bool => OC.ret b)).runLog (fun _ => true)).2
    ∧ (∀ (base : Entry (Layout Unit)) (H' : HIn → Dig),
      (entryAt base [] none id fxStmtW H').transcript = some (ZK60.ProtocolClassify.clsStart [] none id H' fxStmtW))
    ∧ (∀ t : Tr, ¬ ∀ d : Dig, t = ZK60.ProtocolClassify.clsStart [] none id (fun _ => d) fxStmtW)
    ∧ (True ∧ ¬ ∀ w, ¬ fxEvR w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, WinRun.wv_hF, jwin5_card, fxAssoc.1, fxAssoc_fail, fxAt_some, fxConst_fail, fxCoverR_member,
    fxCoverR_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4
