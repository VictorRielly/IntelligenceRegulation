/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, layer E (part 3): **`hcFirst`
at one block at the generic column extractor, with the bind window's heads at ANY whole-step parse `Z` of the run
through `M`** (ruling J7-24 (a)).

* **`hcFirst_jBXZ`**: `BatRD.hcFirst_jBX` (the generic-extractor twin of `BatDoomG.hcFirst_jBG`, first rung
  `BatRJ.jfJLG cxr`) with `hbh : BatZB.BindHdZ …` in place of `FirstCtAsm.BindHd …`; the bind's reading prefix from
  `BatZB.rdJ_forest_takeZ` (as `BatZD.hcFirst_jBGZ` does for v1). Same conclusion.

`BindHd` fails at the shared rule for blocks `k ≥ 1` (FINDING J7-24, `WinSWf.h1ok_false`); `BindHdZ` holds there
(`BatZJ.zJ_ok`), and `BatZB.bindHdZ_of` turns `BindHd` into `BindHdZ` at block `0`. Named premises: `hcFirst_jBX`'s
with `BindHdZ` (none carrying a conclusion). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the shared
rule and has the header's operations; failure control: the unit-step form does not parse).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRD
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSD

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role Shp FirstBlock NIt NItB)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (VxJG VxAJG VxHJG vxJG_lift vxJG_roleSplit vxLogG_run datLogG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG not_src_xOfJPG hrd_jBG)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSt (runF_log_proj)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (XwF GdLen BindHd MsgIn)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape hdShape_hhd)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtDead (BindDoom CtFactsR ctCoverJ)
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG evFirstG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (jAccC_of_WG clJC_runC)
open scoped ENNReal

open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRD (bindDoom_stX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ rdJ_forest_takeZ)

/-! ## `hcFirst` at one block, the bind window at a whole-step parse -/

section Fam

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable (cxr : Role → ColEx L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (a₁ a₂ : ℕ)
  (kk : Option Dig)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
variable (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp) (nA nH dA dH : ℕ) (pos : Fin (2 ^ sh.codeLog) → ℕ)
  (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log with J's positional statement reader (`FirstCtSt`'s instance). -/
local notation "jB" => jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk
  (xOfJP key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr key domain off bi.hdrLen)) bi.A
  (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows coef bi.jp.P xW2

local notation "Rn" => runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
local notation "Ef" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sj" => stepsF R Ks L off Wf hW hW64
local notation "Tk" => toTE (toTFK R Ks L off)

variable {W α : Type}

/-- **`hcFirst` AT BLOCK `k` AT ANY LATER CHAIN** (the twin of `FirstCtAsm.hcFirst_jB` with `Bad` read as `evFirstG LC`;
`FinJ4.jrun_JH4`'s shape, (`FirstCtDead.ctCoverJ` at `J := jB`, the run's log
`runF (forestJ ..) (stepsF .. Wf ..) Ar chs`): with `Bad` read as `evFirstG LC` at `bi.atG` (`hBad`), off the side event
`XwF X0`, the first-rung window's event; the head starts, the bind's false start claim and the per-message conjunct
discharged (module header), the named inputs `GdLen`, `BindHdZ` (the bind window's heads at any whole-step parse
`Z`, ruling J7-24 (a)), `MsgIn`, `hbat`. -/
theorem hcFirst_jBXZ (LC : (HIn → Dig) → LaterCh) {Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α}
    {hdw hdB : α → List (ItF R Ks L)}
    {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}
    (k : Fin ZK60.J.blocks) (iP iA f aT a₃ : ℕ) (lbl labB : List UInt8)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L)))
    (hsT : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < a₁)
    (hw : IsLWinK2 R Ks st kT domT hLT off Wf (csT (jB) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl aT a₃ labB)
      (skT (jB) aT a₃ labB) εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 R Ks st key domain hL off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] εB sHdB (a₁ - 1) Wd hdB
      (.inr (k, .bind)))
    (hshT : HdShape hdw (Sj) sHd sEnt) (hshB : HdShape hdB (Sj) sHdB (a₁ - 1))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (encG : (Fin (sh.width + sh.pads) → GF) →ₗ[GF] (Fin (2 ^ sh.codeLog) → GF))
    (hcode : ExtCode (jB).enc encG e)
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJG cxr nA dA pos kr rows)
      (VxHJG cxr nA nH dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    (fk : α → JOut) (hbiA : bi.A = Ar.bind (fun o => OC.ret (fk o)))
    (hn' : ∀ G, ∀ bga rs acc, JAccWG LC key domain { bi.jp with first := fH (liftH G) } k.1 bi.hdrLen G (bi.A.run G)
      bga rs acc → (towerClaims bi.jp.P acc).length ≤ wT)
    (Acc Bad X0 : (QB L → Dig) → Prop)
    (hBad : ∀ G, Bad G → evFirstG LC U key domain hs hL k.1 (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hgl : ∀ G, Acc G → Bad G → ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G →
      GdLen R Ks st hinj hst Wf hW hW64 a₁ key off Wd (.inr (k, .first)) (.inr (k, .bind)) Ar sEnt aT a₃ kT G)
    (hbh : ∀ G, Acc G → Bad G → ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G →
      BindHdZ R Ks Wf a₁ key off bi pr Wd (.inr (k, .bind)) Ar G)
    (hmsg : ∀ G, Acc G → Bad G → ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G →
      MsgIn R Ks st hinj hst Wf hW hW64 a₁ off bi Wd (.inr (k, .first)) (.inr (k, .bind)) Ar chs iP iA f aT lbl G)
    (hbat : ∀ G, Acc G → Bad G → ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G →
      rdAlive Wf (batCt (jB) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl aT a₃ labB (((Rn) Ar chs).runLog G).2)
        (((Ef (Wd.root (.inr (k, .first)))).chainFrom G []
          ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap (Sj).items)).map (Tk))) :
    ∀ G, Acc G → Bad G → ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs) k.1 G →
      evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs (.inr (k, .first)) G
        ∨ XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G := by
  refine ctCoverJ (jB) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl aT a₃ labB hW hW64 k hsT haT ha hw hwB Ar chs
    Acc Bad (XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0) ?_
  intro G hA hB hN
  by_cases hX : XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G
  · exact Or.inl hX
  · right
    obtain ⟨hgdB, hla, ht1, hgdT, hlen3, htT, ht3⟩ := hgl G hA hB hN hX
    obtain ⟨Z, Y, r, hFv, hZ, hok, hfit, ha'⟩ := hbh G hA hB hN hX
    obtain ⟨s, hsa, hiA, hiH, hl, hfr, hpl⟩ := hmsg G hA hB hN hX
    have hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2 := fun h => hX (Or.inl h)
    have hnc : NoCollL (((Rn) Ar chs).runLog G).2 :=
      Classical.byContradiction fun h => hX (Or.inr (Or.inl h))
    have hp := rdJ_forest_takeZ R Ks L off st hinj hst key domain hL Wf hW hW64 pr hs
      (Wd.root (.inr (k, .bind))) hwB.root_eq G (bi.A.run G) Z Y r (Wd.heads (.inr (k, .bind)) (Ar.run G)) hFv hZ hok
      hfit a₁ ha'
    refine ⟨⟨hdShape_hhd hshB (Ar.run G), hgdB, hla, ht1, ?_⟩,
      ⟨hdShape_hhd hshT (Ar.run G), hgdT, hlen3, htT, ht3, ?_, hbat G hA hB hN hX⟩⟩
    · exact bindDoom_stX U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk key domain hs hL off bi pr nA nH dA
        dH pos rows coef xW2 LC fH k.1 encG hcode htie (forestJ R Ks L st hinj hst) (Sj) Ar chs fk hbiA G (hBad G hB)
        (hn' G) _ hp
    · exact hrd_jBG U hbij R Ks st hinj hst cxr sh hn hnQ mw e kr B wT Wf hW hW64 a₁ a₂ kk key domain hs
        hL off bi pr nA nH dA dH pos rows coef bi.jp.P xW2 Wd (.inr (k, .first)) (.inr (k, .bind)) Ar chs G iP iA f aT lbl hng hnc
        (hwin _ _) s hsa hiA hiH hl hfr hpl

end Fam

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the
shared rule and has the header's operations; failure control: the unit-step form does not parse). No probability
bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatZB.nonVacuitySpec.Fixture
  premises x := BatZB.nonVacuitySpec.premises x
  honestAccepts x := BatZB.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatZB.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSD
