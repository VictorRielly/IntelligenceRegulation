/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (4), first piece: **`hcFirst` at one
block in `FinJ4.jrun_JH4`'s per-block shape**, with the pieces gated so far plugged in.

`FirstCtDead.ctCoverJ` gives `hcFirst`'s shape at block `k` from `BindDoom ∧ CtFactsR` off the side events. Here, at J's
first rung on the block's log with J's positional statement reader (`jB`, as `FirstCtSt` / `FirstCtPl`), the run's
log `runF C Stp Ar chs`, `C := forestJ ..`, `Stp := stepsF .. Wf ..`:

* the side event **`XwF X0`** = the guess event (`FirstCtOrd.guessTgtJ`, tower FINDING T10's ruling (a)) ∨ a collision
  in the run's log (`SharpFS.NoCollL`) ∨ any further event `X0` (at assembly `EvFirstAH` at `Vw2A`);
* **`hcFirst_jB`**: wherever `XwF X0` fails, on `Acc ∧ Bad ∧ ¬ bndOf (evWin ..) k`, the first-rung window's event,
  with these conjuncts DISCHARGED:
  - both head-start bounds (`hhd`, `hhdB`) from the head shapes (`BindEvJ.hdShape_hhd`, named `HdShape` of the two
    windows' head functions, window-level facts);
  - the bind's start claim false (`BindDoom`'s last conjunct) by `FirstCtSt.bindDoom_st`, its `hp` by
    `FirstCtHp.rdJ_forest_take` with `hc` from the bind window's `IsLWinK2.root_eq` (key and domain the block
    transcript's), `Bad` read as `evFirst` at `bi.atG` (`hBad`);
  - the per-message conjunct by `FirstCtPl.hrd_jB`, its `hng` / `hnc` from `¬ XwF X0`;
* **`bad_jb4At`**: `FinJ4.jrun_JH4`'s `evFirst` at `jcAtH (jb4At .. b4 G k) fH G` IS `hBad`'s form at `bi := b4 k`.

Named inputs (none carrying a conclusion; each read off a window's concrete heads or the replay listing, on
acceptance, off the side events): `GdLen` (the two windows' guards, `a₁ ≤ |τB|`, `a₃ < |τT|`, whole steps at `a₁`,
`aT`, `a₃`: the heads' parse under the run rule, closure B's heads machinery); `BindHd` (the bind window's heads are
the block run's heads `nHeads key 0 (vSJ pr o ++ Y) ++ r` with their parse and fit); `MsgIn` (`hrd_jB`'s index bounds,
fuel, and `hpl`: `FirstCtPl.hpl_rep` from the closure lane's `rep` listing); `hbat` (the `c_T` BAT member alive at the
end: piece (g), `FirstCtCarry.batCt_carry` on `LaterChainA.batChain_JVA`); `hcode`, `htie`, `hn'`, `hbiA` (as
`bindDoom_st`); `hwin` (`jrun_JH4`'s own premise). No probability bound.

Witness (`nonVacuity`): the side event holds through its third disjunct at the empty log (`fxXw`); failure fixture
`fxXw_fail`: at the empty log with `X0` false it fails (no guess and no collision in an empty log), so the cover's
first-rung window event is needed there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtPl
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtHp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role Shp FirstBlock NIt NItB)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape hdShape_hhd)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtDead (BindDoom CtFactsR ctCoverJ)
open scoped ENNReal

section Fam

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable (tags : Role → MTag) (h64 : 64 ≤ L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (a₁ a₂ : ℕ)
  (kk : Option Dig)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
variable (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp) (nA dA dH : ℕ) (pos : Fin (2 ^ sh.codeLog) → ℕ)
  (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log with J's positional statement reader (`FirstCtSt`'s instance). -/
local notation "jB" => jfJL U hbij sh hn hnQ mw e kr B wT Wf a₁ a₂ kk
  (xOfJP key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr key domain off bi.hdrLen)) tags h64 bi.A
  (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef bi.jp.P xW2

local notation "Rn" => runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
local notation "Ef" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sj" => stepsF R Ks L off Wf hW hW64
local notation "Tk" => toTE (toTFK R Ks L off)

variable {W α : Type}

/-- **The first rung's side event at one block**: a guess (`FirstCtOrd.guessTgtJ`), a collision in the run's log, or
`X0`. -/
def XwF (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (X0 : (QB L → Dig) → Prop)
    (G : QB L → Dig) : Prop :=
  FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2 ∨ ¬ NoCollL (((Rn) Ar chs).runLog G).2 ∨ X0 G

/-- **The two windows' guards, lengths and whole steps at one oracle** (read off the heads' parse under the run
rule): the bind window's guard at `a₁ - 1` under the block key, `a₁ ≤ |τB|`, whole steps at `a₁`; the `c_T` window's
guard at `sEnt` under `kT`, `a₃ < |τT|`, whole steps at `aT` and `a₃`. -/
def GdLen (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α) (sEnt aT a₃ : ℕ)
    (kT : Option Dig) (G : QB L → Dig) : Prop :=
  (∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L key)) τ1
      (((Ef (Wd.root wB)).chainFrom G [] ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).take (a₁ - 1)))
  ∧ a₁ ≤ (((Ef (Wd.root wB)).chainFrom G [] ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (Tk)).length
  ∧ tRem Wf ((((Ef (Wd.root wB)).chainFrom G [] ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (Tk)).take a₁)
      = some 0
  ∧ (∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kT)) τ1
      (((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).take sEnt))
  ∧ a₃ < (((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).length
  ∧ tRem Wf ((((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT)
      = some 0
  ∧ tRem Wf ((((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).take a₃)
      = some 0

/-- **The bind window's heads at one oracle are the block run's heads followed by any heads**, with their parse
under the block key's rule and their fit, and the block run's operations within `a₁` (`FirstCtHp.rdJ_forest_take`'s
inputs). -/
def BindHd (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig) : Prop :=
  ∃ (Y : List Link.Stp) (r : List (NItB R L)),
    (Wd.heads wB (Ar.run G)).map Subtype.val = nHeads R L key 0 (vSJ pr (bi.A.run G) ++ Y) ++ r
    ∧ Link.StpOK (fun c => Wf (c + off key)) 0 (vSJ pr (bi.A.run G) ++ Y)
    ∧ (∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr (bi.A.run G) ++ Y)), NIt.Fits R L (.std key it))
    ∧ (Link.stpsOps (vSJ pr (bi.A.run G))).length ≤ a₁

/-- **`FirstCtPl.hrd_jB`'s inputs at one oracle**: the frozen prefix `s` (both positional roots inside it, within
`a₁` and the bind reading), the fuel `f`, and `hpl` (the plan and anchor chains per parent message). -/
def MsgIn (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (iP iA f aT : ℕ) (lbl : List UInt8) (G : QB L → Dig) : Prop :=
  ∃ s : ℕ, s ≤ a₁ ∧ bi.hdrLen < s ∧ bi.hdrLen + 10 < s
    ∧ s ≤ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length
    ∧ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length + 1 ≤ f
    ∧ ∀ m, ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        (Ef cp).Chain G τp qsp
        ∧ (Ef ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (Tk)) iP = some ((Ef ca).lastD G τa)
        ∧ absAtR (τa.map (Tk)) iA
          = some ((Ef (Wd.root wB)).lastD G ((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)))
        ∧ digOf? m = some ((Ef cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f

/-- **`hcFirst` AT BLOCK `k` IN `FinJ4.jrun_JH4`'S SHAPE** (`FirstCtDead.ctCoverJ` at `J := jB`, the run's log
`runF (forestJ ..) (stepsF .. Wf ..) Ar chs`): with `Bad` read as `evFirst` at `bi.atG` (`hBad`), off the side event
`XwF X0`, the first-rung window's event; the head starts, the bind's false start claim and the per-message conjunct
discharged (module header), the named inputs `GdLen`, `BindHd`, `MsgIn`, `hbat`. -/
theorem hcFirst_jB {Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α} {hdw hdB : α → List (ItF R Ks L)}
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
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    (fk : α → JOut) (hbiA : bi.A = Ar.bind (fun o => OC.ret (fk o)))
    (hn' : ∀ G, ∀ bga rs acc, JAccW key domain { bi.jp with first := fH (liftH G) } k.1 bi.hdrLen G (bi.A.run G) bga
      rs acc → (towerClaims bi.jp.P acc).length ≤ wT)
    (Acc Bad X0 : (QB L → Dig) → Prop)
    (hBad : ∀ G, Bad G → evFirst U key domain hs hL k.1 (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hgl : ∀ G, Acc G → Bad G → ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G →
      GdLen R Ks st hinj hst Wf hW hW64 a₁ key off Wd (.inr (k, .first)) (.inr (k, .bind)) Ar sEnt aT a₃ kT G)
    (hbh : ∀ G, Acc G → Bad G → ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (Sj) Wd Ar chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off Ar chs X0 G →
      BindHd R Ks Wf a₁ key off bi pr Wd (.inr (k, .bind)) Ar G)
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
    obtain ⟨Y, r, hFv, hok, hfit, ha'⟩ := hbh G hA hB hN hX
    obtain ⟨s, hsa, hiA, hiH, hl, hfr, hpl⟩ := hmsg G hA hB hN hX
    have hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2 := fun h => hX (Or.inl h)
    have hnc : NoCollL (((Rn) Ar chs).runLog G).2 :=
      Classical.byContradiction fun h => hX (Or.inr (Or.inl h))
    have hp := FirstCtHp.rdJ_forest_take R Ks L off st hinj hst key domain hL Wf hW hW64 pr hs
      (Wd.root (.inr (k, .bind))) hwB.root_eq G (bi.A.run G) Y r (Wd.heads (.inr (k, .bind)) (Ar.run G)) hFv hok hfit
      a₁ ha'
    refine ⟨⟨hdShape_hhd hshB (Ar.run G), hgdB, hla, ht1, ?_⟩,
      ⟨hdShape_hhd hshT (Ar.run G), hgdT, hlen3, htT, ht3, ?_, hbat G hA hB hN hX⟩⟩
    · exact FirstCtSt.bindDoom_st U hbij tags h64 sh hn hnQ mw e kr B wT Wf a₁ a₂ kk key domain hs hL off bi pr nA dA
        dH pos rows coef xW2 fH k.1 encG hcode htie (forestJ R Ks L st hinj hst) (Sj) Ar chs fk hbiA G (hBad G hB)
        (hn' G) _ hp
    · exact FirstCtPl.hrd_jB U hbij R Ks st hinj hst tags h64 sh hn hnQ mw e kr B wT Wf hW hW64 a₁ a₂ kk key domain hs
        hL off bi pr nA dA dH pos rows coef xW2 Wd (.inr (k, .first)) (.inr (k, .bind)) Ar chs G iP iA f aT lbl hng hnc
        (hwin _ _) s hsa hiA hiH hl hfr hpl

end Fam

section J4

open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`FinJ4.jrun_JH4`'s `evFirst` at block `k` IS `hcFirst_jB`'s `hBad` form at `bi := b4 k`** (`jb4At` unfolds). -/
theorem bad_jb4At (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ) (G : QB L → Dig)
    (h : evFirst U key domain hs hL k (jcAtH (jb4At key domain hs hL b4 G k) fH G) G) :
    evFirst U key domain hs hL k (jcAtH ((b4 k).atG key domain hs hL G) fH G) G :=
  h

end J4

/-! ## Fixtures -/

section NonVac

/-- **Witness**: the side event holds through `X0`. -/
theorem fxXw (G : Bool → Bool) : (fun _ : Bool → Bool => True) G ∨ False := Or.inl trivial

/-- **Failure fixture**: with `X0` false and no guess or collision the side event fails (an empty disjunction). -/
theorem fxXw_fail : ¬ (False ∨ False ∨ (fun _ : Bool → Bool => False) (fun _ => true)) := by
  rintro (h | h | h) <;> exact h

/-- The component's non-vacuity (gate convention, module header): `fxXw`; failure fixture `fxXw_fail`. No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (False ∨ False ∨ (fun _ : Bool → Bool => False) (fun _ => true))
  honestAccepts _ := (fun _ : Bool → Bool => True) (fun _ => true) ∨ False

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxXw_fail, fxXw (fun _ => true)⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm
