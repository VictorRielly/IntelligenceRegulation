/-
Profile J v2 (D109), lane J7 instance (ruling J7b-2 (a): the block verifier generic in the later chain), the
`evFirstG` restatement of `hcFirst`, part 4: **the bind's false start claim and `hcFirst` at one block, at every later
chain**.

J6's first-rung event at the later chains `LC` (`SBVer.evFirstG LC`, the bundle's `hcFirst` premise at S with
`LC := laterChainR lrV2`) differs from v1's `evFirst` only in the tower step's later chain. The bind's false start
claim reads the event only through the acceptance's core (header length, slot loop) and the false tower claims; so:

* **`evFirstG_atG_src`**: the endpoint's first-rung event at `LC` gives the generic acceptance, the W2 event and the
  source statement FALSE of the run's table (twin of `InclJ.evFirst_atG_src`, `RoleTie.not_src_of_not_towerR`);
* **`stmt_JC`**: `StmtJ.stmt_J` on the acceptance's core `StmtJ.JAccC` (so at every later chain and first rung);
* **`bindSt_falseG`**, **`bindDoom_stG`**: twins of `FirstCtSt.bindSt_false`, `FirstCtSt.bindDoom_st` at `evFirstG LC`;
* **`hcFirst_jBG`**: the twin of `FirstCtAsm.hcFirst_jB` with `Bad` read as `evFirstG LC` (`hBad`) and the claim count
  `hn'` at `JAccWG LC`; every other premise (`GdLen`, `BindHd`, `MsgIn`, `hbat`, the windows, the code tie) is
  `hcFirst_jB`'s, unchanged.

No step reads the later chain's value. No premise carries a conclusion; no bound is touched; the constant does not
move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FirstCtSt`'s (statement `1` makes the start claim false; failure
fixture: statement `0` makes it true).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatW2G
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatDoomG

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
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL)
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

/-! ## 1. The endpoint's event at any later chain -/

section AtG

variable (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K]
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {ι μ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **The endpoint's first-rung event at the later chains `LC`, pointwise, is the generic acceptance at the oracle's
first rung with a false source statement of the run's table** (twin of `InclJ.evFirst_atG_src`). -/
theorem evFirstG_atG_src (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (encK : (μ → K) →ₗ[K] (ι → K))
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (hcode : ExtCode encK encG e) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    (G : QB L → Dig) (h : evFirstG LC U key domain hs hL k ((jcAt4H bi fH G).atG key domain hs hL G) G) :
    ∃ bga rs acc, JAccWG LC key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs acc
      ∧ bi.W2Good G
      ∧ ¬ ZK60.B6b.FirstSrcGood encK e (towerC coef bi.jp.P acc) (towerV U bi.jp.P acc)
        (VxJ tags L h64 (K := K) nA dA dH pos kr rows (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) := by
  obtain ⟨bga, rs, acc, hw, hg, ht⟩ := h
  exact ⟨bga, rs, acc, hw, hg, not_src_of_not_towerR U coef encK encG e hcode (isAJ kr nA)
    (VxJ tags L h64 (K := GF) nA dA dH pos kr rows) (VxAJ tags L h64 nA dA dH pos kr rows)
    (VxHJ tags L h64 nA dA dH pos kr rows) (VxJ tags L h64 (K := K) nA dA dH pos kr rows)
    (vxJ_lift tags L h64 nA dA dH pos kr rows) (vxJ_roleSplit tags L h64 nA dA dH pos kr rows) _
    (htie (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)) _ acc _ _ ht⟩

end AtG

/-! ## 2. The statement conjunct on the acceptance's core -/

section Stmt

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {kr : ℕ}
variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The statement conjunct of `first_fs_adapt3`'s event at J's reader, on the core of an acceptance** (the twin of
`StmtJ.stmt_J` on `JAccC`, so at every later chain and every first rung): on the core `JAccC` of the block prover's output, when the run's reading is a prefix of the chain's
first `a₁` entries and the log starts with the block prover's log, a false source statement of `evFirstSrc` (the
tower claims of `acc` false of the run's table `VxJ (cutsOf ..) (rootsOf ..)`) is a false bind statement at
`xOfJP key labA labH hdrLen (hdrLen + 10) (clJC ..)` read on the chain's first `a₁` entries. -/
theorem stmt_JC {h : ℕ} (A : OC (QB L) Dig JOut) (nA dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ) (rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K) (wT : ℕ) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
    (hdrLen : ℕ) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (hW : JAccC key domain J hdrLen G (A.run G) bga rs acc)
    (chain : List (TItem × Dig)) (a₁ : ℕ) (hp : rdJ pr key domain off G (A.run G) <+: chain.take a₁)
    (Plog R : List (QB L × Dig)) (hP : Plog = (A.runLog G).2 ++ R)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ h) → K)) (e : ℕ) (hn : (towerClaims J.P acc).length ≤ wT)
    (hsrc : ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef J.P acc) (towerV U J.P acc)
      (VxJ tags L h64 nA dA dH pos kr rows (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) :
    ¬ ZK60.B6b.FirstSrcGood enc e
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ Plog
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) (chain.take a₁))).C
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ Plog
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) (chain.take a₁))).v
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ Plog
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) (chain.take a₁))).V := by
  have hl : (A.run G).1.1.length = hdrLen := hW.1
  have ha := posRoot_A pr key domain off G (A.run G) (chain.take a₁) hp
  have hh := posRoot_H pr key domain off G (A.run G) (chain.take a₁) hp
  rw [hl] at ha hh
  refine not_src_xOfJP tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef U J.P wT key
    labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) Plog (chain.take a₁) _ _ ha hh enc e acc _
    (clJC_runC pr key domain off hdrLen _ G (A.run G) bga rs acc hW hp) ?_ hn hsrc
  rw [hP]
  exact vxLog_run tags L h64 nA dA dH pos kr rows key domain hs hL A G R

end Stmt

/-! ## 3. The bind's false start claim at any later chain -/

section JB

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (tags : Role → MTag) (h64 : 64 ≤ L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (Wf : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
variable (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp) (nA dA dH : ℕ) (pos : Fin (2 ^ sh.codeLog) → ℕ)
  (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log with J's positional statement reader. -/
local notation "jB" => jfJL U hbij sh hn hnQ mw e kr B wT Wf a₁ a₂ kk
  (xOfJP key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr key domain off bi.hdrLen)) tags h64 bi.A
  (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef bi.jp.P xW2

/-- **THE BIND'S START CLAIM FALSE, FROM THE FIRST RUNG'S EVENT AT ANY LATER CHAIN** (twin of `FirstCtSt.bindSt_false`):
on `evFirstG LC` at block `k` (`hcFirst`'s instance
`jcAtH (bi.atG .. G) fH G`), at J's first rung `jB` the bind's state at no rounds is false on any reading whose first
`a₁` entries start with the block run's reading, with the data read from any log starting with the block prover's. -/
theorem bindSt_falseG (LC : (HIn → Dig) → LaterCh) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ)
    (encG : (Fin (sh.width + sh.pads) → GF) →ₗ[GF] (Fin (2 ^ sh.codeLog) → GF))
    (hcode : ExtCode (jB).enc encG e)
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    (G : QB L → Dig) (hev : evFirstG LC U key domain hs hL k (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hn' : ∀ bga rs acc, JAccWG LC key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs
      acc →
      (towerClaims bi.jp.P acc).length ≤ wT)
    (τ : List (TItem × Dig)) (hp : rdJ pr key domain off G (bi.A.run G) <+: τ.take a₁)
    (Plog : List (QB L × Dig)) (hP : ∃ R, Plog = (bi.A.runLog G).2 ++ R) :
    ¬ ((jB).bindSub Plog).St (τ.take a₁) [] := by
  obtain ⟨bga, rs, acc, hW, -, hsrc⟩ := evFirstG_atG_src LC tags L h64 U key domain hs hL nA dA dH pos kr rows coef
    (jB).enc encG e hcode k bi fH htie G hev
  obtain ⟨R0, hR0⟩ := hP
  exact stmt_JC tags L h64 pr bi.A nA dA dH pos rows coef U wT key domain hs hL off bi.hdrLen G bga rs acc
    (jAccC_of_WG LC key domain bi.jp (fH (liftH G)) k bi.hdrLen G (bi.A.run G) bga rs acc hW) τ a₁ hp Plog R0 hR0
    (jB).enc e (hn' bga rs acc hW) hsrc

/-- **`BindDoom`'s last conjunct at any later chain** (twin of `FirstCtSt.bindDoom_st`; `FirstCtDead.BindDoom`, at `J := jB`, the run's log `runF C Stp Ar chs`): on
`evFirstG LC` at block `k`, when the block prover is the run prover projected (`hbiA`) and the block run's reading starts
the reading `τ`. -/
theorem bindDoom_stG (LC : (HIn → Dig) → LaterCh) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ)
    (encG : (Fin (sh.width + sh.pads) → GF) →ₗ[GF] (Fin (2 ^ sh.codeLog) → GF))
    (hcode : ExtCode (jB).enc encG e)
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    {ι It α : Type} (C : ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS.ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List It)) (fk : α → JOut)
    (hbiA : bi.A = Ar.bind (fun o => OC.ret (fk o)))
    (G : QB L → Dig) (hev : evFirstG LC U key domain hs hL k (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hn' : ∀ bga rs acc, JAccWG LC key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs
      acc →
      (towerClaims bi.jp.P acc).length ≤ wT)
    (τ : List (TItem × Dig)) (hp : rdJ pr key domain off G (bi.A.run G) <+: τ.take a₁) :
    ¬ ((jB).bindSub ((runF C Stp Ar chs).runLog G).2).St (τ.take (jB).a₁) [] := by
  obtain ⟨R0, hR0⟩ := runF_log_proj C Stp Ar chs fk G
  rw [← hbiA] at hR0
  exact bindSt_falseG U hbij tags h64 sh hn hnQ mw e kr B wT Wf a₁ a₂ kk key domain hs hL off bi pr nA dA dH pos rows
    coef xW2 LC fH k encG hcode htie G hev hn' τ hp _ ⟨R0, hR0⟩

end JB

/-! ## 4. `hcFirst` at one block at any later chain -/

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

/-- **`hcFirst` AT BLOCK `k` AT ANY LATER CHAIN** (the twin of `FirstCtAsm.hcFirst_jB` with `Bad` read as `evFirstG LC`;
`FinJ4.jrun_JH4`'s shape, (`FirstCtDead.ctCoverJ` at `J := jB`, the run's log
`runF (forestJ ..) (stepsF .. Wf ..) Ar chs`): with `Bad` read as `evFirstG LC` at `bi.atG` (`hBad`), off the side event
`XwF X0`, the first-rung window's event; the head starts, the bind's false start claim and the per-message conjunct
discharged (module header), the named inputs `GdLen`, `BindHd`, `MsgIn`, `hbat`. -/
theorem hcFirst_jBG (LC : (HIn → Dig) → LaterCh) {Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α}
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
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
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
    · exact bindDoom_stG U hbij tags h64 sh hn hnQ mw e kr B wT Wf a₁ a₂ kk key domain hs hL off bi pr nA dA
        dH pos rows coef xW2 LC fH k.1 encG hcode htie (forestJ R Ks L st hinj hst) (Sj) Ar chs fk hbiA G (hBad G hB)
        (hn' G) _ hp
    · exact FirstCtPl.hrd_jB U hbij R Ks st hinj hst tags h64 sh hn hnQ mw e kr B wT Wf hW hW64 a₁ a₂ kk key domain hs
        hL off bi pr nA dA dH pos rows coef xW2 Wd (.inr (k, .first)) (.inr (k, .bind)) Ar chs G iP iA f aT lbl hng hnc
        (hwin _ _) s hsa hiA hiH hl hfr hpl

end Fam

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `FirstCtSt`'s (statement `1` makes the start claim false; failure
fixture: statement `0` makes it true). No probability bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := FirstCtSt.nonVacuitySpec.Fixture
  premises x := FirstCtSt.nonVacuitySpec.premises x
  honestAccepts x := FirstCtSt.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := FirstCtSt.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatDoomG
