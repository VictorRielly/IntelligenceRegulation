/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), eighth piece: **the bind's start
claim false, from the first rung's event** (`FirstCtDead.BindDoom`'s last conjunct).

`BindDoom`'s last conjunct is `¬ (J.bindSub P).St (τB.take J.a₁) []` at J's first rung on the block's log
(`FirstJ.jfJL`), `P` the run's log (`RunFS.runF`), `τB` the bind window's reading. By `toCSub` and
`B6bFirstFS.bindSt`, that state at no rounds IS `FirstSrcGood` of the bind's data at the statement `J.xOf₁ (τB.take
J.a₁)`. The first rung's event `evFirst` at block `k` (in `FinJ4.jrun_JH4`'s `hcFirst` form, the instance
`jcAtH ((b4 k).atG .. G) fH G`) gives, under the per-role tie (`InclJ.evFirst_atG_src`), J's acceptance at the oracle's
first rung and a false source statement of the run's table; `StmtJ.stmt_J` carries it to the bind's statement read on
ANY chain whose first `a₁` entries start with the block run's reading, with the table read from ANY log starting with
the block prover's log.

* `bindSub_st_nil` (single-instance `rfl`: the bind's state at no rounds is `FirstSrcGood` of its data);
* **`bindSt_false`**: `evFirst` at block `k` gives `¬ (jB.bindSub Plog).St (τ.take a₁) []`, where `jB` is `jfJL` with
  J's positional statement reader `xOfJP key labA labH hdrLen (hdrLen + 10) (clJC ..)`;
* `runF_log_proj`: the run's log starts with the log of the run prover projected to a block (`Ar.bind (ret ∘ fk)`,
  the closure lane's `hbiA` form);
* **`bindDoom_st`**: `BindDoom`'s last conjunct EXACTLY (`τ.take (jB).a₁`, the run's log `runF C Stp Ar chs`), when
  the block prover is the run prover projected (`hbiA`).

Named premises (none carrying a conclusion): the code `hcode : ExtCode jB.enc encG e` (a property of the installed
code alone; `FourCut.D4RX.extCode_encLin` gives it for a coefficient-row code at distinct points); the per-role tie
`htie` (as `InclJ.evFirst_atG_src`); `hn` (on every acceptance at the oracle's first rung, the tower's claims fit the
`wT` draws); `hp` (the block run's reading `rdJ` is a prefix of the reading's first `a₁` entries: at the forest bind
window, the window root starts at `(key, startMsg domain)` and the heads begin with the block run's heads; the forest
twin of `StmtJ.rdJ_cChain_take`); `hbiA` (the block prover is the run prover projected). No probability bound.

Witness (`nonVacuity`): a member built by `toCSub` with state `x = 0` reads its statement off the header
(`fxSt_false`: statement `1`, the start claim is false, the shape `bindSt_false` concludes); failure fixture
`fxSt_true` (statement `0`: the start claim holds, so the conclusion is not automatic).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtDead
import ZK60Formal.Lib.SegmentRun.JTowerSound.InclJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtSt

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role Shp FirstBlock)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL)

/-! ## 1. The bind's state at no rounds -/

section Nil

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **The bind's state at no rounds is the source claims' truth of its data** (single-instance `rfl`). -/
theorem bindSub_st_nil (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (P : List (Q × Dig)) (hdr : List (TItem × Dig)) :
    (J.bindSub P).St hdr [] ↔ ZK60.B6b.FirstSrcGood J.enc J.e (J.datB P (J.xOf₁ hdr)).C (J.datB P (J.xOf₁ hdr)).v
      (J.datB P (J.xOf₁ hdr)).V :=
  Iff.rfl

end Nil

/-! ## 2. The start claim false from `evFirst` -/

section J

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

/-- **THE BIND'S START CLAIM FALSE, FROM THE FIRST RUNG'S EVENT**: on `evFirst` at block `k` (`hcFirst`'s instance
`jcAtH (bi.atG .. G) fH G`), at J's first rung `jB` the bind's state at no rounds is false on any reading whose first
`a₁` entries start with the block run's reading, with the data read from any log starting with the block prover's. -/
theorem bindSt_false (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ)
    (encG : (Fin (sh.width + sh.pads) → GF) →ₗ[GF] (Fin (2 ^ sh.codeLog) → GF))
    (hcode : ExtCode (jB).enc encG e)
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    (G : QB L → Dig) (hev : evFirst U key domain hs hL k (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hn' : ∀ bga rs acc, JAccW key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs acc →
      (towerClaims bi.jp.P acc).length ≤ wT)
    (τ : List (TItem × Dig)) (hp : rdJ pr key domain off G (bi.A.run G) <+: τ.take a₁)
    (Plog : List (QB L × Dig)) (hP : ∃ R, Plog = (bi.A.runLog G).2 ++ R) :
    ¬ ((jB).bindSub Plog).St (τ.take a₁) [] := by
  obtain ⟨bga, rs, acc, hW, -, hsrc⟩ := evFirst_atG_src tags L h64 U key domain hs hL nA dA dH pos kr rows coef
    (jB).enc encG e hcode k bi fH htie G hev
  obtain ⟨R0, hR0⟩ := hP
  exact stmt_J tags L h64 pr bi.A nA dA dH pos rows coef U wT key domain hs hL off k bi.hdrLen (fH (liftH G)) G bga
    rs acc hW τ a₁ hp Plog R0 hR0 (jB).enc e (hn' bga rs acc hW) hsrc

/-- **The run's log starts with the projected run prover's log** (`runF` is the prover followed by the forest
replay; a projection `Ar.bind (ret ∘ fk)` logs `Ar`'s queries only). -/
theorem runF_log_proj {ι It α : Type} (C : ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS.ChainEncF ι It (QB L) Dig)
    (Stp : Steps It) (Ar : OC (QB L) Dig α) (chs : α → List (ι × List It)) (fk : α → JOut) (G : QB L → Dig) :
    ∃ R, ((runF C Stp Ar chs).runLog G).2 = ((Ar.bind (fun o => OC.ret (fk o))).runLog G).2 ++ R := by
  have h1 : ((Ar.bind (fun o => OC.ret (fk o))).runLog G).2 = (Ar.runLog G).2 := by
    rw [OC.runLog_bind]
    simp [OC.runLog]
  rw [h1]
  unfold runF
  rw [OC.runLog_bind]
  exact ⟨_, rfl⟩

/-- **`BindDoom`'s last conjunct** (`FirstCtDead.BindDoom`, at `J := jB`, the run's log `runF C Stp Ar chs`): on
`evFirst` at block `k`, when the block prover is the run prover projected (`hbiA`) and the block run's reading starts
the reading `τ`. -/
theorem bindDoom_st (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ)
    (encG : (Fin (sh.width + sh.pads) → GF) →ₗ[GF] (Fin (2 ^ sh.codeLog) → GF))
    (hcode : ExtCode (jB).enc encG e)
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    {ι It α : Type} (C : ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS.ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List It)) (fk : α → JOut)
    (hbiA : bi.A = Ar.bind (fun o => OC.ret (fk o)))
    (G : QB L → Dig) (hev : evFirst U key domain hs hL k (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hn' : ∀ bga rs acc, JAccW key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs acc →
      (towerClaims bi.jp.P acc).length ≤ wT)
    (τ : List (TItem × Dig)) (hp : rdJ pr key domain off G (bi.A.run G) <+: τ.take a₁) :
    ¬ ((jB).bindSub ((runF C Stp Ar chs).runLog G).2).St (τ.take (jB).a₁) [] := by
  obtain ⟨R0, hR0⟩ := runF_log_proj C Stp Ar chs fk G
  rw [← hbiA] at hR0
  exact bindSt_false U hbij tags h64 sh hn hnQ mw e kr B wT Wf a₁ a₂ kk key domain hs hL off bi pr nA dA dH pos rows
    coef xW2 fH k encG hcode htie G hev hn' τ hp _ ⟨R0, hR0⟩

end J

/-! ## Fixtures -/

section NonVac

/-- A member built by `toCSub` whose state at the statement `x` is `x = 0`, the statement read as constant `c`. -/
noncomputable def fxStC (c : ℕ) : CSub Dig :=
  toCSub 1 ⟨1, fun _ => 1, fun _ => false, fun _ => []⟩ 0 (fun (x : ℕ) _ => x = 0)
    (fun _ => c) (fun _ => ()) (fun _ => True)

/-- **Witness**: at statement `1` the start claim is false (`bindSt_false`'s conclusion shape). -/
theorem fxSt_false : ¬ (fxStC 1).St [] [] := fun h => absurd (show (1 : ℕ) = 0 from h) (by decide)

/-- **Failure fixture**: at statement `0` the start claim holds, so a false start is not automatic. -/
theorem fxSt_true : (fxStC 0).St [] [] := show (0 : ℕ) = 0 from rfl

/-- The component's non-vacuity (gate convention, module header): `fxSt_false` (a false start claim read off the
header); failure fixture `fxSt_true`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (fxStC 0).St [] []
  honestAccepts _ := ¬ (fxStC 1).St [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxSt_true, fxSt_false⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtSt
