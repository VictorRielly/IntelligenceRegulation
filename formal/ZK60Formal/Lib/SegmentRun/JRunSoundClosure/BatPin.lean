/-
D108, the S bundle's window system (the J7 instance lane): **the first rung's per-block side-event pins at S and their
query bound at the shared `T := qa + 2^63`** (the stage-window lane's `SWSdS.xFS_units` / `hSide_SE2` take, per block,
`(Af k).bind (Vf k)` bounded by ONE `T ≤ qa + 2^63`).

The first-rung cover `BatSF.FstBatS` asks `¬ EvFirstAHS tags L h64 absOf nA nH hA hH (b4 k).A rA rH Vf G` with
`absOf := absDigC (chainEncB P.key domain hs L hL)`, `nA := P.G.a.lanes`, `nH := P.G.h.lanes`, `rA := (·.2.aRoot)`,
`rH := (·.2.hRoot)`, `Vf := firstVJS tags L h64 C.later E P.G.a.checks nA nH hA hH P.G.a.codeLog P.G.h.codeLog`. At S
(`P k := jSegS cfg.key kO n (cntBS cfg k) m2 551`, `C := jCfgV2 kO n`, `E := RDRc.expS tags GfS`, block `k`'s prover
`(P0.bind (vOCS .. (decOutS Lq cfg) ..)).bind (ret ∘ fOutT o0 k)`, `SBLs.b4SSw_hbiA`):

* **`GfS`** (S's first geometry; its numbers are key-free), **`gfS_nums`**: lanes `36` / `42`, checks `275` / `275`,
  code logs `21` / `21`; **`hLaS`**, **`hLhS`** (`32 + 8·lanes ≤ Lq` from `2^20 ≤ Lq`);
* **`absOfS`**, **`VfS`**, **`AfS`**, **`rAS`**, **`rHS`**: the pins as definitions;
* **`qVfS = 24,200`** (`qVfS_eq`: the expansion's `firstWB 1 GfS = 12,100` plus `275·22 + 275·22`), **`VfS_bounded`**;
* **`AfS_bounded`**: block `k`'s prover asks at most `qa + qPreS` (`DecOutS.vOCS_decOutS_bounded`);
* **`TS qa := qa + 2^63`** (the shared `T`, `TS_le : TS qa ≤ qa + 2^63`), **`pinF_bounded`**: `(AfS k).bind VfS` is
  bounded by `qa + qPreS + qVfS = qa + 1,377,777 ≤ TS qa` for every block.

Named premises: `P0.Bounded qa` (the adversary's budget, as the bundle's `A.Bounded qa`), `64 ≤ Lq`, `2^20 ≤ Lq`. None
carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `qa = 0` the pinned bound `qPreS + qVfS` is within `TS 0`; failure
control: a bound one past `qa + 2^63` is not within `TS qa` (the shared `T` is the field's cap, not more).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDRc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSV
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPin

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockSrc FirstRungP FirstGeo Role)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstWB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JTower (absDigC)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS vOCS_decOutS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (qPreS qPreS_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS firstVJS_bounded)

/-! ## 1. S's first geometry and its numbers -/

section Num

/-- **S's first geometry** at a block key and NTT log (`blockFirstGeometry`; its shapes are key-free). -/
abbrev GfS (kO : Dig) (n : ℕ) : FirstGeo := blockFirstGeometry kO n

theorem gfS_nums (kO : Dig) (n : ℕ) :
    (GfS kO n).a.lanes = 36 ∧ (GfS kO n).h.lanes = 42 ∧ (GfS kO n).a.checks = 275 ∧ (GfS kO n).h.checks = 275
      ∧ (GfS kO n).a.codeLog = 21 ∧ (GfS kO n).h.codeLog = 21 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hLaS (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (kO : Dig) (n : ℕ) : 32 + 8 * (GfS kO n).a.lanes ≤ Lq := by
  rw [(gfS_nums kO n).1]
  omega

theorem hLhS (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (kO : Dig) (n : ℕ) : 32 + 8 * (GfS kO n).h.lanes ≤ Lq := by
  rw [(gfS_nums kO n).2.1]
  omega

/-- **The first rung's verifier part's query count at S**: the expansion's budget and the two salted check runs. -/
def qVfS (Lq : ℕ) (kO : Dig) (n : ℕ) : ℕ :=
  firstWB (lrV2OC (L := Lq)).bd (GfS kO n) + ((GfS kO n).a.checks * ((GfS kO n).a.codeLog + 1)
    + (GfS kO n).a.checks * ((GfS kO n).h.codeLog + 1))

theorem qVfS_eq (Lq : ℕ) (kO : Dig) (n : ℕ) : qVfS Lq kO n = 24200 := by
  have hbd : (lrV2OC (L := Lq)).bd = 1 := rfl
  obtain ⟨-, -, hc, hc', hd, hd'⟩ := gfS_nums kO n
  unfold qVfS firstWB
  rw [hbd, hc, hc', hd, hd']

/-- **The shared bound `T`** of the per-block side events. -/
def TS (qa : ℕ) : ℕ := qa + 2 ^ 63

theorem TS_le (qa : ℕ) : TS qa ≤ qa + 2 ^ 63 := le_refl _

end Num

/-! ## 2. The pins at S and their bound -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (h64L : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)

/-- **`absOf` at S**: the bundle chain's digest reader at S's key and domain. -/
abbrev absOfS (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq) :
    QB Lq → Option Dig :=
  absDigC (chainEncB cfg.key cfg.domain hs Lq hL)

/-- **Block `k`'s prover at S** (`SBLs.b4SSw_hbiA`'s right side, decoder `decOutS`). -/
noncomputable abbrev AfS (P0 : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (k : Fin blocks) : OC (QB Lq) Dig JOut :=
  (P0.bind (vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0)).bind (fun o => OC.ret (fOutT o0 k.1 o))

/-- The roots `rA`, `rH`. -/
abbrev rAS (_ : Fin blocks) (o : JOut) : Dig := o.2.aRoot

abbrev rHS (_ : Fin blocks) (o : JOut) : Dig := o.2.hRoot

/-- **`Vf` at S**: the salted first-rung verifier part at S's later geometry, expansion and first geometry. -/
noncomputable abbrev VfS (_ : Fin blocks) : JOut → OC (QB Lq) Dig Unit :=
  firstVJS (cfg.pubAt sJ).tags Lq h64L laterV2
    (expS (L := Lq) (cfg.pubAt sJ).tags (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog))
    (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).a.checks
    (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).a.lanes
    (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).h.lanes
    (hLaS Lq hL20 _ _) (hLhS Lq hL20 _ _)
    (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).a.codeLog
    (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).h.codeLog

/-- **`Vf` at S asks at most `qVfS = 24,200`.** -/
theorem VfS_bounded (k : Fin blocks) (o : JOut) :
    (VfS Lq cfg sJ h64L hL20 k o).Bounded (qVfS Lq (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) :=
  firstVJS_bounded (cfg.pubAt sJ).tags Lq h64L laterV2 _ _ _ _ _ _ _ _ o

/-- **Block `k`'s prover at S asks at most `qa + qPreS`.** -/
theorem AfS_bounded (P0 : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (qa : ℕ) (hP : P0.Bounded qa) (k : Fin blocks) :
    (AfS Lq cfg sJ d0 o0 P0 k).Bounded (qa + qPreS) :=
  ((hP.bind fun b => (vOCS_decOutS_bounded Lq cfg sJ d0 o0 b).1).bind
    (k := fun o => OC.ret (fOutT o0 k.1 o)) (q := 0) fun _ => trivial).mono (Nat.add_zero _).le

/-- **THE PER-BLOCK FIRST-RUNG PINS AT S ARE BOUNDED BY THE SHARED `TS qa`** (`SWSdS.xFS_units`'s `hC`). -/
theorem pinF_bounded (P0 : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (qa : ℕ) (hP : P0.Bounded qa) (k : Fin blocks) :
    ((AfS Lq cfg sJ d0 o0 P0 k).bind (VfS Lq cfg sJ h64L hL20 k)).Bounded (TS qa) := by
  refine ((AfS_bounded Lq cfg sJ d0 o0 P0 qa hP k).bind (VfS_bounded Lq cfg sJ h64L hL20 k)).mono ?_
  rw [qVfS_eq]
  have h := qPreS_le
  unfold TS
  have e : (2 : ℕ) ^ 25 + 24200 ≤ 2 ^ 63 := by norm_num
  omega

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Honest: at `qa = 0` the pinned bound is within `TS 0`. Failure control: `qa + 2^63 + 1` is not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises qa := qa = 0
  honestAccepts qa := qa + qPreS + 24200 ≤ TS qa ∧ ¬ qa + 2 ^ 63 + 1 ≤ TS qa

theorem pin_le (qa : ℕ) : qa + qPreS + 24200 ≤ TS qa := by
  have h := qPreS_le
  have e : (2 : ℕ) ^ 25 + 24200 ≤ 2 ^ 63 := by norm_num
  unfold TS
  omega

theorem pin_fail (qa : ℕ) : ¬ qa + 2 ^ 63 + 1 ≤ TS qa := by
  unfold TS
  omega

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, pin_le 0, pin_fail 0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPin
