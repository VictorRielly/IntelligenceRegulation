/-
D108, the S bundle's window system (the J7 instance lane), work item 1 of the first-rung cover: **the two constants
`BatHcS.hcFirst_SGL` takes (`sEnt ≤ 10`, `kT = some P.kOpen`) pinned at S's actual objects**.

At S the first rung's segment parameters are `P := BatSI.jSegS cfg.key kO n cnt m2 wB` with `kO := (cfg.pubAt
sJ).blockKey` and `n := (cfg.pubAt sJ).nttLog` (the block verifier's `K_open` and NTT log, `RDRc.runC_S`), the
`.first` window reads the tower root of S's root map `BatWX.stS` (`BatTwS.hwT_BJS` at `cT := JRootT.tower`), and its
heads are `BatHdS.hdwF` at the same `kO` (one head, one entry before the window).

* **`towKey_S`**: the tower root of `stS` carries the key `some P.kOpen` (`rfl`);
* **`hkT_S`**: every root equation `stS .. tower = (kT, ⟨startMsg domT, _⟩)` (the `hcT` of `hwT_BJS`) forces
  `kT = some P.kOpen`: the premise `hkT` is not a free choice, it is the tower root's key;
* **`cfgKOpen_S`**: the block configuration S installs at every block, `(jpS cfg sJ k).cfg`, has `K_open = P.kOpen`
  (so the window's key, the heads' key and the verifier's key are one value);
* **`hsE_S`**: at S's heads `hdwF` the head shape holds at `sHd = sEnt = 1` (`BatHdS.hshT_F`), and `1 ≤ 10`,
  `1 < 10` (`hsE` and `hsT` at `aT = 10`, `BatGL.gdLen_of`).

No premise carries a conclusion; no probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWX`'s (the start map at the deployed keys is injective; failure
control: a run key equal to `K_open` at the plan's domain collides).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatKP

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWX (stS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (hdwF hshT_F)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (Lq : ℕ)
  (sJ : ClsStmt Hdr) (h64 : 64 ≤ Lq) (hL : (startMsg cfg.domain).length ≤ Lq) (cnt m2 wB : ℕ)

/-- S's first-rung segment parameters at the public instance's block key and NTT log. -/
local notation "PS" => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB

/-- **The tower root of S's root map carries `some P.kOpen`** (`rfl`). -/
theorem towKey_S : (stS cfg Lq sJ h64 hL JRootT.tower).1 = some (PS).kOpen := rfl

/-- **`hkT` at S** (module header): the `.first` window's root equation at S's tower root forces `kT = some
P.kOpen`. -/
theorem hkT_S (kT : Option Dig) (domT : List UInt8) (hLT : (startMsg domT).length ≤ Lq)
    (hcT : stS cfg Lq sJ h64 hL JRootT.tower = (kT, ⟨startMsg domT, hLT⟩)) : kT = some (PS).kOpen :=
  (congrArg Prod.fst hcT).symm.trans (towKey_S cfg Lq sJ h64 hL cnt m2 wB)

/-- **S's block configuration's `K_open` is `P.kOpen`** at every block. -/
theorem cfgKOpen_S (k : ℕ) : (jpS cfg sJ k).cfg.kOpen = (PS).kOpen := by
  rw [(SBPar.jpS_hJt cfg sJ k).2]
  exact (BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB).1

end AtS

section Heads

variable {L : ℕ} {SrcC FP Oo : Type} (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (kO : Dig) (hkO : Ks (some kO)) (key : Option Dig) (nH mH : ℕ) (Jp : ℕ → JParams SrcC FP)
  (nB lo hi : ℕ → ℕ) (o0 : JOut)

/-- **`hsE` (and `hsT` at `aT = 10`) at S's `.first` heads** (module header): the head shape of `hdwF` holds at
`sHd = sEnt = 1`, and `1 ≤ 10`, `1 < 10`. -/
theorem hsE_S (k : Fin blocks) :
    HdShape (hdwF Rw Ks off Wf hW hW64 kO hkO key nH mH Jp nB lo hi o0 k (Oo := Oo)) (stepsF Rw Ks L off Wf hW hW64)
      1 1 ∧ (1 : ℕ) ≤ 10 ∧ (1 : ℕ) < 10 :=
  ⟨hshT_F Rw Ks off Wf hW hW64 kO hkO key nH mH Jp nB lo hi o0 k, by decide, by decide⟩

end Heads

/-! ## Non-vacuity -/

/-- `BatWX`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatWX.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatWX.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatKP
