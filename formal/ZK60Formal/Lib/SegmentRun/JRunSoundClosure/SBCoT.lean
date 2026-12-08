/-
Profile J v2 (D109), lane J7b, the census data `co` at S on the recording census replay (`SBCz2.J7CenOpZ2`): **the
replay facts at S's twin replay `P2S`, transferred through `SBPq.preOf_PreOCS2S`** (the coordinator's PreOCS-twin
ruling: they are the reduction lane's facts at `SBX.PreOCS`, not re-proved), and the recording replay's budget at S.

* **`P2S Lq hL20 cfg`** (S's twin replay: `SBPq.PreOCS2` at `SBPq.kcS2` with S's hashing steps `XsS.XsS` and S's
  oracle-free steps `KcS.RpS`, `KcS.BpS`), **`preOf_P2S`** (its projection IS the reduction lane's replay
  `PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS ..) (BpS ..))`);
* the transferred fields: **`hPre2S`** (`J7CenOpZ2.hPre` at `qPre := qPreC cfg (csS cfg)`, from `XsS.hPreS`),
  **`hqPre2S`** (`XsS.hqPreS`), **`hPreK2S`**, **`hPreT2S`** (`RedKT.hPreK_S`, `RedKT.hPreT_S`), **`hPreM2S`**
  (`XsS.hPreMS`, only the public domain pin);
* the recording replay's budget at S's leaf computation `lrV2OC` with S's authenticator contract
  `CenAuSJ.auContract_S`: **`bVS`**, **`hRbB_S`** (`J7CenOpZ2.hRbB`), **`hbV_S`** (`J7CenOpZ2.hbV`: `bVS ≤ 2^26`,
  `SBRb2.bV2_room`).

No premise carries a conclusion (`hdom` is the public domain pin). No probability bound; the constant is untouched.
Every object is S's (`cfg.pubAt`, `viDS`, `pDS`, `icsDS`, `XsS`, `lrV2OC`, `auContract_S`); no v1 record meets a
rule-`lr` one in a defeq check.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the recording replay's budget at a replay of budget `0` is `17,989`,
inside `2^26`; failure control: at a replay budget `2^26` the room check fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedKT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.XsS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenAuSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCoT

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.ProtocolClassify
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (chainB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcS RpS BpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBC0 (qPreC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS csS hPreS hqPreS hPreMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RedKT (hPreK_S hPreT_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPq (PreOCS2 kcS2 preOf_PreOCS2S PreOCS2S_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 preOf RbC2 RbC2_bounded bV2_room)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (auContract_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (kJS)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S'S TWIN REPLAY**: `SBPq.PreOCS2` at S's continuation with the tail. -/
noncomputable def P2S : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option PreOut2) :=
  PreOCS2 Lq cfg (kcS2 Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg))

/-- **Its projection is the reduction lane's replay at S.** -/
theorem preOf_P2S :
    preOf (P2S Lq hL20 cfg) = PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) :=
  preOf_PreOCS2S Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)

/-- **`hPre` at S** (`J7CenOpZ2.hPre`, from `XsS.hPreS`). -/
theorem hPre2S : ∀ o, (P2S Lq hL20 cfg o).Bounded (qPreC cfg (csS cfg)) :=
  fun o => PreOCS2S_bounded Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg) _ o (hPreS cfg Lq hL20 o)

/-- **`hqPre` at S.** -/
theorem hqPre2S : qPreC cfg (csS cfg) ≤ 2 ^ 25 := hqPreS cfg

/-- **`hPreK` at S** (`RedKT.hPreK_S` through the projection). -/
theorem hPreK2S : ∀ b G, ∀ e ∈ ((preOf (P2S Lq hL20 cfg) b).runLog G).2, e.1.1 ≠ some (kJS cfg) := by
  rw [preOf_P2S]
  exact hPreK_S Lq cfg hL20 (RpS Lq hL20 cfg) (BpS Lq cfg)

/-- **`hPreT` at S** (`RedKT.hPreT_S` through the projection). -/
theorem hPreT2S : ∀ b G x, (preOf (P2S Lq hL20 cfg) b).run G = some x → x.1.key ≠ some (kJS cfg) := by
  rw [preOf_P2S]
  exact hPreT_S Lq cfg hL20 (RpS Lq hL20 cfg) (BpS Lq cfg)

/-- **`hPreM` at S** (`XsS.hPreMS` through the projection; only the public domain pin). -/
theorem hPreM2S (hdom : cfg.domain = jRunDomainBytes) (A : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) :
    ∀ s G
      (T : RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) G)
        (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
        (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      (preOf (P2S Lq hL20 cfg) (s, (advF A).run G)).run G = some (T.tr2, T.root, T.wc, fr) := by
  rw [preOf_P2S]
  exact hPreMS cfg Lq hL20 hdom A

/-- The recording replay's budget at S. -/
noncomputable def bVS : ℕ := qPreC cfg (csS cfg) + (1200 + (7500 + chainB 1 shield3bOutJointGeo.later))

/-- **`hRbB` at S** (`SBRb2.RbC2_bounded` at `lrV2OC`, `auContract_S`). -/
theorem hRbB_S (h64 : 64 ≤ Lq) (tg : Role → MTag) (C : JointCfg) (nL : ℕ) (kJ : Dig) :
    ∀ b, (RbC2 (auLeaf (lrV2OC (L := Lq)).oc) tg C nL (P2S Lq hL20 cfg) kJ shield3bOutJointGeo b).Bounded
      (bVS cfg) :=
  fun b => RbC2_bounded lrV2OC (auContract_S h64) tg C nL (P2S Lq hL20 cfg) kJ shield3bOutJointGeo _
    (hPre2S Lq hL20 cfg) b

/-- **`hbV` at S** (`SBRb2.bV2_room`). -/
theorem hbV_S : bVS cfg ≤ 2 ^ 26 := bV2_room _ (hqPreS cfg)

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity: at a replay budget `0` the recording replay's budget fits `2^26`; failure control:
at a replay budget `2^26` it does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 0
  honestAccepts q := q + (1200 + (7500 + chainB 1 shield3bOutJointGeo.later)) ≤ 2 ^ 26
    ∧ ¬ (2 ^ 26 + (1200 + (7500 + chainB 1 shield3bOutJointGeo.later)) ≤ 2 ^ 26)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, bV2_room 0 (by norm_num), by
    rw [ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2.chainJ_eq]; norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCoT
