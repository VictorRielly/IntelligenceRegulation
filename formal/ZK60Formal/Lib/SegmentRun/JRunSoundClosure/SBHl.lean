/-
Profile J v2 (D109), lane J7b, the census data `co` at S on the recording census replay (`SBCz2.J7CenOpZ2`), item 1:
**the listed census chain's length `hℓr`**, bounded through the faithful record (`SBFa.fKs_jVerT`) and the recording
joint verification's budget (`SBRb2.jVerT_bounded`).

* **`cenOps_len_le`**: on EVERY run of the recording census replay, the census operations number at most `8 + bJ`,
  where `bJ` bounds the recording joint verification: the child's eight header absorbs, then the record, whose every
  operation fits (`SBOk.okR_jVerT`), so it asks one query per operation (`RepTwI.jOpsOC_log_length`), and its queries
  are the verification's joint-keyed log entries (`SBFa.fKs_jVerT`, the child is keyed by the joint key:
  `SBPe.bindDec`, `SWTlA.jcNewOC_key`);
* **`hlr_C`** (generic): `J7CenOpZ2.hℓr` at the listing `rep := fun G => SBPe.repC .. ((A.bind RbC2 ..).run G)` and any
  `ℓ ≥ 8 + bJ` (the listed chain's items are the census operations' items, `SBPe.hdC_items`);
* **`lJS`** (`8 + (7500 + chainB 1 J.later)` = `16,797`), **`lJS_eq`**, **`hlr_S`**: the field at S's authenticator
  `auLeaf lrV2OC.oc` (budget `SBRb2.jVerT_bounded` at `CenAuSJ.auContract_S`), tags `tgS cfg`, joint key `kJS cfg`,
  under the key separation `NoTrJk.keySepJS`, for every adversary `A`, every replay `P2`, every `C`, `nL`.

Premises: `2^20 ≤ Lq < 2^64`, the census offset `off (some kJ) = 0`, `ℓ ≥ 8 + bJ`. Public facts only; none carries a
conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the length cap at S is `16,797`, below the census window's position
room `2^62` with a positive record allowance; failure control: a record of `2^62` operations exceeds it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBWb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBOk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBSz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCoT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTlA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepTwI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrJk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHl

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 RbC2 jVerT dropT jVerT_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (cenOps cenOps_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (nsCen WfC geoS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFa (AuK fKs_jVerT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPe (repC RbC2_runN1 RbC2_runN2 RbC2_runSS bindDec hdC_items auK_leaf)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J bindJointOC jointChildOps jointChildOps_length)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (chainB)

/-! ## 1. The census operations' count on every run, and `hℓr` -/

section Gen

variable {L : ℕ} (kJ : Dig) (off : Option Dig → UInt64)
  (hW : ∀ k, 0 < WfC (nsCen shield3bOutJointGeo.later) k)
  (hW64 : ∀ k, WfC (nsCen shield3bOutJointGeo.later) k ≤ 2 ^ 64)

/-- **THE CENSUS OPERATIONS NUMBER AT MOST `8 + bJ` ON EVERY RUN** of the recording census replay, when `bJ` bounds
the recording joint verification. -/
theorem cenOps_len_le (hL : 65536 ≤ L) {σ : Type} (au : AuOC L) (tags : Role → MTag) (hau : AuK (KsC kJ) au tags)
    (C : JointCfg) (nL : ℕ) (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (bJ : ℕ)
    (hJ : ∀ sites child ws root fr tl,
      (jVerT au tags C nL shield3bOutJointGeo sites child ws root fr tl).Bounded bJ)
    (b : σ × List (List UInt8)) (G : QB L → Dig) :
    (cenOps kJ shield3bOutJointGeo ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)).length ≤ 8 + bJ := by
  cases hx : (P2 b).run G with
  | none =>
    rw [RbC2_runN1 au tags C nL P2 kJ shield3bOutJointGeo b G hx]
    exact Nat.zero_le _
  | some x =>
    cases hz : (bindJointOC (L := L) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1).run G with
    | none =>
      rw [RbC2_runN2 au tags C nL P2 kJ shield3bOutJointGeo b G x hx hz]
      exact Nat.zero_le _
    | some z =>
      obtain ⟨key, hkey, -, -, hch⟩ := bindDec kJ shield3bOutJointGeo G x.1 x.2.1 x.2.2.1 z hz
      rw [RbC2_runSS au tags C nL P2 kJ shield3bOutJointGeo b G x z hx hz,
        cenOps_some kJ shield3bOutJointGeo b (dropT x) z _ key hkey, List.length_append, jointChildOps_length]
      have hK : KsC kJ z.2.1.key := by
        show z.2.1.key = some kJ
        rw [hch, jOpsOC_run, runOps_key, SWTlA.jcNewOC_key]
      have latS : SWTwB.LatOK shield3bOutJointGeo.later := by
        unfold SWTwB.LatOK
        decide
      obtain ⟨r, -, hsh⟩ := (SBOk.okR_jVerT L hL au tags C nL shield3bOutJointGeo latS x.2.2.1 z.2.1 z.2.2
        x.2.1 x.2.2.2.1 x.2.2.2.2 geoS.1 G).2
      have hfa := fKs_jVerT (KsC kJ) G au tags hau C nL shield3bOutJointGeo x.2.2.1 z.2.1 hK z.2.2 x.2.1 x.2.2.2.1
        x.2.2.2.2
      generalize hv : jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2 = V
        at hfa hsh
      have hB : V.Bounded bJ := by
        rw [← hv]
        exact hJ _ _ _ _ _ _
      have e1 := RepTwI.jOpsOC_log_length G z.2.1 (V.run G).2 hsh.1
      have h2 : (TailKs.fKs (KsC kJ) (V.runLog G).2).length ≤ (V.runLog G).2.length := List.length_filter_le _ _
      have h3 := OC.runLog_length_le G V bJ hB
      rw [hfa, e1] at h2
      omega

/-- **`J7CenOpZ2.hℓr` AT THE CENSUS LISTING `repC`**, for every adversary `A` and any `ℓ ≥ 8 + bJ`. -/
theorem hlr_C (hL : 65536 ≤ L) (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    {σ : Type} (au : AuOC L) (tags : Role → MTag) (hau : AuK (KsC kJ) au tags) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (A : OC (QB L) Dig (σ × List (List UInt8)))
    (bJ : ℕ) (hJ : ∀ sites child ws root fr tl,
      (jVerT au tags C nL shield3bOutJointGeo sites child ws root fr tl).Bounded bJ)
    (ℓ : ℕ) (hℓ : 8 + bJ ≤ ℓ) :
    ∀ G, ∀ q ∈ repC kJ off ((A.bind (RbC2 au tags C nL P2 kJ shield3bOutJointGeo)).run G),
      (q.2.flatMap (stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64).items).length ≤ ℓ := by
  intro G q hq
  rw [OC.run_bind] at hq
  have hitems := hdC_items kJ off hW hW64 hL hL64 hoff hfitC au tags C nL P2 (A.run G) G
  have hlen := congrArg List.length hitems
  rw [List.length_map, List.length_map, opItems_length] at hlen
  have hc := cenOps_len_le kJ hL au tags hau C nL P2 bJ hJ (A.run G) G
  generalize hhd : hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) off (some kJ) rfl
    (cenOps kJ shield3bOutJointGeo) ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo (A.run G)).run G) = hds at hlen
  have hq' : q ∈ [((), hds)] := by
    unfold repC at hq
    split at hq
    · rw [← hhd]
      exact hq
    · cases hq
  rw [List.mem_singleton] at hq'
  subst hq'
  dsimp only
  omega

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (tgS kJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (auContract_S)

/-- **The listed census chain's length cap at S**: the child's eight header absorbs and the recording joint
verification's budget at S's leaf computation. -/
def lJS : ℕ := 8 + (7500 + chainB 1 shield3bOutJointGeo.later)

theorem lJS_eq : lJS = 16797 := by
  unfold lJS
  rw [SBRb2.chainJ_eq]

variable {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  (off : Option Dig → UInt64)
  (hW : ∀ k, 0 < WfC (nsCen shield3bOutJointGeo.later) k)
  (hW64 : ∀ k, WfC (nsCen shield3bOutJointGeo.later) k ≤ 2 ^ 64)

/-- **`J7CenOpZ2.hℓr` AT S**: S's authenticator, tags and joint key, for every adversary `A`, every replay `P2`, every
`C`, `nL`, and every `ℓ ≥ lJS`. -/
theorem hlr_S (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hoff : off (some (kJS cfg)) = 0) (C : JointCfg) (nL : ℕ)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option PreOut2))
    (A : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) (ℓ : ℕ) (hℓ : lJS ≤ ℓ) :
    ∀ G, ∀ q ∈ repC (kJS cfg) off ((A.bind (RbC2 (auLeaf (lrV2OC (L := Lq)).oc) (tgS cfg) C nL P2 (kJS cfg)
        shield3bOutJointGeo)).run G),
      (q.2.flatMap (stepsF R_J (KsC (kJS cfg)) Lq off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64).items).length
        ≤ ℓ :=
  hlr_C (kJS cfg) off hW hW64 (by omega) hL64 hoff (SBSz.hfitC_S (by omega) (kJS cfg))
    (auLeaf (lrV2OC (L := Lq)).oc) (tgS cfg) (auK_leaf (kJS cfg) (tgS cfg) (NoTrJk.keySepJS cfg).2.1) C nL P2 A
    (7500 + chainB 1 shield3bOutJointGeo.later)
    (fun sites child ws root fr tl => jVerT_bounded lrV2OC (auContract_S (by omega)) (tgS cfg) C nL
      shield3bOutJointGeo sites child ws root fr tl) ℓ hℓ

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity: the length cap at S fits the census window's position room `2^62` with a positive
record allowance; failure control: a record of `2^62` operations exceeds the room. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = lJS
  honestAccepts n := (n ≤ 2 ^ 62 ∧ 8 < n) ∧ ¬ (8 + 2 ^ 62 ≤ 2 ^ 62)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨lJS, rfl, by rw [lJS_eq]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHl
