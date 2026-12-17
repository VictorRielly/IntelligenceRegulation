/-
D108, the S bundle's window system (the J7 instance lane), the bind window at S, piece 5: **`hbh` AT S'S RUN**
(`BatZB.BindHdZ` at the bind window of block `k`, S's step rule `WinSWf.WfS` at the block key's offset `offS`), from
`BatSZ.bindHdZ_zJS` with every input but the window's own guard, the acceptance's profile shape and the fits
discharged at S's recording pass.

* **`h64_S`**: `inSq + 28366 < 2^64` (IN-C's squeezes at S are at most its `602` operations);
* **`bindHdZ_S`**: at a block instance whose prover reads block `k` of S's pass `SBHBr.vOCS` (`hA`), whose bind window
  reads the pass's per-block operations (`hop`) with heads `BatSZ.hdBS` (`hhd`), at a profile with `S = 23`, header
  length `hdrLenS k`, header squeezes `inSq + k·1091` (S's `SBHs2.prMS`) and S's block parameters: `BindHdZ` holds on
  every guarded output (`GdBS`) of the profile's shape (`GoodOJ`) whose per-block operations' items fit under the block
  key (the last conjunct of `RungGJ.GateR`). The header parse (`hokZ`, from `BatHd.vOCS_hdr` and `BatWR.hokZ_WS`), the
  own-range rule (`BatWR.hWr_WS`), the slots' squeeze count (`RunHdJ.goodOJ_hsh`), the rule at the bind's draw counter
  (`BatWR.hw_WS`, `wT = 156`) and the split of the recorded operations (`BatOp.vOCS_hops`) are proved here.

Named premises (none carries a conclusion): value equations of the instance (`hA`, `hop`, `hhd`, the profile's
numbers and parameters, as `SBHs2.prMS` / `SBInst.jpS` give them by `rfl`), the free choices `hd0`, `h0`, `hL20`,
`k < 26`, `key ≠ some kO`; facts of the run at the oracle: the guard `GdBS` (the window's definition), `GoodOJ`
(`SBRc.goodOJ_accG` from block `k`'s acceptance), the fits, `|vSJ| ≤ a₁` (`a₁ := i0J pr o` in `FstBatS`). No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWR`'s (the rule reads `156` at the bind's draw counter of block `0` at
`cIn = 5`; failure control: on the tower key the offset is not `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSZ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunHdJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHb

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (NIt FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JTower (AbOnly)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS GdBS bindHdZ_zJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS tlWS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWR (hokZ_WS hWr_WS hw_WS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutPadS (part_sq_le hpsDS)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **IN-C's squeezes at S leave the gap list's room**: `inSq + 28366 < 2^64`. -/
theorem h64_S : (jIncPart (pDS cfg)).sq + 28366 < 2 ^ 64 := by
  have h1 := part_sq_le (jIncPart (pDS cfg)) (hpsDS cfg)
  rw [SBHs2.pDS_len] at h1
  have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  omega

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (Ks : Option Dig → Prop) [DecidablePred Ks]
  (gO kr m2 wB : ℕ) (lat : List ℕ) (kO : Dig)
  (hW : ∀ c, 0 < WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat c)
  (hW64 : ∀ c, WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat c ≤ 2 ^ 64)
  (key : Option Dig) (hk : Ks key) (hkey : key ≠ some kO) {α : Type} (opB : α → List Op) (sHdB e n a₁ : ℕ)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (bi : BlkInst4 K Lq SrcC FP S Lay) (pr : JMProf bi.jp)
variable {W ι : Type} (Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig α) (wB' : W) (Ar : OC (QB Lq) Dig α)
  (G : QB Lq → Dig)

include hkey in
/-- **`hbh` AT S'S RUN**: `BindHdZ` at block `k`'s bind window on every guarded output of the profile's shape whose
per-block operations' items fit, with the header parse, the own-range rule, the slots' squeeze count, the rule at the
bind's draw counter and the recorded split proved at S's pass. -/
theorem bindHdZ_S (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (k : ℕ) (hk26 : k < 26) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hS : pr.S = 23) (hhl : pr.hdrLen = hdrLenS cfg sJ k) (hhs : pr.hdrSq = (jIncPart (pDS cfg)).sq + k * 1091)
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH)
    (hhd : Wd.heads wB' = hdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n)
    (hg : GdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n (Ar.run G))
    (hgood : GoodOJ pr Lq (bi.A.run G))
    (hfitR : ∀ it ∈ opItems 0 (opB (Ar.run G)), NIt.Fits (fun _ => false) Lq (.std key it))
    (hlen : (Link.stpsOps (vSJ pr (bi.A.run G))).length ≤ a₁) :
    BindHdZ (fun _ => false) Ks (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) a₁ key
      (offS kO (jIncPart (pDS cfg)).sq gO) bi pr Wd wB' Ar G := by
  have hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k := by
    rw [← hA, hgood.1, hhl]
  have hhs' : pr.hdrSq = (jIncPart (pDS cfg)).sq + 1091 * k := by rw [hhs]; ring
  have hshp : Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots = 819 := by
    rw [hP]
    exact (SBHs2.jpS_shape cfg sJ k).2
  have hsh : Link.fullSq bi.jp.P 0 (bi.A.run G).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots :=
    RunHdJ.goodOJ_hsh pr (bi.A.run G) hgood (by rw [hS]; norm_num)
  obtain ⟨P0, bs, hP0, hbl, hbs, hhdr⟩ := BatHd.vOCS_hdr Lq cfg sJ decOut d0 o0 hL20 hd0 h0 k b G hsl
  have hokZ := hokZ_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey P0 bs k ((cfg.pubAt b.1).blockDigest k) hP0
    hbl hk26 hbs (h64_S cfg) (bi.A.run G).1.1 (by rw [hA]; exact hhdr)
  have hWr := hWr_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey pr k hk26 hS hhs' hshp
  have hw := hw_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey pr k hk26 (h64_S cfg) hS hhs' hshp
    (bi.A.run G) hgood.2.1 hsh
  obtain ⟨ab, T, hab, hT, hops⟩ := BatOp.vOCS_hops Lq cfg sJ decOut d0 o0 hd0 h0 k b G hsl pr hS hP hsA hsH
  rw [← hA, ← hop] at hops
  have hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr (bi.A.run G) ++ (ab ++ [.sq 156]))),
      NIt.Fits (fun _ => false) Lq (.std key it) := by
    intro it hit
    refine hfitR it ?_
    rw [hops, ← Link.stpsOps_append, opItems_append]
    exact List.mem_append_left _ hit
  exact bindHdZ_zJS (fun _ => false) Ks (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
    (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n a₁ bi pr Wd wB' Ar G hhd hg hgood hsh hWr hokZ ab hab 156
    hw (by norm_num) T hT hops hfit hlen

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: `BatWR`'s (the rule reads `156` at block `0`'s bind draw counter at `cIn = 5`;
failure control: on the tower key the offset is not `0`). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatWR.nonVacuitySpec.Fixture
  premises x := BatWR.nonVacuitySpec.premises x
  honestAccepts x := BatWR.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  BatWR.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHb
