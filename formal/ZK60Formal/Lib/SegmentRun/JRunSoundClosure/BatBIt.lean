/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a), part 4: **the bind
window's ITEMS at S's run, at the cut operations** (towards `FstMsg`'s premise `hBi` in `BatMsg.msgCore`).

* **`bindIt_St`** (twin of `BatTk.gdBS_St` / `BatTk.fstHdr_SAt`, same premises as `fstHdr_SAt` without the run
  header): at S's run from acceptance, the bind window's heads `BatSZ.hdBS … (opBt N opF) sHdB e n` carry exactly the
  first `N` lifted items of block `k`'s recorded operations `opF`, those operations number `N + 2` (the tower's two
  closing absorbs follow the cut), and every item of them fits under the block key.

The proof is `gdBS_St`'s whole-step parse of the cut operations (`BatSZ.zJT_ok`), then `BatMsg.hdBS_items` and
`BatMsg.liftF_take`. Named premises: as `BatTk.fstHdr_SAt` (run facts `hA`, `hop`, `hw`; the profile pins `hP`, `hsA`,
`hsH`; the window constants `hsHd`, `he`, `hN`, `hn`; public choices); none carries a conclusion. No probability bound;
the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatTk`'s (the cut of `[a, b]` at `1` is `[a]`; at `2` it is not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatMsg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatBIt

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (NIt NItB FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JTower (JHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS GdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWR (hokZ_WS hWr_WS hw_WS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1 towAb2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGd (recB_S fitB_S goodS_acc vSJlen_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTk (opBt opBt_app bindY_len gdBS_St)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (Ks : Option Dig → Prop) [DecidablePred Ks]
  (gO kr m2 wB : ℕ) (lat : List ℕ) (kO : Dig)
  (hW : ∀ c, 0 < WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat c)
  (hW64 : ∀ c, WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat c ≤ 2 ^ 64)
  (key : Option Dig) (hk : Ks key) (hkey : key ≠ some kO) {α : Type} (opF : α → List Op) (N sHdB e n : ℕ)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (bi : BlkInst4 K Lq BlockSrc FP S Lay) (Ar : OC (QB Lq) Dig α) (G : QB Lq → Dig)

include hkey in
/-- **THE BIND WINDOW'S ITEMS AT S'S RUN AT THE CUT OPERATIONS** (module header). -/
theorem bindIt_St (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opF (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH)
    (hsHd : sHdB + 265 * k = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 8)
    (he : e = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 72)
    (hN : N = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 229) (hn : N ≤ n)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain bi.jp k (hdrLenS cfg sJ k) G (bi.A.run G) bga rs acc) :
    (hdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
        (offS kO (jIncPart (pDS cfg)).sq gO) key hk (opBt N opF) sHdB e n (Ar.run G)).flatMap
        (stepsF (fun _ => false) Ks Lq (offS kO (jIncPart (pDS cfg)).sq gO)
          (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64).items
      = (liftF (fun _ => false) Ks Lq key hk (opItems 0 (opF (Ar.run G)))).take N
    ∧ (opF (Ar.run G)).length = N + 2
    ∧ ∀ it ∈ opItems 0 (opF (Ar.run G)), NIt.Fits (fun _ => false) Lq (.std key it) := by
  have hk26 : k < 26 := by
    have : blocks = 26 := rfl
    omega
  obtain ⟨hgood, hcs⟩ := goodS_acc Lq cfg sJ decOut d0 o0 bi G hL20 hL64 hd0 h0 k hkb b hA hP LC hs hL bga rs acc hw
  have hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length := by
    rw [hP]
    exact SBPar.jpS_hgt cfg sJ k
  have hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k := by
    rw [← hA]
    exact hgood.1
  obtain ⟨aR, hR, va1, vh1, term1, h1561, h1, h2⟩ := recB_S Lq cfg sJ decOut d0 o0 opF bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hd0 h0 k b hA hop hsl rfl hP hsA hsH
  have hfitR := (fitB_S Lq key opF bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 aR hR va1 vh1 term1 h1561 h1
    hgood).2
  have hg := gdBS_St Lq cfg sJ decOut d0 o0 Ks gO kr m2 wB lat kO hW hW64 key hk hkey opF N sHdB e n bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 hd0 h0 k hk26 b hA hop rfl rfl rfl hP hsA hsH hgood hcs hsHd he
    hN hn
  have hX := vSJlen_S (SBHs2.prMS cfg sJ k hkb bi.jp hP) Lq (bi.A.run G) hgood hcs hgt
  have hS23 : (SBHs2.prMS cfg sJ k hkb bi.jp hP).S = 23 := rfl
  -- the header parse, the own-range rule and the rule at the bind's draw counter
  have hhs' : (SBHs2.prMS cfg sJ k hkb bi.jp hP).hdrSq = (jIncPart (pDS cfg)).sq + 1091 * k := by
    show (jIncPart (pDS cfg)).sq + k * 1091 = _
    ring
  have hshp : Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots = 819 := by
    rw [hP]
    exact (SBHs2.jpS_shape cfg sJ k).2
  have hsh : Link.fullSq bi.jp.P 0 (bi.A.run G).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots :=
    RunHdJ.goodOJ_hsh _ (bi.A.run G) hgood (by rw [hS23]; norm_num)
  obtain ⟨P0, bs, hP0, hbl, hbs, hhdr⟩ := BatHd.vOCS_hdr Lq cfg sJ decOut d0 o0 hL20 hd0 h0 k b G hsl
  have hokZ := hokZ_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey P0 bs k ((cfg.pubAt b.1).blockDigest k) hP0
    hbl hk26 hbs (BatHb.h64_S cfg) (bi.A.run G).1.1 (by rw [hA]; exact hhdr)
  have hWr := hWr_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey (SBHs2.prMS cfg sJ k hkb bi.jp hP) k hk26
    rfl hhs' hshp
  have hw' := hw_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey (SBHs2.prMS cfg sJ k hkb bi.jp hP) k hk26
    (BatHb.h64_S cfg) rfl hhs' hshp (bi.A.run G) hgood.2.1 hsh
  -- the cut operations and their whole-step parse
  have hT : opBt N opF (Ar.run G) = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) (bi.A.run G))
      ++ Link.stpsOps (Link.opsStps (towAb1 aR hR va1 vh1) ++ [.sq 156]) :=
    opBt_app N opF (Ar.run G) _ _ h2 (by rw [List.length_append, hX, bindY_len, hN, hS23])
  obtain ⟨hokW, hopsZ⟩ := BatSZ.zJT_ok (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat)
    (offS kO (jIncPart (pDS cfg)).sq gO) key (SBHs2.prMS cfg sJ k hkb bi.jp hP) (bi.A.run G) hgood hsh hWr hokZ
    (Link.opsStps (towAb1 aR hR va1 vh1)) (BatSO.abOnly_ab1 aR hR va1 vh1) 156 hw' (by norm_num) []
    (fun s hs => absurd hs List.not_mem_nil)
  rw [List.append_nil] at hokW
  have hWops : Link.stpsOps ((CBHdr.parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1
        ++ CBBR.ownStps (SBHs2.prMS cfg sJ k hkb bi.jp hP) (bi.A.run G))
      ++ (Link.opsStps (towAb1 aR hR va1 vh1) ++ [.sq 156])) = opBt N opF (Ar.run G) := by
    rw [hT, Link.stpsOps_append, hopsZ]
  have hfit' : ∀ it ∈ opItems 0 (opBt N opF (Ar.run G)), NIt.Fits (fun _ => false) Lq (.std key it) := by
    intro it hit
    unfold opBt at hit
    rw [BatMsg.opItems_takeB] at hit
    exact hfitR it (List.mem_of_mem_take hit)
  have hI := BatMsg.hdBS_items (fun _ => false) Ks (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
    (offS kO (jIncPart (pDS cfg)).sq gO) key hk (opBt N opF) sHdB e n (Ar.run G) hg _ hWops.symm hokW hfit'
  refine ⟨?_, ?_, hfitR⟩
  · rw [hI]
    unfold opBt
    exact (BatMsg.liftF_take (fun _ => false) Ks key hk (opF (Ar.run G)) N hfitR).symm
  · have h2l : (Link.stpsOps (Link.opsStps (towAb2 term1))).length = 2 := by
      rw [Link.stpsOps_opsStps]
      rfl
    rw [h2, List.length_append, List.length_append, hX, bindY_len, h2l, hN, hS23]

end AtS

/-! ## Non-vacuity -/

/-- `BatTk`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatTk.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatTk.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatBIt
