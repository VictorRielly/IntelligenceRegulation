/-
D108, the S bundle's window system (the J7 instance lane), the replay's tower values, piece 3: **`FstBatS`'s
header conjuncts at S's run from acceptance**, with the run header's values THE ACCEPTANCE'S CLAIM VALUES.

* **`recA_S`**: block `k`'s per-block operations at S's pass are `vSJ`'s, the bind's absorbs at the recorded roots
  and the acceptance's values `acc.claims.a.map value`, `acc.claims.h.map value ++ [0]` (`156` of them), its draws and
  its closing absorbs (`RDSv.vOCS_accOps`, `BatOp.vSJ_recS`, `BatSO.towerOps_split`);
* **`fstZ_SAc`** (twin of `BatFz.fstZ_SA` with the values pinned): at every run header `o` with `o.jo` the recorded
  output, its roots, `o.va = acc.claims.a.map value` and `o.vh = acc.claims.h.map value ++ [0]`, the bind window's
  heads are `nHeads` of a whole-step parse of `vSJ` followed by `bindAb o ++ [.sq 156]`;
* **`fstHdr_SA`**: at every such header, `FstBatS`'s header conjuncts that read `o` and the acceptance: `i0J pr o =
  aM + 2·23 + 73`, the claims' values are `o.va`, `o.vh`, `156 = |o.va| + |o.vh|`, the roots, and the bind-heads
  conjunct; such a header exists at any `prevA`, source and rung (`BatFz.jhdR`).

Named premises (none carries a conclusion): as `BatFz.fstZ_SA`, plus `hsE` (the block parameters' source evaluation
is `jpS`'s: a value equation of the instance, `rfl` at S's block instances). No probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the header with the acceptance's values exists at any recorded output,
roots and values (`BatFz.jhdR`), and `i0J`'s arithmetic: `|vSJ| = 1` gives `i0J = 5`; failure control: not `4`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatFz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDFz

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (NIt NItB FirstBlock BlockSrc FirstRungP BlockCfg Role rekeyShaped)
open ZK60.Lib.SegmentRun.JTower (AbOnly JHd bindAb nHeads i0J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS hdBHS GdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWR (hokZ_WS hWr_WS hw_WS WfS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_eq parseR_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1 towAb2 hdrJ zhJ_parse zhJ_len ownX bindPre_len)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGd (recB_S fitB_S gdBS_S goodS_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGd (vSJlen_S)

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
  (key : Option Dig) (hk : Ks key) (hkey : key ≠ some kO) {α : Type} (opB : α → List Op) (sHdB e n a₁ : ℕ)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (bi : BlkInst4 K Lq BlockSrc FP S Lay) (pr : JMProf bi.jp)
variable {W ι : Type} (Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig α) (wB' : W) (Ar : OC (QB Lq) Dig α)
  (G : QB Lq → Dig)

/-- **Block `k`'s per-block operations at S with the acceptance's values**: on block `k`'s acceptance at its recorded
output, the bind's absorbs carry `acc.claims.a.map value` and `acc.claims.h.map value ++ [0]`. -/
theorem recA_S (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (k : ℕ)
    (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k)
    (hS : pr.S = 23) (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH) (hsE : bi.jp.srcEval = (jpS cfg sJ k).srcEval)
    (LC : (HIn → Dig) → LaterCh) (hdrLen : ℕ) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain bi.jp k hdrLen G (bi.A.run G) bga rs acc) :
    ∃ term : Tr, (acc.claims.a.map Block.ZClaim.value).length
        + (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]).length = 156
      ∧ opB (Ar.run G) = Link.stpsOps (vSJ pr (bi.A.run G))
          ++ Link.stpsOps (Link.opsStps (towAb1 (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot
            (acc.claims.a.map Block.ZClaim.value) (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])) ++ [.sq 156])
          ++ Link.stpsOps (Link.opsStps (towAb2 term)) := by
  have hw' := hw
  rw [hA] at hw'
  obtain ⟨opsK, fr, term, h156, hjo, hls⟩ := RDSv.vOCS_accOps Lq cfg sJ d0 decOut o0 hL20 hd0 h0 k b G hsl bi.jp
    hP hsA hsH hsE LC hdrLen bga rs acc hw'
  have hj2 : (bi.A.run G).2 = fr.1 := by rw [hA, hjo]
  refine ⟨term, h156, ?_⟩
  rw [hj2, hop, hls, hA, hjo, BatOp.vSJ_recS cfg sJ pr k hS hP hsA hsH, ← h156, BatSO.towerOps_split]
  simp only [List.append_assoc]

include hkey in
/-- **`FstBatS`'S BIND-HEADS CONJUNCT AT S'S RUN FROM ACCEPTANCE**, at every run header whose values are the
acceptance's claim values. -/
theorem fstZ_SAc (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH) (hsE : bi.jp.srcEval = (jpS cfg sJ k).srcEval)
    (hhd : Wd.heads wB' = hdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n)
    (hsHd : sHdB + 265 * k = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 8)
    (he : e = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 72)
    (hn : (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 231 ≤ n)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain bi.jp k (hdrLenS cfg sJ k) G (bi.A.run G) bga rs acc) :
    ∀ o : JHd, o.jo = bi.A.run G
      → o.aRoot = (bi.A.run G).2.aRoot → o.hRoot = (bi.A.run G).2.hRoot
      → o.va = acc.claims.a.map Block.ZClaim.value → o.vh = acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] →
      ∃ (Z : List Link.Stp) (rB : List (NItB (fun _ => false) Lq)),
        Link.stpsOps Z = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)
        ∧ Link.StpOK (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat (c + offS kO (jIncPart (pDS cfg)).sq gO key))
          0 (Z ++ (bindAb o ++ [.sq 156]))
        ∧ (Wd.heads wB' (Ar.run G)).map Subtype.val
          = nHeads (fun _ => false) Lq key 0 (Z ++ (bindAb o ++ [.sq 156])) ++ rB := by
  have hk26 : k < 26 := by
    have : blocks = 26 := rfl
    omega
  obtain ⟨hgood, hcs⟩ := goodS_acc Lq cfg sJ decOut d0 o0 bi G hL20 hL64 hd0 h0 k hkb b hA hP LC hs hL bga rs acc hw
  have hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k := by
    rw [← hA]
    exact hgood.1
  obtain ⟨aR, hR, va1, vh1, term1, h1561, h1, -⟩ := BatGd.recB_S Lq cfg sJ decOut d0 o0 opB bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hd0 h0 k b hA hop hsl rfl hP hsA hsH
  have hfitR := (fitB_S Lq key opB bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 aR hR va1 vh1 term1 h1561 h1
    hgood).2
  have hg := gdBS_S Lq cfg sJ decOut d0 o0 Ks gO kr m2 wB lat kO hW hW64 key hk hkey opB sHdB e n bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 hd0 h0 k hk26 b hA hop rfl rfl rfl hP hsA hsH hgood hcs hsHd he hn
  obtain ⟨term, -, h2⟩ := recA_S Lq cfg sJ decOut d0 o0 opB bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G
    hL20 hd0 h0 k b hA hop hsl rfl hP hsA hsH hsE LC (hdrLenS cfg sJ k) bga rs acc hw
  intro o ho ha hh hva hvh
  -- the header parse, the own-range rule, the slots' squeezes and the rule at the bind's draw counter
  have hhs' : (SBHs2.prMS cfg sJ k hkb bi.jp hP).hdrSq = (jIncPart (pDS cfg)).sq + 1091 * k := by
    show (jIncPart (pDS cfg)).sq + k * 1091 = _
    ring
  have hshp : Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots = 819 := by
    rw [hP]
    exact (SBHs2.jpS_shape cfg sJ k).2
  have hsh : Link.fullSq bi.jp.P 0 (bi.A.run G).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots :=
    RunHdJ.goodOJ_hsh _ (bi.A.run G) hgood (by rw [show (SBHs2.prMS cfg sJ k hkb bi.jp hP).S = 23 from rfl]; norm_num)
  obtain ⟨P0, bs, hP0, hbl, hbs, hhdr⟩ := BatHd.vOCS_hdr Lq cfg sJ decOut d0 o0 hL20 hd0 h0 k b G hsl
  have hokZ := hokZ_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey P0 bs k ((cfg.pubAt b.1).blockDigest k) hP0
    hbl hk26 hbs (BatHb.h64_S cfg) (bi.A.run G).1.1 (by rw [hA]; exact hhdr)
  have hWr := hWr_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey (SBHs2.prMS cfg sJ k hkb bi.jp hP) k hk26
    rfl hhs' hshp
  have hw := hw_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey (SBHs2.prMS cfg sJ k hkb bi.jp hP) k hk26
    (BatHb.h64_S cfg) rfl hhs' hshp (bi.A.run G) hgood.2.1 hsh
  have hab : bindAb o = Link.opsStps (towAb1 (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot
      (acc.claims.a.map Block.ZClaim.value) (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])) :=
    BatSO.bindAb_ab1 _ _ _ _ o ha hh hva hvh
  have hops : opB (Ar.run G) = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)
      ++ Link.stpsOps (bindAb o ++ [.sq 156]) ++ Link.stpsOps (Link.opsStps (towAb2 term)) := by
    rw [hab, ho]
    exact h2
  have hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo
      ++ (bindAb o ++ [.sq 156]))), NIt.Fits (fun _ => false) Lq (.std key it) := by
    intro it hit
    refine hfitR it ?_
    rw [hops, ← Link.stpsOps_append, opItems_append]
    exact List.mem_append_left _ hit
  rw [← ho] at hgood hsh hokZ hw
  exact BatSZ.fstZ_zJS (fun _ => false) Ks (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
    (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n Wd wB' Ar G (SBHs2.prMS cfg sJ k hkb bi.jp hP) o 156 hhd
    hg hgood hsh hWr hokZ hw (by norm_num) _ (BatSO.abOnly_ab2 term) hops hfit

include hkey in
/-- **`FstBatS`'S HEADER CONJUNCTS AT S'S RUN FROM ACCEPTANCE**: at every run header `o` with the recorded output,
its roots and the acceptance's claim values, `i0J pr o = aM + 2·23 + 73`, the claims' values are `o.va` / `o.vh`,
`156 = |o.va| + |o.vh|`, the roots are the output's, and the bind-heads conjunct holds (`fstZ_SAc`). -/
theorem fstHdr_SA (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH) (hsE : bi.jp.srcEval = (jpS cfg sJ k).srcEval)
    (hhd : Wd.heads wB' = hdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n)
    (hsHd : sHdB + 265 * k = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 8)
    (he : e = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 72)
    (hn : (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 231 ≤ n)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain bi.jp k (hdrLenS cfg sJ k) G (bi.A.run G) bga rs acc)
    (o : JHd) (ho : o.jo = bi.A.run G) (ha : o.aRoot = (bi.A.run G).2.aRoot) (hh : o.hRoot = (bi.A.run G).2.hRoot)
    (hva : o.va = acc.claims.a.map Block.ZClaim.value)
    (hvh : o.vh = acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) :
    i0J (SBHs2.prMS cfg sJ k hkb bi.jp hP) o = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 73
      ∧ o.jo.2.aRoot = o.aRoot ∧ o.jo.2.hRoot = o.hRoot
      ∧ acc.claims.a.map Block.ZClaim.value = o.va ∧ acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh
      ∧ 156 = o.va.length + o.vh.length
      ∧ ∃ (Z : List Link.Stp) (rB : List (NItB (fun _ => false) Lq)),
        Link.stpsOps Z = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)
        ∧ Link.StpOK (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat (c + offS kO (jIncPart (pDS cfg)).sq gO key))
          0 (Z ++ (bindAb o ++ [.sq 156]))
        ∧ (Wd.heads wB' (Ar.run G)).map Subtype.val
          = nHeads (fun _ => false) Lq key 0 (Z ++ (bindAb o ++ [.sq 156])) ++ rB := by
  obtain ⟨hgood, hcs⟩ := goodS_acc Lq cfg sJ decOut d0 o0 bi G hL20 hL64 hd0 h0 k hkb b hA hP LC hs hL bga rs acc hw
  have hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length := by
    rw [hP]
    exact SBPar.jpS_hgt cfg sJ k
  have hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k := by
    rw [← hA]
    exact hgood.1
  obtain ⟨term, h156, -⟩ := recA_S Lq cfg sJ decOut d0 o0 opB bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G
    hL20 hd0 h0 k b hA hop hsl rfl hP hsA hsH hsE LC (hdrLenS cfg sJ k) bga rs acc hw
  have hX := vSJlen_S (SBHs2.prMS cfg sJ k hkb bi.jp hP) Lq (bi.A.run G) hgood hcs hgt
  refine ⟨?_, by rw [ho, ha], by rw [ho, hh], hva.symm, hvh.symm, by rw [hva, hvh, h156], fstZ_SAc Lq cfg sJ decOut
    d0 o0 Ks gO kr m2 wB lat kO hW hW64 key hk hkey opB sHdB e n bi Wd wB' Ar G hL20 hL64 hd0 h0 k hkb b hA hop hP hsA
    hsH hsE hhd hsHd he hn LC hs hL bga rs acc hw o ho ha hh hva hvh⟩
  show (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)).length + 4 = _
  have hS : (SBHs2.prMS cfg sJ k hkb bi.jp hP).S = 23 := rfl
  rw [ho, hX, hS]

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- `i0J`'s arithmetic on a one-operation `vSJ`. -/
theorem fxI0_ok : [Op.squeeze].length + 4 = 5 := rfl

/-- **Failure control**: not `4`. -/
theorem fxI0_bad : [Op.squeeze].length + 4 ≠ 4 := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises x := x.length = 1
  honestAccepts x := x.length + 4 = 5 ∧ (∀ (jo : JOut) (va vh : List Fp2) (pv : Dig) (sc : BlockSrc) (rg : FirstRungP),
      ∃ o : JHd, o.jo = jo ∧ o.aRoot = jo.2.aRoot ∧ o.hRoot = jo.2.hRoot ∧ o.va = va ∧ o.vh = vh ∧ o.prevA = pv
        ∧ o.src = sc ∧ o.rung = rg) ∧ [Op.squeeze].length + 4 ≠ 4

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.squeeze], rfl, fxI0_ok, fun jo va vh pv sc rg => BatFz.jhdR jo va vh pv sc rg, fxI0_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDFz
