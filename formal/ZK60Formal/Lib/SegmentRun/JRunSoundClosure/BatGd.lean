/-
D108, the S bundle's window system (the J7 instance lane), the bind window at S, piece 6: **`hbh`'s RUN FACTS AT AN
ACCEPTING RUN** (`BatHb.bindHdZ_S`'s guard, profile shape, fits and length bound, from block `k`'s acceptance at S).

* **`vSJlen_S`**: on an output of the profile's shape with a core of the block's shape, `|vSJ| = aM + (2S + 69)`;
* **`recB_S`**: block `k`'s per-block operations at S's pass are `vSJ`'s, then the bind's four absorbs, its `156`
  draws and its two closing absorbs (`BatOp.vOCS_ops`, `BatOp.vSJ_recS`, `BatSO.towerOps_split`);
* **`fitB_S`** (`bindHdZ_S`'s `hfitR`): every item of the per-block operations fits under the block key (`vSJ`'s
  operations by `GoodOJ`, the tower's by `JRunInst.jTowerOps_fit` at `|va| + |vh| = 156`);
* **`gdBS_S`** (`bindHdZ_S`'s `hg`): the guard `BatSZ.GdBS` holds at `sHdB + 265·k = aM + 8` (the header's parse,
  the own part, `M`'s five steps and three of the bind's absorbs: `BindEvJ.bindHd_take`, `CBHdrJ.zhJ_len`,
  `CBHdrJ.bindPre_len`), `e = aM + 2S + 72` (`= i0J - 1`) and any `n ≥ aM + 2S + 231` (all the per-block items);
* **`goodS_acc`**: `GoodOJ` at S's block-`k` profile `SBHs2.prMS` from block `k`'s acceptance `JAccWG` at any later
  chain (`SBRc.goodOJ_accG` with `SBDc.hdecS` and `SBHs2.vOCS_hsq`);
* **`bindHdZ_SA`**: **`hbh` AT S'S RUN FROM ACCEPTANCE**: `BindHdZ` at block `k`'s bind window with every run fact of
  `bindHdZ_S` discharged from the acceptance; what remains are value equations of the instance, the window's
  constants and free choices.

Named premises (none carries a conclusion): the instance's value equations (`hA`, `hop`, `hhd`, `hP`, `hsA`, `hsH`),
the window constants' equations (`hsHd`, `he`, `hn`, `ha₁`: each a choice of a number, met by `sHdBS`, `eS`, `nS`,
`a₁S` below), free choices (`hL20`, `hL64`, `hd0`, `h0`, `k < 26`, `key ≠ some kO`), the deployed domain's facts `hs`,
`hL` (met at the run domain, `FarDepSJ.hsDomS`), and the acceptance itself. No probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the guard's constants at the first block's profile numbers
(`aM = 2000`, `S = 23`, `k = 1`: `sHdB = 1743`, `e = 2118`); failure control: one head more breaks `sHdB + 265·k =
aM + 8`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBDc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatGd

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (NIt FirstBlock BlockSrc FirstRungP BlockCfg Role rekeyShaped)
open ZK60.Lib.SegmentRun.JTower (AbOnly)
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

/-! ## 1. Counts of a block run of the profile's shape -/

section Cnt

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ)

/-- **`|vSJ| = aM + (2S + 69)`** on an output of the profile's shape whose core has the block's shape. -/
theorem vSJlen_S (jo : JOut) (hgood : GoodOJ pr L jo) (hcs : CoreShape J.P.geom jo.2)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length) :
    (Link.stpsOps (vSJ pr jo)).length = pr.aM + (2 * pr.S + 69) := by
  have hfl := (Link.slots_shape J.P ([], jo.2) hcs hgt).1
  rw [vSJ_ops_length]
  simp only [jAllOps, List.length_append, hgood.1, jRootOps_length, Link.fullOps_length, hfl, JMProf.aM]

/-- **`|ownX| = 16 + shapeLen`** on a core of the block's shape. -/
theorem ownX_len (jo : JOut) (hcs : CoreShape J.P.geom jo.2) (hgt : J.P.geom.slots.length = J.P.geom.terms.length) :
    (ownX (J := J) jo).length = 16 + Link.shapeLen J.P 0 J.P.geom.slots := by
  have hfl := (Link.slots_shape J.P ([], jo.2) hcs hgt).1
  simp only [ownX, List.length_append, jRootOps_length, Link.fullOps_length, hfl]

/-- No item is rekey-shaped under the rule refusing every label. -/
theorem noRk (t : TItem) : ¬ rekeyShaped (fun _ => false) t := by
  cases t with
  | absorb l x => exact fun h => Bool.false_ne_true h.1
  | squeeze _ => exact fun h => h

end Cnt

/-! ## 2. At S -/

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
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (bi : BlkInst4 K Lq SrcC FP S Lay) (pr : JMProf bi.jp)
variable {W ι : Type} (Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig α) (wB' : W) (Ar : OC (QB Lq) Dig α)
  (G : QB Lq → Dig)

/-- **Block `k`'s per-block operations at S** are `vSJ`'s, then the bind's four absorbs, `156` draws, two absorbs. -/
theorem recB_S (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (k : ℕ)
    (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k)
    (hS : pr.S = 23) (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH) :
    ∃ (aR hR : Dig) (va vh : List Fp2) (term : Tr), va.length + vh.length = 156
      ∧ opB (Ar.run G) = Link.stpsOps (vSJ pr (bi.A.run G)) ++ jTowerOps aR hR va vh term
      ∧ opB (Ar.run G) = Link.stpsOps (vSJ pr (bi.A.run G))
          ++ Link.stpsOps (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156])
          ++ Link.stpsOps (Link.opsStps (towAb2 term)) := by
  obtain ⟨opsK, fr, va, vh, term, h156, hjo, hls⟩ := BatOp.vOCS_ops Lq cfg sJ decOut d0 o0 hd0 h0 k b G hsl
  have h1 : opB (Ar.run G) = Link.stpsOps (vSJ pr (bi.A.run G)) ++ jTowerOps fr.1.aRoot fr.1.hRoot va vh term := by
    rw [hop, hls, hA, hjo, BatOp.vSJ_recS cfg sJ pr k hS hP hsA hsH]
    simp only [List.append_assoc]
  refine ⟨fr.1.aRoot, fr.1.hRoot, va, vh, term, h156, h1, ?_⟩
  rw [h1, ← h156, BatSO.towerOps_split]
  simp only [List.append_assoc]

/-- **`hfitR` AT S**: every item of block `k`'s per-block operations fits under the block key. -/
theorem fitB_S (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (aR hR : Dig) (va vh : List Fp2) (term : Tr)
    (h156 : va.length + vh.length = 156)
    (h1 : opB (Ar.run G) = Link.stpsOps (vSJ pr (bi.A.run G)) ++ jTowerOps aR hR va vh term)
    (hgood : GoodOJ pr Lq (bi.A.run G)) :
    (∀ op ∈ opB (Ar.run G), op.len ≤ Lq)
      ∧ ∀ it ∈ opItems 0 (opB (Ar.run G)), NIt.Fits (fun _ => false) Lq (.std key it) := by
  have hf : ∀ op ∈ opB (Ar.run G), op.len ≤ Lq := by
    intro op hop'
    rw [h1, List.mem_append] at hop'
    rcases hop' with h | h
    · exact hgood.2.2.2.1 op h
    · exact jTowerOps_fit aR hR va vh term Lq hL20 (by omega) (by omega) op h
  refine ⟨hf, fun it hit => ?_⟩
  obtain ⟨h2, h3⟩ := opItems_fit Lq hL64 0 _ hf it hit
  exact ⟨h2, h3, noRk it⟩

include hkey in
/-- **THE GUARD AT S'S RUN** (`bindHdZ_S`'s `hg`): at `sHdB + 265·k = aM + 8`, `e = aM + 2S + 72` and
`n ≥ aM + 2S + 231`, `GdBS` holds on every output of the profile's shape with a core of the block's shape. -/
theorem gdBS_S (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hk26 : k < 26) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hS : pr.S = 23) (hhl : pr.hdrLen = hdrLenS cfg sJ k) (hhs : pr.hdrSq = (jIncPart (pDS cfg)).sq + k * 1091)
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH)
    (hgood : GoodOJ pr Lq (bi.A.run G)) (hcs : CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsHd : sHdB + 265 * k = pr.aM + 8) (he : e = pr.aM + 2 * pr.S + 72) (hn : pr.aM + 2 * pr.S + 231 ≤ n) :
    GdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n (Ar.run G) := by
  have hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length := by
    rw [hP]
    exact SBPar.jpS_hgt cfg sJ k
  have hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k := by
    rw [← hA, hgood.1, hhl]
  have hhs' : pr.hdrSq = (jIncPart (pDS cfg)).sq + 1091 * k := by rw [hhs]; ring
  have hshp : Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots = 819 := by
    rw [hP]
    exact (SBHs2.jpS_shape cfg sJ k).2
  have hsh : Link.fullSq bi.jp.P 0 (bi.A.run G).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots :=
    RunHdJ.goodOJ_hsh pr (bi.A.run G) hgood (by rw [hS]; norm_num)
  obtain ⟨P0, bs, hP0, hbl, hbs, hhdr⟩ := BatHd.vOCS_hdr Lq cfg sJ decOut d0 o0 hL20 hd0 h0 k b G hsl
  have hhdrA : (bi.A.run G).1.1 = hdrJ P0 bs k ((cfg.pubAt b.1).blockDigest k) := by rw [hA]; exact hhdr
  have hokZ := hokZ_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey P0 bs k ((cfg.pubAt b.1).blockDigest k) hP0
    hbl hk26 hbs (BatHb.h64_S cfg) (bi.A.run G).1.1 hhdrA
  have hWr := hWr_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey pr k hk26 hS hhs' hshp
  have hw := hw_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey pr k hk26 (BatHb.h64_S cfg) hS hhs' hshp
    (bi.A.run G) hgood.2.1 hsh
  obtain ⟨aR, hR, va, vh, term, h156, h1, h2⟩ :=
    recB_S Lq cfg sJ decOut d0 o0 opB bi pr Ar G hd0 h0 k b hA hop hsl hS hP hsA hsH
  have hfop := (fitB_S Lq key opB bi pr Ar G hL20 hL64 aR hR va vh term h156 h1 hgood).1
  -- the whole-step parse of the per-block operations
  obtain ⟨hokW, hopsZ⟩ := BatSZ.zJT_ok (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat)
    (offS kO (jIncPart (pDS cfg)).sq gO) key pr (bi.A.run G) hgood hsh hWr hokZ
    (Link.opsStps (towAb1 aR hR va vh)) (BatSO.abOnly_ab1 aR hR va vh) 156 hw (by norm_num)
    (Link.opsStps (towAb2 term)) (BatSO.abOnly_ab2 term)
  -- abbreviations
  have hZh : Link.stpsOps (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1) = (bi.A.run G).1.1 := parseR_ops _ _
  have hWops : Link.stpsOps ((parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
      ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156]) ++ Link.opsStps (towAb2 term)) = opB (Ar.run G) := by
    rw [h2, Link.stpsOps_append, Link.stpsOps_append, hopsZ]
  have hparse : parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (opB (Ar.run G))
      = (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
        ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156]) ++ Link.opsStps (towAb2 term) :=
    parseR_eq _ _ _ hWops hokW
  -- every head of the whole parse is an item of the per-block operations, and fits
  have hmem : ∀ t ∈ Link.stpHeads 0 ((parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
      ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156]) ++ Link.opsStps (towAb2 term)),
      t.Ok ∧ t.len ≤ Lq := by
    intro t ht
    have h := Link.stpHeads_mem _ 0 _ hokW t ht
    rw [hWops] at h
    exact opItems_fit Lq hL64 0 _ hfop t h
  -- the header's parse length
  have hZlen : (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1).length + 265 * k = pr.hdrLen := by
    rw [WfS_run (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey, hhdrA,
      zhJ_parse (jIncPart (pDS cfg)).sq P0 bs k _ _ hP0 hbl hk26 hbs (BatHb.h64_S cfg), zhJ_len P0 bs k _ hbl hbs,
      ← hhdrA, hgood.1]
  have hox := ownX_len (bi.A.run G) hcs hgt
  have hX := vSJlen_S pr Lq (bi.A.run G) hgood hcs hgt
  have haM : pr.aM = pr.hdrLen + 16 + Link.shapeLen bi.jp.P 0 bi.jp.P.geom.slots := rfl
  unfold BatSZ.GdBS hdBHS
  rw [hparse]
  refine ⟨?_, ?_⟩
  · -- the first `sHdB` heads: the header's parse, the own part, `M`, three of the bind's absorbs
    obtain ⟨hl3, ho3⟩ := bindPre_len pr (bi.A.run G) hgood _ hZh ((towAb1 aR hR va vh).take 3)
    have hsplit : (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
        ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156]) ++ Link.opsStps (towAb2 term)
        = (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
          (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G)
            ++ Link.opsStps ((towAb1 aR hR va vh).take 3))
          ++ (Link.opsStps ((towAb1 aR hR va vh).drop 3) ++ [.sq 156] ++ Link.opsStps (towAb2 term)) := by
      conv_lhs => rw [← List.take_append_drop 3 (towAb1 aR hR va vh), Link.opsStps_append]
      simp only [List.append_assoc]
    have hokW' := hokW
    rw [hsplit] at hokW'
    have hokP := ZK60.Lib.SegmentRun.JTower.stpOK_left _ 0 _ _ hokW'
    have hfitP : ∀ t ∈ Link.stpHeads 0 (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G)
          ++ Link.opsStps ((towAb1 aR hR va vh).take 3)), t.Ok ∧ t.len ≤ Lq := by
      intro t ht
      refine hmem t ?_
      rw [hsplit, ZK60.Lib.SegmentRun.JTower.stpHeads_append]
      exact List.mem_append_left _ ht
    have h := ZK60.Lib.SegmentRun.JTowerSound.BindEvJ.bindHd_take (fun _ => false) Ks
      (offS kO (jIncPart (pDS cfg)).sq gO) (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64 key hk _
      (Link.opsStps ((towAb1 aR hR va vh).drop 3) ++ [.sq 156] ++ Link.opsStps (towAb2 term)) hokP hfitP
      (fun t _ => noRk t)
    have h3 : ((towAb1 aR hR va vh).take 3).length = 3 := rfl
    rw [hl3, h3] at h
    rw [ho3, h3] at h
    rw [hsplit]
    have hs' : sHdB = (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1).length + (ownX (J := bi.jp) (bi.A.run G)).length
        + 5 + 3 := by omega
    rw [hs', h]
    omega
  · -- all heads: every per-block item
    have h := ZK60.Lib.SegmentRun.JTowerSound.BindEvJ.bindHd_take (fun _ => false) Ks
      (offS kO (jIncPart (pDS cfg)).sq gO) (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64 key hk _ [] hokW hmem
      (fun t _ => noRk t)
    rw [List.append_nil] at h
    have hle := CBHdrJ.liftF_len_le (fun _ => false) Ks (L := Lq) key hk (Link.stpHeads 0
      ((parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
        ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156]) ++ Link.opsStps (towAb2 term)))
    rw [ZK60.Lib.SegmentRun.JTower.stpHeads_length] at hle
    rw [List.take_of_length_le hle, hWops] at h
    rw [h, h2]
    have e1 : (Link.stpsOps (Link.opsStps (towAb1 aR hR va vh) ++ [Link.Stp.sq 156])).length = 160 := by
      rw [Link.stpsOps_append, Link.stpsOps_opsStps, List.length_append]
      have a : (towAb1 aR hR va vh).length = 4 := rfl
      have c : (Link.stpsOps [Link.Stp.sq 156]).length = 156 := by
        simp only [Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.append_nil,
          List.length_replicate]
      rw [a, c]
    have e2 : (Link.stpsOps (Link.opsStps (towAb2 term))).length = 2 := by
      rw [Link.stpsOps_opsStps]
      rfl
    rw [List.length_append, List.length_append, e1, e2, hX]
    omega

/-- **`GoodOJ` and the block's core shape FROM BLOCK `k`'S ACCEPTANCE AT S** (at S's block-`k` profile
`SBHs2.prMS`, any later chain `LC`): `SBRc.goodOJ_accG` with `SBDc.hdecS` and `SBHs2.vOCS_hsq`. -/
theorem goodS_acc (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)) (hP : bi.jp.P = (jpS cfg sJ k).P)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain bi.jp k (hdrLenS cfg sJ k) G (bi.A.run G) bga rs acc) :
    GoodOJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) Lq (bi.A.run G) ∧ CoreShape bi.jp.P.geom (bi.A.run G).2 := by
  have h' : SBVer.JBlockAccG LC cfg.key cfg.domain bi.jp k (hdrLenS cfg sJ k) G
      (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)) := by
    rw [← hA]
    exact hw.1
  have hc := SBDc.hdecS Lq cfg sJ decOut d0 o0 h0 LC bi.jp k b G h'
  rw [← hA, ← hP] at hc
  have hsq := SBHs2.vOCS_hsq Lq cfg sJ decOut d0 o0 hL20 hd0 h0 k b G h'.1
  rw [← hA] at hsq
  have hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length := by
    rw [hP]
    exact SBPar.jpS_hgt cfg sJ k
  have hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ Lq ∧ 55 + 16 * slotTerms bi.jp.P j ≤ Lq := by
    intro j hj
    rw [hP] at hj ⊢
    refine ⟨SBPar.jpS_hgeom cfg sJ k j hj, ?_⟩
    rw [SBPar.jpS_P] at hj ⊢
    exact SBPar.jPkR_geomL lrV2 _ _ _ _ _ Lq hL20 k j hj
  exact ⟨SBRc.goodOJ_accG (SBHs2.prMS cfg sJ k hkb bi.jp hP) LC lrV2 hL20 hL64 cfg.key cfg.domain hs hL k
    (SBHs2.prS_hPm cfg sJ k hkb bi.jp hP) hgt hgeomL G (bi.A.run G) bga rs acc hw hc hsq, hc.2⟩

include hkey in
/-- **`hbh` AT S'S RUN FROM ACCEPTANCE**: `BindHdZ` at block `k`'s bind window (S's block-`k` profile `SBHs2.prMS`)
on every oracle at which block `k`'s verifier accepts (`JAccWG` at any later chain, the first conjunct of J6's
events `SBVer.evFirstG` …), at the window constants `sHdB + 265·k = aM + 8`, `e = aM + 2S + 72`,
`n ≥ aM + 2S + 231`, `a₁ ≥ aM + 2S + 69` (`consts_S`: all four met at once, with `e = a₁ - 1`). -/
theorem bindHdZ_SA (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH)
    (hhd : Wd.heads wB' = hdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n)
    (hsHd : sHdB + 265 * k = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 8)
    (he : e = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 72)
    (hn : (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 231 ≤ n)
    (ha₁ : (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 69 ≤ a₁)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain bi.jp k (hdrLenS cfg sJ k) G (bi.A.run G) bga rs acc) :
    BindHdZ (fun _ => false) Ks (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) a₁ key
      (offS kO (jIncPart (pDS cfg)).sq gO) bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Wd wB' Ar G := by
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
  obtain ⟨aR, hR, va, vh, term, h156, h1, -⟩ := recB_S Lq cfg sJ decOut d0 o0 opB bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hd0 h0 k b hA hop hsl rfl hP hsA hsH
  have hfit := (fitB_S Lq key opB bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 aR hR va vh term h156 h1
    hgood).2
  have hg := gdBS_S Lq cfg sJ decOut d0 o0 Ks gO kr m2 wB lat kO hW hW64 key hk hkey opB sHdB e n bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 hd0 h0 k hk26 b hA hop rfl rfl rfl hP hsA hsH hgood hcs hsHd he hn
  have hX := vSJlen_S (SBHs2.prMS cfg sJ k hkb bi.jp hP) Lq (bi.A.run G) hgood hcs hgt
  have hS : (SBHs2.prMS cfg sJ k hkb bi.jp hP).S = 23 := rfl
  exact BatHb.bindHdZ_S Lq cfg sJ decOut d0 o0 Ks gO kr m2 wB lat kO hW hW64 key hk hkey opB sHdB e n a₁ bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Wd wB' Ar G hL20 hd0 h0 k hk26 b hA hop rfl rfl rfl hP hsA hsH hhd hg hgood hfit
    (by rw [hX, hS]; omega)

/-- **The window constants are met at once** (`sHdB`, `e = a₁ - 1`, `n`, `a₁ = aM + 2S + 73`, the value of `i0J`
at a header of the block's run). -/
theorem consts_S (k : ℕ) (hkb : k < blocks) {J : JParams SrcC FP} (hP : J.P = (jpS cfg sJ k).P) :
    ∃ sHdB e n a₁ : ℕ, sHdB + 265 * k = (SBHs2.prMS cfg sJ k hkb J hP).aM + 8
      ∧ e = (SBHs2.prMS cfg sJ k hkb J hP).aM + 2 * 23 + 72
      ∧ (SBHs2.prMS cfg sJ k hkb J hP).aM + 2 * 23 + 231 ≤ n
      ∧ (SBHs2.prMS cfg sJ k hkb J hP).aM + 2 * 23 + 69 ≤ a₁ ∧ e + 1 = a₁ := by
  have h1 : (SBHs2.prMS cfg sJ k hkb J hP).aM = hdrLenS cfg sJ k + 16 + Link.shapeLen J.P 0 J.P.geom.slots := rfl
  have h2 := SBHs2.hdrLenS_eq cfg sJ k
  refine ⟨(SBHs2.prMS cfg sJ k hkb J hP).aM + 8 - 265 * k, (SBHs2.prMS cfg sJ k hkb J hP).aM + 2 * 23 + 72,
    (SBHs2.prMS cfg sJ k hkb J hP).aM + 2 * 23 + 231, (SBHs2.prMS cfg sJ k hkb J hP).aM + 2 * 23 + 73, ?_, rfl,
    le_rfl, by omega, by omega⟩
  rw [h1, h2]
  omega

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The guard's constants at the profile numbers `aM = 2000`, `S = 23`, block `1`. -/
def fxBg : ℕ × ℕ := (1743, 2118)

theorem fxBg_ok : fxBg.1 + 265 * 1 = 2000 + 8 ∧ fxBg.2 = 2000 + 2 * 23 + 72 := ⟨rfl, rfl⟩

/-- **Failure control**: one head more breaks `sHdB + 265·k = aM + 8`; and no item is rekey-shaped under the rule
refusing every label (a digest-sized absorb included). -/
theorem fxBg_bad : ¬ rekeyShaped (fun _ => false) (.absorb [] (List.replicate 32 0)) ∧ ¬ (fxBg.1 + 1 + 265 * 1 = 2000 + 8) :=
  ⟨noRk _, by decide⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x.1 + 265 * 1 = 2000 + 8 ∧ x.2 = 2000 + 2 * 23 + 72
  honestAccepts x := ¬ rekeyShaped (fun _ => false) (.absorb [] (List.replicate 32 0)) ∧ ¬ (x.1 + 1 + 265 * 1 = 2000 + 8)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxBg, fxBg_ok, fxBg_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatGd
