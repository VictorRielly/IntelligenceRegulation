/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a): **S'S BIND WINDOW
ENDED AT THE BIND'S DRAWS** (the anchor point of the code: `bind_with_zero_policy` anchors the outer state after the
draws, before the tower's two closing absorbs).

* generic: **`opBt n opB`** (the recorded operations cut at `n`), **`opBt_app`** (a cut at the left part's length is the
  left part), **`hdBS_whole`** (on a guarded output whose recorded operations are those of a whole-step list `W` that
  parses under the rule and fits, the heads are exactly `nHeads key 0 W`), **`fstZ_whole`** (the bind-heads conjunct
  with NO rest: the heads are `nHeads` of `Z ++ (bindAb o ++ [.sq wT])` exactly);
* the per-block window at S: **`nBtS k := aMS k + 275`** (the item count through the draws), **`hdBFt`** (`BatSZ.hdBS`
  at `opBt (nBtS k) (opBk k)`, cap `nBtS k`), **`hshB_St`** (`hshB` at S's bind constants);
* at S's run from acceptance: **`gdBS_St`** (the guard at the cut operations, twin of `BatGd.gdBS_S`), **`fstHdr_SAt`**
  (twin of `RDFz.fstHdr_SA` at the cut operations: `i0J`, the values, the roots, and the bind heads `nHeads (Z ++
  (bindAb o ++ [.sq 156]))` with NO rest).

Named premises (none carries a conclusion): as `RDFz.fstHdr_SA`, with the cut `N = aM + 2·23 + 229` and the cap
`N ≤ n`. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the cut of `[a, b]` at `1` is `[a]` (`fxCut_ok`); failure control: the
cut at `2` is not `[a]` (`fxCut_bad`), so the cut point is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDFz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHdS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTk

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS hdBHS GdBS hdBS_pos hdBS_shape liftNK_appS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF liftF_val)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWR (hokZ_WS hWr_WS hw_WS WfS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_eq parseR_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1 towAb2 hdrJ zhJ_parse zhJ_len ownX bindPre_len)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGd (recB_S fitB_S goodS_acc vSJlen_S noRk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (opBk aMS sHdBS eBS OutT)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)

/-! ## 1. Generic: the cut operations and the whole heads -/

section Gen

/-- **The recorded operations cut at `n`.** -/
def opBt {α : Type} (n : ℕ) (opB : α → List Op) : α → List Op := fun a => (opB a).take n

/-- **A cut at the left part's length is the left part.** -/
theorem opBt_app {α : Type} (n : ℕ) (opB : α → List Op) (a : α) (X Y : List Op) (h : opB a = X ++ Y)
    (hn : X.length = n) : opBt n opB a = X := by
  unfold opBt
  rw [h, ← hn]
  exact List.take_left' rfl

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (off : Option Dig → UInt64)
  (key : Option Dig) (hk : Ks key) {α : Type} (opB : α → List Op)

/-- **THE WHOLE HEADS**: on a guarded output whose recorded operations are those of a whole-step list `W` that parses
under the rule and fits, the heads are exactly `nHeads key 0 W`. -/
theorem hdBS_whole (sHdB e n : ℕ) (a : α) (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a)
    (W : List Link.Stp) (hops : opB a = Link.stpsOps W) (hok : Link.StpOK (fun c => Wf (c + off key)) 0 W)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps W), NIt.Fits R L (.std key it)) :
    (hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n a).map Subtype.val = nHeads R L key 0 W := by
  have hfit' : ∀ t ∈ Link.stpHeads 0 W, (NIt.std key t).Fits R L := fun t ht =>
    hfit t (Link.stpHeads_mem _ 0 W hok t ht)
  have h := liftNK_appS R L key (Link.stpHeads 0 W) [] hfit'
  rw [List.append_nil] at h
  rw [hdBS_pos R Ks L Wf hW hW64 off key hk opB sHdB e n a hg]
  unfold hdBHS
  rw [hops, parseR_eq _ _ W rfl hok, liftF_val, h]
  exact List.append_nil _

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {W ι : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig)

/-- **`FstBatS`'s bind-heads conjunct with NO rest** (`Y := bindAb o ++ [.sq wT]`, the recorded operations exactly
`vSJ`'s and `Y`'s). -/
theorem fstZ_whole {J : JParams SrcC FP} (prJ : JMProf J) (o : JHd) (wT sHdB e n : ℕ)
    (hhd : Wd.heads wB = hdBS R Ks L Wf hW hW64 off key hk opB sHdB e n)
    (hg : GdBS R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G))
    (hgood : GoodOJ prJ L o.jo) (hsh : Link.fullSq J.P 0 o.jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, prJ.hdrSq ≤ k → k < prJ.cM + (2 * prJ.S + 67) →
      Wf (UInt64.ofNat k + off key) = prJ.W (UInt64.ofNat k))
    (hokZ : Link.StpOK (fun c => Wf (c + off key)) 0 (parseR (fun c => Wf (c + off key)) o.jo.1.1))
    (hw : Wf (UInt64.ofNat (Link.sqN (Link.stpsOps (vSJ prJ o.jo))) + off key) = wT) (hw0 : 0 < wT)
    (hops : opB (Ar.run G) = Link.stpsOps (vSJ prJ o.jo) ++ Link.stpsOps (bindAb o ++ [.sq wT]))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ prJ o.jo ++ (bindAb o ++ [.sq wT]))), NIt.Fits R L (.std key it)) :
    ∃ Z : List Link.Stp,
      Link.stpsOps Z = Link.stpsOps (vSJ prJ o.jo)
      ∧ Link.StpOK (fun c => Wf (c + off key)) 0 (Z ++ (bindAb o ++ [.sq wT]))
      ∧ (Wd.heads wB (Ar.run G)).map Subtype.val = nHeads R L key 0 (Z ++ (bindAb o ++ [.sq wT])) := by
  have hab : AbOnly (bindAb o) := by
    intro s hs
    simp only [bindAb, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  obtain ⟨hok, hops1⟩ := BatSZ.zJT_ok Wf off key prJ o.jo hgood hsh hWr hokZ (bindAb o) hab wT hw hw0 []
    (fun s hs => absurd hs List.not_mem_nil)
  rw [List.append_nil] at hok
  have hfZ : ∀ it ∈ opItems 0 (Link.stpsOps ((parseR (fun c => Wf (c + off key)) o.jo.1.1 ++ ownStps prJ o.jo)
      ++ (bindAb o ++ [.sq wT]))), NIt.Fits R L (.std key it) := by
    rw [Link.stpsOps_append, hops1, ← Link.stpsOps_append]
    exact hfit
  refine ⟨_, hops1, hok, ?_⟩
  rw [hhd]
  refine hdBS_whole R Ks L Wf hW hW64 off key hk opB sHdB e n (Ar.run G) hg _ ?_ hok hfZ
  rw [hops, Link.stpsOps_append (parseR (fun c => Wf (c + off key)) o.jo.1.1 ++ ownStps prJ o.jo), hops1]

end Gen

/-! ## 2. The per-block window at S's constants -/

section Win

variable {L : ℕ} {Oo : Type} (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (key : Option Dig) (hk : Ks key) (sHdB eB nB : Fin blocks → ℕ)

/-- **Block `k`'s `.bind` heads, ended at the draws**: `hdBS` at block `k`'s operations cut at `nB k`, cap `nB k`. -/
noncomputable def hdBFt (k : Fin blocks) : OutT Oo → List (ItF Rw Ks L) :=
  hdBS Rw Ks L Wf hW hW64 off key hk (opBt (nB k) (opBk k)) (sHdB k) (eB k) (nB k)

/-- **`hshB`** at block `k`, at any `a₁` with `a₁ - 1 = eB k`. -/
theorem hshB_Ft (k : Fin blocks) (a₁ : ℕ) (h : a₁ - 1 = eB k) :
    HdShape (hdBFt Rw Ks off Wf hW hW64 key hk sHdB eB nB k (Oo := Oo)) (stepsF Rw Ks L off Wf hW hW64) (sHdB k)
      (a₁ - 1) := by
  rw [h]
  exact hdBS_shape Rw Ks L Wf hW hW64 off key hk (opBt (nB k) (opBk k)) (sHdB k) (eB k) (nB k)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **S's bind window's item count through the draws**: `aM + 275` (`aM + 2·23 + 229`: `vSJ`'s `aM + 115`, the
bind's four absorbs and `156` draws). -/
noncomputable def nBtS (k : ℕ) : ℕ := aMS cfg sJ k + 275

/-- **`hshB` at S's per-block bind constants, ended at the draws** (`a₁ := a₁S`). -/
theorem hshB_St (k : Fin blocks) :
    HdShape (hdBFt Rw Ks off Wf hW hW64 key hk (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1)
        (fun j => nBtS cfg sJ j.1) k (L := L) (Oo := Oo))
      (stepsF Rw Ks L off Wf hW hW64) (sHdBS cfg sJ k.1) (BatHdS.a₁S cfg sJ k.1 - 1) :=
  hshB_Ft Rw Ks off Wf hW hW64 key hk (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => nBtS cfg sJ j.1)
    k (BatHdS.a₁S cfg sJ k.1) (BatHdS.constsS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).2.2.2.2

end Win

/-! ## 3. At S's run from acceptance, at the cut operations -/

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
variable (bi : BlkInst4 K Lq BlockSrc FP S Lay) (pr : JMProf bi.jp)
variable {W ι : Type} (Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig α) (wB' : W) (Ar : OC (QB Lq) Dig α)
  (G : QB Lq → Dig)

/-- The bind's absorbs and draws carry `160` operations. -/
theorem bindY_len (aR hR : Dig) (va vh : List Fp2) :
    (Link.stpsOps (Link.opsStps (towAb1 aR hR va vh) ++ [Link.Stp.sq 156])).length = 160 := by
  rw [Link.stpsOps_append, Link.stpsOps_opsStps, List.length_append]
  have a : (towAb1 aR hR va vh).length = 4 := rfl
  have c : (Link.stpsOps [Link.Stp.sq 156]).length = 156 := by
    simp only [Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.append_nil,
      List.length_replicate]
  rw [a, c]

include hkey in
/-- **THE GUARD AT S'S RUN AT THE CUT OPERATIONS** (twin of `BatGd.gdBS_S`): at `sHdB + 265·k = aM + 8`,
`e = aM + 2S + 72`, the cut `N = aM + 2S + 229` and `N ≤ n`, `GdBS` holds at `opBt N opF`. -/
theorem gdBS_St (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hk26 : k < 26) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opF (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hS : pr.S = 23) (hhl : pr.hdrLen = hdrLenS cfg sJ k) (hhs : pr.hdrSq = (jIncPart (pDS cfg)).sq + k * 1091)
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH)
    (hgood : GoodOJ pr Lq (bi.A.run G)) (hcs : CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsHd : sHdB + 265 * k = pr.aM + 8) (he : e = pr.aM + 2 * pr.S + 72) (hN : N = pr.aM + 2 * pr.S + 229)
    (hn : N ≤ n) :
    GdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk (opBt N opF) sHdB e n (Ar.run G) := by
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
    recB_S Lq cfg sJ decOut d0 o0 opF bi pr Ar G hd0 h0 k b hA hop hsl hS hP hsA hsH
  have hfopF := (fitB_S Lq key opF bi pr Ar G hL20 hL64 aR hR va vh term h156 h1 hgood).1
  have hX := vSJlen_S pr Lq (bi.A.run G) hgood hcs hgt
  -- the cut operations
  have hT : opBt N opF (Ar.run G) = Link.stpsOps (vSJ pr (bi.A.run G))
      ++ Link.stpsOps (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156]) :=
    opBt_app N opF (Ar.run G) _ _ h2 (by rw [List.length_append, hX, bindY_len, hN]; omega)
  have hfop : ∀ op ∈ opBt N opF (Ar.run G), op.len ≤ Lq := fun op h => hfopF op (List.mem_of_mem_take h)
  -- the whole-step parse of the cut operations
  obtain ⟨hokW, hopsZ⟩ := BatSZ.zJT_ok (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat)
    (offS kO (jIncPart (pDS cfg)).sq gO) key pr (bi.A.run G) hgood hsh hWr hokZ
    (Link.opsStps (towAb1 aR hR va vh)) (BatSO.abOnly_ab1 aR hR va vh) 156 hw (by norm_num) []
    (fun s hs => absurd hs List.not_mem_nil)
  rw [List.append_nil] at hokW
  have hWops : Link.stpsOps ((parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
      ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156])) = opBt N opF (Ar.run G) := by
    rw [hT, Link.stpsOps_append, hopsZ]
  have hparse : parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (opBt N opF (Ar.run G))
      = (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
        ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156]) :=
    parseR_eq _ _ _ hWops hokW
  have hmem : ∀ t ∈ Link.stpHeads 0 ((parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
      ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156])), t.Ok ∧ t.len ≤ Lq := by
    intro t ht
    have h := Link.stpHeads_mem _ 0 _ hokW t ht
    rw [hWops] at h
    exact opItems_fit Lq hL64 0 _ hfop t h
  have hZlen : (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
      (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1).length + 265 * k = pr.hdrLen := by
    rw [WfS_run (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey, hhdrA,
      zhJ_parse (jIncPart (pDS cfg)).sq P0 bs k _ _ hP0 hbl hk26 hbs (BatHb.h64_S cfg), zhJ_len P0 bs k _ hbl hbs,
      ← hhdrA, hgood.1]
  have hox := BatGd.ownX_len (bi.A.run G) hcs hgt
  have haM : pr.aM = pr.hdrLen + 16 + Link.shapeLen bi.jp.P 0 bi.jp.P.geom.slots := rfl
  unfold BatSZ.GdBS hdBHS
  rw [hparse]
  refine ⟨?_, ?_⟩
  · -- the first `sHdB` heads: the header's parse, the own part, `M`, three of the bind's absorbs
    obtain ⟨hl3, ho3⟩ := bindPre_len pr (bi.A.run G) hgood _ (parseR_ops _ _) ((towAb1 aR hR va vh).take 3)
    have hsplit : (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
        ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156])
        = (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
          (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G)
            ++ Link.opsStps ((towAb1 aR hR va vh).take 3))
          ++ (Link.opsStps ((towAb1 aR hR va vh).drop 3) ++ [.sq 156]) := by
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
      (Link.opsStps ((towAb1 aR hR va vh).drop 3) ++ [.sq 156]) hokP hfitP (fun t _ => noRk t)
    have h3 : ((towAb1 aR hR va vh).take 3).length = 3 := rfl
    rw [hl3, h3] at h
    rw [ho3, h3] at h
    rw [hsplit]
    have hs' : sHdB = (parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1).length + (ownX (J := bi.jp) (bi.A.run G)).length
        + 5 + 3 := by omega
    rw [hs', h]
    omega
  · -- all heads: every item of the cut operations
    have h := ZK60.Lib.SegmentRun.JTowerSound.BindEvJ.bindHd_take (fun _ => false) Ks
      (offS kO (jIncPart (pDS cfg)).sq gO) (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64 key hk _ [] hokW hmem
      (fun t _ => noRk t)
    rw [List.append_nil] at h
    have hle := CBHdrJ.liftF_len_le (fun _ => false) Ks (L := Lq) key hk (Link.stpHeads 0
      ((parseR (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
        (c + offS kO (jIncPart (pDS cfg)).sq gO key)) (bi.A.run G).1.1 ++ ownStps pr (bi.A.run G))
        ++ (Link.opsStps (towAb1 aR hR va vh) ++ [.sq 156])))
    rw [ZK60.Lib.SegmentRun.JTower.stpHeads_length] at hle
    rw [List.take_of_length_le hle, hWops] at h
    rw [h, hT, List.length_append, bindY_len, hX]
    omega

include hkey in
/-- **`FstBatS`'S HEADER CONJUNCTS AT S'S RUN AT THE CUT OPERATIONS** (twin of `RDFz.fstHdr_SA`): at every run header
`o` with the recorded output, its roots and the acceptance's claim values, `i0J pr o = aM + 2·23 + 73`, the claims'
values are `o.va` / `o.vh`, `156 = |o.va| + |o.vh|`, the roots are the output's, and the bind window's heads are
EXACTLY `nHeads` of a whole-step parse of `vSJ` followed by `bindAb o ++ [.sq 156]`. -/
theorem fstHdr_SAt (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hop : opF (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k [])
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH) (hsE : bi.jp.srcEval = (jpS cfg sJ k).srcEval)
    (hhd : Wd.heads wB' = hdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk (opBt N opF) sHdB e n)
    (hsHd : sHdB + 265 * k = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 8)
    (he : e = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 72)
    (hN : N = (SBHs2.prMS cfg sJ k hkb bi.jp hP).aM + 2 * 23 + 229) (hn : N ≤ n)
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
      ∧ ∃ Z : List Link.Stp,
        Link.stpsOps Z = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)
        ∧ Link.StpOK (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat (c + offS kO (jIncPart (pDS cfg)).sq gO key))
          0 (Z ++ (bindAb o ++ [.sq 156]))
        ∧ (Wd.heads wB' (Ar.run G)).map Subtype.val
          = nHeads (fun _ => false) Lq key 0 (Z ++ (bindAb o ++ [.sq 156])) := by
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
  obtain ⟨aR, hR, va1, vh1, term1, h1561, h1, -⟩ := recB_S Lq cfg sJ decOut d0 o0 opF bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hd0 h0 k b hA hop hsl rfl hP hsA hsH
  have hfitR := (fitB_S Lq key opF bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 aR hR va1 vh1 term1 h1561 h1
    hgood).2
  have hg := gdBS_St Lq cfg sJ decOut d0 o0 Ks gO kr m2 wB lat kO hW hW64 key hk hkey opF N sHdB e n bi
    (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G hL20 hL64 hd0 h0 k hk26 b hA hop rfl rfl rfl hP hsA hsH hgood hcs hsHd he
    hN hn
  obtain ⟨term, h156, h2⟩ := RDFz.recA_S Lq cfg sJ decOut d0 o0 opF bi (SBHs2.prMS cfg sJ k hkb bi.jp hP) Ar G
    hL20 hd0 h0 k b hA hop hsl rfl hP hsA hsH hsE LC (hdrLenS cfg sJ k) bga rs acc hw
  have hX := vSJlen_S (SBHs2.prMS cfg sJ k hkb bi.jp hP) Lq (bi.A.run G) hgood hcs hgt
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
  have hw' := hw_WS (jIncPart (pDS cfg)).sq gO kr m2 wB lat kO key hkey (SBHs2.prMS cfg sJ k hkb bi.jp hP) k hk26
    (BatHb.h64_S cfg) rfl hhs' hshp (bi.A.run G) hgood.2.1 hsh
  have hab : bindAb o = Link.opsStps (towAb1 (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot
      (acc.claims.a.map Block.ZClaim.value) (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])) :=
    BatSO.bindAb_ab1 _ _ _ _ o ha hh hva hvh
  have hopsF : opF (Ar.run G) = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)
      ++ Link.stpsOps (bindAb o ++ [.sq 156]) ++ Link.stpsOps (Link.opsStps (towAb2 term)) := by
    rw [hab, ho]
    exact h2
  have hops : opBt N opF (Ar.run G) = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)
      ++ Link.stpsOps (bindAb o ++ [.sq 156]) := by
    refine opBt_app N opF (Ar.run G) _ _ hopsF ?_
    have hS23 : (SBHs2.prMS cfg sJ k hkb bi.jp hP).S = 23 := rfl
    rw [List.length_append, ho, hX, hab, bindY_len, hN, hS23]
  have hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo
      ++ (bindAb o ++ [.sq 156]))), NIt.Fits (fun _ => false) Lq (.std key it) := by
    intro it hit
    refine hfitR it ?_
    rw [hopsF, ← Link.stpsOps_append, opItems_append]
    exact List.mem_append_left _ hit
  rw [← ho] at hgood hsh hokZ hw'
  have hZ := fstZ_whole (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
    (offS kO (jIncPart (pDS cfg)).sq gO) key hk (opBt N opF) Wd wB' Ar G (SBHs2.prMS cfg sJ k hkb bi.jp hP) o 156
    sHdB e n hhd hg hgood hsh hWr hokZ hw' (by norm_num) hops hfit
  refine ⟨?_, by rw [ho, ha], by rw [ho, hh], hva.symm, hvh.symm, by rw [hva, hvh, h156], hZ⟩
  show (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb bi.jp hP) o.jo)).length + 4 = _
  have hS : (SBHs2.prMS cfg sJ k hkb bi.jp hP).S = 23 := rfl
  rw [ho, hX, hS]

end AtS

/-! ## Non-vacuity -/

section NonVac

theorem fxCut_ok : opBt 1 (fun _ : Unit => [Op.squeeze, Op.absorb [] []]) () = [Op.squeeze] := rfl

theorem fxCut_bad : opBt 2 (fun _ : Unit => [Op.squeeze, Op.absorb [] []]) () ≠ [Op.squeeze] := by
  unfold opBt
  simp

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := opBt n (fun _ : Unit => [Op.squeeze, Op.absorb [] []]) () = [Op.squeeze]
    ∧ opBt 2 (fun _ : Unit => [Op.squeeze, Op.absorb [] []]) () ≠ [Op.squeeze]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, fxCut_ok, fxCut_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTk
