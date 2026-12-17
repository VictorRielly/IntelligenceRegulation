/-
D108, the S bundle's window system (the J7 instance lane), the hposN choice, item 3: **`hpar` FOR THE RUN RECORD AT
EVERY ORACLE** (`RepSRoot`'s `hpar`: the run record parses exactly under S's run rule `WinSWf.WfS`, read at the run
key's offset).

* **`runParseJ`** (pure lists): the part before block `0` with `cIn` squeezes, at most `26` blocks of J's shape
  (`CBHdrJ.BsJ`) and a tail with at most `822` squeezes (at most `gO` when all `26` blocks are present) parse exactly
  under `wRunJ cIn (gO units ++ tl)`: fewer than `26` blocks put the tail inside the next block's `822` unit runs
  (`CBHdr.hdr_stpOK`, `CBHdrJ.bOk_J`), all `26` put it in the tail's `gO` unit runs (`CBOut.out_parse_eq`);
* **`RopsF`**, **`vSingOCF_ropsF`** (generic, every oracle): the pass's final operations are empty with no OUT-C
  decode (IN-C absent or refused), or the run's part before block `0` (header, `bind_root`, IN-C: `sqN hdr + inSq`
  squeezes) followed by at most `nb` blocks of J's shape (`BatHd.spLoopF_hdF`: an undecoded frame adds nothing);
  **`vOCJsTG_ropsF`**; **`vOCS_ropsF`** at S (`SBHs2.hinS`, `BatHd.blkS_bSh`);
* **`decOutS_sq`**: every value S's OUT-C decoder returns has exactly `708` OUT-C squeezes (`PfVS.pOS_sq`), from the
  decoded core's shape alone (`rt_decodeStage_spec`, `ProfO.jso_slots_sq`, `InCnt.jcPartSq`);
* **`opsE_formS`** and **`hpar_S`**: AT S, EVERY INPUT AND ORACLE, the extended record `SWPassE.opsE` (the run
  chain's operations at `vOCSE` / `vOCSE2`) parses exactly under `WfS cIn gO kr m2 wB lat` at the run key
  (`cIn = (jIncPart (pDS cfg)).sq`), for every `gO ≥ 708`.

Named premises (none carries a conclusion): `hkey : cfg.key ≠ some kO` (the run key is not the opening key; at S
`BatWX.hkeyS`), `hgO : 708 ≤ gO`, `h64 : cIn + 28366 + gO < 2^64` (public constants), `hL20`, `hd0` (the default
source's lengths, met by `SBHs2.d0F`). No probability bound; the constant does not move. NO FINDING: `hpar` holds at
every adversarial oracle.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): one squeeze and no block parses under `wRunJ 0 [1]` (`runParseJ` at a
concrete fixture); failure control: `823` squeezes exceed the `822` bound the tail premise asks.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDOc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOut
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSWf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PfVS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDPa

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN sqN_append stpsOps shapeLen)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun (pfxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh hdr_stpOK flatMap_stps_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (BShJ BsJ gsJ wRunJ gsJ_length pfxBs bOk_J hlt_J h64_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (out_parse_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHd (spLoopF_hdF blkS_bSh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS tlWS twS offS offS_key)

/-! ## 1. The parse of a record of J's form (pure lists) -/

section Parse

/-- **A RECORD OF J'S FORM PARSES UNDER THE RUN RULE**: the part before block `0` (`cIn` squeezes), at most `26`
blocks of J's shape, then a tail with at most `822` squeezes (and at most `gO`). -/
theorem runParseJ (cIn gO : ℕ) (tl : List ℕ) (P0 post : List Op) (bs : List BSh) (hP0 : sqN P0 = cIn)
    (hb : BsJ bs) (hk : bs.length ≤ 26) (h822 : sqN post ≤ 822) (hgO : sqN post ≤ gO)
    (h64 : cIn + 28366 + gO < 2 ^ 64) :
    ∃ Z : List Link.Stp, Link.stpsOps Z = P0 ++ bs.flatMap (BSh.ops 23) ++ post
      ∧ Link.StpOK (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) 0 Z := by
  rcases Nat.lt_or_ge bs.length 26 with hlt | hge
  · cases bs with
    | nil =>
      refine ⟨Link.opsStps (P0 ++ post), by rw [Link.stpsOps_opsStps]; simp, ?_⟩
      have h := hdr_stpOK 23 156 (gsJ cIn) (List.replicate gO 1 ++ tl) (by norm_num) (pfxBs P0 [])
        (bOk_J cIn P0 [] 0 hP0 rfl (by norm_num) hb) (hlt_J cIn P0 [] 0 rfl (by norm_num)) (P0 ++ post)
        (by
          show sqN (P0 ++ post) ≤ cIn + 822
          rw [sqN_append, hP0]
          omega)
        (h64_J cIn P0 [] 0 rfl (by norm_num) (by omega))
      exact h
    | cons b bs' =>
      refine ⟨(pfxBs P0 (b :: bs')).flatMap (BSh.stps 23) ++ Link.opsStps post, ?_, ?_⟩
      · rw [Link.stpsOps_append, flatMap_stps_ops, Link.stpsOps_opsStps]
        simp only [pfxBs, List.flatMap_cons, BSh.pre_ops, List.append_assoc]
      · refine hdr_stpOK 23 156 (gsJ cIn) (List.replicate gO 1 ++ tl) (by norm_num) (pfxBs P0 (b :: bs'))
          (bOk_J cIn P0 (b :: bs') _ hP0 rfl hlt hb) (hlt_J cIn P0 (b :: bs') _ rfl hlt) post ?_
          (h64_J cIn P0 (b :: bs') _ rfl hlt (by omega))
        simp only [pfxBs, gsJ, List.length_cons, List.getElem_cons_succ, List.getElem_replicate]
        exact h822
  · have hk26 : bs.length = 26 := by omega
    have h := out_parse_eq cIn gO P0 bs post tl hP0 hk26 hb hgO h64
    exact ⟨_, h.1, h.2.1⟩

end Parse

/-! ## 2. The pass's final operations (generic, every oracle) -/

section Gen

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **The record form**: no operation and no OUT-C decode, or the part before block `0` (`s0` squeezes) followed by
at most `nb` blocks of J's shape. -/
def RopsF (s0 nb : ℕ) (r : (List JOut × Option Oo) × List (List Op) × List Op) : Prop :=
  (r.2.2 = [] ∧ r.1.2 = none) ∨
    ∃ (P0 : List Op) (bs : List BSh), sqN P0 = s0 ∧ bs.length ≤ nb ∧ BsJ bs ∧ r.2.2 = P0 ++ bs.flatMap (BSh.ops 23)

/-- **THE PASS'S FINAL OPERATIONS HAVE J'S FORM**, at every oracle. -/
theorem vSingOCF_ropsF (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (inSq : ℕ)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → sqN (inOps d.1) = inSq)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, ∃ bb : BSh, ((blkOC j d.1 t).run G).1 = bb.ops 23 ∧ BShJ bb) :
    RopsF (sqN hdr + inSq) nb
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G) := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  rcases segs[0]? with _ | raw0
  · exact Or.inl ⟨rfl, rfl⟩
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact Or.inl ⟨rfl, rfl⟩
    · have his := hin raw0 (st0 t0) _ d hd
      dsimp only
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have hbs : sqN (jBindOps (stmtD0 (st0 t0)) d.2.1) = 0 := rfl
      have hs0 : sqN (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) = sqN hdr + inSq := by
        rw [sqN_append, sqN_append, hbs, his, Nat.add_zero]
      obtain ⟨⟨bs, hm, hb, he⟩, -, -⟩ := spLoopF_hdF G decFC posC (st0 t0) blkOC bdig0 o0 segs hc
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb
      dsimp only at he
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at he
      unfold outOCF
      rw [OC.run_bind]
      exact Or.inr ⟨_, bs, hs0, hm, hb, he⟩

end Gen

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`vSingOCF_ropsF` on J's recording pass** `VSingT.vOCJsTG`. -/
theorem vOCJsTG_ropsF (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (inSq : ℕ)
    (hin : ∀ raw a p' d, (decIn raw a p').run G = some d → sqN (inOpsJ Vi p cx0 d.1) = inSq)
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      ∃ bb : BSh, ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1 = bb.ops 23 ∧ BShJ bb) :
    RopsF (sqN hdr + inSq) blocks
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_ropsF G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs inSq hin hc

end J

/-! ## 3. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandOutR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.StageV (outcAGroups outcHGroups)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (hinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS pOS pOG pO_eqG pAG pHG oPubS h15S jsoPOR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO (jso_slots_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (pOS_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InCnt (jcPartSq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (outcOpsS opsE outcOpsS_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDOc (vOCS_outDec)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **S's pass's final operations have J's form** at `s0 = inSq`, at every input and oracle. -/
theorem vOCS_ropsF (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RopsF (jIncPart (pDS cfg)).sq blocks ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1 := by
  have h := vOCJsTG_ropsF G (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (viDS cfg)
    (pDS cfg) rcCx0 (cfg.pubAt b.1) (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1)
    (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2 (jIncPart (pDS cfg)).sq
    (fun raw a p' d hd => (hinS Lq cfg hL20 G b.1 raw a p' d hd).2)
    (fun j raw b' p' d hd t => by
      obtain ⟨bb, h1, h2, -⟩ := blkS_bSh Lq cfg sJ (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt b.1).blockDigest d0 hd0
        (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1))
        b.1 G j raw b' p' d hd t
      exact ⟨bb, h1, h2⟩)
  have hh0 : sqN (clsHdrOf cfg.hw b.1) = 0 := clsHdrOps_sqN _ _ _
  rw [hh0, Nat.zero_add] at h
  exact h

/-- **EVERY VALUE S'S OUT-C DECODER RETURNS HAS `708` OUT-C SQUEEZES**, at every statement and oracle (the decoded
core's shape alone). -/
theorem decOutS_sq (G : QB Lq → Dig) (s : ClsStmt Hdr) (raw : List UInt8) (bnd p : Dig)
    (y : StageSeg × OutWire.DecodedOutAttachment × Dig) (h : (decOutS Lq cfg s raw bnd p).run G = some y) :
    sqN (outcOpsS cfg s.verdict (some y)) = 708 := by
  rw [decOutS_run] at h
  have hx : OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
      (expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s))) bnd p raw = .ok y := by
    cases hx : OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
        (expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s))) bnd p raw with
    | error e =>
      rw [hx] at h
      simp [Except.toOption] at h
    | ok r =>
      rw [hx] at h
      simp only [Except.toOption, Option.some.injEq] at h
      rw [h]
  obtain ⟨plain, hplain, -, -⟩ := OutWire.decodeJointOut_spec _ _ _ _ _ _ y.1 y.2.1 y.2.2 hx
  obtain ⟨-, hcs, -⟩ := rt_decodeStage_spec (s := gOut (cfg.pubAt s)) rfl hplain
  have hgt : (voS cfg s.verdict).bp.geom.slots.length = (voS cfg s.verdict).bp.geom.terms.length := rfl
  have hsh : StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core := ⟨hcs.1, hcs.2.1⟩
  have hq1 : sqN (rtOutcData (voS cfg s.verdict) y.1).pre
      = (jIncPart (jsoPOR lrV2 (voS cfg s.verdict) 8 29 10 outcAGroups outcHGroups
          (pAG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict)
          (pHG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict))).preSq := by
    show sqN (rtOutcFrame (voS cfg s.verdict).stageIndex (voS cfg s.verdict).pub.wDigest
      ++ (StageFS.stageRootOps (voS cfg s.verdict).bp y.1.core 2
        ++ Block.fullOps (voS cfg s.verdict).bp 0 y.1.core.slots))
      = 2 + ZK60.Exec.Link.shapeSq (voS cfg s.verdict).bp 0 (voS cfg s.verdict).bp.geom.slots
    rw [sqN_append, sqN_append, rt_sqN_stageRoot, jso_slots_sq (voS cfg s.verdict).bp y.1.core hsh hgt]
    simp only [rtOutcFrame, sqN]
    omega
  have e : sqN (stpsOps (rtPartStps (jIncPart (jsoPOR lrV2 (voS cfg s.verdict) 8 29 10 outcAGroups outcHGroups
          (pAG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict)
          (pHG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict)))
        (rtOutcData (voS cfg s.verdict) y.1)))
      = (jIncPart (jsoPOR lrV2 (voS cfg s.verdict) 8 29 10 outcAGroups outcHGroups
          (pAG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict)
          (pHG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) s.verdict))).sq := by
    rw [jcPartSq, hq1]
    rfl
  rw [pO_eqG] at e
  exact e.trans (pOS_sq cfg)

/-- **THE EXTENDED RECORD'S FORM AT S**: empty, or the part before block `0` (`inSq` squeezes), at most `26` blocks of
J's shape, then OUT-C's operations (at most `708` squeezes), at every input and oracle. -/
theorem opsE_formS (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    opsE cfg b.1.verdict ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G) = []
      ∨ ∃ (P0 : List Op) (bs : List BSh) (post : List Op), sqN P0 = (jIncPart (pDS cfg)).sq ∧ bs.length ≤ 26
        ∧ BsJ bs ∧ sqN post ≤ 708
        ∧ opsE cfg b.1.verdict ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G)
          = P0 ++ bs.flatMap (BSh.ops 23) ++ post := by
  have hq := vOCS_outDec Lq cfg sJ (decOutS Lq cfg) d0 o0 b G
  have hr := vOCS_ropsF Lq cfg sJ (decOutS Lq cfg) d0 o0 hL20 hd0 b G
  unfold opsE
  generalize (vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G = out at hq hr
  rcases hr with ⟨h1, h2⟩ | ⟨P0, bs, hP0, hm, hb, he⟩
  · left
    have h2' : out.1.1.2 = none := h2
    have h1' : out.1.2.2 = [] := h1
    rw [h1', h2', outcOpsS_none]
    rfl
  · right
    refine ⟨P0, bs, outcOpsS cfg b.1.verdict out.1.1.2, hP0, hm, hb, ?_, by rw [← he]⟩
    generalize out.1.1.2 = od at hq
    rcases od with _ | y
    · rw [outcOpsS_none]
      exact Nat.zero_le _
    · obtain ⟨raw, bnd, p, hy⟩ := hq y rfl
      exact le_of_eq (decOutS_sq Lq cfg G b.1 raw bnd p y hy)

/-- **`hpar` AT S, EVERY INPUT AND ORACLE**: the extended record (the run chain's operations at `vOCSE` /
`vOCSE2`) parses exactly under S's run rule `WfS cIn gO kr m2 wB lat` at the run key's offset, for every `gO ≥ 708`. -/
theorem hpar_S (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (kO : Dig) (gO kr m2 wB : ℕ)
    (lat : List ℕ) (hkey : cfg.key ≠ some kO) (hgO : 708 ≤ gO) (h64 : (jIncPart (pDS cfg)).sq + 28366 + gO < 2 ^ 64)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ∃ Z : List Link.Stp, Link.stpsOps Z = opsE cfg b.1.verdict ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G)
      ∧ Link.StpOK (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
          (c + offS kO (jIncPart (pDS cfg)).sq gO cfg.key)) 0 Z := by
  have ho : offS kO (jIncPart (pDS cfg)).sq gO cfg.key = 0 := offS_key _ _ _ _ hkey
  rw [ho]
  rcases opsE_formS Lq cfg sJ d0 o0 hL20 hd0 b G with he | ⟨P0, bs, post, hP0, hm, hb, hp, he⟩
  · exact ⟨[], he.symm, trivial⟩
  · obtain ⟨Z, hZ, hok⟩ := runParseJ (jIncPart (pDS cfg)).sq gO (twS kr m2 wB lat) P0 post bs hP0 hb hm
      (by omega) (by omega) h64
    exact ⟨Z, hZ.trans he.symm, hok⟩

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Honest: one squeeze, no block and an empty part before block `0` parse under `wRunJ 0 [1]`. Failure control: `823`
squeezes exceed the tail premise's `822`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises post := post = [Op.squeeze]
  honestAccepts post := (∃ Z : List Link.Stp, Link.stpsOps Z = [] ++ ([] : List BSh).flatMap (BSh.ops 23) ++ post
      ∧ Link.StpOK (fun c => wRunJ 0 (List.replicate 1 1 ++ []) (c + 0)) 0 Z)
    ∧ ¬ sqN (List.replicate 823 Op.squeeze) ≤ 822

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.squeeze], rfl, runParseJ 0 1 [] [] [Op.squeeze] [] rfl (fun _ h => absurd h List.not_mem_nil) (by norm_num)
    (by decide) (by decide) (by norm_num), by rw [Link.sqN_replicate]; omega⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDPa
