/-
D108, the S bundle's window system (the J7 instance lane), the hposN choice (`nE = nT = ℓ := NR`, `NR := bV + nO`):
**S's numbers and the run record's length at every oracle**.

S's recording pass `SBHBr.vOCS` asks at most `bV = QCntS.qPreS = 1,353,577` queries (`QCntS.vOCS_bounded`, OUT-C's
decoder at its `11,008`), and OUT-C's part has `nO = 860` operations (`PfVS.pOS_len`). So:

* **`nOS := 860`**, **`NRS := qPreS + nOS = 1,354,437`** (`NRS_eq`), **`NRS_lt : NRS < 2^27`**: the hposN ruling's
  condition holds, NOT FOR VICTOR;
* **`bVE2S`**: the extended pass's query bound at `bV = qPreS`, `nE = nT = NRS` (`RDSe2.vOCSE2_bounded`'s form):
  `qPreS + (1 + NRS) + 28·(1 + NRS) = 40,632,279` (`bVE2S_eq`) `< 2^26` (`bVE2S_lt`); **`vOCSE2S_bounded`**: the
  extended pass is bounded by it;
* **`vSingOCF_opsLen`** (generic): the single pass's operations number at most `|hdr| + 2 + inLen + nb·cL` at every
  oracle, when IN-C's decoded segments have `inLen` operations and every decoded block's computation has `cL` (an
  undecoded block adds none); **`vOCJsTG_opsLen`**: the same on J's recording pass;
* **`vOCS_ropsLen`**: AT S, at every input and oracle, the run's operations `ropsS` number at most
  `8 + 2 + 602 + 26·1553 = 40,990` (`SBHs2.hinS`, `SBHs2.blkS_count`: the frame decoder enforces the geometry);
* **`opsE_len_le`**, **`vOCS_opsELen`**: the extended operations `opsE` (the run's, then OUT-C's) number at most
  `41,850 ≤ NRS` once OUT-C's operations number at most `860` (named premise `hO`, the OUT-C decoder's geometry), so
  the replay cap `nE = NRS` never cuts the run record.

Named premises (none carrying a conclusion): `hd0` (the tower-data default's lengths `111` / `45`, S's `d0F`), `2^20 ≤
Lq`, and `hO` on OUT-C's operation count. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the deployed fixture an output without an OUT-C decode whose run
record meets the bound has `opsE` within `NRS`; failure control: a record of `NRS + 1` operations exceeds `NRS` (the
cap is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QCntS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PfVS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN sqN_append)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs (spLoopF_cnt)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (blkS_count hinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (qPreS preLenS vOCS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (pOS_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS opsE outcOpsS outcOpsS_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_bounded)

/-! ## 1. S's numbers -/

section Num

/-- OUT-C's operation count at S (`PfVS.pOS_len`). -/
def nOS : ℕ := 860

/-- **The replay caps at S**: `nE = nT = ℓ := bV + nO`. -/
def NRS : ℕ := qPreS + nOS

theorem NRS_eq : NRS = 1354437 := rfl

/-- **The hposN ruling's condition**: `bV + nO < 2^27` at S. -/
theorem NRS_lt : NRS < 2 ^ 27 := by
  rw [NRS_eq]
  norm_num

/-- The extended pass's query bound at S (`RDSe2.vOCSE2_bounded`'s form at `bV = qPreS`, `nE = nT = NRS`). -/
def bVE2S : ℕ := (qPreS + ((1 + NRS) + 0)) + ((blocks + 2) * (1 + NRS) + 0)

theorem bVE2S_eq : bVE2S = 40632279 := rfl

theorem bVE2S_lt : bVE2S < 2 ^ 26 := by
  rw [bVE2S_eq]
  norm_num

theorem run_le_NRS : 40990 + 860 ≤ NRS := by
  rw [NRS_eq]
  norm_num

end Num

/-! ## 2. The single pass's operations at every oracle (generic) -/

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **THE PASS'S OPERATIONS ARE AT MOST `|hdr| + 2 + inLen + nb·cL`** at every oracle: IN-C's decoded segments have
`inLen` operations, every decoded block's computation `cL`, and an undecoded segment or block adds none. -/
theorem vSingOCF_opsLen (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (inSq cS cL : ℕ)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → (inOps d.1).length = inLen ∧ sqN (inOps d.1) = inSq)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, sqN ((blkOC j d.1 t).run G).1 = cS ∧ ((blkOC j d.1 t).run G).1.length = cL) :
    ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
      G).2.2.length ≤ hdr.length + 2 + inLen + nb * cL := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  rcases segs[0]? with _ | raw0
  · exact Nat.zero_le _
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact Nat.zero_le _
    · obtain ⟨hil, his⟩ := hin raw0 (st0 t0) _ d hd
      dsimp only
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have hbl : (jBindOps (stmtD0 (st0 t0)) d.2.1).length = 2 := rfl
      have hbs : sqN (jBindOps (stmtD0 (st0 t0)) d.2.1) = 0 := rfl
      obtain ⟨m, hm, hl, -⟩ := (spLoopF_cnt G decFC posC (st0 t0) blkOC bdig0 o0 segs cS cL hc
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) (hdr.length + 2 + inLen) (sqN hdr + inSq)
        (by simp only [List.length_append, hbl, hil])
        (by rw [sqN_append, sqN_append, hbs, his, Nat.add_zero]) nb).1
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at hl
      unfold outOCF
      rw [OC.run_bind]
      show y.1.2.length ≤ _
      rw [hl]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right cL hm) _

end Loop

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`vSingOCF_opsLen` on J's recording pass** (generic in the authenticator and the decoders). -/
theorem vOCJsTG_opsLen (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (inSq cS cL : ℕ)
    (hin : ∀ raw a p' d, (decIn raw a p').run G = some d →
      (inOpsJ Vi p cx0 d.1).length = (jIncPart p).len ∧ sqN (inOpsJ Vi p cx0 d.1) = inSq)
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      sqN ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1 = cS
        ∧ ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1.length = cL) :
    (((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.2.2).length
      ≤ hdr.length + 2 + (jIncPart p).len + blocks * cL := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_opsLen G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs inSq cS cL hin hc

end J

/-! ## 3. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **S'S RUN RECORD AT EVERY INPUT AND ORACLE**: the run's operations `ropsS` number at most
`8 + 2 + 602 + 26·1553 = 40,990`. -/
theorem vOCS_ropsLen (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    (ropsS ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).length ≤ 40990 := by
  refine le_trans (vOCJsTG_opsLen G _ cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (viDS cfg) (pDS cfg) rcCx0
    (cfg.pubAt b.1) (decOS Lq cfg b.1) _ (decOut b.1) _ (SBHBr.nBS cfg sJ) d0 _ _ _ o0 b.2 (jIncPart (pDS cfg)).sq
    1091 1553 (hinS Lq cfg hL20 G b.1)
    (fun j raw b' p' d hd t => blkS_count Lq cfg sJ _ _ d0 hd0 _ _ _ b.1 G j raw b' p' d hd t)) (le_of_eq ?_)
  rw [(preLenS cfg b.1).1, (preLenS cfg b.1).2]
  rfl

/-- **The extended operations are within `41,850`** once OUT-C's operations are within `860`. -/
theorem opsE_len_le (v : ℕ) (out : OutS) (hr : out.1.2.2.length ≤ 40990)
    (hO : (outcOpsS cfg v out.1.1.2).length ≤ nOS) : (opsE cfg v out).length ≤ 40990 + 860 := by
  unfold opsE
  rw [List.length_append]
  unfold nOS at hO
  omega

/-- **AT S: THE REPLAY CAP `nE = NRS` NEVER CUTS THE RUN RECORD** (given OUT-C's operation count). -/
theorem vOCS_opsELen (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (hO : (outcOpsS cfg b.1.verdict ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.2).length ≤ nOS) :
    (opsE cfg b.1.verdict ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).length ≤ NRS :=
  (opsE_len_le cfg b.1.verdict _ (vOCS_ropsLen Lq cfg sJ decOut d0 o0 hL20 hd0 b G) hO).trans run_le_NRS

/-- **The extended pass at S's caps is bounded by `bVE2S = 40,632,279`** (OUT-C's decoder at its `11,008`). -/
theorem vOCSE2S_bounded (kO : Dig) (dT dA dP : List UInt8) (hOq : ∀ b r x y, (decOut b r x y).Bounded 11008)
    (b : ClsStmt Hdr × JFrames) :
    (vOCSE2 cfg Lq sJ decOut d0 o0 NRS kO NRS dT dA dP b).Bounded bVE2S :=
  vOCSE2_bounded cfg Lq sJ decOut d0 o0 NRS kO NRS dT dA dP qPreS
    (fun b' => vOCS_bounded cfg Lq sJ decOut d0 o0 b' (hOq b'.1)) b

/-- OUT-C's part at S has `nOS` operations. -/
theorem nOS_eq : (jIncPart (pOS cfg)).len = nOS := pOS_len cfg

end AtS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Honest: at the deployed fixture an output without an OUT-C decode whose run record meets the bound has `opsE`
within `NRS`. Failure control: a record of `NRS + 1` operations exceeds `NRS`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := OutS
  premises out := out.1.2.2.length ≤ 40990 ∧ out.1.1.2 = none
  honestAccepts out := (opsE fxCfgS 0 out).length ≤ NRS ∧ ¬ (List.replicate (NRS + 1) Op.squeeze).length ≤ NRS

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((([], none), [], []), []), ⟨Nat.zero_le _, rfl⟩,
    (opsE_len_le fxCfgS 0 _ (Nat.zero_le _) (by rw [outcOpsS_none]; exact Nat.zero_le _)).trans run_le_NRS,
    by rw [List.length_replicate]; omega⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn
