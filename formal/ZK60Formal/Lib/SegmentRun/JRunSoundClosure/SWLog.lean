/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 24: **THE LOG TRANSFER AT S** (the window prover's
log extends the common replay log, and the input closeness, the zero condition and the token words read at that log
are the bundle's, read at the prover's own log).

The bundle's IN-C window prover is `AsmInst.runP (aProj s0 A) vOC`; at S the replay is `SBHBr.vOCS …` (`SBX.vOCS_eqD`:
an `SBX.inPreD`, whose log starts with the fresh keyed transcript and the classifier header). The bundle's relations
`FinalSJ.ClA`, `ZA`, `tokA` read the prover's OWN log `(A.runLog G).2`. So:

* `advSg` (the bundle prover's frames, a segments adversary) with `advSg_log` (its log is the prover's own);
* `decNone`, **`jcPreR_none_log`**: the common replay `FourCut.Pfx.jcPreR` at the decoder that decodes nothing logs the
  fresh transcript and the header only;
* **`inPreD_log_pre`**: every `inPreD` (any decoder, default, continuation) logs that common replay first;
* **`win_log_S`**: the window prover's log at S is `jcLg4 … (advSg s0 A) G ++ Rx` (the common log at the prover's
  statement's header);
* **`closeIn_win`**, **`zeroIn_win`**, **`jOpsS_win`**: at the window prover's log, `CloseInJS`, `ZeroInJS` and the
  salted extraction `jOpsS` are `ClA`, `ZA` and the extraction at the prover's own log (`OwnLogSJ.own_closeInJS`,
  `own_zeroInJS`, `own_epxOpsS`, with `KeySep` from the pinned keys, `FarDepSJ.keySepS`).

Premises: public facts only (`2^20 ≤ Lq`, `hs`, `hL`); none carries a conclusion; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration (`SWTr.fxCfgS`) and a prover that asks no
query, the window prover's log equals the common log with no tail beyond the replay, and `ClA` fails there (the salted
extraction at the empty log finds nothing, `SaltEpxJ.fx_closeInJS_nil`); control: the frames adversary's log is
empty while the window prover's log is not (the replay asks the fresh transcript).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWLog

open ZK60 ZK60.Sound ZK60.Exec ZK60.ProtocolClassify ZK60.StageX
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JHonest
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcPreR jcLg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ (own_closeInJS own_zeroInJS own_epxOpsS)

/-! ## 1. The common replay at the decoder that decodes nothing; every `inPreD` logs it first -/

section Pre

variable {L : ℕ}

/-- The decoder that decodes nothing. -/
def decNone : List UInt8 → Dig → Dig → Option (Unit × Dig × Dig) := fun _ _ _ => none

/-- **The common replay at `decNone` logs the fresh transcript and the header only.** -/
theorem jcPreR_none_log (domain : List UInt8) (key : Option Dig) (hdr : List Op) (stmtD0 : Dig → Dig)
    (st0 pos0 : Tr → Dig) (segs : List (List UInt8)) (G : QB L → Dig) :
    ((jcPreR (L := L) domain key hdr stmtD0 st0 pos0 decNone segs).runLog G).2
      = ((jcNewOC (L := L) domain key).runLog G).2
        ++ ((jOpsOC (L := L) ((jcNewOC (L := L) domain key).run G) hdr).runLog G).2 := by
  unfold jcPreR
  rw [OC.runLog_bind, OC.runLog_bind]
  rcases segs[0]? with _ | raw0
  · simp [OC.runLog]
  · simp [decNone, OC.runLog]

/-- **Every `inPreD` logs the common replay first** (whatever its decoder, default and continuation). -/
theorem inPreD_log_pre {Bytes InSeg β : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (dflt : β)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β) (stmtD1 : Dig → Dig) (st1 pos1 : Tr → Dig)
    (segs1 : List (List UInt8)) (G : QB L → Dig) :
    ∃ Rx : List (QB L × Dig),
      ((inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).runLog G).2
        = ((jcPreR (L := L) domain key hdr stmtD1 st1 pos1 decNone segs1).runLog G).2 ++ Rx := by
  rw [jcPreR_none_log]
  unfold inPreD
  rw [OC.runLog_bind, OC.runLog_bind]
  exact ⟨_, (List.append_assoc _ _ _).symm⟩

end Pre

/-! ## 2. At S: the window prover's log extends the common log -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jEpW)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (vOCS_eqD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA tokA ZA ClA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (keySepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **The bundle prover's frames, as a segments adversary** (the adversary `jcLg4` reads). -/
def advSg (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) : OC (QB Lq) Dig (List (List UInt8)) :=
  (aProj s0 A).bind fun b => OC.ret b.2

/-- **Its log is the prover's own.** -/
theorem advSg_log (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) :
    ((advSg Lq s0 A).runLog G).2 = (A.runLog G).2 := by
  unfold advSg aProj
  rw [runLog_bindRet, runLog_bindRet]

/-- The statement digest, state and position readers of the common log at `decNone` (not read). -/
def zD : Dig → Dig := fun _ => zeroDig
/-- The transcript reader of the common log at `decNone` (not read). -/
def zT : Tr → Dig := fun _ => zeroDig

/-- **THE WINDOW PROVER'S LOG AT S EXTENDS THE COMMON LOG** at the prover's statement's header. -/
theorem win_log_S (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) :
    ∃ Rx : List (QB Lq × Dig),
      ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).runLog G).2
        = jcLg4 cfg.domain cfg.key (clsHdrOf cfg.hw (sOfA Lq s0 A G)) zD zT zT decNone (advSg Lq s0 A) G ++ Rx := by
  obtain ⟨dV, cV, hV⟩ := vOCS_eqD Lq cfg sJ0 decOut d0 o0 ((aProj s0 A).run G)
  obtain ⟨Rx, hRx⟩ := inPreD_log_pre cfg.domain cfg.key (clsHdrOf cfg.hw ((aProj s0 A).run G).1)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ.inOpsJ (FarDepSJ.viDS cfg) (FarDepSJ.pDS cfg) rcCx0)
    (jIncPart (FarDepSJ.pDS cfg)).len (cfg.pubAt ((aProj s0 A).run G).1).stmtDigest Tr.state
    ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC.posOC (FarDepSJ.decOS Lq cfg ((aProj s0 A).run G).1)
    ((aProj s0 A).run G).2 dV cV zD zT zT ((advSg Lq s0 A).run G) G
  refine ⟨Rx, ?_⟩
  unfold runP jcLg4
  rw [OC.runLog_bind, OC.runLog_bind, hV, hRx, advSg_log]
  unfold advSg aProj
  rw [runLog_bindRet, List.append_assoc]
  rfl

include hL20 in
theorem h143S : 143 ≤ Lq := le_trans (by norm_num) hL20

variable (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

/-- **`CloseInJS` AT THE WINDOW PROVER'S LOG IS `ClA`** (the input closeness at the prover's own log). -/
theorem closeIn_win (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) :
    CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (sOfA Lq s0 A G) ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).runLog G).2
      ↔ ClA Lq hL20 R cfg hs hL s0 A G := by
  obtain ⟨Rx, hRx⟩ := win_log_S Lq R cfg sJ0 decOut d0 o0 s0 A G
  have h := own_closeInJS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone
    (advSg Lq s0 A) G _ Rx hRx
  rw [advSg_log] at h
  exact h

/-- **`ZeroInJS` AT THE WINDOW PROVER'S LOG IS `ZA`.** -/
theorem zeroIn_win (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) :
    ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (sOfA Lq s0 A G) ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).runLog G).2
      ↔ ZA Lq hL20 R cfg hs hL s0 A G := by
  obtain ⟨Rx, hRx⟩ := win_log_S Lq R cfg sJ0 decOut d0 o0 s0 A G
  have h := own_zeroInJS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone
    (advSg Lq s0 A) G _ Rx hRx
  rw [advSg_log] at h
  exact h

/-- **THE SALTED EXTRACTION AT THE WINDOW PROVER'S LOG IS THE ONE AT THE PROVER'S OWN LOG.** -/
theorem jOpsS_win (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) :
    jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).runLog G).2 (sOfA Lq s0 A G)
      = jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (A.runLog G).2 (sOfA Lq s0 A G) := by
  obtain ⟨Rx, hRx⟩ := win_log_S Lq R cfg sJ0 decOut d0 o0 s0 A G
  have h := own_epxOpsS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone (advSg Lq s0 A) G _ Rx hRx 11 6 (2 ^ 11)
    (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
  rw [advSg_log] at h
  exact h

/-- **The token words at the window prover's log are `tokA`.** -/
theorem tokA_win (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig)
    (t : shieldS0.Tok) :
    jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key cfg.domain hs hL
        ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).runLog G).2 (sOfA Lq s0 A G)) t
      = tokA Lq hL20 R cfg hs hL s0 A G t := by
  rw [jOpsS_win Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A G]
  rfl

end AtS

/-! ## 3. Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fx_hsS fx_hLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (fx_closeInJS_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA ClA)

/-- The prover that asks no query (no statement, an error receipt). -/
def fxA0 : AdvS Unit (2 ^ 20) := OC.ret (none, .error ())

/-- At the query-free prover the frames adversary's log is empty. -/
theorem fx_advSg_nil (s0 : ClsStmt Unit) (G : QB (2 ^ 20) → Dig) : ((advSg (2 ^ 20) s0 fxA0).runLog G).2 = [] := by
  rw [advSg_log]
  rfl

/-- At the query-free prover `ClA` fails at S's deployed configuration (its own log is empty). -/
theorem fx_ClA_nil (s0 : ClsStmt Unit) (G : QB (2 ^ 20) → Dig) :
    ¬ ClA (2 ^ 20) (le_refl _) _ fxCfgS fx_hsS fx_hLS s0 fxA0 G :=
  fx_closeInJS_nil fxCfgS.P₀.stageTag (2 ^ 20) (by norm_num) fxCfgS.key fxCfgS.domain fx_hsS fx_hLS Unit (by norm_num)
    (sOfA (2 ^ 20) s0 fxA0 G)

/-- **Control**: the common replay at S's domain and key is not empty (it asks the fresh transcript). -/
theorem fx_jcPreR_ne (G : QB (2 ^ 20) → Dig) :
    ((jcPreR (L := 2 ^ 20) fxCfgS.domain fxCfgS.key [] zD zT zT decNone []).runLog G).2 ≠ [] := by
  rw [jcPreR_none_log]
  unfold jcNewOC
  split
  · simp [OC.runLog]
  · rename_i h
    exact absurd fx_hLS h

/-- Premises: S's deployed domain fits `2^20`. Honest: at the query-free prover the frames adversary's log is empty
and `ClA` fails (the log transfer's target is not automatic); control: the common replay is not empty. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := (startMsg fxCfgS.domain).length ≤ 2 ^ 20
  honestAccepts s0 := (∀ G, ((advSg (2 ^ 20) s0 fxA0).runLog G).2 = [])
    ∧ (∀ G, ¬ ClA (2 ^ 20) (le_refl _) _ fxCfgS fx_hsS fx_hLS s0 fxA0 G)
    ∧ ∀ G : QB (2 ^ 20) → Dig, ((jcPreR (L := 2 ^ 20) fxCfgS.domain fxCfgS.key [] zD zT zT decNone []).runLog G).2 ≠ []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fx_hLS, fx_advSg_nil _, fx_ClA_nil _, fx_jcPreR_ne⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWLog
