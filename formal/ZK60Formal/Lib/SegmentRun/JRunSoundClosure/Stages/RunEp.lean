/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 1 (profile J, `w16b6j-dev-v1`): **IN-C's input endpoint on
J's run; `hXI`, `hepX` and `hepL` reduced to `CloseIn`.**

S4a's `jcsr_inc_doom_run` keeps three endpoint premises named: `hXI` (the token words are the endpoint matrix's entries at
the view), `hepX` (the IO claim of the input endpoint is `claimSem` of an endpoint matrix, ruling (b)) and `hepL` (the
endpoint claim is local below IN-C's head). Here they are discharged at J's installed input endpoint (the earlier
classifier's input commitment, shared through `clsHdrOf`), leaving W16R2's proximity premise `CloseIn` (ruling (c)) as the
one named endpoint premise.

COPIED WITH ATTRIBUTION from GPT 6.2 Astra's checked scratch files (never imported; SHA-256 verified before copying):
* `J7EndpointOnRun.lean`, SHA-256 58a933751c5c757c3075959d088691fc60d426d4c3fbc8819f06bd3f5646aaea (coordination
  2026-12-05T02:39:31Z): `hXI_of_closeIn`.
* `J7StageEndpointSemantics.lean`, SHA-256 5b0cbaebf4e9341d15d24d101818b053d25e5822364ff62efc15501691131e97
  (02:42:11Z): `hXI_at_stage_prefix`, `endpointClaim`, `endpointClaim_spec`, `endpointClaim_loc`.
The proofs are Astra's, unchanged except for the namespace; Astra's `hXI_on_JRt` (the same read at J's full trace) is not
needed by the stage port and is not copied.

New here:
* **`jcsr_inc_doom_run_cl`**: `jcsr_inc_doom_run` at `epX := endpointClaim`, `XI := epUxV … 6` and `tokX` the input
  token words, CONCRETE (ruling (b)): the input commitment's message decoded from the openings on the log, read at the
  token's endpoint place (written inline in the statement; a separate `def` abstracts the commitment's `msg_place` proof
  and then no longer unifies cheaply with Astra's statement), with
  `hXI`, `hepX`, `hepL` DISCHARGED; the one named endpoint premise is `CloseIn` of the input commitment's openings on the
  log (ruling (c)), plus the header identity `hhdr : Rt.hdr = clsHdrOf hw s` (`rfl` at `jRtInst`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CloseIn` is not trivially true: over `GF`, with the zero code on two
columns and no error budget, the zero rows are close inside every column set (`ncep_close_zero`) and a nonzero row is not
(`ncep_far_one`); `endpointClaim_loc`'s side condition `1 < n` holds at IN-C's head bound `Rt.hdr.length + 26` for every
header (`ncep_n_ok`). S4b step 1 creates no probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd
import ZK60Formal.RunShieldInstP
import ZK60Formal.RunStgShieldInXRun
import ZK60Formal.JRunProf
import ZK60Formal.BindingUTest
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.End
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF)
open ZK60.RunShape.Shield (shieldS0)
open Code

/-! ## 1. Astra's endpoint reads (copied with attribution, proofs unchanged) -/

section Astra

variable {Hdr : Type} (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

local notation "CinJ" => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- (Astra, `J7EndpointOnRun.lean`) Under `CloseIn` of the input commitment's openings on the log, at any transcript
starting with the classifier header, the endpoint matrix's token entries are the decoded message's entries. -/
theorem hXI_of_closeIn {K : Type} [Field K] [Fintype K] [Algebra GF K]
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (lg : List (QB L × Dig))
    (H : HIn → Dig) (t0 : Tr) (suffix : List Op)
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) lg s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops)) :
    let τ := opTrace H t0 (clsHdrOf hw s ++ suffix)
    ∀ (t : shieldS0.Tok) (hr : t.val / 2^8 < 6) (hc : t.val % 2^8 < 2^8 + 256),
      epUxV (K := K) tag L h64 key domain hs hL 6
          (stgVw (ZK60.Exec.Block.absOfC (chainEncB key domain hs L hL)) lg τ)
          ⟨t.val / 2^8, hr⟩ ⟨t.val % 2^8, hc⟩
        = algebraMap GF K (((CinJ).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot lg j.val) 768).1
          ((CinJ).place (shdP_epPos t).1) (shdP_epPos t).2) := by
  let C := shdP_cin Hdr tag
  let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) lg s
  have hcan : ∀ j o, ops j = some o → ∀ a ∈ o.col.1, a.Canon :=
    fun j o ho => epxAt_canon tag L h64 key domain hs hL abRdIn 11 6 s.inRoot lg j.val o ho
  have hex := C.agree_of_closeIn ops hcan (exX ops) (exX_spec ops) (exU ops) (exU_spec ops) 768 hcl
  intro τ t hr hc
  have ht : t.val < 128 := t.isLt
  have ht8 : t.val < 2 ^ 8 := by omega
  have hx : ZK60.Exec.Block.absAt τ 1 = some (abExpMsg (hw s.hdr).inDig s.inRoot) := rfl
  let row : Fin 6 := ⟨t.val / 2^8, hr⟩
  let col : Fin (2^8 + 256) := ⟨t.val % 2^8, hc⟩
  have hrow : row = shdP_epPlace (shdP_epPos t).1 := Fin.ext (Nat.div_eq_of_lt ht8)
  have hcol : col.val = (shdP_epPos t).2.val := Nat.mod_eq_of_lt ht8
  have he := epUxV_tokW (K := K) (T := shieldS0.Tok) (St := ClsStmt Hdr) (Salt := EpxSalt 6) tag L h64 key domain hs hL 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag
    s.inRoot lg τ (abExpMsg (hw s.hdr).inDig s.inRoot) hx (abRdIn_expMsg _ _) hex t ⟨t.val / 2^8, hr⟩ ⟨t.val % 2^8, hc⟩ hrow hcol
  exact he

open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- (Astra, `J7StageEndpointSemantics.lean`) At the end of any segment prefix followed by any operation suffix, the
input tokens are the same decoded message entries. -/
theorem hXI_at_stage_prefix {K : Type} [Field K] [Fintype K] [Algebra GF K]
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (lg : List (QB L × Dig))
    (Rt : JRt key domain L E R I) (hhdr : Rt.hdr = clsHdrOf hw s) (mS : ℕ → ℕ) (k : ℕ) (tailOps : List Op)
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg first l segs G)
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) lg s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops)) :
    ∀ (t : shieldS0.Tok) (hr : t.val / 2^8 < 6) (hc : t.val % 2^8 < 2^8 + 256),
      epUxV (K := K) tag L h64 key domain hs hL 6
          (stgVw (ZK60.Exec.Block.absOfC (chainEncB key domain hs L hL)) lg
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T k ++ tailOps)))
          ⟨t.val / 2^8, hr⟩ ⟨t.val % 2^8, hc⟩
        = algebraMap GF K (((CinJ).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot lg j.val) 768).1
          ((CinJ).place (shdP_epPos t).1) (shdP_epPos t).2) := by
  obtain ⟨rest, hp⟩ := JRt.preOps_bindPre Rt mS T k
  unfold JRt.bindPre at hp
  rw [hhdr, List.append_assoc] at hp
  rw [hp, List.append_assoc]
  exact hXI_of_closeIn tag L h64 key domain hs hL hw s lg (liftH G) (Tr.newKeyed (liftH G) domain key) _ hcl

/-- (Astra) The installed endpoint commitment is decoded to six rows; the IO claim applies its linear functional to the
decoded matrix at the current view. -/
noncomputable def endpointClaim {K : Type} [Field K] [Algebra GF K] (U : K)
    (v : StgVw L) (z : ZK60.Exec.Block.ZClaim) : K :=
  claimSem U 6 8 256 (epUxV (K := K) tag L h64 key domain hs hL 6 v) z

/-- (Astra) `hepX` at the installed endpoint. -/
theorem endpointClaim_spec {K : Type} [Field K] [Algebra GF K] (U : K) :
    ∀ v z, endpointClaim tag L h64 key domain hs hL U v z =
      claimSem U 6 8 256 (epUxV (K := K) tag L h64 key domain hs hL 6 v) z := fun _ _ => rfl

/-- (Astra) `hepL` at the installed endpoint, for every bound `1 < n`. -/
theorem endpointClaim_loc {K : Type} [Field K] [Algebra GF K] (U : K) {n : ℕ} (hn : 1 < n) :
    VwLoc n (endpointClaim tag L h64 key domain hs hL U) := by
  intro v v' h1 h2
  funext z
  unfold endpointClaim
  rw [vwLoc_epUxV (K := K) tag L h64 key domain hs hL 6 n hn v v' h1 h2]

end Astra

/-! ## 2. IN-C's doom on J's run with the endpoint premises reduced to `CloseIn` -/

section IncCl

open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_inc_doom_run)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJ'" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **IN-C'S DOOM ON J'S RUN, ENDPOINT PREMISES REDUCED TO `CloseIn`** (S4b step 1). `jcsr_inc_doom_run` at J's
installed input endpoint: `epX := endpointClaim` (Astra), `XI := epUxV … 6`, `tokX` the decoded input message read at
each token's endpoint place. `hXI` (by `hXI_at_stage_prefix`), `hepX` (`endpointClaim_spec`) and `hepL` (`endpointClaim_loc`) are
DISCHARGED; the named endpoint premise is `hcl`, `CloseIn` of the input commitment's openings on the log `Lg G`
(ruling (c)); `hhdr` (`Rt.hdr = clsHdrOf hw s`) is `rfl` at `jRtInst`. A refused `jcsInRel` at `jcXr` gives IN-C's
reading at `τ` AND IN-C's doom there. -/
theorem jcsr_inc_doom_run_cl (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (eI : ℕ) (Lg : (QB L → Dig) → List (QB L × Dig)) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    -- ruling (c): the input commitment's openings on the log are close inside the opened columns
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (Lg G) s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
      (fun G t => ((CinJ' tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot (Lg G) j.val) 768).1
        ((CinJ' tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg E R segs) G) :
    (∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest))
        (Rt.bindPre T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs)
      ∧ StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf (Exec.Block.absOfC (chainEncB key domain hs L hL)) F
        (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
          (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
        sshDgI eI (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest)) := by
  have hloc : VwLoc (Rt.hdr.length + 4 + (7 + 15)) (endpointClaim tag L h64 key domain hs hL U) :=
    endpointClaim_loc tag L h64 key domain hs hL U (by omega)
  have hXI := hXI_at_stage_prefix (K := K) tag L h64 key domain hs hL hw s (Lg G) Rt hhdr mS 0 rest G T hcl
  refine jcsr_inc_doom_run key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0 epRoot Vo Epad hE n0 rA rH 6 hrA
    (by decide) xJ Rt hin hm (endpointClaim tag L h64 key domain hs hL U) hloc
    (epUxV (K := K) tag L h64 key domain hs hL 6) (endpointClaim_spec tag L h64 key domain hs hL U)
    hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP
    hep hpow hlw8 hostOf F eI Lg mS T hcan rest hrest _ ?_ hnot
  intro t hr hc
  with_reducible exact hXI t hr hc

end IncCl

/-! ## 3. The stage readings at the four-cut matrix (coordinator request 2026-12-05)

The final J endpoint reads J's matrix at the common log of the four-cut layer: `jcX4 … = jcXr … (jcLg4 …) …`
(`FourCut/End.lean`, an `abbrev`). The stage lemmas take the log as a free argument `Lg`, so they apply at `jcLg4` by
instantiation: `jcsr_hX4` is `jcsr_hX` at `Lg := jcLg4 …`, `segs := jcSegs Adv`, concluding with `jcX4`. -/

section FourCut

open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_hX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcLg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv (jcSegs)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **`hX` at the four-cut matrix**: on every operation list starting with J's bind prefix, the view's matrix at J's
root position, over the common log `jcLg4`, is `jcX4` (`jcsr_hX` instantiated; no new proof). -/
theorem jcsr_hX4 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (rest : List Op) :
    jXv xJ Rt.rootPos (stgVw (absOfC (chainEncB key domain hs L hL))
      (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ rest)))
      = jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R G :=
  jcsr_hX Rt T xJ (absOfC (chainEncB key domain hs L hL)) (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) rest

end FourCut

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Exec

/-- The zero code on two columns over `GF`. -/
def ncepD : Submodule GF (Fin 2 → GF) := ⊥

/-- Zero rows are close inside every column set, with no error budget (the column set must then be all columns). -/
theorem ncep_close_zero : CloseIn ncepD 0 Finset.univ (fun _ : Unit => (0 : Fin 2 → GF)) :=
  ⟨Finset.univ, le_rfl, by simp, fun _ => ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩⟩

/-- A row equal to `1` is not close to the zero code with no error budget, whatever the column set. -/
theorem ncep_far_one (X : Finset (Fin 2)) : ¬ CloseIn ncepD 0 X (fun _ : Unit => fun _ : Fin 2 => (1 : GF)) := by
  rintro ⟨S, -, hS, hf⟩
  obtain ⟨u, hu, hfu⟩ := hf ()
  have hu0 : u = 0 := (Submodule.mem_bot GF).mp hu
  have hcard : S.card = 2 := by
    have := Finset.card_le_univ S
    simp at hS this
    omega
  have h0 : (0 : Fin 2) ∈ S := by
    have : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    simp [this]
  have := hfu 0 h0
  rw [hu0] at this
  simp at this

/-- `endpointClaim_loc`'s side condition at IN-C's head bound, for every header length. -/
theorem ncep_n_ok (n : ℕ) : 1 < n + 4 + (7 + 15) := by omega

/-- The component's non-vacuity (gate convention): the endpoint premise `CloseIn` that remains is inhabited and can
fail (zero rows close, a nonzero row not, at the zero code over `GF`), and `endpointClaim_loc` applies at IN-C's head
bound for every header. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Finset (Fin 2)
  premises X := X = Finset.univ
  honestAccepts X := CloseIn ncepD 0 X (fun _ : Unit => (0 : Fin 2 → GF))
    ∧ ¬ CloseIn ncepD 0 X (fun _ : Unit => fun _ : Fin 2 => (1 : GF)) ∧ 1 < 0 + 4 + (7 + 15)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨Finset.univ, rfl, ncep_close_zero, ncep_far_one _, ncep_n_ok 0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp
