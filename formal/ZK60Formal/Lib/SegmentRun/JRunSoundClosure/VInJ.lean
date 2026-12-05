/-
D102 step 7, lane J7 closure, item 3 pieces 1-2: **the IN-C cap check, and the single-pass oracle replay at the
installed record.**

Item 1 (the check, NO finding): the replays ask IN-C's operations through `jcOpsN (2 + inLen)`, a cap. At J's
installed run schedule (`jRtInst`: `inOps seg = stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))`,
`inLen = (jIncPart p).len`) the cap NEVER cuts: `JInSeg` carries the decoder's shape, so on EVERY decoded segment (not
only on an accepted IN-C) the operations number exactly `(jIncPart p).len` (`InCnt.jcInC_count`), and `bind_root`'s two
absorbs come first:

* **`jcIn_full`**: `jcOpsN (2 + (jIncPart p).len) t (jBindOps a r ++ inOpsJ …) = jOpsOC t (jBindOps a r ++ inOpsJ …)`
  for every segment, transcript and digests (as `BlkFull.jcInstS_full` for the blocks).

Item 2 (the single pass at the installed record; generic `VSing` instantiated):

* `inOpsJ` (IN-C's operations at the installed schedule), `decInJ` (the shaped installed IN-C decoder as an oracle
  computation, `SigAd.jDecInI_OC_run`), `blkOCJ` (the block computation with the twin source part `SrcSkip.jcSrcOCs`
  and the terminal part `jcTermOCH` at a `FirstOC`), **`vOCJ`** (`VSing.vSingOC` at the installed components: digests
  `V.stmtDigest`, `V.blockDigest`, state `Tr.state`, position tag `posOC`, `decInJ`, `decFrameOC V`, `blkOCJ`, J's 26
  blocks, OUT-C `decOutOC V`);
* the installed record's oracle-reading components as runs (`iR_state`, `iR_pos`, `iR_decodeIn`, `iR_decodeFrame`),
  exactly the forms `RepOC.jcRepOC_runH` takes;
* **`vOCJ_bounded`** (`bV`: `1 + |hdr| + 2 + Σ_{j<4} inB + (2 + inLen) + Σ_{j<26} (2 + decoder + block) + 2 +
  Σ_{j<3} outB`, the block term `2 + (16 + slots) + nB + term + nB` from `BlkRep.jcBlkOC_bounded`);
* **`vOCJ_proj`** (for `k < 26`, block `k`'s projection of the single pass IS `jcRepOC` at the installed components,
  at every oracle: the form `hBr` is discharged from, `VSing.vSingOC_proj`).

No premise added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the empty part (every count `0`) the cap `2` is the
plain replay of `bind_root`'s two absorbs (`fxIn2`, via `jcOpsN_full`); failure fixture `fxIn1_cut`: the cap `1` on the
same two absorbs is NOT the plain replay (bounded by one query, the plain replay asks two), so the count `2 + inLen` is
load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSing
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BlkFull
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InCnt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Exec.Link (stpsOps)
open ZK60.ProtocolClassify (RtPart RtInc rtPartStps)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock Role BlockCfg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcRepOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcBlkOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC jcTermOCH jcTermOCH_bounded jcTermBH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_run posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (jDecInOC jDecInOC_bounded groupReadOC groupReadOC_bounded inB
  decOutOC decOutOC_bounded outB gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC decFrameOC_run decFrameOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn jDecInI_OC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (vSingOC vSingOC_bounded vSingOC_proj projOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkFull (jcOpsN_full fxSq_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InCnt (jcInC_count)

/-! ## 1. The IN-C cap never cuts (item 1) -/

section Cap

variable {L : ℕ}

/-- **IN-C's operations at J's installed run schedule** (`jRtInst`'s `inOps`). -/
def inOpsJ (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (seg : JInSeg Vi p) : List Op :=
  stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))

/-- **THE IN-C CAP NEVER CUTS**: on every decoded segment (shaped, `JInSeg`), at every transcript and digests,
`bind_root`'s two absorbs and IN-C's operations number exactly `2 + (jIncPart p).len`, so the capped replay is the
plain one. -/
theorem jcIn_full (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (seg : JInSeg Vi p) (t : Tr) (a r : Dig) :
    jcOpsN (L := L) (2 + (jIncPart p).len) t (jBindOps a r ++ inOpsJ Vi p cx0 seg)
      = jOpsOC t (jBindOps a r ++ inOpsJ Vi p cx0 seg) := by
  refine jcOpsN_full _ t _ ?_
  have hc := (jcInC_count Vi Lq hL20 p Gs I cx0 seg).1
  unfold inOpsJ
  rw [List.length_append, hc]
  simp only [jBindOps, List.length_cons, List.length_nil]
  omega

end Cap

/-! ## 2. The single pass at the installed record (item 2) -/

section Def

variable {L : ℕ} {PB FP : Type}

/-- **The shaped installed IN-C decoder as an oracle computation** (`SigAd.jDecInI_OC_run`'s term). -/
noncomputable def decInJ (Vi : IncV) (p : RtPart) (V : PublicInstance PB) :
    List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)) :=
  jDecInOC Vi p (gIn V) (InWire.jInWireGeomOk (gIn V)) (InWire.jInWirePrefix (gIn V)) (InWire.jInWireLimit (gIn V))
    32 (groupReadOC V.maskTag (gIn V)) V.tokenRoot

/-- **J's installed block computation** with the twin source part and the terminal part at a `FirstOC`. -/
noncomputable def blkOCJ (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FP) :
    ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr) :=
  jcBlkOC J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) (jcTermOCH tags cfg F nB)

/-- **THE SINGLE-PASS ORACLE REPLAY AT THE INSTALLED RECORD** (`VSing.vSingOC` at the installed components; J's 26
blocks; the OUT-C decode included). -/
noncomputable def vOCJ (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart)
    (cx0 : IncCtx) (V : PublicInstance PB) (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (o0 : JOut) (segs : List (List UInt8)) :
    OC (QB L) Dig (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) :=
  vSingOC domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC
    (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) blkOC o0 blocks (decOutOC V) segs

end Def

section Comp

variable {L : ℕ} {PB : Type} {Vi : IncV} {p : RtPart}

/-- The installed record's state is `Tr.state`. -/
theorem iR_state (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (G : QB L → Dig) :
    (iR V Ic G).state = Tr.state := rfl

/-- The installed record's position tag is `posOC`'s run. -/
theorem iR_pos (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (G : QB L → Dig) :
    (iR V Ic G).pos = fun t => (posOC t).run G :=
  funext fun t => (posOC_run G t).symm

/-- The installed record's shaped IN-C decoder is `decInJ`'s run. -/
theorem iR_decodeIn (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (G : QB L → Dig) :
    (iR V Ic G).decodeIn = fun r b s => (decInJ Vi p V r b s).run G :=
  funext fun r => funext fun b => funext fun s => (jDecInI_OC_run G V Ic r b s).symm

/-- The installed record's frame decoder is `decFrameOC`'s run. -/
theorem iR_decodeFrame (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (G : QB L → Dig) :
    (iR V Ic G).decodeFrame = fun j r b q => (decFrameOC V j r b q).run G :=
  funext fun j => funext fun r => funext fun b => funext fun q => (decFrameOC_run G V j r b q).symm

end Comp

section Val

variable {L : ℕ} {PB FP : Type}

/-- **`bV` at the installed record**: the single pass asks at most this many queries (position tags `2`, the decoders'
budgets, IN-C's `2 + inLen`, each block's `2 + (16 + slots) + nB + term + nB`). -/
theorem vOCJ_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart)
    (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FP) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FP)
    (o0 : JOut) (segs : List (List UInt8)) :
    (vOCJ domain key hdr Vi p cx0 V (blkOCJ J V.blockDigest nB d0 tags cfg F) o0 segs).Bounded
      (1 + (hdr.length + (2 + ((∑ j ∈ Finset.range 4, inB (gIn V) j) + ((2 + (jIncPart p).len)
        + (∑ j ∈ Finset.range blocks, (2 + ((2 + (V.blocksAt j).P.geom.maskPath) * (V.blocksAt j).P.geom.maskChecks
          + (2 + ((16 + jcSlotsB (J j).P 0 (nB j)) + (nB j + (jcTermBH cfg F nB j + (nB j + 0)))))))
        + (2 + ((∑ j ∈ Finset.range 3, outB (gOut V) j) + 0)))))))) := by
  have hI : ∀ r b s, (decInJ (L := L) Vi p V r b s).Bounded (∑ j ∈ Finset.range 4, inB (gIn V) j) := fun r b s =>
    jDecInOC_bounded Vi p (gIn V) _ _ _ _ _ (inB (gIn V)) (groupReadOC_bounded V.maskTag (gIn V)) _ r b s
  have hF : ∀ j r b q, (decFrameOC (L := L) V j r b q).Bounded
      ((2 + (V.blocksAt j).P.geom.maskPath) * (V.blocksAt j).P.geom.maskChecks) := fun j r b q =>
    decFrameOC_bounded V j r b q
  have hB : ∀ j fr t, (blkOCJ J V.blockDigest nB d0 tags cfg F j fr t).Bounded
      (2 + ((16 + jcSlotsB (J j).P 0 (nB j)) + (nB j + (jcTermBH cfg F nB j + (nB j + 0))))) := fun j fr t =>
    jcBlkOC_bounded J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCH tags cfg F nB)
      (fun j => 16 + jcSlotsB (J j).P 0 (nB j)) (jcTermBH cfg F nB)
      (fun j fr t => jcSrcOCs_bounded J nB d0 j fr t) (fun j fr sc t => jcTermOCH_bounded tags cfg F nB j fr sc t)
      j fr t
  have hO : ∀ r b q, (decOutOC (L := L) V r b q).Bounded (∑ j ∈ Finset.range 3, outB (gOut V) j) := fun r b q =>
    decOutOC_bounded V r b q
  exact vSingOC_bounded domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC
    (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) (blkOCJ J V.blockDigest nB d0 tags cfg F) o0 blocks
    (decOutOC V) 2 (∑ j ∈ Finset.range 4, inB (gIn V) j) (∑ j ∈ Finset.range 3, outB (gOut V) j)
    (fun j => (2 + (V.blocksAt j).P.geom.maskPath) * (V.blocksAt j).P.geom.maskChecks)
    (fun j => 2 + ((16 + jcSlotsB (J j).P 0 (nB j)) + (nB j + (jcTermBH cfg F nB j + (nB j + 0)))))
    (fun t => posOC_bounded t) hI hF hB hO segs

/-- **Block `k`'s projection of the installed single pass IS `jcRepOC` at the installed components**, at every
oracle (`k < 26`). -/
theorem vOCJ_proj (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (segs : List (List UInt8)) (k : ℕ) (hk : k < blocks) :
    projOut o0 k ((vOCJ domain key hdr Vi p cx0 V blkOC o0 segs).run G)
      = (jcRepOC domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC
          (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) blkOC o0 k segs).run G :=
  vSingOC_proj G domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC
    (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) blkOC o0 blocks (decOutOC V) segs k hk

end Val

/-! ## Non-vacuity -/

section NonVac

/-- **The cap `2 + 0` is the plain replay** of two operations (the empty part's count `0` after two leading
operations, here two squeezes). -/
theorem fxIn2 (t : Tr) : jcOpsN (L := 64) (2 + 0) t [.squeeze, .squeeze] = jOpsOC t [.squeeze, .squeeze] :=
  jcOpsN_full _ t _ (le_of_eq rfl)

/-- **Failure fixture (the count is load-bearing)**: the cap `1` on the same two operations is NOT the plain replay
(the capped one asks at most one query, the plain one asks both). -/
theorem fxIn1_cut (t : Tr) : jcOpsN (L := 64) 1 t [.squeeze, .squeeze] ≠ jOpsOC t [.squeeze, .squeeze] := by
  intro he
  have hb : (jOpsOC (L := 64) t [.squeeze, .squeeze]).Bounded 1 := he ▸ jcOpsN_bounded 1 t _
  simp only [jOpsOC, fxSq_fit, ↓reduceDIte, OC.Bounded] at hb
  exact hb zeroDig

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises _ := True
  honestAccepts t := jcOpsN (L := 64) (2 + 0) t [.squeeze, .squeeze] = jOpsOC t [.squeeze, .squeeze]
    ∧ jcOpsN (L := 64) 1 t [.squeeze, .squeeze] ≠ jOpsOC t [.squeeze, .squeeze]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨PosOC.tr0, trivial, fxIn2 _, fxIn1_cut _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ
