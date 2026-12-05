/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 7X: **`hcanXT` DISCHARGED at J's IN-C decoder**: the
input endpoint's opening (IN-C's segment's close) is canonical.

`BndI.jso_bndI` / `BndIH.jso_bndIH` name `hcanXT : ∀ G T, ∀ z ∈ T.inSeg.1.closes, Block.HidingCanon z`. The segment's
closes are read by `rdCloses` inside `rdStageBody` (StageVerifyExec.lean), each by `rdHiding`, whose acceptance gives
`HidingCanon` (`rdHiding_ok`, ExecBlockWire.lean). On J's run the IN-C segment is decoded by `jDecIn` (the stage lane's
`jcsr_canon_in` path: `jTrace_decIn`, `decodeJointIn_stage`), so every close of every trace's IN-C segment is canonical.

* **`jso_rdCloses_canon`**: every opening `rdCloses` accepts is canonical;
* **`jso_decodeStage_closes`**: every close of a segment `decodeStage` accepts is canonical;
* **`jso_canonX_in`**: on every trace of a run whose IN-C decoder is J's (`jDecIn`), `∀ z ∈ T.inSeg.1.closes,
  HidingCanon z` (`hcanXT`'s body; generic in the tower's first rung, so it serves `jso_bndI` and `jso_bndIH`).

No new premise: the decoder equation `hRi` is the stage lane's `jcsr_canon_in`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `rdCloses` accepts the empty close list on any bytes (so
`jso_rdCloses_canon`'s premise is inhabited) and canonicity is refutable: an opening whose proximity vector holds a
non-canonical element is not `HidingCanon` (`jso_canon_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV
open ZK60.J
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.ProtocolClassify (RtPart RtInc)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. The decoder reads canonical closes -/

/-- **Every opening `rdCloses` accepts is canonical.** -/
theorem jso_rdCloses_canon : ∀ (cs : List (Block.Dim × ℕ × ℕ)) (os : List Block.OpeningZk) (bs rest : List UInt8),
    rdCloses cs bs = .ok (os, rest) → ∀ o ∈ os, Block.HidingCanon o
  | [], os, bs, rest, h => by
    have h' : Block.Rd.ret ([] : List Block.OpeningZk) bs = .ok (os, rest) := h
    obtain ⟨e1, -⟩ := Block.Rd.ret_ok h'
    rw [e1]
    intro o ho
    simp at ho
  | c :: cs, os, bs, rest, h => by
    have h' : Block.Rd.bnd (Block.rdHiding c.1 c.2.1 c.2.2)
        (fun o => Block.Rd.bnd (rdCloses cs) fun os => Block.Rd.ret (o :: os)) bs = .ok (os, rest) := h
    obtain ⟨o, m1, e1, e2⟩ := Block.Rd.bnd_ok h'
    obtain ⟨os', m2, e3, e4⟩ := Block.Rd.bnd_ok e2
    obtain ⟨e5, -⟩ := Block.Rd.ret_ok e4
    rw [e5]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Block.rdHiding_ok e1).2.1
    · exact jso_rdCloses_canon cs os' m1 m2 e3 x hx

/-- **Every close of a segment `decodeStage` accepts is canonical.** -/
theorem jso_decodeStage_closes {s : StageGeom} {bnd st : Dig} {bytes : List UInt8} {seg : StageSeg} {e : Dig}
    (h : decodeStage s bnd st bytes = .ok (seg, e)) : ∀ z ∈ seg.closes, Block.HidingCanon z := by
  unfold decodeStage at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r rest hr
      split at h
      · cases h
      · cases h
        unfold rdStageBody at hr
        obtain ⟨u, m1, e1, e2⟩ := Block.Rd.bnd_ok hr
        obtain ⟨br, m2, e3, e4⟩ := Block.Rd.bnd_ok e2
        obtain ⟨c, m3, e5, e6⟩ := Block.Rd.bnd_ok e4
        obtain ⟨cl, m4, e7, e8⟩ := Block.Rd.bnd_ok e6
        obtain ⟨e', m5, e9, e10⟩ := Block.Rd.bnd_ok e8
        obtain ⟨hce, -⟩ := Block.Rd.ret_ok e10
        cases hce
        exact jso_rdCloses_canon _ cl m3 m4 e7

/-! ## 2. On J's run -/

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}

/-- **`hcanXT` AT J'S IN-C DECODER**: on every trace of a run whose IN-C decoder is `jDecIn`, every close of the IN-C
segment (the input endpoint's opening) is canonical. -/
theorem jso_canonX_in (Vi : IncV) (p : RtPart) (Gs : StageGeom) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)} {G : QB L → Dig}
    (hRi : (R G).decodeIn = jDecIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming)
    (T : JTrace E R I JT J tags cfg first l segs G) : ∀ z ∈ T.inSeg.1.closes, Block.HidingCanon z := by
  obtain ⟨-, hd⟩ := jTrace_decIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming hRi T
  obtain ⟨plain, hp⟩ := decodeJointIn_stage Gs geomOk pfx limit segTrailer opDec incoming _ _ _ _ _ _ hd
  exact jso_decodeStage_closes hp

/-! ## 3. Non-vacuity -/

/-- An opening whose proximity vector holds a non-canonical element is not canonical. -/
theorem jso_canon_fail (o : Block.OpeningZk) (x : Fp2) (hx : x ∈ o.proxVec) (hn : ¬ x.Canon) :
    ¬ Block.HidingCanon o :=
  fun h => hn (h.2.1 x hx)

/-- The component's non-vacuity (gate convention): `rdCloses` accepts the empty close list on any bytes, and
canonicity is refutable (`jso_canon_fail`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises bs := rdCloses [] bs = .ok ([], bs)
  honestAccepts _ := ∀ (o : Block.OpeningZk) (x : Fp2), x ∈ o.proxVec → ¬ x.Canon → ¬ Block.HidingCanon o

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], rfl, jso_canon_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX
