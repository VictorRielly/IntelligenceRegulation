/-
D108, the S bundle's window system (the J7 instance lane), the replay's tower values, piece 1: **the recording pass's
paired record WITH THE TRANSCRIPT each block ran at** (generic; the twin of `BatOp.RecP` that also says at which
transcript each decoded block's computation ran).

* `RecT T0 Qt` (index-aligned `JOut`s and per-block operations; every `JOut` is `o0`, or it is the operations `opsK`
  before the block with its stage absorbs and a frame `fr`, and the per-block operations are `opsK` followed by a list
  `zo` with `Qt i fr (runOps T0 opsK) zo`: the block ran at the transcript of the operations before it), `recT_snoc`,
  `recT_rep`, `recT_getD`;
* **`spLoopF_recT`**: through the twin loop, when every decoded frame's block computation returns a list `zo` with
  `Qt j fr t zo` and leaves the transcript `runOps t zo` (no operation dropped by a cap), the loop's transcript is
  `runOps T0` of its operations and its record satisfies `RecT`;
* **`vSingOCF_recT`**: the same for the pass, from the fresh keyed transcript `T0`, when the decoded IN-C segment's
  operations are within the pass's IN-C cap (`hin`); **`vOCJsTG_recT`** on J's recording pass.

Named premises: `hc` (the block computation's operations and transcript on decoded frames) and `hin` (the IN-C cap on
decoded segments), facts of the computations; none carries a conclusion. No probability bound; the constant does not
move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-entry record whose block ran at the transcript of no operations
satisfies `RecT` at the predicate "the transcript is `T0`" (`fxTr_ok`); failure control `fxTr_bad`: at the predicate
"the transcript is not `T0`" it does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDTr

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.B6b.TowerExec (BlockSrc BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

/-! ## 1. The paired record with transcripts -/

section Rec

variable (H : HIn → Dig) (T0 : Tr) (Qt : ℕ → Core × Option (List UInt8) → Tr → List Op → Prop) (bdig0 : ℕ → Dig)
  (o0 : JOut)

/-- **The paired record with transcripts**: index-aligned `JOut`s and per-block operations; every `JOut` is `o0`, or
it is the operations `opsK` before the block with its stage absorbs and a frame `fr`, and the per-block operations are
`opsK` followed by a list `zo` with `Qt i fr (runOps H T0 opsK) zo`. -/
def RecT (js : List JOut) (ls : List (List Op)) : Prop :=
  js.length = ls.length ∧ ∀ i jo, js[i]? = some jo → jo = o0
    ∨ ∃ (opsK zo : List Op) (fr : Core × Option (List UInt8)), Qt i fr (runOps H T0 opsK) zo
      ∧ jo = ((opsK ++ jStageOps i (bdig0 i), fr.2), fr.1) ∧ ls[i]? = some (opsK ++ zo)

theorem recT_snoc {js : List JOut} {ls : List (List Op)} (jo' : JOut) (l' : List Op)
    (h : RecT H T0 Qt bdig0 o0 js ls)
    (hn : jo' = o0 ∨ ∃ (opsK zo : List Op) (fr : Core × Option (List UInt8)),
      Qt js.length fr (runOps H T0 opsK) zo
      ∧ jo' = ((opsK ++ jStageOps js.length (bdig0 js.length), fr.2), fr.1) ∧ l' = opsK ++ zo) :
    RecT H T0 Qt bdig0 o0 (js ++ [jo']) (ls ++ [l']) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], fun i jo hi => ?_⟩
  rcases Nat.lt_or_ge i js.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    rcases h i jo hi with e | ⟨opsK, zo, fr, hq, he, hls⟩
    · exact Or.inl e
    · refine Or.inr ⟨opsK, zo, fr, hq, he, ?_⟩
      rw [List.getElem?_append_left (by rw [← hl]; exact hlt), hls]
  · rw [List.getElem?_append_right hge] at hi
    rcases hk : i - js.length with _ | m
    · rw [hk] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have e : i = js.length := by omega
      subst e
      rcases hn with e | ⟨opsK, zo, fr, hq, he, hls⟩
      · exact Or.inl e
      · refine Or.inr ⟨opsK, zo, fr, hq, he, ?_⟩
        rw [List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self, hls]
        rfl
    · rw [hk] at hi
      simp at hi

theorem recT_rep (nb : ℕ) : RecT H T0 Qt bdig0 o0 (List.replicate nb o0) (List.replicate nb []) :=
  ⟨by simp, fun _ jo hi => Or.inl (List.eq_of_mem_replicate (List.mem_of_getElem? hi))⟩

theorem recT_getD {js : List JOut} {ls : List (List Op)} (h : RecT H T0 Qt bdig0 o0 js ls) (k : ℕ) :
    js.getD k o0 = o0 ∨ ∃ (opsK zo : List Op) (fr : Core × Option (List UInt8)), Qt k fr (runOps H T0 opsK) zo
      ∧ js.getD k o0 = ((opsK ++ jStageOps k (bdig0 k), fr.2), fr.1) ∧ ls.getD k [] = opsK ++ zo := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : js[k]? with _ | jo
  · exact Or.inl rfl
  · rcases h.2 k jo hi with e | ⟨opsK, zo, fr, hq, he, hls⟩
    · exact Or.inl e
    · refine Or.inr ⟨opsK, zo, fr, hq, he, ?_⟩
      rw [List.getD_eq_getElem?_getD, hls]
      rfl

end Rec

/-! ## 2. Through the loop and the pass -/

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **THROUGH THE LOOP**: when every decoded frame's block computation, at every transcript `t`, returns a list `zo`
with `Qt j fr t zo` and leaves the transcript `runOps t zo`, the loop's transcript stays `runOps T0` of its operations
and its record satisfies `RecT`. -/
theorem spLoopF_recT (G : QB L → Dig) (T0 : Tr) (Qt : ℕ → Core × Option (List UInt8) → Tr → List Op → Prop)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → ∀ t, Qt j d.1 t ((blkOC j d.1 t).run G).1
      ∧ ((blkOC j d.1 t).run G).2 = runOps (liftH G) t ((blkOC j d.1 t).run G).1)
    (x : Tr × List Op) (hx : x.1 = runOps (liftH G) T0 x.2) :
    ∀ n, ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1.length = n
      ∧ ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.1
        = runOps (liftH G) T0 ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.2
      ∧ RecT (liftH G) T0 Qt bdig0 o0 ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1
        ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.2
  | 0 => ⟨rfl, hx, ⟨rfl, fun _ _ h => by simp [spLoopF, OC.run] at h⟩⟩
  | n + 1 => by
    obtain ⟨h2, ht, h3⟩ := spLoopF_recT G T0 Qt decFC posC b blkOC bdig0 o0 segs hc x hx n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at h2 ht h3
    unfold spStepF
    have hdflt : (y.2.1 ++ [o0]).length = n + 1 ∧ y.1.1 = runOps (liftH G) T0 y.1.2
        ∧ RecT (liftH G) T0 Qt bdig0 o0 (y.2.1 ++ [o0]) (y.2.2 ++ [y.1.2]) :=
      ⟨by rw [List.length_append, h2]; rfl, ht, recT_snoc (liftH G) T0 Qt bdig0 o0 o0 _ h3 (Or.inl rfl)⟩
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases hd : (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        obtain ⟨hq, hz⟩ := hc n raw b _ d hd y.1.1
        generalize (blkOC n d.1 y.1.1).run G = z at hq hz
        dsimp only [OC.run]
        refine ⟨by rw [List.length_append, h2]; rfl, ?_, recT_snoc (liftH G) T0 Qt bdig0 o0 _ _ h3
          (Or.inr ⟨y.1.2, z.1, d.1, ?_, ?_, rfl⟩)⟩
        · rw [hz, ht, runOps_append]
        · rw [h2, ← ht]
          exact hq
        · rw [h2]

/-- **The pass's paired record satisfies `RecT`** from the fresh keyed transcript, when the decoded IN-C segment's
operations are within the IN-C cap. -/
theorem vSingOCF_recT (G : QB L → Dig) (Qt : ℕ → Core × Option (List UInt8) → Tr → List Op → Prop)
    (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → (inOps d.1).length ≤ inLen)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → ∀ t, Qt j d.1 t ((blkOC j d.1 t).run G).1
      ∧ ((blkOC j d.1 t).run G).2 = runOps (liftH G) t ((blkOC j d.1 t).run G).1) :
    RecT (liftH G) (Tr.newKeyed (liftH G) domain key) Qt bdig0 o0
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).1.1
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.1 := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  have ht0 : (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr := by
    rw [jOpsOC_run, jcNewOC_run]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0 at ht0
  rcases segs[0]? with _ | raw0
  · exact recT_rep (liftH G) _ Qt bdig0 o0 nb
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact recT_rep (liftH G) _ Qt bdig0 o0 nb
    · dsimp only
      rw [OC.run_bind]
      have hl : (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1).length ≤ 2 + inLen := by
        rw [List.length_append]
        have := hin raw0 _ _ d hd
        simp only [jBindOps, List.length_cons, List.length_nil]
        omega
      have ht1 : (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G
          = runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) := by
        rw [jcOpsN_run G _ _ _ hl, ht0]
        simp only [List.append_assoc, runOps_append]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1 at ht1
      rw [OC.run_bind]
      have h3 := (spLoopF_recT G _ Qt decFC posC (st0 t0) blkOC bdig0 o0 segs hc
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) ht1 nb).2.2
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at h3
      unfold outOCF outOC
      rw [OC.run_bind]
      rcases segs[nb + 1]? with _ | raw
      · exact h3
      · simp only [OC.run_bind]
        exact h3

end Loop

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`vSingOCF_recT` on J's recording pass** (`.1.1.1` its `JOut`s, `.1.2.1` its per-block operations). -/
theorem vOCJsTG_recT (G : QB L → Dig) (Qt : ℕ → Core × Option (List UInt8) → Tr → List Op → Prop) (au : AuOC L)
    (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8))
    (hin : ∀ raw a p' d, (decIn raw a p').run G = some d → (inOpsJ Vi p cx0 d.1).length ≤ (jIncPart p).len)
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      Qt j d.1 t ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1
      ∧ ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).2
        = runOps (liftH G) t ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1) :
    RecT (liftH G) (Tr.newKeyed (liftH G) domain key) Qt V.blockDigest o0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.1.1
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.2.1 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_recT G Qt domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs hin hc

end J

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's frame. -/
def fxFr : Core × Option (List UInt8) := (Replay.ncCore, none)

/-- The fixture's record: one decoded block with no operations before it. -/
def fxJs : List JOut := [((([] : List Op) ++ jStageOps 0 zeroDig, fxFr.2), fxFr.1)]

theorem fxTr_ok (H : HIn → Dig) (T0 : Tr) :
    RecT H T0 (fun _ _ t _ => t = T0) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore) fxJs [[]] := by
  refine ⟨rfl, fun i jo hi => Or.inr ⟨[], [], fxFr, rfl, ?_, ?_⟩⟩
  · rcases i with _ | i
    · simp only [fxJs, List.getElem?_cons_zero, Option.some.injEq] at hi
      exact hi.symm
    · simp [fxJs] at hi
  · rcases i with _ | i
    · rfl
    · simp [fxJs] at hi

/-- **Failure control**: at the predicate "the block did not run at `T0`" the same record fails. -/
theorem fxTr_bad (H : HIn → Dig) (T0 : Tr) :
    ¬ RecT H T0 (fun _ _ t _ => t ≠ T0) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore) fxJs [[]] := by
  rintro ⟨-, h⟩
  rcases h 0 _ rfl with e | ⟨opsK, zo, fr, hq, he, hls⟩
  · simp [jStageOps] at e
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hls
    have hk : opsK = [] := by
      cases opsK with
      | nil => rfl
      | cons _ _ => simp at hls
    subst hk
    exact hq rfl

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (HIn → Dig) × Tr
  premises x := x.2 = Tr.newKeyed x.1 [] none
  honestAccepts x :=
    RecT x.1 x.2 (fun _ _ t _ => t = x.2) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore) fxJs [[]]
      ∧ ¬ RecT x.1 x.2 (fun _ _ t _ => t ≠ x.2) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore) fxJs [[]]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => zeroDig, Tr.newKeyed (fun _ => zeroDig) [] none), rfl, fxTr_ok _ _, fxTr_bad _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDTr
