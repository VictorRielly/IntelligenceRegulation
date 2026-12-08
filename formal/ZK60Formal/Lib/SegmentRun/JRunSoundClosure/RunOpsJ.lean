/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), item `hpfx` (design question of session 11): **every decoded
block's parse operations are a prefix of the run's operations, on every run**.

`VSingF.vOCJsF` records, per block `j`, the `JOut` `((pre ++ jStageOps j b, rt), core)` when the frame decodes and the
default `o0` when it does not; the loop's operations only grow (`pre ++ z.1` with `z.1` the block computation's
operations), and the last component of the output is the loop's final operations. So:

* `RecOK P o0 js ops` (every recorded `JOut` is `o0` or its header operations followed by `P i core` are a prefix of
  `ops`), `recOK_nil`, `recOK_mono`, **`recOK_snoc`**;
* **`spLoopF_inv`**: through the twin loop, the operations only grow, one `JOut` per block, `RecOK` at `P` whenever every
  block computation's operations start with `jStageOps j (bdig0 j) ++ P j core`;
* `inPre_pred` (a property of `VSing.inPre`'s value from its default and its continuation), **`vSingOCF_rec`**;
* at J: **`jcBlkOC_opsPre`** (`BlkRep.jcBlkOC`'s operations start with the stage absorbs and `jcPreOps`), **`vOCJsF_rec`**:
  on every oracle, every recorded `JOut` of `vOCJsF` is `o0` or `jo.1.1 ++ jcPreOps J (fun _ => 23) i (jo.2, none)` is
  a prefix of the run's final operations (`.2.2`); `vOCJsF_hdr_pfx` (block `i`'s header operations alone).

So the answer to the design question is yes for decoded blocks; on undecoded blocks the `JOut` is `o0`, whose header
operations are fixed by the bundle (`o0.1.1 = []` makes the block window's guard refuse; `RunHdJ`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `recOK_snoc` at a one-entry record whose header operations `[squeeze]`
followed by `P = [squeeze]` are a prefix of three squeezes (`fxRec_ok`); failure fixture `fxRec_fail`: at the
operations `[squeeze]` the same entry is not recorded correctly (the prefix fact is the content). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (decOutOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ decInJ blkOCJ)

/-! ## 1. The record invariant -/

section Rec

/-- **Every recorded `JOut` is `o0`, or its header operations followed by `P i core` are a prefix of `ops`.** -/
def RecOK (P : ℕ → Core → List Op) (o0 : JOut) (js : List JOut) (ops : List Op) : Prop :=
  ∀ i jo, js[i]? = some jo → jo = o0 ∨ jo.1.1 ++ P i jo.2 <+: ops

variable {P : ℕ → Core → List Op} {o0 : JOut}

theorem recOK_nil (ops : List Op) : RecOK P o0 [] ops := by
  intro i jo h
  simp at h

theorem recOK_mono {js : List JOut} {ops ops' : List Op} (h : RecOK P o0 js ops) (hp : ops <+: ops') :
    RecOK P o0 js ops' :=
  fun i jo hi => (h i jo hi).imp_right (fun h' => h'.trans hp)

theorem recOK_snoc {js : List JOut} {ops : List Op} (jo' : JOut) (h : RecOK P o0 js ops)
    (hn : jo' = o0 ∨ jo'.1.1 ++ P js.length jo'.2 <+: ops) : RecOK P o0 (js ++ [jo']) ops := by
  intro i jo hi
  rcases Nat.lt_or_ge i js.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi
    exact h i jo hi
  · rw [List.getElem?_append_right hl] at hi
    rcases hk : i - js.length with _ | m
    · rw [hk] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have e : i = js.length := by omega
      subst e
      exact hn
    · rw [hk] at hi
      simp at hi

theorem recOK_rep (nb : ℕ) (ops : List Op) : RecOK P o0 (List.replicate nb o0) ops := by
  intro i jo hi
  left
  exact (List.eq_of_mem_replicate (List.mem_of_getElem? hi))

end Rec

/-! ## 2. Through the twin loop -/

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- The loop invariant: the operations only grow, one `JOut` per block, `RecOK`. -/
def LInvF (P : ℕ → Core → List Op) (o0 : JOut) (x : Tr × List Op) (n : ℕ)
    (y : (Tr × List Op) × List JOut × List (List Op)) : Prop :=
  x.2 <+: y.1.2 ∧ y.2.1.length = n ∧ RecOK P o0 y.2.1 y.1.2

/-- **The twin loop's invariant.** -/
theorem spLoopF_inv (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (P : ℕ → Core → List Op)
    (hblk : ∀ j fr t, ∃ tw, ((blkOC j fr t).run G).1 = jStageOps j (bdig0 j) ++ (P j fr.1 ++ tw))
    (x : Tr × List Op) :
    ∀ n, LInvF P o0 x n ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G)
  | 0 => ⟨List.prefix_refl _, rfl, recOK_nil _⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := spLoopF_inv G decFC posC b blkOC bdig0 o0 segs P hblk x n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at h1 h2 h3
    unfold spStepF
    have hdflt : LInvF P o0 x (n + 1) (y.1, y.2.1 ++ [o0], y.2.2 ++ [y.1.2]) :=
      ⟨h1, by rw [List.length_append, h2]; rfl, recOK_snoc o0 h3 (Or.inl rfl)⟩
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        obtain ⟨tw, htw⟩ := hblk n d.1 y.1.1
        generalize (blkOC n d.1 y.1.1).run G = z at htw
        dsimp only [OC.run]
        have hz : y.1.2 <+: y.1.2 ++ z.1 := List.prefix_append _ _
        refine ⟨h1.trans hz, by rw [List.length_append, h2]; rfl, recOK_snoc _ (recOK_mono h3 hz) (Or.inr ?_)⟩
        rw [h2, htw]
        dsimp only
        rw [List.append_assoc]
        refine List.prefix_append_right_inj (y.1.2) |>.mpr ?_
        rw [← List.append_assoc]
        exact List.prefix_append _ _

/-- **A property of `VSing.inPre`'s value** from its default and its continuation. -/
theorem inPre_pred {β : Type} (Q : β → Prop) (G : QB L → Dig) (domain : List UInt8) (key : Option Dig)
    (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (segs : List Bytes) (d : β) (c : Tr → Tr × List Op → OC (QB L) Dig β) (hd : Q d)
    (hc : ∀ t0 x, Q ((c t0 x).run G)) :
    Q ((inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d c).run G) := by
  unfold inPre
  simp only [OC.run_bind]
  rcases segs[0]? with _ | raw0
  · exact hd
  · simp only [OC.run_bind]
    rcases (decInC raw0 (st0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G))
      ((posC ((jOpsOC ((jcNewOC domain key).run G) hdr).run G)).run G)).run G with _ | d
    · exact hd
    · simp only [OC.run_bind]
      exact hc _ _

/-- **The twin pass's record**: every recorded `JOut` is `o0` or its header operations and `P i core` are a prefix of
the run's final operations. -/
theorem vSingOCF_rec (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (P : ℕ → Core → List Op)
    (hblk : ∀ j fr t, ∃ tw, ((blkOC j fr t).run G).1 = jStageOps j (bdig0 j) ++ (P j fr.1 ++ tw)) :
    RecOK P o0 ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
      G).1.1
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.2 := by
  unfold vSingOCF
  refine inPre_pred (fun r : (List JOut × Option Oo) × List (List Op) × List Op => RecOK P o0 r.1.1 r.2.2) G domain
    key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ (recOK_rep nb _) ?_
  intro t0 x
  rw [OC.run_bind]
  obtain ⟨-, -, h3⟩ := spLoopF_inv G decFC posC (st0 t0) blkOC bdig0 o0 segs P hblk x nb
  generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs x nb).run G = y at h3
  unfold outOCF outOC
  rw [OC.run_bind]
  rcases segs[nb + 1]? with _ | raw
  · exact h3
  · simp only [OC.run_bind]
    exact h3

end Loop

/-! ## 3. At J -/

section J

variable {L : ℕ} {PB FPj SrcC FP : Type}

/-- **`jcBlkOC`'s operations start with the stage absorbs and `jcPreOps`.** -/
theorem jcBlkOC_opsPre (G : QB L → Dig) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ∃ tw, ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run G).1
      = jStageOps j (bdig0 j) ++ (jcPreOps J mS j (fr.1, none) ++ tw) := by
  unfold jcBlkOC
  simp only [OC.run_bind]
  exact ⟨_, rfl⟩

/-- **THE RUN'S OPERATIONS EXTEND EVERY DECODED BLOCK'S PARSE OPERATIONS** (J's single pass, every oracle): every
recorded `JOut` is `o0`, or `jo.1.1 ++ jcPreOps J (fun _ => 23) i (jo.2, none)` is a prefix of the run's final
operations. -/
theorem vOCJsF_rec (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) :
    RecOK (fun i c => jcPreOps J (fun _ => 23) i (c, none)) o0
      ((vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G).1.1
      ((vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G).2.2 :=
  vSingOCF_rec G domain key hdr _ _ _ _ _ _ _ _ _ o0 blocks _ segs _
    (fun j fr t => jcBlkOC_opsPre G J (fun _ => 23) V.blockDigest nB _ _ j fr t)

/-- Block `i`'s `JOut` (`o0` past the record). -/
def joAt (o0 : JOut) (js : List JOut) (i : ℕ) : JOut := js.getD i o0

/-- **Block `i`'s `JOut` is `o0`, or its header operations with `jcPreOps` are a prefix of the run's operations.** -/
theorem recOK_at {P : ℕ → Core → List Op} {o0 : JOut} {js : List JOut} {ops : List Op} (h : RecOK P o0 js ops)
    (i : ℕ) : joAt o0 js i = o0 ∨ (joAt o0 js i).1.1 ++ P i (joAt o0 js i).2 <+: ops := by
  unfold joAt
  rw [List.getD_eq_getElem?_getD]
  rcases hi : js[i]? with _ | jo
  · left
    rfl
  · exact h i jo hi

/-- **Block `i`'s header operations** are a prefix of the run's operations, when `o0`'s are empty. -/
theorem recOK_hdr {P : ℕ → Core → List Op} {o0 : JOut} {js : List JOut} {ops : List Op} (h : RecOK P o0 js ops)
    (h0 : o0.1.1 = []) (i : ℕ) : (joAt o0 js i).1.1 <+: ops := by
  rcases recOK_at h i with e | e
  · rw [e, h0]
    exact List.nil_prefix
  · exact (List.prefix_append _ _).trans e

end J

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's record: one `JOut` with header operations `[squeeze]`. -/
def fxJo : JOut := (([Op.squeeze], none), Replay.ncCore)

/-- **One entry recorded correctly** at `P = [squeeze]` and three squeezes. -/
theorem fxRec_ok : RecOK (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo]
    [Op.squeeze, Op.squeeze, Op.squeeze] :=
  recOK_snoc (js := []) fxJo (recOK_nil _) (Or.inr ⟨[Op.squeeze], rfl⟩)

/-- **Failure fixture**: at the operations `[squeeze]` the same entry is not recorded correctly. -/
theorem fxRec_fail : ¬ RecOK (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo] [Op.squeeze] := by
  intro h
  rcases h 0 fxJo rfl with e | e
  · exact absurd (congrArg (fun j : JOut => j.1.1) e) (by simp [fxJo])
  · have := e.length_le
    simp [fxJo] at this

/-- The component's non-vacuity (gate convention): one decoded entry recorded against three squeezes, not against one. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := ops = [Op.squeeze, Op.squeeze, Op.squeeze]
  honestAccepts ops := RecOK (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo] ops
    ∧ ¬ RecOK (fun _ _ => [Op.squeeze]) (([], none), Replay.ncCore) [fxJo] [Op.squeeze]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.squeeze, Op.squeeze, Op.squeeze], rfl, fxRec_ok, fxRec_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ
