/-
Profile J v2 (D109), the J7 bundle at S: **the instance fact `hsq`, part 1: the recording pass's block headers have a
FIXED squeeze count at every oracle where block `k`'s header has the run's length** (the twin of
`HdrRep.jcRep_hsq` on the recording single pass `VSingF.vSingOCF`, which S's block provers read through
`VSingT.vSingOCT_proj`).

The pass builds block `k`'s header as the run header, `bind_root`'s two absorbs, IN-C's operations on the decoded
segment 0, the operations of every earlier block whose frame decodes, and block `k`'s `pb-run-*` absorbs; where segment
0 or IN-C is missing it records the default `o0` everywhere, and an undecoded block records `o0` and adds nothing. So:

* `RecJ` (every recorded output is `o0` or satisfies `Q` at its index), `recJ_snoc`, `recJ_rep`, `recJ_getD`; `HdQ`
  (a header of `c0 + m·cL + 2` operations and `s0 + m·cS` squeezes for some `m ≤ i`);
* **`spLoopF_cnt`**: through the loop, when every decoded frame's block computation emits `cS` squeezes and `cL`
  operations at every transcript, the operations grow by whole blocks and every recorded header satisfies `HdQ`;
* **`vSingOCF_hd`**: the pass's record satisfies `HdQ` at `c0 = |hdr| + 2 + inLen`, `s0 = sqN hdr + inSq`, given IN-C's
  contract `hin` on every decoded segment 0 (its operations have `inLen` operations and `inSq` squeezes);
* **`vSingOCF_hsq`**: if block `k`'s recorded header has the run's length `|hdr| + 2 + inLen + k·cL + 2`, it has
  exactly `sqN hdr + inSq + k·cS` squeezes (`0 < cL`, `o0.1.1 = []`): the length forces every earlier block to have
  decoded.

Named premises (none carries a conclusion): `hin` (IN-C's counts on decoded segments), `hc` (the per-block counts on
decoded frames), `0 < cL`, `o0.1.1 = []`. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `HdQ` holds of a header of `c0 + 2` operations at `m = 0`; failure
control: at `c0 = 0`, `cL = 1` a header of length `3` at index `0` (one block too many) does not satisfy `HdQ`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBDc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrSq
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Exec.Link (sqN sqN_append)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)

/-! ## 1. The record predicate on whole outputs -/

section Rec

/-- **Every recorded `JOut` is `o0`, or satisfies `Q` at its block index.** -/
def RecJ (Q : ℕ → JOut → Prop) (o0 : JOut) (js : List JOut) : Prop :=
  ∀ i jo, js[i]? = some jo → jo = o0 ∨ Q i jo

/-- **A header of `c0 + m·cL + 2` operations with `s0 + m·cS` squeezes, for some `m ≤ i`.** -/
def HdQ (c0 s0 cL cS : ℕ) (i : ℕ) (jo : JOut) : Prop :=
  ∃ m, m ≤ i ∧ jo.1.1.length = c0 + m * cL + 2 ∧ sqN jo.1.1 = s0 + m * cS

variable {Q : ℕ → JOut → Prop} {o0 : JOut}

theorem recJ_nil : RecJ Q o0 [] := by
  intro i jo h
  simp at h

theorem recJ_snoc {js : List JOut} (jo' : JOut) (h : RecJ Q o0 js) (hn : jo' = o0 ∨ Q js.length jo') :
    RecJ Q o0 (js ++ [jo']) := by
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

theorem recJ_rep (nb : ℕ) : RecJ Q o0 (List.replicate nb o0) := by
  intro i jo hi
  left
  exact List.eq_of_mem_replicate (List.mem_of_getElem? hi)

theorem recJ_getD {js : List JOut} (h : RecJ Q o0 js) (i : ℕ) : js.getD i o0 = o0 ∨ Q i (js.getD i o0) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : js[i]? with _ | jo
  · left
    rfl
  · exact h i jo hi

end Rec

/-! ## 2. Through the loop -/

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **The loop's counts**: the operations grow by `m ≤ n` whole blocks, one output per block, and every recorded
header satisfies `HdQ` at the loop's starting counts. -/
theorem spLoopF_cnt (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (cS cL : ℕ)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, sqN ((blkOC j d.1 t).run G).1 = cS ∧ ((blkOC j d.1 t).run G).1.length = cL)
    (x : Tr × List Op) (c0 s0 : ℕ) (hx : x.2.length = c0) (hxs : sqN x.2 = s0) :
    ∀ n, (∃ m, m ≤ n ∧ ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.2.length = c0 + m * cL
        ∧ sqN ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.2 = s0 + m * cS)
      ∧ ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1.length = n
      ∧ RecJ (HdQ c0 s0 cL cS) o0 ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1
  | 0 => ⟨⟨0, le_refl 0, by simp [spLoopF, OC.run, hx], by simp [spLoopF, OC.run, hxs]⟩, rfl, recJ_nil⟩
  | n + 1 => by
    obtain ⟨⟨m, hm, hl, hs⟩, h2, h3⟩ := spLoopF_cnt G decFC posC b blkOC bdig0 o0 segs cS cL hc x c0 s0 hx hxs n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at hl hs h2 h3
    unfold spStepF
    have hdflt : (∃ m', m' ≤ n + 1 ∧ y.1.2.length = c0 + m' * cL ∧ sqN y.1.2 = s0 + m' * cS)
        ∧ (y.2.1 ++ [o0]).length = n + 1 ∧ RecJ (HdQ c0 s0 cL cS) o0 (y.2.1 ++ [o0]) :=
      ⟨⟨m, by omega, hl, hs⟩, by rw [List.length_append, h2]; rfl, recJ_snoc o0 h3 (Or.inl rfl)⟩
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases hd : (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        obtain ⟨hzs, hzl⟩ := hc n raw b _ d hd y.1.1
        generalize (blkOC n d.1 y.1.1).run G = z at hzs hzl
        dsimp only [OC.run]
        refine ⟨⟨m + 1, by omega, ?_, ?_⟩, by rw [List.length_append, h2]; rfl, recJ_snoc _ h3 (Or.inr ?_)⟩
        · rw [List.length_append, hl, hzl]
          ring
        · rw [sqN_append, hs, hzs]
          ring
        · refine ⟨m, by omega, ?_, ?_⟩
          · show (y.1.2 ++ jStageOps n (bdig0 n)).length = c0 + m * cL + 2
            rw [List.length_append, hl]
            rfl
          · show sqN (y.1.2 ++ jStageOps n (bdig0 n)) = s0 + m * cS
            rw [sqN_append, hs, HdrSq.jcSq_stage, Nat.add_zero]

/-- **The pass's record satisfies `HdQ`** at the counts after the run header, `bind_root` and IN-C. -/
theorem vSingOCF_hd (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (inSq cS cL : ℕ)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → (inOps d.1).length = inLen ∧ sqN (inOps d.1) = inSq)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, sqN ((blkOC j d.1 t).run G).1 = cS ∧ ((blkOC j d.1 t).run G).1.length = cL) :
    RecJ (HdQ (hdr.length + 2 + inLen) (sqN hdr + inSq) cL cS) o0
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
        G).1.1 := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  rcases segs[0]? with _ | raw0
  · exact recJ_rep nb
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact recJ_rep nb
    · obtain ⟨hil, his⟩ := hin raw0 (st0 t0) _ d hd
      dsimp only
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have hbl : (jBindOps (stmtD0 (st0 t0)) d.2.1).length = 2 := rfl
      have hbs : sqN (jBindOps (stmtD0 (st0 t0)) d.2.1) = 0 := rfl
      have h3 := (spLoopF_cnt G decFC posC (st0 t0) blkOC bdig0 o0 segs cS cL hc
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) (hdr.length + 2 + inLen) (sqN hdr + inSq)
        (by simp only [List.length_append, hbl, hil])
        (by rw [sqN_append, sqN_append, hbs, his, Nat.add_zero]) nb).2.2
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at h3
      unfold outOCF outOC
      rw [OC.run_bind]
      rcases segs[nb + 1]? with _ | raw
      · exact h3
      · simp only [OC.run_bind]
        exact h3

/-- **THE RECORDED HEADER'S SQUEEZE COUNT**: if block `k`'s recorded header has the run's length, it has exactly
`sqN hdr + inSq + k·cS` squeezes. -/
theorem vSingOCF_hsq (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (inSq cS cL : ℕ)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → (inOps d.1).length = inLen ∧ sqN (inOps d.1) = inSq)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, sqN ((blkOC j d.1 t).run G).1 = cS ∧ ((blkOC j d.1 t).run G).1.length = cL)
    (hcL : 0 < cL) (ho0 : o0.1.1 = []) (k : ℕ)
    (hlen : ((((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
      G).1.1).getD k o0).1.1.length = hdr.length + 2 + inLen + k * cL + 2) :
    sqN ((((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
      G).1.1).getD k o0).1.1 = sqN hdr + inSq + k * cS := by
  rcases recJ_getD (vSingOCF_hd G domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC
    segs inSq cS cL hin hc) k with e | ⟨m, -, hl, hs⟩
  · rw [e, ho0] at hlen
    simp at hlen
  · rw [hl] at hlen
    have hmk : m * cL = k * cL := by omega
    have hmk' : m = k := Nat.eq_of_mul_eq_mul_right hcL hmk
    rw [hs, hmk']

end Loop

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: a header of `c0 + 2` operations with `s0` squeezes satisfies `HdQ` at `m = 0`
(`([], none)` padded to two operations, `c0 = 0`); failure control: at `cL = 1` a header of length `3` at index `0`
does not (no `m ≤ 0` gives `0 + m + 2 = 3`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := HdQ n 0 1 0 0 ((([Op.absorb [] [], Op.absorb [] []], none), Replay.ncCore))
    ∧ ¬ HdQ n 0 1 0 0 ((([Op.absorb [] [], Op.absorb [] [], Op.absorb [] []], none), Replay.ncCore))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ⟨0, le_refl 0, rfl, rfl⟩, ?_⟩
  rintro ⟨m, hm, hl, -⟩
  have : m = 0 := by omega
  subst this
  simp at hl

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs
