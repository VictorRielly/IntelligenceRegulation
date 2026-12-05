/-
D102 step 7, lane J7 closure, `hsq` parts (a) and (c): **the replay's header has a FIXED squeeze count at EVERY oracle
where block `k`'s verifier sees a header of the run's length** (`hsq` of `jM_bound`, whose event `evM` ranges over
every oracle, not only the run's traces).

Off the run's traces the replay `jcRep` still builds its header as the run header, `bind_root`'s two absorbs, IN-C's
operations on the decoded segment 0, the operations of every earlier block whose frame decodes (`jcLoop` skips a
block whose segment or frame is missing), and block `k`'s `pb-run-*` absorbs; where segment 0, segment `k + 1` or a
decode is missing it returns the default `o0` (empty header). This file:
* **`jcLoop_count`**: when every decoded frame's computation emits `cS` squeezes and `cL` operations at every oracle,
  the loop after `n` blocks has added `m·cL` operations and `m·cS` squeezes for some `m ≤ n` (the decoded ones);
* `jBlksLen_const`: the run's count of `k` blocks of `c` operations each (`2 + c` with the `pb-run-*` absorbs);
* **`jcRep_hsq`**: if IN-C's operations on every decoded segment 0 have `inLen` operations and `inSq` squeezes (`hin`,
  part (a): a contract on the fixed function `inOps`, strictly weaker than fixing the operations), every decoded
  frame's computation `cS`/`cL` (part (b)), `0 < cL` and the default's header is empty, then a replay header of the run's
  length `|hdr| + 2 + inLen + k·cL + 2` has exactly `sqN hdr + inSq + k·cS` squeezes: the length forces every earlier
  block to have decoded (part (c));
* **`jcInst_blkSq`**: at J's installed instance every block's computation has `1091` squeezes and `1553` operations
  (`3 + 819 + 113 + 111 + 45`; `2 + 1551`);
* **`jcInst_hsq`**: `hsq` of `jM_bound` for block `k`'s prover `jcProver Adv (jcRep … (jcBlkJ …) o0 k)` at installed
  J, header length `Rt.hdrLen (fun _ => 1551) k`, squeeze count `sqN hdr + inSq + 1091·k`, from `hin`, `hd0` (the
  default's lengths) and `ho0`.

Added premises: `hin` (part (a), named; on the decoded segments only), `hd0` (a choice of the free default `d0`),
`ho0` (the default output's header is empty, as in `jcDec_inst`). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at the installed count `c = 1551`, `k = 3`: `jBlksLen_const` (three
blocks are `3·1553` operations) and the failure fixture `jcBlksLen_skip`: a run of `k + 1` blocks is `2 + c` operations
longer than one of `k` blocks, so a skipped block changes the header's length: the length equation is what forces every
block (`jcRep_hsq`'s argument is not vacuous). `jcLoop_zero`: the empty loop adds nothing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrSq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HdrRep

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (sqN sqN_append)
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. The block loop's counts -/

section Loop

variable {L : ℕ} {Bytes : Type}

/-- **The block loop adds whole blocks**: `m ≤ n` decoded blocks, each `cL` operations and `cS` squeezes. -/
theorem jcLoop_count (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig)) (pos0 : Tr → Dig)
    (b : Dig) (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)
    (x : Tr × List Op) (cS cL : ℕ)
    (hc : ∀ (j : ℕ) (raw : Bytes) (p : Dig) (d : (Core × Option (List UInt8)) × Dig), decF j raw b p = some d →
      ∀ (t : Tr) (G : QB L → Dig), sqN ((blkOC j d.1 t).run G).1 = cS ∧ ((blkOC j d.1 t).run G).1.length = cL)
    (G : QB L → Dig) :
    ∀ n, ∃ m, m ≤ n ∧ ((jcLoop decF pos0 b blkOC segs x n).run G).2.length = x.2.length + m * cL
      ∧ sqN ((jcLoop decF pos0 b blkOC segs x n).run G).2 = sqN x.2 + m * cS
  | 0 => ⟨0, le_refl 0, by simp [jcLoop, OC.run], by simp [jcLoop, OC.run]⟩
  | n + 1 => by
    obtain ⟨m, hm, hl, hs⟩ := jcLoop_count decF pos0 b blkOC segs x cS cL hc G n
    simp only [jcLoop, OC.run_bind]
    generalize (jcLoop decF pos0 b blkOC segs x n).run G = y at hl hs
    cases hseg : segs[n + 1]? with
    | none => exact ⟨m, by omega, by simpa [hseg, OC.run] using hl, by simpa [hseg, OC.run] using hs⟩
    | some raw =>
      cases hd : decF n raw b (pos0 y.1) with
      | none => exact ⟨m, by omega, by simpa [hseg, hd, OC.run] using hl, by simpa [hseg, hd, OC.run] using hs⟩
      | some d =>
        obtain ⟨h1, h2⟩ := hc n raw (pos0 y.1) d hd y.1 G
        refine ⟨m + 1, by omega, ?_, ?_⟩
        · simp only [hd, OC.run_bind, OC.run, List.length_append, hl, h2]
          ring
        · simp only [hd, OC.run_bind, OC.run, sqN_append, hs, h1]
          ring

/-- The empty loop adds nothing. -/
theorem jcLoop_zero (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig)) (pos0 : Tr → Dig)
    (b : Dig) (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)
    (x : Tr × List Op) (G : QB L → Dig) : (jcLoop decF pos0 b blkOC segs x 0).run G = x := rfl

/-- The run's count of `k` blocks of `c` operations each. -/
theorem jBlksLen_const (c : ℕ) : ∀ k, jBlksLen (fun _ => c) k = k * (2 + c)
  | 0 => by rw [jBlksLen, Nat.zero_mul]
  | k + 1 => by
    rw [jBlksLen, jBlksLen_const c k]
    ring

/-- **Failure fixture**: one block more is a longer header (`k + 1` blocks of `c` operations are `2 + c` more). -/
theorem jcBlksLen_skip (c k : ℕ) : jBlksLen (fun _ => c) (k + 1) = jBlksLen (fun _ => c) k + (2 + c) := rfl

end Loop

/-! ## 2. The replay's header -/

section Rep

variable {L : ℕ} {Bytes InSeg : Type}

/-- **The replay's header squeeze count, at every oracle where the header has the run's length** (parts (a), (c)). -/
theorem jcRep_hsq (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (inSq cS cL : ℕ)
    (hin : ∀ (raw : Bytes) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d →
      (inOps d.1).length = inLen ∧ sqN (inOps d.1) = inSq)
    (hc : ∀ (j : ℕ) (raw : Bytes) (b p : Dig) (d : (Core × Option (List UInt8)) × Dig), decF j raw b p = some d →
      ∀ (t : Tr) (G : QB L → Dig), sqN ((blkOC j d.1 t).run G).1 = cS ∧ ((blkOC j d.1 t).run G).1.length = cL)
    (hcL : 0 < cL) (ho0 : o0.1.1 = []) (segs : List Bytes) (G : QB L → Dig)
    (hlen : ((jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k segs).run G).1.1.length
      = hdr.length + 2 + inLen + k * cL + 2) :
    sqN ((jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k segs).run G).1.1
      = sqN hdr + inSq + k * cS := by
  unfold jcRep at hlen ⊢
  simp only [OC.run_bind] at hlen ⊢
  generalize (jcNewOC (L := L) domain key).run G = tn at hlen ⊢
  generalize (jOpsOC (L := L) tn hdr).run G = t0 at hlen ⊢
  cases h0 : segs[0]? with
  | none =>
    simp only [h0, OC.run, ho0, List.length_nil] at hlen
    omega
  | some raw0 =>
    cases h1 : decIn0 raw0 (st0 t0) (pos0 t0) with
    | none =>
      simp only [h0, h1, OC.run, ho0, List.length_nil] at hlen
      omega
    | some d =>
      obtain ⟨hil, his⟩ := hin raw0 (st0 t0) (pos0 t0) d h1
      simp only [h0, h1, OC.run_bind] at hlen ⊢
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
        at hlen ⊢
      obtain ⟨m, hm, hl, hs⟩ := jcLoop_count decF pos0 (st0 t0) blkOC segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) cS cL (fun j raw p e he => hc j raw (st0 t0) p e he) G k
      generalize (jcLoop decF pos0 (st0 t0) blkOC segs (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)
        k).run G = y at hl hs hlen ⊢
      cases h2 : segs[k + 1]? with
      | none =>
        simp only [h2, OC.run, ho0, List.length_nil] at hlen
        omega
      | some raw =>
        cases h3 : decF k raw (st0 t0) (pos0 y.1) with
        | none =>
          simp only [h2, h3, OC.run, ho0, List.length_nil] at hlen
          omega
        | some e =>
          simp only [h2, h3, OC.run] at hlen ⊢
          have hbl : (jBindOps (stmtD0 (st0 t0)) d.2.1).length = 2 := rfl
          have hbs : sqN (jBindOps (stmtD0 (st0 t0)) d.2.1) = 0 := rfl
          have hsl : (jStageOps k (bdig0 k)).length = 2 := rfl
          rw [List.length_append, hl, List.length_append, List.length_append, hbl, hil, hsl] at hlen
          have hmk : m * cL = k * cL := by omega
          have hmk' : m = k := Nat.eq_of_mul_eq_mul_right hcL hmk
          rw [sqN_append, hs, sqN_append, sqN_append, hbs, his, jcSq_stage, hmk']
          omega

end Rep

/-! ## 3. At J's installed instance -/

section Inst

variable {L : ℕ} {SrcC FP InSeg : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

/-- **J's installed per-block counts**: `1091` squeezes and `1553` operations at every block. -/
theorem jcInst_blkSq (j : ℕ) :
    jcBlkSq (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH j = 1091
      ∧ jcBlkLenD (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH j
        = 1553 := by
  have hs := jPk_shape tag ioIn ioOut checkOpening Rp j
  have hc := jcCnt_sums j
  have hn : (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length = 23 := by
    rw [jPk_slots]
    exact w16shield_len
  refine ⟨?_, ?_⟩
  · show 3 + Link.shapeSq (jPk tag ioIn ioOut checkOpening Rp j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots
        + (2 * 23 + 67) + (sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
        + (sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1)) = 1091
    rw [hs.2, hn, hc.1, hc.2]
  · show 2 + (16 + Link.shapeLen (jPk tag ioIn ioOut checkOpening Rp j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots
        + (2 * 23 + 69) + (sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
        + (sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1) + 6)) = 1553
    rw [hs.1, hn, hc.1, hc.2]

/-- **`hsq` of `jM_bound` at J's installed instance**: block `k`'s prover (the adversary, then the replay with J's
installed block computation `jcBlkJ` and decoder `jDecFrame`) has, at EVERY oracle where J's block verifier accepts a
header of the run's length `Rt.hdrLen (fun _ => 1551) k`, exactly `sqN hdr + inSq + 1091·k` squeezes in its header. -/
theorem jcInst_hsq (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (key : Option Dig) (domain : List UInt8) (hdr : List Op) (inOps : InSeg → List Op) (inLen inSq : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hin : ∀ (raw : List UInt8) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d →
      (inOps d.1).length = inLen ∧ sqN (inOps d.1) = inSq)
    (d0 : SrcC × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (o0 : JOut) (ho0 : o0.1.1 = []) (Adv : OC (QB L) Dig (List (List UInt8))) (k : ℕ) (J' : JParams SrcC FP)
    (G : QB L → Dig)
    (hacc : JBlockAcc key domain J' k (hdr.length + 2 + inLen + jBlksLen (fun _ => 1551) k + 2) G
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0) o0 k)).run G)) :
    sqN ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0) o0 k)).run G).1.1
      = sqN hdr + inSq + k * 1091 := by
  have hlen := hacc.1
  rw [jcProver_run] at hlen ⊢
  rw [jBlksLen_const] at hlen
  refine jcRep_hsq domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 _ _ o0 k inSq 1091 1553 hin
    (fun j raw b p dd hdd t G' => ?_) (by norm_num) ho0 (Adv.run G) G (by rw [hlen])
  have hn : (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length = 23 := by
    rw [jPk_slots]
    exact w16shield_len
  have hd0' : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1 := by
    rw [hn, (jcCnt_sums j).1, (jcCnt_sums j).2]
    exact hd0
  have h := jcInst_blkCount tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first lim mLim expand maxTower
    bdig0 d0 j hd0' raw b p dd.1 dd.2 hdd t G'
  rw [(jcInst_blkSq tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j).1,
    (jcInst_blkSq tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j).2] at h
  exact h

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises _ := True
  honestAccepts x := jBlksLen (fun _ => x.1) (x.2 + 1) = jBlksLen (fun _ => x.1) x.2 + (2 + x.1)
    ∧ jBlksLen (fun _ => x.1) x.2 = x.2 * (2 + x.1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1551, 3), trivial, jcBlksLen_skip 1551 3, jBlksLen_const 1551 3⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HdrRep
