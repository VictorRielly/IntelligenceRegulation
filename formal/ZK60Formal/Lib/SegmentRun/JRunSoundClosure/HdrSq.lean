/-
D102 step 7, lane J7 closure, `hsq` part (b): **the constructed block computation emits a FIXED number of squeezes
and of operations on every frame of the decoder's shape, at every oracle** (not only on the run's traces).

`jcBlkOC` returns its full operation list `jStageOps ++ (jcPreOps fr ++ jTowerOps … sc.2.1 sc.2.2 term)` whatever the
verification does (the caps bound only the queries): the list depends on the oracle only through the source part's
output `sc` (the tower's value lists) and the terminal transcript (absorbed, never counted). This file:
* `jcSq_root`, `jcSq_stage`, `jcSq_tower`, `jcSq_pre`, `jcLen_pre`: the squeezes and lengths of the pieces (`M`'s
  steps have `2·S + 67` squeezes whatever the opening, `stpsSq_mStps`; the slot phase's are the shape's,
  `full_shape`);
* **`jcBlkOC_ops`**: the computation's operation list at oracle `G` (any `G`, any frame);
* **`jcSrcOC_len`**: the source part's value lists have the program's claim counts `sumFrom cntA 0 n` and
  `sumFrom cntH 0 n + 1` on every frame with `n` slots, when the over-cap default `d0` has those lengths (`hd0`: a
  choice of the free parameter `d0`, never returned on traces); through `jSlotsLoop_sim` and `slotsLoop_claims` on an
  accepting loop, `d0` otherwise;
* **`jcBlkD_count`**: `jcBlkD`'s operation list at every oracle and every frame of the shape has `jcBlkSq` squeezes
  and `jcBlkLenD` operations (the `pb-run-*` absorbs and the run's count `jBlkLen`);
* **`jcInst_blkCount`**: the same for J's installed computation `jcBlkJ` on every frame the installed decoder
  (`jDecFrame` at `jPk`) accepts (`hdefA`/`hdefH` by `jPk_hdefA`/`jPk_hdefH`, the shape by `jDecFrame_shape`).

Added premises: `hdefA`/`hdefH` (the program's table counts; at installed J `jPk_hdefA`/`jPk_hdefH`), the frame's
shape (`hsl`, `hrd`: the decoder's, `jDecFrame_shape`), `hd0` (the default's lengths). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcSq_root` (J's sixteen root operations hold exactly three squeezes)
and the failure fixture `jcSq_tower_pos`: the tower part's squeeze count is NOT fixed by the frame alone (one value
more, one squeeze more), so `hd0` and the claim counts are needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBlk
import ZK60Formal.LinkW16GlueW16
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (sqN sqN_append sqN_replicate fullSq shapeSq full_shape fullOps_sq sqN_stpsOps stpsSq_mStps
  fullLen shapeLen)
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRep
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. The pieces' counts -/

section Pieces

variable {SrcC FP : Type}

theorem jcSq_root (sA sH : SrcShape) (core : Core) : sqN (jRootOps sA sH core) = 3 := rfl

theorem jcSq_stage (j : ℕ) (d : Dig) : sqN (jStageOps j d) = 0 := rfl

theorem jcSq_tower (aRoot hRoot : Dig) (va vh : List Fp2) (term : Tr) :
    sqN (jTowerOps aRoot hRoot va vh term) = va.length + vh.length := by
  simp only [jTowerOps, sqN_append, sqN_replicate]
  simp only [sqN]
  omega

theorem jcSq_pre (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) :
    sqN (jcPreOps J mS j fr) = 3 + fullSq (J j).P 0 fr.1.slots + (2 * mS j + 67) := by
  rw [jcPreOps, sqN_append, sqN_append, jcSq_root, fullOps_sq, sqN_stpsOps, stpsSq_mStps]

theorem jcLen_pre (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) :
    (jcPreOps J mS j fr).length = 16 + fullLen (J j).P 0 fr.1.slots + (2 * mS j + 69) := by
  rw [jcPreOps, List.length_append, List.length_append, ZK60.Exec.Link.fullOps_length, jMOps_length]
  rfl

end Pieces

/-! ## 2. The computation's operation list at every oracle -/

section Ops

variable {L : ℕ} {SrcC FP : Type}

/-- **`jcBlkOC`'s operation list at any oracle and frame**: the `pb-run-*` absorbs, the frame's operations and the
tower's on the source part's value lists `sc` (some transcript `t0` it starts from) and some terminal `term`. -/
theorem jcBlkOC_ops (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (G : QB L → Dig) :
    ∃ t0 term, ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run G).1
      = jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot
          ((srcOC j fr t0).run G).2.1 ((srcOC j fr t0).run G).2.2 term) := by
  refine ⟨(jcOpsN 2 t (jStageOps j (bdig0 j))).run G, ?_⟩
  simp only [jcBlkOC, OC.run_bind, OC.run]
  exact ⟨_, rfl⟩

/-- **The source part's value lists have the program's claim counts** on every frame with the geometry's slot count,
at every oracle (an accepting slot loop adds `sumFrom cnt 0 n` claims; otherwise the default `d0`). -/
theorem jcSrcOC_len (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t0 : Tr) (G : QB L → Dig) (cntA cntH : ℕ → ℕ)
    (hdefA : ∀ (s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), (J j).P.define s hist dr = .ok df →
      cmCount .a df.tabs = cntA s)
    (hdefH : ∀ (s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), (J j).P.define s hist dr = .ok df →
      cmCount .h df.tabs = cntH s)
    (hd0 : d0.2.1.length = sumFrom cntA 0 fr.1.slots.length
      ∧ d0.2.2.length = sumFrom cntH 0 fr.1.slots.length + 1) :
    ((jcSrcOC J nB d0 j fr t0).run G).2.1.length = sumFrom cntA 0 fr.1.slots.length
      ∧ ((jcSrcOC J nB d0 j fr t0).run G).2.2.length = sumFrom cntH 0 fr.1.slots.length + 1 := by
  unfold jcSrcOC
  split_ifs
  · simp only [OC.run_bind, OC.run, jcSlotsLoopOC_run]
    generalize hres : jSlotsLoop (liftH G) (J j).P j _ _ _ [] 0 fr.1.slots {} [] _ = res
    cases res with
    | error e => exact hd0
    | ok x =>
      obtain ⟨recs', accJ', ios', t'⟩ := x
      obtain ⟨accW', hW, -, ha, hh⟩ := jSlotsLoop_sim (liftH G) (J j).P j _ _ _ fr.1.slots [] 0 {} {} [] _ recs'
        accJ' ios' t' hres rfl rfl rfl
      have hca := slotsLoop_claims (liftH G) (J j).P _ _ _ .a cntA hdefA fr.1.slots [] 0 {} _ recs' accW' t' hW
      have hch := slotsLoop_claims (liftH G) (J j).P _ _ _ .h cntH hdefH fr.1.slots [] 0 {} _ recs' accW' t' hW
      simp only [Claims4.get] at hca hch
      show ((jSourceClaims (J j) accJ'.claims.a (accJ'.claims.h ++ [(J j).P.logupSumClaim])).getD d0).2.1.length = _
        ∧ ((jSourceClaims (J j) accJ'.claims.a (accJ'.claims.h ++ [(J j).P.logupSumClaim])).getD d0).2.2.length = _
      simp only [jSourceClaims, jSplitLast_append, Option.bind_eq_bind, Option.bind_some]
      by_cases hbal : balanceOk (J j).P.logupSumClaim = true
      · cases hev : (J j).srcEval accJ'.claims.a accJ'.claims.h (J j).P.logupSumClaim with
        | none => simp [hbal, hd0]
        | some sc0 =>
          simp only [hbal, guard_true, Option.bind_some, Option.pure_def, Option.getD_some, List.length_map,
            List.length_append, List.length_singleton]
          rw [ha, hh, hca, hch]
          simp
      · simp [hbal, hd0]
  · exact hd0

end Ops

/-! ## 3. `jcBlkD`'s counts on every frame of the shape -/

section Blk

variable {L : ℕ} {SrcC FP : Type}

/-- The fixed squeeze count of block `j`'s computation. -/
def jcBlkSq (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  3 + shapeSq (J j).P 0 (J j).P.geom.slots + (2 * mS j + 67)
    + (sumFrom (cntA j) 0 (J j).P.geom.slots.length + (sumFrom (cntH j) 0 (J j).P.geom.slots.length + 1))

/-- The fixed operation count of block `j`'s computation (the `pb-run-*` absorbs and the stage's). -/
def jcBlkLenD (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  2 + (16 + shapeLen (J j).P 0 (J j).P.geom.slots + (2 * mS j + 69)
    + (sumFrom (cntA j) 0 (J j).P.geom.slots.length + (sumFrom (cntH j) 0 (J j).P.geom.slots.length + 1) + 6))

/-- **`jcBlkD`'s operation list has `jcBlkSq` squeezes and `jcBlkLenD` operations** at every oracle, on every frame of
the decoder's shape (`hsl`, `hrd`), given the program's table counts and the default's lengths. -/
theorem jcBlkD_count (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2)
    (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), (J k).P.define s hist dr = .ok df →
      cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), (J k).P.define s hist dr = .ok df →
      cmCount .h df.tabs = cntH k s)
    (j : ℕ) (hd0 : d0.2.1.length = sumFrom (cntA j) 0 (J j).P.geom.slots.length
      ∧ d0.2.2.length = sumFrom (cntH j) 0 (J j).P.geom.slots.length + 1)
    (fr : Core × Option (List UInt8)) (hsl : fr.1.slots.length = (J j).P.geom.slots.length)
    (hrd : ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J j).P i).1 + (slotShape (J j).P i).2.1)
    (t : Tr) (G : QB L → Dig) :
    sqN ((jcBlkD J mS tags cfg first bdig0 nB d0 j fr t).run G).1 = jcBlkSq J mS cntA cntH j
      ∧ ((jcBlkD J mS tags cfg first bdig0 nB d0 j fr t).run G).1.length = jcBlkLenD J mS cntA cntH j := by
  obtain ⟨t0, term, hops⟩ := jcBlkOC_ops J mS bdig0 nB (jcSrcOC J nB d0) (jcTermOC tags cfg first nB) j fr t G
  have hl := jcSrcOC_len J nB d0 j fr t0 G (cntA j) (cntH j) (hdefA j) (hdefH j) (by rw [hsl]; exact hd0)
  rw [hsl] at hl
  have hsh := full_shape (J j).P 0 fr.1.slots (J j).P.geom.slots hsl (fun i sp s hsp hs => by
    rw [hrd i sp hsp]
    unfold slotShape
    rw [List.getD_eq_getElem?_getD, hs]
    rfl)
  unfold jcBlkD
  rw [hops]
  refine ⟨?_, ?_⟩
  · rw [sqN_append, sqN_append, jcSq_stage, jcSq_pre, jcSq_tower, hl.1, hl.2, hsh.2, jcBlkSq]
    omega
  · rw [List.length_append, List.length_append, jcLen_pre, jTowerOps_length, hl.1, hl.2, hsh.1, jcBlkLenD]
    simp only [jStageOps, List.length_cons, List.length_nil]

end Blk

/-! ## 4. At J's installed instance: every frame the installed decoder accepts -/

section Inst

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

/-- **J's installed block computation emits a fixed number of squeezes and operations on every frame the installed
decoder accepts, at every oracle** (the default `d0` with the program's claim counts). -/
theorem jcInst_blkCount (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (bdig0 : ℕ → Dig) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (hd0 : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1)
    (raw : List UInt8) (b p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower j raw b p
      = some (fr, fin))
    (t : Tr) (G : QB L → Dig) :
    sqN ((jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0 j fr t).run G).1
        = jcBlkSq (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH j
      ∧ ((jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0 j fr t).run G).1.length
        = jcBlkLenD (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH
          j := by
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact jcBlkD_count (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) tags
    (jCfgV2 kOpen nttLog) first bdig0 (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0
    jCntA jCntH
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    j hd0 fr hsl hrd t G

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: one more tower value is one more squeeze (the tower part's count is not fixed by the frame
alone). -/
theorem jcSq_tower_pos (aRoot hRoot : Dig) (va vh : List Fp2) (x : Fp2) (term : Tr) :
    sqN (jTowerOps aRoot hRoot (x :: va) vh term) = sqN (jTowerOps aRoot hRoot va vh term) + 1 := by
  rw [jcSq_tower, jcSq_tower, List.length_cons]
  omega

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Core
  premises _ := True
  honestAccepts c := (∀ sA sH : SrcShape, sqN (jRootOps sA sH c) = 3)
    ∧ ∀ (aRoot hRoot : Dig) (va vh : List Fp2) (x : Fp2) (term : Tr),
      sqN (jTowerOps aRoot hRoot (x :: va) vh term) = sqN (jTowerOps aRoot hRoot va vh term) + 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨Replay.ncCore, trivial, fun sA sH => jcSq_root sA sH Replay.ncCore, jcSq_tower_pos⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq
