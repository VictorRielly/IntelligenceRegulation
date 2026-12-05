/-
D102 step 7, lane J7 closure, item 2 check (a): **the block computation's caps never cut a step on a decoded frame.**

`BlkRep.jcBlkOC` asks the frame's operations `jcPreOps` and the tower's `jTowerOps` through `jcOpsN (nB j)`, i.e. only
their first `nB j` operations. `ChgJ.run_chain_sound_FR` lists replay chains in WHOLE steps, so a truncation inside a
wide squeeze run (`M`'s `2S + 2` or `64`, the bind's draws) would leave a partial step that no listed chain can hold.
At J's installed instance `nB j = jcNBJ j` is block `j`'s exact operation count, and the installed decoder fixes the
frame's shape, so neither cap ever truncates:

* `jcOpsN_full` (a cap at least the list's length is the plain replay), `runLog_bind_congr` (generic: two binds with
  the same first computation agree at `G` when their continuations agree at its value);
* `jcBlkOCF`, the block computation with the two caps removed, and **`jcBlkOC_full`**: at an oracle `G`, when the
  frame's operations and the tower's operations (at every value the source part can return at `G`) fit the cap,
  `jcBlkOC` and `jcBlkOCF` have the same value AND the same log;
* `defOff_shapeLen` (generic: the define offset of a slot schedule is its shape length), `jcPre_le` (on a frame of the
  decoder's shape, `|jcPreOps| ≤ jBlkLen`), `jcTower_le` (with the program's claim counts, `|jTowerOps| ≤ jBlkLen`);
* **`jcInstS_full`**: at J's installed instance, on EVERY frame the installed decoder accepts (`jDecFrame` at `jPk`),
  at EVERY oracle and transcript, the installed block computation with the twin source part (`SrcSkip.jcSrcOCs`) and
  any terminal part has the run and log of its uncapped twin `jcBlkOCF`: the block asks its `pb-run-*` absorbs, the
  source part, ALL of `jcPreOps` (so all of `M`'s `2S + 67` squeezes), the terminal part and ALL of `jTowerOps` (the
  bind's `|va| + |vh|` draws contiguous). Premise `hd0`: the free over-cap default's lengths are the program's claim
  counts (as `HdrSq.jcInst_blkCount`).

So the run chain's asked operations end each block at a block boundary, never inside a step: item 1 of session 27 is
answered with NO finding on the truncation.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64`, a cap of `1` on one squeeze is the plain replay
(`fxOne`, via `jcOpsN_full`), while the failure fixture `fxTwo_cut` shows a cap of `1` on two squeezes is NOT the plain
replay (the capped one is bounded by `1`, the plain one is not: it asks both squeezes), so the length premise is
load-bearing. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrSq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcSkip
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BlkFull

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (fullLen shapeLen full_shape)
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. Generic: an uncut cap, and binds that agree at one oracle -/

section Gen

variable {L : ℕ}

/-- **A cap at least the list's length is the plain replay.** -/
theorem jcOpsN_full (n : ℕ) (t : Tr) (ops : List Op) (h : ops.length ≤ n) :
    jcOpsN (L := L) n t ops = jOpsOC t ops := by
  unfold jcOpsN
  rw [List.take_of_length_le h]

/-- **Two binds with the same first computation agree at `G`** (value and log) when their continuations agree at the
first computation's value at `G`. -/
theorem runLog_bind_congr {α β : Type} (G : QB L → Dig) :
    ∀ (x : OC (QB L) Dig α) (f g : α → OC (QB L) Dig β),
      (f (x.run G)).runLog G = (g (x.run G)).runLog G → (x.bind f).runLog G = (x.bind g).runLog G
  | .ret _, _, _, h => h
  | .ask i k, f, g, h => by
    simp only [OC.bind, OC.runLog]
    rw [runLog_bind_congr G (k (G i)) f g h]

end Gen

/-! ## 2. The uncapped block computation -/

section Blk

variable {L : ℕ} {SrcC FP : Type}

/-- **Block `j`'s computation with the caps removed** (`BlkRep.jcBlkOC` with `jOpsOC` for `jcOpsN`). -/
def jcBlkOCF (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) : OC (QB L) Dig (List Op × Tr) :=
  (jOpsOC t (jStageOps j (bdig0 j))).bind fun t0 =>
    (srcOC j fr t0).bind fun sc =>
      (jOpsOC t0 (jcPreOps J mS j fr)).bind fun tM =>
        (termOC j fr sc tM).bind fun term =>
          (jOpsOC tM (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term)).bind fun t' =>
            .ret (jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term),
              t')

/-- **THE CAPS DO NOT CUT**: at `G`, when the frame's operations fit the cap and the tower's operations fit it at every
value the source part returns at `G` (and every terminal), the capped block computation has the value and the log of
the uncapped one. -/
theorem jcBlkOC_full (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (G : QB L → Dig)
    (hpre : (jcPreOps J mS j fr).length ≤ nB j)
    (htw : ∀ t0 term, (jTowerOps fr.1.aRoot fr.1.hRoot ((srcOC j fr t0).run G).2.1 ((srcOC j fr t0).run G).2.2
      term).length ≤ nB j) :
    (jcBlkOC J mS bdig0 nB srcOC termOC j fr t).runLog G = (jcBlkOCF J mS bdig0 srcOC termOC j fr t).runLog G := by
  unfold jcBlkOC jcBlkOCF
  rw [jcOpsN_full 2 t (jStageOps j (bdig0 j)) (le_of_eq rfl)]
  refine runLog_bind_congr G _ _ _ ?_
  refine runLog_bind_congr G _ _ _ ?_
  rw [jcOpsN_full _ _ _ hpre]
  refine runLog_bind_congr G _ _ _ ?_
  refine runLog_bind_congr G _ _ _ ?_
  try dsimp only
  rw [jcOpsN_full _ _ _ (htw _ _)]

end Blk

/-! ## 3. The caps fit on frames of the decoder's shape -/

section Fit

variable {SrcC FP : Type}

/-- **The define offset of a slot schedule is its shape length.** -/
theorem defOff_shapeLen (P : BlockParams) : ∀ (j : ℕ) (ss : List (ℕ × ℕ × ℕ)),
    (∀ i, i < ss.length → slotShape P (j + i) = ss.getD i (0, 0, 0)) → defOff P j ss.length = shapeLen P j ss
  | _, [], _ => rfl
  | j, s :: ss, h => by
    have h0 : slotShape P j = s := by simpa using h 0 (by simp)
    have ih := defOff_shapeLen P (j + 1) ss (fun i hi => by
      have h1 := h (i + 1) (by simp; omega)
      rwa [show j + (i + 1) = j + 1 + i by omega] at h1)
    simp only [List.length_cons, defOff, shapeLen, h0, ih]

/-- **The frame's operations fit `jBlkLen`** on a frame of the decoder's shape. -/
theorem jcPre_le (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (hsl : fr.1.slots.length = (J j).P.geom.slots.length)
    (hrd : ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J j).P i).1 + (slotShape (J j).P i).2.1) :
    (jcPreOps J mS j fr).length ≤ jBlkLen J mS cntA cntH j := by
  have hsh := full_shape (J j).P 0 fr.1.slots (J j).P.geom.slots hsl (fun i sp s hsp hs => by
    rw [hrd i sp hsp]
    unfold slotShape
    rw [List.getD_eq_getElem?_getD, hs]
    rfl)
  have hd : defOff (J j).P 0 (J j).P.geom.slots.length = shapeLen (J j).P 0 (J j).P.geom.slots :=
    defOff_shapeLen (J j).P 0 (J j).P.geom.slots (fun i _ => by simp [slotShape])
  rw [jcLen_pre, hsh.1, jBlkLen, hd]
  omega

/-- **The tower's operations fit `jBlkLen`** at the program's claim counts. -/
theorem jcTower_le (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (j : ℕ) (aRoot hRoot : Dig)
    (va vh : List Fp2) (term : Tr) (ha : va.length = sumFrom (cntA j) 0 (J j).P.geom.slots.length)
    (hh : vh.length = sumFrom (cntH j) 0 (J j).P.geom.slots.length + 1) :
    (jTowerOps aRoot hRoot va vh term).length ≤ jBlkLen J mS cntA cntH j := by
  rw [jTowerOps_length, ha, hh, jBlkLen]
  omega

end Fit

/-! ## 4. At J's installed instance: no cap cuts on any decoded frame -/

section Inst

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

/-- **AT J, THE INSTALLED BLOCK COMPUTATION ASKS EVERY OPERATION OF ITS BLOCK**: on every frame the installed decoder
accepts, at every oracle and transcript, the installed block computation (cap `jcNBJ`, the twin source part
`jcSrcOCs`, any terminal part) has the value and the log of its uncapped twin `jcBlkOCF`. -/
theorem jcInstS_full (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (bdig0 : ℕ → Dig) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (hd0 : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (raw : List UInt8) (b p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower j raw b p
      = some (fr, fin))
    (t : Tr) (G : QB L → Dig) :
    (jcBlkOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) bdig0
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
        (jcSrcOCs (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0) termOC j fr t).runLog G
      = (jcBlkOCF (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) bdig0
        (jcSrcOCs (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0) termOC j fr t).runLog G := by
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  refine jcBlkOC_full _ _ _ _ _ _ j fr t G
    (jcPre_le (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH j fr
      hsl hrd) (fun t0 term => ?_)
  have hl := jcSrcOC_len (L := L) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0 j fr t0 G (jCntA j) (jCntH j)
    (fun s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp j s hist dr df h)
    (fun s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp j s hist dr df h) (by rw [hsl]; exact hd0)
  rw [hsl] at hl
  rw [jcSrcOCs_run_eq]
  exact jcTower_le (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH
    j _ _ _ _ term hl.1 hl.2

end Inst

/-! ## Non-vacuity -/

section NonVac

theorem fxSq_fit (d : Dig) (c : UInt64) : (squeezeMsg d c).length ≤ 64 := by
  simp [squeezeMsg, squeezeTag, le64_length]

/-- A cap of `1` on one squeeze is the plain replay. -/
theorem fxOne (t : Tr) : jcOpsN (L := 64) 1 t [.squeeze] = jOpsOC t [.squeeze] :=
  jcOpsN_full 1 t [.squeeze] (le_of_eq rfl)

/-- **Failure fixture**: a cap of `1` on two squeezes is NOT the plain replay: the capped one asks at most one
query, the plain one asks both squeezes. -/
theorem fxTwo_cut (t : Tr) : jcOpsN (L := 64) 1 t [.squeeze, .squeeze] ≠ jOpsOC t [.squeeze, .squeeze] := by
  intro he
  have hb : (jOpsOC (L := 64) t [.squeeze, .squeeze]).Bounded 1 := he ▸ jcOpsN_bounded 1 t _
  simp only [jOpsOC, fxSq_fit, ↓reduceDIte, OC.Bounded] at hb
  exact hb zeroDig

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises _ := True
  honestAccepts t := jcOpsN (L := 64) 1 t [.squeeze] = jOpsOC t [.squeeze]
    ∧ jcOpsN (L := 64) 1 t [.squeeze, .squeeze] ≠ jOpsOC t [.squeeze, .squeeze]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨PosOC.tr0, trivial, fxOne _, fxTwo_cut _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BlkFull
