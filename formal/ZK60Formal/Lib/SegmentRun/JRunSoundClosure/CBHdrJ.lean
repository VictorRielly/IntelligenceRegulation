/-
D102 step 7, J7 closure B (FINDING 8, option (a), item 1 rest at J): **J's header parse `Zh` under the run rule, the
gap list, and the item counts at the event.**

* `towAb1`, `towAb2` (the bind's four absorbs and its two closing absorbs), **`bShJ`** (block `j`'s operations as a
  `CBHdr.BSh`), **`bShJ_ops`** (they ARE `jStageOps ++ (jcPreOps ++ jTowerOps)`, the block computation's list,
  `HdrSq.jcBlkOC_ops`), `bShJ_sq`, `towAb1_sq`, `towAb2_sq`;
* **`jcInstS_bSh`**: at J's installed instance, on EVERY frame the installed decoder accepts, at every oracle, the
  installed block computation (cap `jcNBJ`, the twin source part `jcSrcOCs`, any terminal part) returns the operations
  of a block of the FIXED shape: `822` single squeezes (`3` root, `819` slots), `M` on the frame's mask opening, the
  bind's `156` draws (`111 + 44 + 1`), absorbs without squeezes (`jDecFrame_shape`, `full_shape`, `jPk_shape`,
  `jcSrcOC_len`, `jcCnt_sums`; premise `hd0` as `BlkFull.jcInstS_full`);
* the gaps: `gsJ cIn := (cIn + 822) :: replicate 25 822` (`cIn` the squeezes of the run's part before block `0`:
  header, `bind_root`, IN-C), `wRunJ cIn tl := wRun 23 156 (gsJ cIn) tl`; **`pfxJ_J`** (block `j`'s segment starts at
  `0` for `j = 0`, else at `cIn + 1091·j`), **`cMJ_J`** (its `M` counter `cIn + 1091·j + 822`), `pfxJ_le_J`;
* **J'S HEADER PARSE**: `hdrJ P0 bs k d` (the part before block `0`, the blocks `bs`, block `k`'s `pb-run-*`
  absorbs), `zhJ`, **`zhJ_parse`** (`parseR` of the header under the run rule IS `zhJ`), **`zhJ_ok`** (`StpOK` at
  `wRunJ`, offset `0`), **`zhJ_ops`** (`stpsOps (parseR …) = header`, always), **`zhJ_len`** (`|Zh| + 265·k = |hdr|`),
  **`hdrJ_sq`** (the header's squeezes `cIn + 1091·k`: block `k`'s `hdrSq`, so `cMJ_J` is `pr.cM` of `jcInst_pr`);
* the counts at the event (generic in the forest rule): **`okr_cnt`** (the first `|Zh| + n` lifted heads of
  `Zh ++ ownStps` carry exactly `hdrLen + n` items, `n ≤ |jRootOps ++ fullOps|`: `CBBR.OKR`'s count with
  `sH := |Zh| + n`, `sI := hdrLen + n`), **`okr_end`** (all heads carry the `|vSJ|` items: `CBBRB.OKRB`'s `eI`), and
  for the tower lane's `BindEvJ.hdShape_lift`: **`bindPre_ok`** (the run's steps before the bind's fourth absorb,
  `Zh ++ ownStps ++ opsStps ab`, parse under the rule) and `bindPre_len` (their step and operation counts).

Named premises (none carries a conclusion): the frame decoder's acceptance, `hd0` (the free default's lengths), the
blocks' shape `BOk` (from `jcInstS_bSh` per block), `k < 26`, `sqN P0 = cIn` and `cIn + 28366 < 2^64`; at the counts
the profile's shape `GoodOJ`, the slots' squeeze count, the own-range rule premise `hWr` (`CBRun.wRun_hWr`), the
header's parse, no rekey-shaped item.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `cIn = 5` the gap list's block-`1` start is `1096` and its `M` counter
`1918` (`fxJ_pfx`, `fxJ_cM`); failure fixture `fxJ_bad`: at block `1`'s start the run rule is `1`, at its `M` counter it
is NOT `1` (`fxJ_r1`: the first `M` run is `1`, the row-coefficient run `48`), so the header parse must split the wide
runs. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BlkFull
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindEvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (sqN sqN_append fullSq shapeSq full_shape fullOps_sq)
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jPk_shape jcCnt_sums)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps vSJ_split ownOK own_sq)

/-! ## 1. A block's operations as a `BSh` -/

section Blk

/-- The bind's four absorbs. -/
def towAb1 (aRoot hRoot : Dig) (va vh : List Fp2) : List Op :=
  [.absorb (ascii "b6b-source-bat-a-root") aRoot.toList, .absorb (ascii "b6b-source-bat-h-root") hRoot.toList,
    .absorb (ascii "b6b-source-bat-a-values") (va.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-source-bat-h-values") (vh.flatMap Fp2.toBytes)]

/-- The bind's two closing absorbs. -/
def towAb2 (term : Tr) : List Op :=
  [.absorb (ascii "b6b-checked-tower-terminal") term.state.toList,
    .absorb (ascii "b6b-checked-tower-draws") (le64 term.counter)]

theorem towAb1_sq (aRoot hRoot : Dig) (va vh : List Fp2) : sqN (towAb1 aRoot hRoot va vh) = 0 := rfl

theorem towAb2_sq (term : Tr) : sqN (towAb2 term) = 0 := rfl

variable {SrcC FP : Type}

/-- **Block `j`'s operations as a `BSh`**: the `pb-run-*` absorbs, J's root operations and the slots single; `M` on
the frame's mask opening; the bind's absorbs, its `|va| + |vh|` draws, its closing absorbs. -/
def bShJ (J : ℕ → JParams SrcC FP) (j : ℕ) (d : Dig) (fr : Core × Option (List UInt8)) (va vh : List Fp2)
    (term : Tr) : BSh :=
  ⟨jStageOps j d ++ (jRootOps (J j).srcA (J j).srcH fr.1 ++ fullOps (J j).P 0 fr.1.slots), fr.1.maskOpen,
    towAb1 fr.1.aRoot fr.1.hRoot va vh, va.length + vh.length, towAb2 term⟩

/-- **They are the block computation's operations.** -/
theorem bShJ_ops (J : ℕ → JParams SrcC FP) (S j : ℕ) (d : Dig) (fr : Core × Option (List UInt8)) (va vh : List Fp2)
    (term : Tr) :
    (bShJ J j d fr va vh term).ops S
      = jStageOps j d ++ (jcPreOps J (fun _ => S) j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot va vh term) := by
  simp only [BSh.ops, bShJ, jcPreOps, jTowerOps, towAb1, towAb2, List.append_assoc]

theorem bShJ_sq (J : ℕ → JParams SrcC FP) (j : ℕ) (d : Dig) (fr : Core × Option (List UInt8)) (va vh : List Fp2)
    (term : Tr) : sqN (bShJ J j d fr va vh term).a = 3 + fullSq (J j).P 0 fr.1.slots := by
  simp only [bShJ]
  rw [sqN_append, sqN_append, jcSq_stage, jRootOps_sq, fullOps_sq]
  omega

end Blk

/-! ## 2. At J's installed instance: every decoded frame has the fixed shape -/

section Inst

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

/-- **J's block shape**: `822` single squeezes, the bind's `156` draws, absorbs without squeezes. -/
def BShJ (b : BSh) : Prop := sqN b.a = 822 ∧ sqN b.t1 = 0 ∧ b.nT = 156 ∧ sqN b.t2 = 0

/-- **AT J, EVERY DECODED FRAME'S BLOCK COMPUTATION RETURNS A BLOCK OF THE FIXED SHAPE**: on every frame the installed
decoder accepts, at every oracle and transcript, the installed block computation's operations are `bShJ`'s, with
`822` single squeezes and `156` draws. -/
theorem jcInstS_bSh (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (bdig0 : ℕ → Dig) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (hd0 : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (raw : List UInt8) (b p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower j raw b p
      = some (fr, fin))
    (t : Tr) (G : QB L → Dig) :
    ∃ bs : BSh, ((jcBlkOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) bdig0
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
        (jcSrcOCs (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0) termOC j fr t).run G).1
      = bs.ops 23 ∧ BShJ bs ∧ bs.mo = fr.1.maskOpen := by
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  obtain ⟨t0, term, hops⟩ := jcBlkOC_ops (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    (fun _ => 23) bdig0 (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    (jcSrcOCs (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
      (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0) termOC j fr t G
  have hl := jcSrcOC_len (L := L) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0 j fr t0 G (jCntA j) (jCntH j)
    (fun s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp j s hist dr df h)
    (fun s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp j s hist dr df h) (by rw [hsl]; exact hd0)
  rw [hsl] at hl
  rw [← jcSrcOCs_run_eq] at hl
  have hsh := full_shape (jPk tag ioIn ioOut checkOpening Rp j) 0 fr.1.slots
    (jPk tag ioIn ioOut checkOpening Rp j).geom.slots hsl (fun i sp s hsp hs => by
      rw [hrd i sp hsp]
      unfold slotShape
      rw [List.getD_eq_getElem?_getD, hs]
      rfl)
  have hsl23 : (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length = 23 := by
    rw [jPk_slots]
    exact InstGeo.w16shield_len
  refine ⟨bShJ (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) j (bdig0 j) fr
    ((jcSrcOCs (L := L) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
      (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0 j fr t0).run G).2.1
    ((jcSrcOCs (L := L) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
      (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0 j fr t0).run G).2.2 term, ?_,
    ⟨?_, towAb1_sq _ _ _ _, ?_, towAb2_sq _⟩, rfl⟩
  · rw [hops, bShJ_ops]
  · rw [bShJ_sq, InstGeo.jcInst_P, hsh.2, (jPk_shape tag ioIn ioOut checkOpening Rp j).2]
  · show List.length _ + List.length _ = 156
    rw [hl.1, hl.2, hsl23, (jcCnt_sums j).1, (jcCnt_sums j).2]

end Inst

/-! ## 3. The gaps at J -/

section Gaps

/-- **J's gap list**: block `0`'s unit runs hold the run's part before it (`cIn` squeezes) and its own `822`; every
later block `822`. -/
def gsJ (cIn : ℕ) : List ℕ := (cIn + 822) :: List.replicate 25 822

/-- **J's run rule.** -/
def wRunJ (cIn : ℕ) (tl : List ℕ) : UInt64 → ℕ := wRun 23 156 (gsJ cIn) tl

theorem gsJ_length (cIn : ℕ) : (gsJ cIn).length = 26 := rfl

theorem gsJ_get0 (cIn : ℕ) : (gsJ cIn)[0]'(by rw [gsJ_length]; omega) = cIn + 822 := rfl

theorem gsJ_getS (cIn i : ℕ) (hi : i + 1 < 26) : (gsJ cIn)[i + 1]'(by rw [gsJ_length]; exact hi) = 822 := by
  simp only [gsJ, List.getElem_cons_succ, List.getElem_replicate]

/-- **Where block `j`'s segment starts at J**: `0` for block `0`, else `cIn + 1091·j`. -/
theorem pfxJ_J (cIn : ℕ) : ∀ j, j ≤ 26 → pfxJ 23 156 (gsJ cIn) j = if j = 0 then 0 else cIn + 1091 * j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [pfxJ_succ 23 156 (gsJ cIn) j (by rw [gsJ_length]; omega), pfxJ_J cIn j (by omega)]
    rcases j with _ | i
    · rw [gsJ_get0]
      simp
    · rw [gsJ_getS cIn i (by omega)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      omega

/-- **Block `j`'s `M` counter at J**: `cIn + 1091·j + 822`. -/
theorem cMJ_J (cIn j : ℕ) (hj : j < 26) : cMJ 23 156 (gsJ cIn) j = cIn + 1091 * j + 822 := by
  rw [cMJ_eq 23 156 (gsJ cIn) j (by rw [gsJ_length]; exact hj), pfxJ_J cIn j (by omega)]
  rcases j with _ | i
  · rw [gsJ_get0]
    simp
  · rw [gsJ_getS cIn i hj]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]

theorem pfxJ_le_J (cIn j : ℕ) (hj : j ≤ 26) : pfxJ 23 156 (gsJ cIn) j ≤ cIn + 1091 * j := by
  rw [pfxJ_J cIn j hj]
  split_ifs <;> omega

end Gaps

/-! ## 4. J's header parse -/

section Hdr

/-- Block `0`'s single part takes the run's part before it. -/
def pfxBs (P0 : List Op) : List BSh → List BSh
  | [] => []
  | b :: bs => b.pre P0 :: bs

/-- The header's tail: block `k`'s `pb-run-*` absorbs (with the part before block `0` when no block precedes). -/
def tlJ (P0 : List Op) (bs : List BSh) (k : ℕ) (d : Dig) : List Op :=
  match bs with
  | [] => P0 ++ jStageOps k d
  | _ :: _ => jStageOps k d

/-- **Block `k`'s header at J**: the run's part before block `0`, the blocks `bs`, block `k`'s `pb-run-*` absorbs. -/
def hdrJ (P0 : List Op) (bs : List BSh) (k : ℕ) (d : Dig) : List Op :=
  P0 ++ bs.flatMap (BSh.ops 23) ++ jStageOps k d

/-- **J's header parse.** -/
def zhJ (P0 : List Op) (bs : List BSh) (k : ℕ) (d : Dig) : List Link.Stp :=
  (pfxBs P0 bs).flatMap (BSh.stps 23) ++ Link.opsStps (tlJ P0 bs k d)

theorem pfxBs_length (P0 : List Op) (bs : List BSh) : (pfxBs P0 bs).length = bs.length := by
  cases bs <;> rfl

theorem hdrJ_eq (P0 : List Op) (bs : List BSh) (k : ℕ) (d : Dig) :
    hdrJ P0 bs k d = (pfxBs P0 bs).flatMap (BSh.ops 23) ++ tlJ P0 bs k d := by
  cases bs with
  | nil => simp [hdrJ, pfxBs, tlJ]
  | cons b bs => simp only [hdrJ, pfxBs, tlJ, List.flatMap_cons, BSh.pre_ops, List.append_assoc]

variable (cIn : ℕ) (P0 : List Op) (bs : List BSh) (k : ℕ) (d : Dig)

/-- The blocks' shape premise at J: block `bs[i]` is of J's shape. -/
def BsJ : Prop := ∀ b ∈ bs, BShJ b

theorem bOk_J (hP0 : sqN P0 = cIn) (hk : bs.length = k) (hk26 : k < 26) (hb : BsJ bs) :
    BOk 156 (gsJ cIn) (pfxBs P0 bs) := by
  refine ⟨by rw [pfxBs_length, gsJ_length]; omega, fun i hi => ?_⟩
  rw [pfxBs_length] at hi
  cases bs with
  | nil => exact absurd hi (by simp)
  | cons b bs =>
    rcases i with _ | i
    · obtain ⟨h1, h2, h3, h4⟩ := hb b List.mem_cons_self
      refine ⟨?_, h2, h3, h4⟩
      show sqN (P0 ++ b.a) = _
      rw [sqN_append, h1, hP0]
      rfl
    · have hm : (b :: bs)[i + 1]'hi ∈ b :: bs := List.getElem_mem hi
      obtain ⟨h1, h2, h3, h4⟩ := hb _ hm
      refine ⟨?_, h2, h3, h4⟩
      show sqN ((b :: bs)[i + 1]'hi).a = _
      rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [gsJ_length]; simp at hi; omega),
        Option.getD_some, gsJ_getS cIn i (by simp at hi; omega)]

theorem tlJ_sq (hP0 : sqN P0 = cIn) (hlt : (pfxBs P0 bs).length < (gsJ cIn).length) :
    sqN (tlJ P0 bs k d) ≤ (gsJ cIn)[(pfxBs P0 bs).length] := by
  cases bs with
  | nil =>
    show sqN (P0 ++ jStageOps k d) ≤ cIn + 822
    rw [sqN_append, jcSq_stage, hP0]
    omega
  | cons b bs =>
    show sqN (jStageOps k d) ≤ _
    rw [jcSq_stage]
    exact Nat.zero_le _

theorem hlt_J (hk : bs.length = k) (hk26 : k < 26) : (pfxBs P0 bs).length < (gsJ cIn).length := by
  rw [pfxBs_length, gsJ_length]
  omega

theorem h64_J (hk : bs.length = k) (hk26 : k < 26) (h64 : cIn + 28366 < 2 ^ 64) :
    pfxJ 23 156 (gsJ cIn) ((pfxBs P0 bs).length + 1) < 2 ^ 64 := by
  have := pfxJ_le_J cIn ((pfxBs P0 bs).length + 1) (by rw [pfxBs_length]; omega)
  rw [pfxBs_length] at this ⊢
  omega

/-- **J'S HEADER PARSES UNDER THE RUN RULE** (offset `0`). -/
theorem zhJ_ok (tl : List ℕ) (hP0 : sqN P0 = cIn) (hk : bs.length = k) (hk26 : k < 26) (hb : BsJ bs)
    (h64 : cIn + 28366 < 2 ^ 64) : Link.StpOK (fun c => wRunJ cIn tl (c + 0)) 0 (zhJ P0 bs k d) :=
  hdr_stpOK 23 156 (gsJ cIn) tl (by norm_num) (pfxBs P0 bs) (bOk_J cIn P0 bs k hP0 hk hk26 hb)
    (hlt_J cIn P0 bs k hk hk26) _ (tlJ_sq cIn P0 bs k d hP0 (hlt_J cIn P0 bs k hk hk26)) (h64_J cIn P0 bs k hk hk26 h64)

/-- **`parseR` OF J'S HEADER UNDER THE RUN RULE IS `zhJ`.** -/
theorem zhJ_parse (tl : List ℕ) (hP0 : sqN P0 = cIn) (hk : bs.length = k) (hk26 : k < 26) (hb : BsJ bs)
    (h64 : cIn + 28366 < 2 ^ 64) : parseR (fun c => wRunJ cIn tl (c + 0)) (hdrJ P0 bs k d) = zhJ P0 bs k d := by
  rw [hdrJ_eq]
  exact hdr_parse 23 156 (gsJ cIn) tl (by norm_num) (pfxBs P0 bs) (bOk_J cIn P0 bs k hP0 hk hk26 hb)
    (hlt_J cIn P0 bs k hk hk26) _ (tlJ_sq cIn P0 bs k d hP0 (hlt_J cIn P0 bs k hk hk26)) (h64_J cIn P0 bs k hk hk26 h64)

/-- **The parse has the header's operations** (always). -/
theorem zhJ_ops (tl : List ℕ) :
    Link.stpsOps (parseR (fun c => wRunJ cIn tl (c + 0)) (hdrJ P0 bs k d)) = hdrJ P0 bs k d :=
  parseR_ops _ _

/-- **`|Zh| + 265·k = |hdr|`** (each earlier block's wide runs: `47 + 63 + 155` fewer steps). -/
theorem zhJ_len (hk : bs.length = k) (hb : BsJ bs) : (zhJ P0 bs k d).length + 265 * k = (hdrJ P0 bs k d).length := by
  have hn : ∀ b ∈ pfxBs P0 bs, b.nT = 156 := by
    intro b hb'
    cases bs with
    | nil => exact absurd hb' (by simp [pfxBs])
    | cons b0 bs =>
      simp only [pfxBs, List.mem_cons] at hb'
      rcases hb' with rfl | h
      · exact (hb b0 List.mem_cons_self).2.2.1
      · exact (hb b (List.mem_cons_of_mem _ h)).2.2.1
  have h := flatMap_stps_len 23 156 (pfxBs P0 bs) hn
  rw [pfxBs_length, hk] at h
  rw [hdrJ_eq, zhJ, List.length_append, List.length_append, Link.opsStps, List.length_map]
  omega

theorem ops_sq_J (b : BSh) (hb : BShJ b) : sqN (b.ops 23) = 1091 := by
  rw [← BSh.stps_ops, Link.sqN_stpsOps, BSh.stps_sq 23 b hb.2.1 hb.2.2.2, hb.1, hb.2.2.1]

theorem flatMap_sq_J : ∀ bs : List BSh, BsJ bs → sqN (bs.flatMap (BSh.ops 23)) = 1091 * bs.length
  | [], _ => rfl
  | b :: bs, hb => by
    rw [List.flatMap_cons, sqN_append, ops_sq_J b (hb b List.mem_cons_self),
      flatMap_sq_J bs (fun b' h => hb b' (List.mem_cons_of_mem _ h)), List.length_cons]
    ring

/-- **The header's squeezes**: `cIn + 1091·k` (block `k`'s `hdrSq`). -/
theorem hdrJ_sq (hP0 : sqN P0 = cIn) (hk : bs.length = k) (hb : BsJ bs) : sqN (hdrJ P0 bs k d) = cIn + 1091 * k := by
  rw [hdrJ, sqN_append, sqN_append, flatMap_sq_J bs hb, jcSq_stage, hP0, hk]
  omega

end Hdr

/-! ## 5. The counts at the event (generic in the forest rule) -/

section Cnt

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}

theorem liftF_len_le (kS : Option Dig) (hk : Ks kS) : ∀ ts : List TItem, (liftF R Ks L kS hk ts).length ≤ ts.length
  | [] => le_rfl
  | t :: ts => by
    by_cases hF : (ZK60.B6b.TowerExec.NIt.std kS t).Fits R L
    · rw [liftF, dite_eq_left_of_eq_true (eq_true hF), List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (liftF_len_le kS hk ts)
    · rw [liftF, dite_eq_right_of_eq_false (eq_false hF)]
      exact Nat.zero_le _

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (kB : Option Dig) (hk : Ks kB) (o : UInt64)

/-- The own single part: J's root operations and the slots. -/
def ownX (jo : JOut) : List Op := jRootOps J.srcA J.srcH jo.2 ++ Block.fullOps J.P 0 jo.2.slots

theorem own_split (jo : JOut) (n : ℕ) :
    ownStps pr jo = Link.opsStps ((ownX (J := J) jo).take n)
      ++ (Link.opsStps ((ownX (J := J) jo).drop n) ++ Link.mStps pr.S jo.2.maskOpen) := by
  unfold ownStps
  rw [← List.append_assoc, ← Link.opsStps_append, List.take_append_drop]
  rfl

/-- The whole parse `Zh ++ ownStps` is OK, and its operations are J's through `M`. -/
theorem whole_ok (jo : JOut) (hgood : GoodOJ pr L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 Zh) :
    Link.StpOK (fun c => Wf (c + o)) 0 (Zh ++ ownStps pr jo)
      ∧ Link.stpsOps (Zh ++ ownStps pr jo) = Link.stpsOps (vSJ pr jo) := by
  refine ⟨Link.StpOK.append _ 0 Zh _ hokZ ?_, ?_⟩
  · rw [← Link.sqN_stpsOps, hZh, hgood.2.1, Link.u64_zero_add]
    exact ownOK pr Wf o jo hsh hWr
  · rw [vSJ_split, Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_opsStps, hZh]

/-- **OKR'S COUNT**: the first `|Zh| + n` lifted heads of `Zh ++ ownStps` carry exactly `hdrLen + n` items
(`n ≤ |jRootOps ++ fullOps|`). -/
theorem okr_cnt (hL64 : L < 2 ^ 64) (hoff : off kB = o) (jo : JOut) (hgood : GoodOJ pr L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 Zh)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)), ¬ rekeyShaped R t) (n : ℕ)
    (hn : n ≤ (ownX (J := J) jo).length) :
    (((liftF R Ks L kB hk (Link.stpHeads 0 (Zh ++ ownStps pr jo))).take (Zh.length + n)).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length = pr.hdrLen + n := by
  obtain ⟨hokAll, hopsAll⟩ := whole_ok pr Wf o jo hgood hsh hWr Zh hZh hokZ
  have hmem : ∀ t ∈ Link.stpHeads 0 (Zh ++ ownStps pr jo), t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)) := by
    intro t ht
    rw [← hopsAll]
    exact Link.stpHeads_mem _ 0 _ hokAll t ht
  have hZ : Zh ++ ownStps pr jo = (Zh ++ Link.opsStps ((ownX (J := J) jo).take n))
      ++ (Link.opsStps ((ownX (J := J) jo).drop n) ++ Link.mStps pr.S jo.2.maskOpen) := by
    rw [own_split pr jo n, List.append_assoc]
  have hX := own_sq pr jo hsh
  have hXs := sqN_append ((ownX (J := J) jo).take n) ((ownX (J := J) jo).drop n)
  rw [List.take_append_drop] at hXs
  have hc : pr.hdrSq + 3 ≤ pr.cM := by unfold JMProf.cM; omega
  have hokPre : Link.StpOK (fun c => Wf (c + off kB)) 0 (Zh ++ Link.opsStps ((ownX (J := J) jo).take n)) := by
    rw [hoff]
    refine Link.StpOK.append _ 0 Zh _ hokZ ?_
    rw [← Link.sqN_stpsOps, hZh, hgood.2.1, Link.u64_zero_add]
    refine Link.stpOK_opsStps _ _ _ (fun i hi => ?_)
    show Wf (UInt64.ofNat (pr.hdrSq + i) + o) = 1
    have hXo : sqN (ownX (J := J) jo) = pr.cM - pr.hdrSq := hX
    rw [hWr _ (by omega) (by omega)]
    exact pr.W_lt _ (by omega)
  have hheads : ∀ t ∈ Link.stpHeads 0 ((Zh ++ Link.opsStps ((ownX (J := J) jo).take n))
      ++ (Link.opsStps ((ownX (J := J) jo).drop n) ++ Link.mStps pr.S jo.2.maskOpen)),
      t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)) := by
    rw [← hZ]
    exact hmem
  have hfit : ∀ it ∈ Link.stpHeads 0 (Zh ++ Link.opsStps ((ownX (J := J) jo).take n)), it.Ok ∧ it.len ≤ L := by
    intro it hit
    refine opItems_fit L hL64 0 _ hgood.2.2.2.1 it (hheads it ?_)
    rw [ZK60.Lib.SegmentRun.JTower.stpHeads_append]
    exact List.mem_append_left _ hit
  have h := ZK60.Lib.SegmentRun.JTowerSound.BindEvJ.bindHd_take R Ks off Wf hW hW64 kB hk _ _ hokPre hfit
    (fun t ht => hnr t (hheads t ht))
  have hpl : (Zh ++ Link.opsStps ((ownX (J := J) jo).take n)).length = Zh.length + n := by
    rw [List.length_append, Link.opsStps, List.length_map, List.length_take]
    omega
  rw [hZ, ← hpl, h, Link.stpsOps_append, Link.stpsOps_opsStps, hZh, List.length_append, List.length_take,
    hgood.1]
  omega

/-- **OKRB'S END**: all lifted heads of `Zh ++ ownStps` carry J's `|vSJ|` items. -/
theorem okr_end (hL64 : L < 2 ^ 64) (hoff : off kB = o) (jo : JOut) (hgood : GoodOJ pr L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 Zh)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)), ¬ rekeyShaped R t) :
    ((liftF R Ks L kB hk (Link.stpHeads 0 (Zh ++ ownStps pr jo))).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length = (Link.stpsOps (vSJ pr jo)).length := by
  obtain ⟨hokAll, hopsAll⟩ := whole_ok pr Wf o jo hgood hsh hWr Zh hZh hokZ
  have hmem : ∀ t ∈ Link.stpHeads 0 (Zh ++ ownStps pr jo), t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)) := by
    intro t ht
    rw [← hopsAll]
    exact Link.stpHeads_mem _ 0 _ hokAll t ht
  have hok' : Link.StpOK (fun c => Wf (c + off kB)) 0 (Zh ++ ownStps pr jo) := by
    rw [hoff]
    exact hokAll
  have h := ZK60.Lib.SegmentRun.JTowerSound.BindEvJ.bindHd_take R Ks off Wf hW hW64 kB hk (Zh ++ ownStps pr jo) []
    hok' (fun it hit => opItems_fit L hL64 0 _ hgood.2.2.2.1 it (hmem it hit))
    (fun t ht => hnr t (hmem t (by rw [List.append_nil] at ht; exact ht)))
  rw [List.append_nil] at h
  have hle : (liftF R Ks L kB hk (Link.stpHeads 0 (Zh ++ ownStps pr jo))).length ≤ (Zh ++ ownStps pr jo).length := by
    have := liftF_len_le R Ks (L := L) kB hk (Link.stpHeads 0 (Zh ++ ownStps pr jo))
    rwa [ZK60.Lib.SegmentRun.JTower.stpHeads_length] at this
  rw [List.take_of_length_le hle] at h
  rw [h, hopsAll]

/-- **THE RUN'S STEPS BEFORE THE BIND'S FOURTH ABSORB PARSE** (for `BindEvJ.hdShape_lift`): `Zh ++ ownStps ++
opsStps ab` for absorbs `ab` (no squeeze). -/
theorem bindPre_ok (jo : JOut) (hgood : GoodOJ pr L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 Zh)
    (ab : List Op) (hab : sqN ab = 0) :
    Link.StpOK (fun c => Wf (c + o)) 0 (Zh ++ ownStps pr jo ++ Link.opsStps ab) :=
  Link.StpOK.append _ 0 _ _ (whole_ok pr Wf o jo hgood hsh hWr Zh hZh hokZ).1
    (by
      rw [Link.u64_zero_add]
      exact Link.stpOK_opsStps _ _ _ (fun i hi => absurd hi (by omega)))

/-- **Their counts**: `|Zh| + |ownX| + 5 + |ab|` steps and `hdrLen + |ownX| + (2S + 69) + |ab|` operations. -/
theorem bindPre_len (jo : JOut) (hgood : GoodOJ pr L jo) (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1)
    (ab : List Op) :
    (Zh ++ ownStps pr jo ++ Link.opsStps ab).length = Zh.length + (ownX (J := J) jo).length + 5 + ab.length
      ∧ (Link.stpsOps (Zh ++ ownStps pr jo ++ Link.opsStps ab)).length
        = pr.hdrLen + (ownX (J := J) jo).length + (2 * pr.S + 69) + ab.length := by
  have hm : (Link.mStps pr.S jo.2.maskOpen).length = 5 := by simp [Link.mStps, Link.mPre]
  have hmo : (Link.stpsOps (Link.mStps pr.S jo.2.maskOpen)).length = 2 * pr.S + 69 := by
    simp [Link.mStps, Link.mPre, Link.stpsOps, Link.Stp.ops]
  refine ⟨?_, ?_⟩
  · rw [ownStps, List.length_append, List.length_append, List.length_append, Link.opsStps, Link.opsStps,
      List.length_map, List.length_map, hm]
    rfl
  · rw [ownStps, Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_opsStps,
      Link.stpsOps_opsStps, hZh, List.length_append, List.length_append, List.length_append, List.length_append,
      hmo, hgood.1]
    simp only [ownX, List.length_append]
    omega

end Cnt

/-! ## Non-vacuity -/

section NonVac

theorem fxJ_pfx : pfxJ 23 156 (gsJ 5) 1 = 1096 := by
  rw [pfxJ_J 5 1 (by norm_num)]
  rfl

theorem fxJ_cM : cMJ 23 156 (gsJ 5) 1 = 1918 := by
  rw [cMJ_J 5 1 (by norm_num)]

/-- At block `1`'s start the run rule is `1`. -/
theorem fxJ_r0 : wRunJ 5 [] (UInt64.ofNat 1096) = 1 := by
  unfold wRunJ
  rw [← fxJ_pfx, wRun_blk 23 156 (gsJ 5) [] (by norm_num) 1 (by decide) _ le_rfl (by rw [fxJ_pfx, fxJ_cM]; norm_num)
    (by rw [fxJ_pfx]; norm_num), fxJ_pfx, fxJ_cM]
  rfl

/-- At block `1`'s row-coefficient counter the run rule is `48`. -/
theorem fxJ_r1 : wRunJ 5 [] (UInt64.ofNat 1919) = 48 := by
  unfold wRunJ
  rw [wRun_blk 23 156 (gsJ 5) [] (by norm_num) 1 (by decide) _ (by rw [fxJ_pfx]; norm_num)
    (by rw [fxJ_cM]; norm_num) (by norm_num), fxJ_cM]
  rfl

/-- **Failure fixture**: the run rule is not `1` everywhere in a later block's header range (the parse must split). -/
theorem fxJ_bad : wRunJ 5 [] (UInt64.ofNat 1919) ≠ 1 := by
  rw [fxJ_r1]
  decide

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := pfxJ 23 156 (gsJ 5) 1 = 1096 ∧ cMJ 23 156 (gsJ 5) 1 = 1918
  honestAccepts _ := wRunJ 5 [] (UInt64.ofNat 1096) = 1 ∧ wRunJ 5 [] (UInt64.ofNat 1919) ≠ 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fxJ_pfx, fxJ_cM⟩, fxJ_r0, fxJ_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
