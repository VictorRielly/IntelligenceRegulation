# J7 closure B: record

Sub-lane of the J7 closure lane (D102 step 7, D63): new files `JRunSoundClosure/CB*.lean` that the closure lane's
final assembly of `jrun_rel_instB` at J consumes. Branch `claude/lean-j7-stages` (the finished window-cores lane's
worktree); gate labels `j7cb-*`. No existing file is modified (root import lines only, in separate labelled commits).

Items (the staffing note of 2026-12-05T10:19:31Z):
1. the `JStW` twin: four stage windows (IN-C LogUp, IN-C slots + define, OUT-C LogUp, OUT-C slots + define), 187
   windows, the composition to `JRelD`, `jrun_rel_instB` restated (and, by the coordinator's 10:26:00Z ruling on the
   first-rung root split, a `bind` kind per block: 213 windows);
2. the stage side event's bound at the oracle replay: `StgTrueAtC` / `StgTrueAt` from the census at the window
   prover's log (`OpenOk ⇒ StgTrueAtC`), `JcsOpenBndIn/Out` at the window prover `runP Adv vOC` (vOC a parameter);
3. `X` / `Xc4` for `hcsIO` read from the oracle replay's log (twins of `jcX4` / `jcLg4`), vOC a parameter;
4. the forest data on `ForestJ` (roots, per-root caps, `Steps`), OUT-C's `hpos8`, `hn0`, `hO`.

## Session 1 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations`, `claude/lean-j7-closure`, `claude/lean-j7-tower`,
`claude/lean-j7-fourcut` into `claude/lean-j7-stages` (all clean).

### Gated pieces

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBStW.lean`: `JStW4` (census, `inLk`, `inSd`, `outLk`, `outSd`), `JWin4 := JStW4 ⊕ (Fin blocks × JBW)`, **`jwin4_card`** (187), `StRefIn`, `StRefOut`, `jwGood4` (stage LogUp window `¬ (Ref ∧ lk)`, union window `¬ (Ref ∧ ¬ lk)`, blocks as `RelInstB.jwGoodB hlp`), **`jwGoodB_of_good4`**, **`jrelD_of_good4`**, `cb4_lk_cover`, `cb4_sd_cover`, **`jrun_rel_inst4`**; fixture `fxSplit4` | ae90f777b | j7cb-g1 PASSED on 6aeb685d0 | c3ca9364d2d98ab57583a3a9e34b4da00debdc2d45c51497a51ca3e05c762250 |
| `CBBind.lean`: `JBW8` (first, **bind**, later, m, sc, rel, lk, io), `JWin5 := JStW4 ⊕ (Fin blocks × JBW8)`, **`jwin5_card`** (213), `jwGood5 … bnd` (first `¬ (FirstFails ∧ ¬ bnd k)`, bind `¬ (FirstFails ∧ bnd k)`), **`jwGood4_of_good5`**, **`jrelD_of_good5`**, `cb5_first_iff` (FirstFails = `evFirst` at block `k`), `cb5_bind_cover`, `cb5_first_cover`, **`jrun_rel_inst5`**; fixture `fxSplit5` | a9225a177 | j7cb-g1 (as above) | (as above) |
| `CBOpen.lean` (item 2): **`cbIn_trueAtC`** / **`cbOut_trueAt`** (on a trace the window prover replays, J's census true of `jcXr xJ absOf (wLog A) E R segs` and the opening facts at `A`'s log give `StgTrueAtC` / `StgTrueAt` there; the census's IO half read at `A`'s own log by `jStageIOV_of` + `jcXr_hXJ`, no `jcsci_hout` move), `CbInX` / `CbOutX` (the union windows' `Xw`), **`cbIn_open_bound`** / **`cbOut_open_bound`** (`≤ εInOpen` / `εOutOpen` from `JcsOpenBndIn/Out` at the window prover; named `hopsA`, `hcanT`, OUT-C `hfitT`, `hshT`, `hOT`), `cb_prH_sub`; OUT-C's **`cbOut_hO`** (`jpre_length`), **`cbOut_hpos8`**, `cbOut_hn0`; fixture `fxOpenSub` | 985e386ab (+ 429579a2e) | j7cb-g2 PASSED on 429579a2e, 4555 jobs, 360 witnesses, 1091 modules / 41,537 decls | 4ea5b79b4dc4f87e63db3ec304ec139e97f4983f8e4efb83c9aa233647c86d61 |
| `CBIO.lean` (item 3): `jcLgW` (the window prover's log, twin of `jcLg4`), `jcXW` (J's matrix read there at J's root, twin of `jcX4`), `cbW_runLog`, `cbW_run` (a projected block prover `W.bind (ret ∘ f)` has `W`'s log and the projected result), **`cbW_jr4`** (the fourth-cut position shows J's root, `opAbs_preOps`), **`cbW_xc4`** (`xc4J xJ` at the block prover's fourth cut is `jcXW` at `G`: the same log, `jcXr_hXJ`), **`cbHcsIOW`** (twin of `Rep4.jcHcsIO4H`: on every accepted run each block's IO claims are `ioSem` of `jcXW`; named `hlogA`, `hopsA`, `hjpos`, `hcs`); fixtures `fxW_log`, `fxW_jr` | 5d69852ac (+ 2564bdfe2) | j7cb-g3 PASSED on 2564bdfe2, 4556 jobs, 361 witnesses, 1092 modules / 41,548 decls | 659e940c73702535b89763c3f6bb8a3c2c90b4382543177fa4697dbfb46a1c73 |

Root imports (commit 6aeb685d0, import lines only), after `.WinStJ`: `.CBStW`, `.CBBind`.
Gate j7cb-g1: build 4554 jobs; ZKLEAN NONVACUITY OK 359 owned typed witnesses; AXIOMS OK 1090 modules / 41,524
declarations, only `propext` / `Classical.choice` / `Quot.sound`; J4/J5 corpus OK; advisory skipped; 0 warnings in the
new files.

### Item 1: what the final assembly uses

* Window family: `CBBind.JWin5` (213) per the coordinator's 10:26:00Z ruling; `CBStW.JWin4` (187) remains for a
  family without the bind split (also `jwGood5` at `bnd := fun _ _ => False`).
* Good predicates: `jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
  bnd`; at J `hlp := WinCvH.EvHlpJ`, `lkIn` / `lkOut` := `WinStL.EvStLkJ` at IN-C's / OUT-C's LogUp start
  (`hdrLen + 1`), `bnd k` := the bind window's event at block `k` (the tower lane's).
* Covers (`hacc`): stage LogUp windows `cb4_lk_cover` (`Xw = False`); stage union windows `cb4_sd_cover` then
  `WinCvStL.stInSDCover` / `stOutSDCover` (`Xw` = the opening failure, item 2); first-rung / bind windows
  `cb5_first_cover` / `cb5_bind_cover` then the tower lane's covers; blocks as `RelInstB`.

### Item 3: what the final assembly uses
* `X := jcXW xJ absOfC (runP Adv vOC) (iE V) (iR V Ic) segs` (= `jcXr … (wLog (runP Adv vOC))`, the matrix `CBOpen`'s
  census uses), `Xc4 := xc4J xJ` (so `jcBi4R`'s `csX4 = withIO4 … (xc4J xJ)` by definition: `hcs` is `rfl`).
* Note for the assembly: `RelInst.JcCsIOD` / `JRelD` take a G-independent `BlkInst`, whose `csX` reads only the block's
  three cuts; the IO semantics needs J's root and the fourth cut, read at `G` (`BlkInst4.atG`), as `AsmJ` does.
  `cbHcsIOW` is stated at `BlkInst4` / `atG` (the twin of `jcHcsIO4H`); the RelInst-level statement needs the
  four-cut form of `JcCsIOD` (closure lane's choice).

### FINDING (item 4, STOPPED before code): the per-root `hF` at the shared tower root `c_T`
See the coordination entry: all 26 blocks' first-rung and later-rung windows sit on the one root `c_T`; `RunFS.eF` sums
every window on a root whose `inW` holds, and the `c_T` windows' `inW` are position ranges with no block index, so
`hF` needs `εmax ≥ 26·(ε_F + ε_L)` (sound; a factor up to 26 on that term). Options (a) accept with a counting lemma,
(b) a collision-side-event twin separating blocks, (c) a union window per kind on `c_T`. Recommended (a), numbers
checked by the budget lanes; (b) only if the `c_T` term dominates `εmax` at J.

### Plan (ordered)
1. On the ruling: item 4 (`CBForest.lean`): the root assignment of `JWin5` (census, stage, block, `c_T` roots; anchor
   and plan roots host no window), `hF` by per-root sums (`WinF.eF_le_root`), the `c_T` count, the block-root sum
   with the bind cap in place of `ε_F + ε_L`, `C := ForestJ.forestJ`, `Steps := stepsK` with `LaterWidths.wJL`.
2. `chs`, `hwin`, `hB`: need the window family `Wd` (the tower lane's bind / first windows not yet built).
