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

### Plan (ordered)
1. Item 2: DONE (`CBOpen`, j7cb-g2). Root import `.CBOpen` after `.CBBind` (429579a2e).
2. Item 3: `X` / `Xc4` at the oracle replay's log.
3. Item 4: forest data; OUT-C's `hpos8`, `hn0`, `hO`.
