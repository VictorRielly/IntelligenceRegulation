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

### Plan (session 1, superseded by session 2 below)
1. On the ruling: item 4 (`CBForest.lean`).
2. `chs`, `hwin`, `hB`: need the window family `Wd`.

## Session 2 (2026-12-05)

Rulings implemented (Neon confirmed 10:50:00Z): FINDING 8 (a) (one run rule, own-range plug-in twins, the header's
parse under it); item-4 FINDING (a) (factor 26 on `c_T`, counting lemma). Setup: merged
`origin/perf/zk-batch-optimizations` (twice; last at `e673b3185`), `claude/lean-j7-closure`, `claude/lean-j7-tower`,
`claude/lean-j7-fourcut` (all clean).

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBRun.lean`: runs algebra (`wRuns_append_ge`, `wRuns_rep_one`, `wRuns_blk`), **the run rule** `wRun S wT gs tl` (`segJ`, `runsJ`, `pfxJ`, `cMJ`), **`wRun_blk`**, **`wRun_hWr`** (on block `j`'s own range `[hdrSq, cM + (2S + 67))` the run rule IS `pr.W`), `wRun_bind`, **`wRun_tower`**, `wJ_tower`, `wJL_tower`, **`wRun_wJ`**, `wRun_wJL` (one `K_open` offset `offT` for every block), `wRun_pos`, `wRun_le`; agreement from a step boundary: `tRem_take_from`, `rdAlive_agree_from`, `subSt_agree_from`, `allSt_agree_from`, **`everSt_agree_from`**; fixtures `fx_in`, `fx_out` | 87c509dbf | j7cb-g4 | (below) |
| `CBBR.lean`: `ownStps`, `vSJ_split`, **`ownOK`**, **`bR_everSt`**, **`bR_event`** (twin of `WinBF.bF_event`, own-range `hWr`, guard `sI` items, start `sH` heads, header parse `Zh`), `OKR`, `headsR`, **`IsBWinR`**, **`bR_round`**, `bR_e`, **`bR_stab`**, **`bR_cov`**, **`bR_ev`**; fixtures `fxA_tr`, `fxA_ag`, `fxA_fail` | 9a4f06c56 (+ 73e70312b) | j7cb-g4 PASSED on 73e70312b, 4567 jobs, 372 witnesses, 1103 modules / 41,858 decls | 2e27e2133c6d14d08efbef0afaeac525e5cefbee8416ed3ec24f1a0c0579dc8b |

Root imports (commit 73e70312b, import lines only), after `.CBIO`: `.CBRun`, `.CBBR`.

### What the assembly uses
* Rule: `Wf := CBRun.wRun 23 wT gs (replicate gO 1 ++ (replicate (kr + 1) 1 ++ [m2, wB] ++ lat))`, offsets `0` on the
  run key and `offT 23 wT gs gO` on `K_open`; `gs` the 26 blocks' gaps with `pfxJ j <= hdrSq_j` and
  `cMJ j = (jcInst_pr j ..).cM` (J's frame counts, to instantiate), `gO` at least OUT-C's squeeze count.
* Block-root windows: `CBBR.IsBWinR` with `sI` = the old `s` (an item count, `>= hdrLen`), `sH` = the rule's head
  count before it, heads `headsR` of `Zh ++ ownStps`; plug-ins `bR_round`, `bR_e`, `bR_stab`, `bR_cov`, `bR_ev`
  (`hWr` from `wRun_hWr`).

### FINDING 9 (item 4, the run root's cap sum)
With one run root, every block's run-chain windows (M, Sc, Rel, Lk, IO, bind) are on it and their ranges `csIn sI`
are unbounded above, so `RunFS.eF` at a step in block 25's region counts the windows of all 26 blocks: the run root's
cap sum is `stage sums + 26 * (block run-kind sum)`. Options: (a) accept (sound, counting lemma as for `c_T`);
(b) bounded ranges `sI <= |tau| < eI` (`eI` the fixed item count at the window's heads' end, `vSJ_ops_length`), so
different blocks' windows are disjoint and the run root's sum is `stage sums + max_k (block run-kind sum)`; needs
`IsBWinR`'s range field bounded (mine) and the tower lane's bind window bounded likewise. Recommended (b).

### Ruling on FINDING 9 (coordinator, 11:05:30Z): option (b)
Bounded ranges for the run-root block windows (and OUT-C as the last segment); the bind windows may stay unbounded
(option (b2), `26·ε_bind`). Implemented below (`CBBRB`, `CBForest` section 3).

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBBRB.lean`: `csInB`, `OKRB`, `headsRB`, **`IsBWinRB`** (range `[sI, eI)`), `bRB_range`, **`bRB_round`**, `bRB_e`, **`bRB_stab`**, **`bRB_cov`**, **`bRB_ev`**; fixtures `fxB_in`, `fxB_out` | 6ab0da844 | j7cb-g5 | (below) |
| `CBForest.lean`: `onT`, **`rtJ`**, `sumR`, `sumT`, **`root_sum_le`**, **`hF_J`**, `capJ`, `univ_JBW8`, `sumR_capJ`, **`sumT_capJ`** (`26·(cap first + cap later)`); ruling (b): **`eF_seg_le`**, `hdis_of_ranges`, `sgJ`, `sumRB`, **`hF_JB`**; fixtures `fx_sumR` (161), `fx_sumT` (52), `fxR_le`, `fx_merged` (213) | b3c3ed119 (+ 3e1e946ce) | j7cb-g5 PASSED on 3e1e946ce, 4569 jobs, 374 witnesses, 1105 modules / 41,920 decls | abe47fe2c595eabd091a31a78fe31bd0413b7ff7193dce4eb76abc5018e36487 |

Root imports (commit 3e1e946ce, import lines only), after `.CBBR`: `.CBBRB`, `.CBForest`.

At J: `εmax := max (sumRB ε) (sumT ε)` = max(census + IN-C caps + `26·ε_bind` + max(block run-kind sum, OUT-C caps),
`26·(ε_F + ε_L)`), with `ε := capJ εS cap` and `hdis` from `hdis_of_ranges` (block `k`'s kinds in
`[hdrLen_k, eI_k)`, `eI_k = |vSJ ops| <= hdrLen_{k+1}`; OUT-C from its start, unbounded above).

### Plan (ordered, for session 3)
1. Item 1 rest: the header parse `Zh` at J (`StpOK wRun 0` of the run's operations before block `k`, earlier blocks'
   `M` and bind runs as wide steps, from `BlkFull` / `HdrSq` frame shapes); the gaps `gs` (`pfxJ k <= hdrSq_k`,
   `cMJ k = cM_k`), `gO`; `sH` per kind (and the tower lane's `BindEvJ.HdShape` `sHd`); `OKRB`'s counts at the event
   (a length lemma: the lifted heads of an OK parse carry `|stpsOps|` items when everything fits).
2. Item 2 rest: the kinds' wrappers (twins of `WinCvS` / `WinCvR` users of `bPlug_ev`, calling `bRB_ev`); the stage
   windows under the run rule (OUT-C's `WAgree W W1` premise reads earlier wide runs: twin with
   `everSt_agree_from`; IN-C unsegmented).
3. Item 3: `C := forestJ`, `Steps := stepsF` at `wRun` with offsets `0` / `offT`, roots, `chs`, `hwin` (OK parses are
   unique and prefix-monotone, so each block's heads are a prefix of the run chain's), `hB`; bind / first-rung windows
   as named inputs (tower lane: `BindWin`, `BindEvJ`, `FirstCt*`).

## Session 3 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (f2b35fe0e), `claude/lean-j7-closure`, `claude/lean-j7-tower`,
`claude/lean-j7-fourcut` (clean, a228f6d58). Rulings read: FINDING 10 (a-additive, `WireVerifyH` / `entryAt`; nothing
here reads `JRt.hstart`), FINDING 11 (tower, option (a)).

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBHdr.lean` (generic): **`stpOK_unique`**, `parseR`, **`parseR_ops`** (always), **`parseR_eq`**, `parseR_ok`; `BSh` (`ops`, `stps`, `stps_ops`, `stps_sq`, `stps_len`, `pre`), `pfxJ_succ`, `pfxJ_mono`, **`blk_stpOK`**, `BOk`, **`run_stpOK`**, **`hdr_stpOK`**, **`hdr_parse`**, `flatMap_stps_ops`, `flatMap_stps_len`; fixtures `fxP_ok`, `fxP_eq`, `fxP_fail` | 3f6d11fc5 (+ 66b9c02ac) | j7cb-g6 PASSED on 66b9c02ac, 4579 jobs, 384 witnesses, 1115 modules / 42,231 decls | 5a9787c49dd0450c90160c49ede6afd33d6cedf0d3765d104822af02842f4446 |
| `CBHdrJ.lean` (at J): `towAb1/2`, `bShJ`, **`bShJ_ops`**, `bShJ_sq`, `BShJ`, **`jcInstS_bSh`** (every decoded frame: 822 single squeezes, 156 draws), `gsJ`, `wRunJ`, **`pfxJ_J`**, **`cMJ_J`**, `pfxJ_le_J`, `hdrJ`, `zhJ`, **`zhJ_parse`**, **`zhJ_ok`**, `zhJ_ops`, **`zhJ_len`** (`|Zh| + 265k = |hdr|`), **`hdrJ_sq`** (`cIn + 1091k`); counts **`okr_cnt`**, **`okr_end`**, **`bindPre_ok`**, `bindPre_len`; fixtures `fxJ_pfx`, `fxJ_cM`, `fxJ_r0`, `fxJ_r1`, `fxJ_bad` | 3f6d11fc5 (+ 66b9c02ac) | j7cb-g6 (as above) | (as above) |
| `CBEvR.lean` (item 2, guard): **`okrb_of`** (`OKRB` at `sH := zL + n`, `sI := hdrLen + n`, `eI ≥ |vSJ|`), **`hWr_J`** (own-range rule premise at `wRunJ` for block `k`'s profile), **`okrb_J`** (`OKRB` at J with `Zh := parseR (wRunJ ·)` of `hdrJ P0 bs k d`, `sH := (hdrLen - 265k) + n`); fixtures `fxR_in`, `fxR_out` | 160e26e75 (+ 530b2a969) | j7cb-g7 PASSED on 530b2a969, 4580 jobs, 385 witnesses, 1116 modules / 42,238 decls | 58ec3dd61a1885583a934edb0b79680258fbcff0104055f912f09d94cb9569a9 |

Root imports, after `.CBForest`: `.CBHdr`, `.CBHdrJ` (66b9c02ac), `.CBEvR` (530b2a969).

### What the assembly uses
* Rule `Wf := wRunJ cIn tl` (`= CBRun.wRun 23 156 (gsJ cIn) tl`), `tl := replicate gO 1 ++ (replicate (kr + 1) 1 ++
  [m2, wB] ++ lat)`; `cIn := sqN (hdr ++ jBindOps .. ++ inOps ..)` (installed: `sqN hdr + (jIncPart p).sq`,
  `InCnt.jcInC_count`); block `k`'s profile `InstGeo.jcInst_pr k hdrLen_k (cIn + 1091k)`.
* Header parse `Zh := fun jo => parseR (fun c => wRunJ cIn tl (c + 0)) jo.1.1`: `stpsOps (Zh jo) = jo.1.1` ALWAYS
  (`parseR_ops`), and on a header `hdrJ P0 bs k d` of blocks of J's shape (`jcInstS_bSh` per block; the closure lane's
  `VSing` collects `x.1.2 ++ jStageOps k (bdig0 k)`, `x.1.2 = P0 ++` the blocks' returned lists) it is `zhJ` with
  `StpOK` (`zhJ_parse`, `zhJ_ok`).
* Block-root kind windows (`CBBRB.IsBWinRB`): `sI := hdrLen_k + n_kind` (the old start; `n_kind ≤ 16 + 1258`),
  `sH := (hdrLen_k - 265k) + n_kind`, `eI := hdrLen_k + 1389` (`|vSJ|` on the shape); guard at the event `okrb_J`;
  `hWr` by `hWr_J`.
* Bind window (tower lane, `BindEvJ.hdShape_lift`): `pre := Zh jo ++ ownStps pr jo ++ opsStps (first three bind
  absorbs)`, `sHd := (hdrLen_k - 265k) + 1274 + 5 + 3`, `sEnt := hdrLen_k + 1389 + 3` (`bindPre_ok`, `bindPre_len`).

### Plan (ordered, for session 4)
1. Item 2 rest: the kinds' event wrappers (twins of `WinCvR.lkFPlug_ev`, `defFPlug_ev`, `WinCvS.scFPlug_ev`, the M /
   Rel / IO users of `bPlug_ev`): each is the original's proof with `bPlug_ev` replaced by `CBBRB.bRB_ev`, `IsBWin` by
   `IsBWinRB`, `hWr` own-range, plus the guard `hok := okrb_J ..`; then the OUT-C stage twin under the run rule
   (`everSt_agree_from` at the OUT-C header's end; the header parse is `zhJ` at `k = 26` with tail OUT-C's single
   squeezes inside `gO`: needs a `hdr_stpOK` variant past the last block, counters in `[offT - gO, offT)`).
2. Item 3: `C := forestJ`, `Steps := stepsF` at `wRunJ` (offset `0` run key, `offT` on `K_open`), roots, `chs`,
   `hwin` (prefix property: `parseR` of a longer header extends the shorter one's parse, from `stpOK_unique` on the
   common prefix), `hB`; bind / first-rung windows as named inputs.

## Session 4 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations`, `claude/lean-j7-closure` (FinJ, WireVerifyH), `claude/lean-j7-tower`,
`claude/lean-j7-fourcut` (all clean, d8a4b13ea).

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBBURB.lean` (bounded run-rule UNION window, the define layers' and IO's): **`bR_start`**, **`IsBUWinRB`**, `bURB_range`, **`bURB_round`** (union bound), `bURB_e` (`n·εmax`), **`bURB_stab`**, **`bURB_cov`**, **`bURB_ev`**; witness from `WinBU.bu_round` / `bu_mem` / `bu_lt_one`, `CBBRB.fxB_in` / `fxB_out` | f01b8ac12 (+ 94326b996) | j7cb-g8 PASSED on 94326b996, 4593 jobs, 398 witnesses, 1129 modules / 42,432 decls | 24d53cfbedf71d4a2b980065c3019233260f5cdae50f99e65293f3e2eb823fef |
| `CBKind.lean` (plug-ins): `cbRet_run`, `cbRet_log`; the event moves **`cbMJF_mv`**, **`cbDefF_mv`**, **`cbLkF_mv`**, **`cbScF_mv`** (block prover to run prover at one oracle, from `A.run G = f (Ap.run G)` and equal logs at `G`); **`cbM_ev`**, **`cbDef_ev`**, **`cbLk_ev`**, **`cbSc_ev`** (conclusion `BindEvJ.evWin`); fixtures `fxRet`, `fxRet_fail` | f01b8ac12 | j7cb-g8 (as above) | (as above) |
| `CBKindJ.lean` (covers in `FinJ.jrun_J`'s shape): **`cbM_cover`** (`hcM`, `Xw = EvXJ`), **`cbRel_cover`** (`hcRel`, `hlp := WinCvH.EvHlpJ`), **`cbLk_cover`** (`hcLk`), **`cbIO_cover`** (`hcIO`), **`cbSc_cover4`** (`hcSc` at the FOUR-CUT instance, see FINDING 12); fixtures `fxRelOr`, `fxRelOr_fail` | f01b8ac12 | j7cb-g8 (as above) | (as above) |

Root imports (94326b996, import lines only), after `.CBEvR`: `.CBBURB`, `.CBKind`, `.CBKindJ`.

### What the assembly uses (item 2, block kinds)
* Windows: `M` = `IsBWinRB` at `mCs .. (Ap.bind (ret ∘ f_k))`, `sI := hdrLen + 8`; `lk` = `IsBWinRB` at the LogUp
  schedule, `sI := hdrLen + posA + 1`; `sc` = `IsBWinRB` at `csAt U (blockSchedXR4 ..)`, `sI := hdrLen + posH + 1`;
  `rel` = `IsBUWinRB` at the `nR + nH` joined layers, `io` = `IsBUWinRB` at `n = 1`, both `sI := hdrLen + posH + 1`;
  `sH := (hdrLen - 265k) + (sI - hdrLen)`, `eI := hdrLen + 1389`; `Ap := runP Adv vOCJs`, `f_k` block `k`'s output.
* Guard `hok` from `CBEvR.okrb_J`; `hWr` from `CBEvR.hWr_J`.
* NEW named premises at each `G` (the assembly's, from the choice of `bi`): `hrun : (bi k).A.run G = f_k (Ap.run G)`,
  `hlog : ((bi k).A.runLog G).2 = (Ap.runLog G).2`. Both hold by `rfl` / `cbRet_log` if the closure lane sets
  `(bi k).A := (runP Adv vOCJs).bind (ret ∘ f_k)`; with `(bi k).A = jcProver Adv (rep k)` they need the replay's
  log equality (as `CBIO`'s `hlogA`).

### FINDING 12 (STOPPED: `hcSc` at a G-independent `bi`)
`FinJ.jrun_J`'s `hcSc` reads `evSc` at `jcAtH (bi k) fH G` with `bi k : BlkInst` (three cuts, `F` G-independent),
while the slots' cover (`WinCvS.scCover`, finding L31-1: `SlotEvalN` only at the four-cut polynomials) needs `evSc`
at the four-cut instance `(jcAt4H b4 fH G).atG ..`, whose `F` reads the fourth cut of `G`'s log. No G-independent
`bi` has that `F`, so a premise identifying the two would be unsatisfiable. Same root as item (E) (`hcsIO`).
Options: (a) restate `jrun_J` (or a twin) over a `BlkInst4` family with `atG`, as `AsmJ` does (the closure lane's
`JcCsIOD` four-cut form; `cbSc_cover4` then plugs in directly); (b) keep `BlkInst` and give `jrun_J` the slots' event
at `atG` through an `F` that reads the log (changes `BlkInst`, not recommended). Recommended (a), with (E).

### Plan (ordered, for session 5)
1. Item 2 rest: the stage windows under the run rule (OUT-C twin with a header parse past the last block,
   `everSt_agree_from`; IN-C unsegmented), their covers `hcInLk` / `hcOutLk` / `hcInSd` / `hcOutSd`, the census cover
   `hcCen`.
2. Item 3: `C`, `Stp`, `Wd`, roots, `e`/`he`, `hdis`, `chs`, `hwin`, `hB`. Note for `hwin`: `chs o` may list one
   chain per window (`(Wd.root w, Wd.heads w o)`), making `hwin` immediate at the cost of `nV` / `Bv` counting each
   window's chain separately (`collBound` terms negligible at 256-bit digests; `Bv` to be checked); otherwise the
   prefix lemma for `parseR` (`StpOK` is prefix-closed; a clean split gives `parseR ops1 <+: parseR (ops1 ++ ops2)`).
3. Item 4 (E) with the closure lane, together with FINDING 12.

## Session 5 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations`, `claude/lean-j7-closure` (FinJH, WireVerifyH, BrVJ, InvR),
`claude/lean-j7-tower`, `claude/lean-j7-fourcut` (all clean). Ruling read: FINDING 12 approved (11:56:06Z): the closure
lane writes the `BlkInst4` twin of `jrun_JH` with `(bi k).A := (runP Adv vOCJs).bind (ret ∘ f_k)`.

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBStg.lean` (item 2, IN-C and census under the run rule): **`cbIn_hok`** (operations with at most `cIn + 822` squeezes are well stepped under `wRunJ cIn tl` from `0`), `cbX_ret` (J's matrix at the window prover `Ap.bind (ret ∘ f)` is `CBIO.jcXW … Ap`), **`cbStLk_cover`** (`hcInLk`: `EvStLkJ` at the window prover is `evWin` of the LogUp window, `Xw` any), **`cbInSd_cover`** (`hcInSd`: `stInSDCover` then `stSDPlug_ev` at `Wf := wRunJ cIn tl`, `o := 0`; side event `CBOpen.CbInX`), `IsCenWin`, `cen_round`, `cen_stab`, `cen_cov`, `cen_e`, `cen_inW`, `cen_ev`, **`cbCen_cover`** (`hcCen`, side event `RunAcc ∧ ¬ CensusOK`); fixtures `fx_hok`, `fx_hok_fail`, `fxCen_is` | 3f1d2f793 (+ 5e3c3947d) | j7cb-g9 PASSED on the working tree at 3f1d2f793 + 5e3c3947d (committed after, `git diff` empty), 4610 jobs, 415 witnesses, 1146 modules / 42,683 decls | 3141c0edad9037cc534749d3f51d7ac57d17621e6b7a51eaa30ff5e0f9190457 |
| `CBFor2.lean` (item 3, generic): **`hdis_of_ranges_top`** (an unbounded TOP segment, OUT-C, starting at or after every block segment's end), `chsW` (one chain per window), **`chsW_hwin`**, `chsW_hℓ`, **`chsW_fLen`**, `vSumFrom_le`, `eR_le`, **`vTotF_le`** (the verifier's charge ≤ `fLen · εmax`), **`bv_le`** (`hB` at `Bv := (nR + nV)·εmax`); fixtures `fx_top_ok`, `fx_top_fail` | 3f1d2f793 (+ 5e3c3947d) | j7cb-g9 (as above) | (as above) |

Root imports (5e3c3947d, import lines only), after `.CBKindJ`: `.CBStg`, `.CBFor2`.

### What the assembly uses (IN-C, census)
* IN-C windows: `IsStLkWin` / `IsStSDWin` at `Wf := wRunJ cIn tl`, `o := 0`, `kS := key`, `m := 15`,
  `hdrLen := |hdr| + 4`, `s2 := H + 1` (LogUp), `s1 := H + 20` (slots + define), `Ap := runP Adv vOCJs`,
  `f := projOut o0 0`, `ops := (·.1.1)` (guarded, see the plan); `lkIn := EvStLkJ … (Ap.bind (ret ∘ f)) ops`;
  `InSat` := `jcsInRel` read at the window prover's log (equal to `Ap`'s, `cbX_ret`); `Xw (.inl .inLk) := False`,
  `Xw (.inl .inSd) := CbInX … (Ap.bind (ret ∘ f)) ops` (bound `CBOpen.cbIn_open_bound`).
* Census: `IsCenWin` (state always true, no range, no heads, cap `0`); `Xw (.inl .census) := RunAcc ∧ ¬ CensusOK`.
  OPEN (owner to assign): its bound is J's joint tower's (`Adv.jrun_knowledge_oc`'s `hFirstJ` / `hLaterJ` form,
  `censusTrue_of_wideTrue`); no closure-B window kind carries it.
* Forest: `chs := chsW Wd` (choice for `hwin`, below), `hwin := chsW_hwin Wd`, `ℓ`, `nV` from per-window heads bounds
  (`chsW_hℓ`, `chsW_fLen`), `Bv := (nR + nV)·εmax` with `hB := bv_le` and `hF := hF_JB`; `nR` bounds `fLen (rep G)`
  (the closure lane's replay listing). `hdis`: blocks' segments `[hdrLen_k + n, hdrLen_k + 1389)`, OUT-C the top
  segment from its start (`hdis_of_ranges_top`).
* Choice for `hwin`: ONE CHAIN PER WINDOW. `hwin` needs no parse-prefix lemma; `nV = Σ_w (n w + 1)` over 213 windows
  enters only the collision terms (negligible at 256-bit digests) and `Bv = (nR + nV)·εmax`, below the adversary's
  `qa·εmax` whenever `nR + nV ≤ qa`. Bv stays an honest, explicit count.

### FINDING 13 (STOPPED: OUT-C's two stage windows)
(i) The OUT-C windows' heads and their event's operations must be J's operations through the 26 blocks, OUT-C's frame,
head and slots AS A FUNCTION OF THE RUN PROVER'S OUTPUT (`IsStLkWin.heads_eq`, `WinCvStL.stOutSDCover`'s `hops`).
`FinJ.vOCJs`'s output carries J's operations only up to each block's `pb-run-*` absorbs (`JOut_k.1.1 = preOps T k ++
jStageOps k`); the last block's own operations (`jBlkOps (liftH G) …`, whose tower terminal is computed with the oracle)
are in the single pass's final loop state but `VSing.outOC` drops them. So no `ops : α → List Op` meets OUT-C's `hops`.
(ii) Under the run rule OUT-C's operations contain every block's wide runs, so `WinStL`'s event guard (a single-step
parse, `StpOK Wf 0 (opsStps ops)`) is false at `wRunJ`, and `IsStLkWin` uses one start for heads and items, which differ
by `265·26` past the blocks. OUT-C needs a twin of `WinStL`'s plug-ins with the header parse (`zhJ` past the last block),
split counts `sH` / `sI` (as `CBBR.IsBWinR`) and `stCsF_event`'s twin through `CBRun.everSt_agree_from`.
Options: (a) RECOMMENDED: the closure lane adds a twin of `vSingOC` / `vOCJs` whose `outOC` also returns the loop's
final operations (e.g. one more `JOut` entry `((y.1.2, none), c0)`, the output type unchanged, `bVJ` unchanged, `nX`
unchanged, `vSingOC_proj` for `k < 26` unchanged) with its value lemma (on an accepted run the entry's operations are
`Rt.preOps mS T 26`); closure B then writes (ii). (b) Keep OUT-C's covers as named premises of the final statement
(not admissible under D63's "no premise carrying a conclusion"). (c) Rewrite OUT-C's stage reading on its own root
(not possible: J's transcript is one chain).

### Plan (ordered, for session 6)
1. On the ruling for FINDING 13: OUT-C's twin plug-ins under the run rule (`IsStLkWinR` / `IsStSDWinR` with `Zh`, `sH`,
   `sI`; events with the parse guard), `hcOutLk` / `hcOutSd`, OUT-C's `hok` (`hdr_stpOK` past the last block: all 26
   blocks then single squeezes within `tl`'s leading `replicate gO 1`).
2. Guarded stage operations (heads items bounded for every output, as `CBBRB.headsRB`'s `eI`), so `chsW_hℓ` /
   `chsW_fLen` apply to the stage windows; per-window `n w` (block kinds `eI_k`, stage windows their guard, census `0`).
3. Item 3 rest: `C := forestJ`, `Stp := stepsF` at `wRunJ` (offsets `0` / `offT`), `Wd` assembled from the per-kind
   window data (bind, first-rung, later windows from the tower / later lanes, named), `cR`, `cT`, `hroot`, `ε`/`he`.
4. The coordinator's 12:06:47Z notes: joint witnesses for the `CBKind` / `CBKindJ` fixtures; an `IsBUWinRB` instance
   witness for `CBBURB`.

## Session 6 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations`, `claude/lean-j7-closure` (FinJ4, KeySepJ), `claude/lean-j7-tower`,
`claude/lean-j7-fourcut` (all clean). Rulings read (12:17:22Z): FINDING 13 (i) to the closure lane, (ii) to closure B;
census side event to the tower lane; `hwin` choice accepted (the final assembly shows `nR + nV ≤ qa` at J's numbers or
keeps `Bv` explicit).

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBGrd.lean` (stage-operation guards): `gL`, `hdCnt`, **`gOps`** (`gL hdCnt N ∘ ops`), `gOps_cnt`, `gOps_of`, `gOps_mem`, **`gOps_sq`**, `gOps_fit`, **`gOps_lab`**, **`gOps_hops`** (CBStg's `hsqA` / `hlabA` / `hopsA` transfer), **`hdCnt_eq`** (count = number of operations on a well-stepped list within `L`, no rekey item), `gOps_of_len`; heads bounds **`hh_gOps`**, `headsRB_le`, **`bRB_hh`**, **`bURB_hh`**, `cen_hh`; fixtures `fxG_in`, `fxG_out` | ffa5da303 (+ 24fe928fb) | j7cb-g10 PASSED on the working tree (committed after, `git diff` empty), 4619 jobs, 424 witnesses, 1155 modules / 42,840 decls | e68a1459900b3360771f7a2257ffa5d8afda295b91544fdafab1da0d5808ec52 |
| `CBWd.lean` (assembly): `WinOK` (the five per-window facts), **`wd_round`**, **`wd_stab`**, **`wd_cov`**, **`wd_e`**, **`wd_hℓ`**, **`wd_hnV`** (at `chsW`), `hroot_of_st`; **`winOK_bRB`**, **`winOK_bURB`**, **`winOK_stLk`**, **`winOK_stSD`**, **`winOK_cen`**; `rg_bRB`, `rg_bURB`, `rg_csIn`; fixtures `fxOK_cen`, `fxOK_fail` | ffa5da303 (+ 24fe928fb) | j7cb-g10 (as above) | (as above) |
| `CBFix.lean` (audit notes): `bWd` / `bUWd`, **`bWd_is`**, **`bUWd_is`** (instance witnesses), `bWd_root_fail`, `bUWd_root_fail`; **`fxOK_bRB`**, **`fxOK_bURB`** (`winOK_bRB` / `winOK_bURB` with every premise instantiated together: empty schedules, `allSt_nil`); **`fxJ_kind`**, **`fxJ_kindU`** (CBKind / CBKindJ structural premises together: window, `hoff`, `hrun`, `hlog`) | a1d6f3b8d (+ 599ca539d) | j7cb-g11 PASSED on the working tree (committed after, `git diff` empty), 4620 jobs, 425 witnesses, 1156 modules / 42,855 decls | 19dd4f5aeb4ff6b51d60cf06c6624f06e23f01f67da1eceee2328c2623cbc374 |

Root imports, after `.CBFor2`: `.CBGrd`, `.CBWd` (24fe928fb), `.CBFix` (599ca539d).

### What the assembly uses
* `hround`, `hstab`, `hcov`, `he` := `wd_round` / `wd_stab` / `wd_cov` / `wd_e` at `εw := CBForest.capJ εS cap`;
  `chs := chsW Wd`, `hwin := chsW_hwin Wd`, `ℓ := sup nw`, `hℓ := wd_hℓ`, `nV := Σ_w (nw w + 1)`, `hnV := wd_hnV`;
  `hroot := hroot_of_st` (start messages; `st` injective); `hdis` by `hdis_of_ranges_top` with `rg_bRB` / `rg_bURB` /
  `rg_csIn`.
* Per window: M, Lk, Sc `winOK_bRB` (nw `eI_k`); Rel, IO `winOK_bURB` (nw `eI_k`); IN-C `winOK_stLk` / `winOK_stSD`
  at `ops := gOps … N (·.1.1)` (nw `N`); census `winOK_cen` (nw `0`). NAMED: first-rung, bind, later-rung windows'
  `WinOK` (tower / later lanes' plug-ins), OUT-C's two windows.
* IN-C: `hsqA`, `hlabA` at `gOps` by `gOps_sq` / `gOps_lab`; `hopsA` at `gOps` by `gOps_hops` with the guard at J
  from `gOps_of_len` (J's IN-C operations well stepped, within `L`, no rekey item, at most `N` of them).

### FINDING 14 (OUT-C: the run prover must carry the final operations)
`jrun_JH4` fixes the windows' output type `α = List JOut × Option (…)` and the run prover `runP Adv vOCJs`; every
window's heads are a function of that output. The closure lane's `VSingF.vOCJsF` (FINDING 13 (i)) returns the final
operations, but in a DIFFERENT output type, so OUT-C's windows can read them only if the run prover is
`runP Adv vOCJsF`. Needed from the closure lane (its 12:23:30Z "not yet proved, on request"): `vOCJsF`'s log equals
`vOCJs`'s and its query bound `bVJ`, and `jrun_JH4`'s twin at `vOCJsF` (α := `vOCJsF`'s output; `hposN` / `hrep` /
`hB` re-read at it). Closure B's covers and constructors are generic in `α`, `Ap` and `f` (block `k`'s projection
becomes `projOut o0 k ∘ Prod.fst`), so they port unchanged. Then closure B writes OUT-C's run-rule twins.

### Plan (ordered, for session 7)
1. OUT-C under the run rule at `Ap := runP Adv vOCJsF`: `IsStLkWinR` / `IsStSDWinR` (header-parse heads `zhJ` past
   block 25 then OUT-C's single steps, split counts `sH` / `sI`, guard as `OKRB` with a heads bound), their `WinOK`
   (rounds / stab / e as `WinStL`'s at `s0 := sI`; cov from the guard), the event twin of `WinStS.stCsF_event`
   through `CBRun.everSt_agree_from`, then `hcOutLk` / `hcOutSd` (`WinCvStL.stOutSDCover`'s `hops` from
   `vOCJsF_last`).
2. A `jrun_JH4`-shaped assembly statement taking the per-kind structures (with the tower kinds' `WinOK` named) in
   place of `hround` … `hnV`, once the closure lane's `vOCJsF` twin of `jrun_JH4` exists.

## Session 7 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (444acea32), `claude/lean-j7-closure` (BvJ, HopsJ, VLogF, FinJ4F),
`claude/lean-j7-tower` (FirstCtSt), `claude/lean-j7-fourcut` (all clean). Rulings read: FINDING 14 approved (12:40:27Z;
the closure lane's twin `FinJ4F.jrun_JH4F` at `vOCJsF` is gated, j7c-g84); FINDING 15 (12:48:33Z, option (a)): `chs`
lists the replay's own chains, `hwin` by the parse-prefix lemma, the tower windows hold only on their own block's
`c_T` chain; `CBFor2.chsW` / `chsW_hwin` stay gated but are NOT used. 6037cd15b: the comment-only reword of
`CBFor2.lean:5` (12:30:14Z exception).

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBTw.lean` (item 1): `gHd` (heads guard), **`gHd_hh`**, `gHd_of`, `gHd_cases`, **`hdShape_gHd`**; **`winOK_lK2`** (generic two-start window), `rg_lK2`; **`winOK_bindJ`** (`BindWin` facts, `bindW_fam`), **`winOK_ct`** (`FirstCtSub` / `FirstCtStab.ctFam`), **`winOK_lj`** (`LaterPlug.ljSix_sk` / `_and` / `_eps`, `LaterFamJ.ljFamJ`; `hRl` named); fixtures `fxT_keep`, `fxT_drop` | f91ccee5f (+ be3fa2b2a) | j7cb-g12 PASSED on the working tree (committed after, `git diff` empty), 4627 jobs, 432 witnesses, 1163 modules / 42,950 decls | f1b10345b57b765879f26b1615fb43d69e26accd3bfbe63e14b0a28527fe2183 |
| `CBPfx.lean` (FINDING 15 generic parts): **`parseR_split`**, **`parseR_pfx`**, `stpHeads_pfx`, **`liftF_pfx`**, **`heads_pfx`**, `gL_pfx`, **`gHd_pfx`**, `items_pfx`, `hwin_of`; `withInW`, `withInW_at`, `withInW_ne`, **`evWin_withInW`**, **`winOK_withInW`**, **`cov_csInB`**; fixtures `fxPf_ok`, `fxPf_fail` | bb63ea3a1 (+ 71d8c2720) | j7cb-g13 PASSED on the working tree (committed after, `git diff` empty), 4628 jobs, 433 witnesses, 1164 modules / 42,971 decls | 1427c00c3b35b3f8eb2b01156710c112f18df74a93dd82166d03fb6e458795ee |

Root imports, after `.CBFix`: `.CBTw` (be3fa2b2a), `.CBPfx` (71d8c2720).

Requested (12:53:12Z entry): LATER lane `ljCsF_rbr` (`winOK_lj`'s `hRl`, from `LaterSix.six_rbr` and BASE's
`lbaseCSub_rbr`); TOWER / LATER lanes block `k`'s `c_T` heads `hdT k` at the twin's output with `HdShape`, and a fixed
block marker `mkT k` (disjoint across blocks, covering block `k`'s chain past `sEnt`); CLOSURE lane: `rep`'s form.

### Plan (ordered, for session 8)
1. FINDING 15 (before OUT-C): (a) the bind window bounded (`withInW` at `csInB sEnt eI_k`, cover by `cov_csInB` with
   the guard `n_bind < eI_k`), so `CBForest.sgJ` can give it block `k`'s segment and the `26·ε_bind` term goes; (b) the
   tower windows restricted to `csIn sEnt ∧ mkT k` once the tower / later lanes give `mkT`; a `c_T` cap lemma (twin of
   `hF_JB` with disjointness on `cT` too: `sumT` without the factor 26); (c) `chsJ o` := `(cR, run chain)` (lifted heads
   of `parseR wRunJ` of all of `o`'s operations, `VSingF.vOCJsF_last`), `(cT, hdT k o)` for `k < 26`, anchor, plan; `hwin`
   by `heads_pfx` (block kinds: `Zh jo ++ ownStps jo` is a clean split of the run parse; IN-C: single steps, a prefix of
   all operations; tower kinds: `gHd_pfx` and `hdT`).
2. Instance data at J: `Wd` (213 windows) from the per-kind structures at the twin's output (block projection
   `projOut o0 k ∘ Prod.fst`), `ε := capJ`, `cR` / `cT`, the IN-C guard (`HopsJ.jcHopsAJ` is gated: transfer by
   `CBGrd.gOps_hops` with `gOps_of_len`).
3. OUT-C at `FinJ4F.jrun_JH4F` (run-rule twins of `WinStL`, header parse past block 25, `vOCJsF_last`).

## Session 8 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (444acea32, already in), `claude/lean-j7-closure` (twice; RepJ,
ConstJ at the second), `claude/lean-j7-tower` (FirstCtHp, FirstCtPl, FirstCtCx), `claude/lean-j7-fourcut` (all clean).
Rulings and notes read: FINDING 15 (12:48:33Z, the bind-window correction accepted: the (b2) allowance withdrawn);
the closure lane's ConstJ (13:05:15Z: 2^-95.217 under conditions (i)-(iii)) and the coordinator's 13:05:42Z note.

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| `CBSeg.lean` (FINDING 15 (bind)): `bndW` (family-wide upper bounds on ranges), `bndW_inW`, `bndW_lt`, **`evWin_bndW`**, **`winOK_bndW`** (`WinOK` survives when the heads carry fewer than `e` items), `rg_bndW`; `sumSg` (per-root segmented sum), **`eF_sumSg`**; at J **`sgJB`** (the bind window in its block's segment), `univ_JStW4`, `sum_run_kinds_cap`, `sumSg_cR_none`, `sumSg_cR_blk`, `sumSg_cR_out`, **`sumSg_cR_le`** (run root: census + inLk + inSd + max(bind + M + Sc + Rel + Lk + IO, outLk + outSd), no factor 26), `sumSg_cT_le` (c_T: `sumT`, still `26·(first + later)`), `sumSg_other`, **`hF_JS`**; fixtures `fxBnd_in`, `fxBnd_out`, `fx_sumSg_cR` (≤ 9 at unit caps, against `sumRB`'s 34) | Batch 48 M2 | `lake build` PASSED (4335 jobs, 0 errors/warnings) | verified in Batch 48 M2 |
| `CBChs.lean` (`hwin` at the replay's run chain): **`stpOK_pfx`** (well-stepped parses of comparable operation lists are comparable), `HasP`, `lpN`, **`lpParse`** (parse of the longest well-stepped prefix), `lpN_spec`, `lpParse_ok`, `lpParse_ops`, **`lp_pfx`**, `runHd`, **`heads_lp_pfx`**, **`headsRB_pfx`** (a bounded block window's heads are a prefix of `runHd` of the run's operations given the block parse well stepped and its operations a prefix), `items_runHd_pfx`; fixtures `fxLp_ok`, `fxLp_pfx`, `fxLp_fail` (plain `parseR` of a stopped run is single steps and does not extend the block's wide step) | Batch 48 M2 | `lake build` PASSED (4335 jobs, 0 errors/warnings) | verified in Batch 48 M2 |

### FINDING 16 (STOPPED: no fixed block marker on `c_T`)
All 26 blocks' `c_T` chains start at the one root `(some kOpen, startMsg firstOpeningProfile)` (one `kOpen` for every
block, `Adv.lean` `jInstJ .. kOpen ..`); their items are `B6bFirstExec.firstT0`'s absorbs (fixed label
`b6b-native-rung-parent` with the parent DIGEST, then the A / H / U / W2 geometries of `TowerBackend.blockFirstGeometry
key nttLog`, the same for every block), the fold shape (same), then data (roots, values, rounds, positions), and the
later rungs' fixed geometries. No item carries the block index in a fixed form, so `mkT` cannot exist and a fixed range
`inW` cannot restrict a tower window to its own block's chain. Every `c_T` chain step is charged all 26 blocks' tower
windows: in `hF` (`sumT = 26·(first + later)`, already in ConstJ's `emax`, harmless there) and in `Bv` on `repJ`'s
26 `c_T` chains (`26 × 2^-98.98 = 2^-94.3` for the first rung alone, over D105's floor; ConstJ's condition (ii)).
Options: (a) RECOMMENDED, Lean only: ONE first-rung window and ONE later window on `c_T` (not 26 each) whose
statement reader dispatches on the block index READ FROM THE LOG (the anchor chain absorbs the run transcript's
`b6b-outer-counter` at the block's bind, fixed per block at J's shape; reached as the statement already is, parent ->
plan -> anchor), running block `k`'s schedule; per-step cap the per-block cap, charge per chain once; needs the tower /
later lanes' window statements at the dispatching reader (stability as `FirstCtStab`'s cut), `JWin5` with the tower
kinds out of `Fin blocks × JBW8` (closure lane), covers `hcFirst` / `hcLater` per block mapped to the merged window's
event. (b) Protocol change: absorb the block index into `c_T` (e.g. per-block start message), giving 26 roots `c_T,k`
with two windows each; Rust prover and verifier change, Victor's decision. (c) Accept the factor 26: constant over
2^-95, FOR VICTOR. (d) A `RunFS` charge reading the log prefix (`e w P τ it`, zero when the window's reader returns
`none`), the framework twin of (a).

### Conditions of ConstJ (13:05:42Z) from this side
(i) Every closure-B constructor takes its window's cap as a parameter (`winOK_bRB`, `winOK_bURB`, `winOK_stLk`,
`winOK_stSD`, `winOK_bindJ`, `winOK_ct`, `winOK_lj`, `winOK_bndW`); `CBSeg.sumSg` is per kind (`capJ εS cap`); the
assembly instantiates `εmax := capN w`. (ii) Tower windows: FINDING 16. Sc / Rel / IO and the stage-slot windows'
actual charges on `repJ` against the 2^20 allowance: NOT yet counted (next). (iii) Closure B's side events are `CbInX`
(IN-C opening), `CbOutX` (OUT-C opening), the census (`RunAcc ∧ ¬ CensusOK`, the tower's joint bound); no other.

### Plan (ordered, for session 9)
1. On the FINDING 16 ruling: the tower windows' restriction (or the merged windows' `WinOK`).
2. `chs := repJ`'s chains (`RepJ.repJ cR cT cA cP hR hT hA hP 26`), with `hR o := runHd .. (wRunJ cIn tl) (all of o's
   operations, VSingF.vOCJsF_fin / vOCJsF_last)`; `hwin` per kind: block kinds `headsRB_pfx` (the two premises from
   the replay's structure, or a heads guard), IN-C single steps, bind (`BindHd` form, `heads_lp_pfx`), tower kinds on
   `hT k`; `hpfx` reflexive. Note `parseR` of all operations is all-or-nothing, so `hR` must be `runHd` (CBChs) or
   the closure lane's concrete `hR` must agree with it.
3. The 2^20 allowances: count Sc, Rel, IO, IN-C / OUT-C slot windows' charges on `repJ` (rounds × round error).
4. Instance data at J (`Wd`, `ε := epsJ`, `cR`/`cT`, IN-C guard), then OUT-C at `FinJ4F.jrun_JH4F`.

## Session 9 (2026-12-06, Milestone B48-M2)

Completed the remaining Closure B deliverables needed for `FinJ4F.jrun_JH4F` and `KnowJF` wiring:

| Piece | Description | Build |
|---|---|---|
| `CBOut.lean` (OUT-C under `wRunJ`) | Header parse `zhOut P0 bs` (`(zhOut P0 bs).length + 6890 = \|P0 ++ bs.flatMap (BSh.ops 23)\|`, `wRunJ_tail_one`, `out_parse_eq` splitting `parseR (wRunJ cIn (replicate gO 1 ++ tl)) ops = zhOut P0 bs ++ Link.opsStps post`), `OKOut` / `headsOut` (`headsOut_hh`, `headsOut_cov`, `headsOut_pfx <+: CBChs.runHd`), `IsOutLkWin` / `IsOutSDWin`, `winOK_outLk` / `winOK_outSd`, `outF_ev`, **`cbOutLk_cover`** (`hcOutLk`), **`cbOutSd_cover`** (`hcOutSd`); fixtures `fxOut_ok`, `fxOut_fail` (`nonVacuity`) | `lake build` PASSED (4327 jobs, 0 errors/warnings) |
| `CBSegL.lean` (FINDING 16 `WinsL`/`eSup`/`ctInW` bridge) | `vTotFL` prefix & `BvJ` compatibility (`eRB_mono`, `vTotFL_mono`, `vTotFL_append`, `vTotFL_eq_vTotF`, `vTotFL_pfx_zero`, `vTotFL_pfx`, **`hBL_pfx`**); replay splitting without `hdisj` (`chgVL_le`, `chgFL_bind_sum_le`, **`run_chain_sound_LFR`**); `JWin5` + `ctInW` bridge (**`wdCT`**, `eTBlock`, **`eSupJ`**, `ctInW_wdCT_disj`, **`eFL_wdCT_le_eSupJ`**, **`eFL_wdCT_le`**); `RepJ`/`ConstJ` compatibility (**`hBRL_repJ_CT`**, **`hBRL_J_CT`**, charging each `c_T` chain `1x` `.first` + `1x` `.later` instead of `26x`); fixtures `fxCT_ok` (`≤ 2`), `fxCT_fail` (`= 52` without `ctP`) (`nonVacuity`) | `lake build` PASSED (4335 jobs, 0 errors/warnings) |

Root imports added in a separate root-import-only commit touching only `formal/ZK60Formal.lean` (`.CBSeg`, `.CBChs`, `.CBOut`, `.CBSegL` after `.CBPfx`).
