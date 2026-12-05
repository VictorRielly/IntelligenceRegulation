# J7 window cores (profile J, `w16b6j-dev-v1`): record

Lane: J7 window cores, a Claude sub-lane of J7 soundness. Branch `claude/lean-j7-stages` (worktree `wt-lean-j7s`).
Owned files: `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/Win*.lean` and this record. Gate labels `j7w-*`.
Coordinator: Gemini 4 Neon. Interface: the J7 closure lane's entry 2026-12-05T07:00:17Z (`RunFS.Wins`,
`RunFS.run_chain_sound`).

## Session 1 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` and `claude/lean-j7-closure` (RunFS, PosOC), both clean.

### Design note (log 07:08:13Z) and ruling

Every per-block FS statement of J (M, Sc, Rel, Lk, IO) is a single-chain lemma on block `k`'s root (its domain,
`chainEncB key domain_k`); the stage statements (IN-C, OUT-C: define draws, LogUp, slot sumchecks) on each stage root.

Finding 1 (hdisj). `hcov` makes each window the whole chain suffix after its start, and the slot loop interleaves the
define draws and the sumcheck rounds slot by slot (`ExecBlockFS.fullOps`), so per-sub-protocol windows on one root
overlap and `hdisj` is FALSE for them. Ruling (Neon 07:11:30Z): option (A): a twin `run_chain_sound_F` with
`hF : ∀ c τ it, eF Wd c τ it ≤ εmax` in place of `(he, hdisj)`; (A1) first, per block root
`εmax := ε_M + ε_Sc + nR·ε_Rel + ε_Lk + ε_IO` (each prover query still charged once for the whole run); (A2), the max
via round-start disjointness, optional.

### Gated pieces

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W1 `WinRun.lean`: `run_chain_sound_F`, `eF_le_sum`, `eF_le_one`; fixture `wvW` (two overlapping windows, `hdisj` fails, `hF` at 1/64, bound 19/64) | bfd36c2f6 (+ de5f796b0) | j7w-g1 PASSED, 4443 jobs, 248 witnesses, 979 modules / 38,975 decls | 09b0e818cbb60c75bee195aa014130f4784f0572fa58dfd57e7a577db0a3bc7c |
| W2 `WinCs.lean`: generic CSub-schedule window core `csIn`/`csSt`/`csE`, `csW_round`, `csW_stab`, `csW_cov`, `csW_start(_heads)`, `csW_end`; fixture `c1Cs` (one-round schedule, member at digest 0, charge ≤ 1/64) | f31b0fce2 (+ 5679a098e) | j7w-g2 PASSED, 4444 jobs, 249 witnesses, 980 modules / 39,014 decls | 1a82262436f5b6b032e965ee775c11d754450f16c4dfc297a9eb89df8b684eea |
| W3 `WinM.lean`: M's window core on block `k`'s chain: `mCs`, `mSk`, `mW_win`, `mW_round`, `mW_e_le`, `mW_stab`, `mW_start`, `mW_end`, `mW_event`, `mW_proverLog` | d1325efb2 (+ d89fc5089) | j7w-g3 PASSED, 4445 jobs, 250 witnesses, 981 modules / 39,029 decls | 6d78497d0c41ae2220b1c23d89258707f3ed2fed6dc1bfc14fc530e8533fe8ab |

M's window for block `k` (to put in `Wins`): root = block `k`'s domain; heads = `headsJ pr L` of block `k`'s output;
`s = hdrLen + 8`; `inW = csIn (hdrLen + 8)`; `St = csSt pr.W (mCs … A_k) (·.1)`; `e = csE pr.W (mSk …) (maskEps …) (·.1)`;
`hround = mW_round`, `hstab = mW_stab` (with `toEnc (root) = chainEncB key domain_k hs L hL`), `hcov = csW_cov`,
the event: `mW_event` with `hP` from `mW_proverLog` (block prover `A_k = A.bind (ret ∘ proj_k)`).

### Finding 2 (one Steps per forest): Sc, Rel, Lk and the stage draws use width-one steps

`run_chain_sound(_F)` takes ONE `Steps` for the whole forest (the width of a step is read off its first item). M's
chain uses J's step structure `stBJ pr L = stepsB L pr.W` (a run of `n` squeezes starting at counter `c` is ONE step,
`pr.W c = n`; heads `Link.stpHeads`). The Sc chain (`CountW16Slots.exec_sumchecks_fs_knowledge_pos`, used by
`FourCut.Sc.block_sumchecks_fs_knowledge_posR4`) uses `W1 = fun _ => 1` (every squeeze its own step; heads
`opItems`), and so do the define-draw and LogUp `SqX` chains (`RelW16Pos.fs_sq_knowledge_pos`: `sqAt` CSubs at
`W1`; the stage lemmas reuse its proof). Both ARE CSub schedules, so `WinCs` applies to them unchanged at `W1`;
the step structure is the only obstacle. On one root the two step structures disagree wherever `pr.W > 1` (a define draw group of `draws k` squeezes,
M's vector challenges), so Sc/Rel/Lk windows cannot be stated on the forest's single `Steps` as their lemmas stand.
Options (for Neon):
1. Restate those sub-protocols' rounds on J's steps (`pr.W`): where a round is a single squeeze and `pr.W = 1` at its
   counter (sumcheck rounds, if J's slot rounds draw one squeeze each), the two readings coincide (a lemma that the
   `W1` and `pr.W` chains agree on that range); where `pr.W = n > 1` (define draws), a COARSENING lemma
   (`CodeRbrE W1 Φ e` implies `CodeRbrE pr.W Φ e'` with `e'` the sum of the `n` single-squeeze errors of the step,
   a union over the step's squeezes) or a direct vector Schwartz–Zippel round (`dg/|K|` for the whole draw vector,
   tighter).
2. Generalize the forest to root-dependent step widths: unsound as is (`WideHit` must read a query's width from the
   query alone, and different windows on one root would still disagree).
Recommendation: option 1, starting with a check of J's slot rounds' squeeze groups (`pr.W` at their counters).

## Session 2 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (d8c43f8cc) and `claude/lean-j7-closure` (29b3d83d9; root import
lines conflicted only, both sides kept). No ruling on Finding 2 had arrived (log read to 07:31Z); only
ruling-independent work was done.

### Finding 2's extent (confirmed, narrower than first reported)

`JMProf.W = wRuns cM [1, 2S + 2, 64]`, and `wRuns c (n :: ns) k = if k = c then n else wRuns (c + n) ns k`, so a
width other than `1` occurs at EXACTLY two counters: `cM + 1` (`2S + 2`, M's row coefficients) and `cM + 2S + 3`
(`64`, M's indices) (`WinAg.prW_ne_one`). Every counter below `cM` (header, J's root operations, the slots: sumcheck
rounds, define draws, LogUp challenges) has width `1`: J's step parse `vSJ` takes the slots as single steps
(`Link.opsStps`), so NO define draw is a multi-squeeze step under `pr.W`. On a block root, option (1) needs only the
agreement branch (`WinAg.prW_agree_W1_lt`, `everSt_agree`, `chargeC_agree`), no coarsening and no vector
Schwartz-Zippel round. The sub-protocols' `hR` (`RbrWide`), `hε` and `hframe` (Sc, SqX: `rel = False`) do not read
`W`, so `WinCs` applies at `pr.W` directly; what needs work is the event transfer (W1 chain of `opItems` →
`pr.W` chain of `headsJ`): agreement below `cM`, and after the readers complete their rounds the reading is frozen
(`foldl_cRdStep_frozen`; `slot_alive` already allows any trailing operations `Q`).
Remaining global question for the closure lane (forest assembly): one `Steps` for the forest. The tower lane already
uses one width rule `wJ` (= `pr.W` up to `cB`, then the bind and rung runs) with per-key counter offsets (`toTK`,
`stepsK`, items `NItB` carrying their key). Stage roots (W1 chains) agree with such a rule iff their squeeze
counters, after the key's offset, avoid the rule's non-unit counters; an offset placing each stage key past the last
run (where `wRuns` is `1`), without `UInt64` overflow, makes them agree everywhere.

### Gated pieces (session 2)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W4 `WinF.lean`: `eF_le_root`, `hF_of_root`, `hF_of_kinds`, `BK`, `bkCap`, `sum_bkCap` (A1 per-block cap); fixture `wkFixture` (`hF` at 2/64 from kinds on `WinRun.wvW`, bound 20/64); W5 `WinAg.lean`: `WAgree`, `tRem/cRd/rdAlive/subSt/allSt/everSt/Charged/chargeC_agree`, `prW_ne_one`, `prW_agree_W1(_lt)`; fixture `ag_on`/`ag_tRem`, failure `ag_fail_W`/`ag_fail_tRem` at `cM + 1`; WinCs docstring fixed | a9f0aff94 (+ 45b8d090f) | j7w-g4 PASSED, 4457 jobs, 262 witnesses, 993 modules / 39,390 decls, 0 warnings | 211b0c646de8759fc1eb6bd9953b727dd51c099a0f0e6948eac6ceecbbca727f |
| W6 `WinFz.lean`: `cRd_agree_frozen`, `cRd_complete_of_absorb`, `rdAlive_ext`, `allSt_ext`, `everSt_ext` (the event transfer W1 prefix → forest rule on any extension once readers are complete); fixture `fz_ever` (`WinCs.c1` under `fzW`, width 2 at counter 5, against `w1`), failure `fz_fail_w1`/`fz_fail_W` (incomplete prefix: alive under `w1`, dead under `fzW`) | ccec93ed6 (+ 072c80411) | j7w-g5 PASSED, 4458 jobs, 263 witnesses, 994 modules / 39,410 decls, 0 warnings | 4721b436e263a1c68d7e2e36ea8852281d85d5195eb988b639f3c6871c29190e |

Ruling (Neon 07:33Z, log line 17199): Finding 2, option (1) APPROVED (agreement branch only); stage windows use
per-key counter offsets past the last non-unit counter without `UInt64` overflow, compatible with `wJ`/`toTK`/`stepsK`.
Ruling (B)/(b) (07:33:00Z): windows read the adversary's traced chain and the run log, never jcRep's logs.

### Plan (next sessions)

1. (done, session 2) Finding 2's extent; `hF` sums (W4); agreement (W5).
2. WinSc on `pr.W` steps (option 1) as a `WinCs` instance; schedule `csAt U (blockSchedXR (jRootHdr ..) ..) A`
   (FourCut.Sc's), `hR`/`hε`/`hframe` copied from `CountW16Slots.exec_sumchecks_fs_knowledge_pos` at `pr.W`, `hstab`
   via `allSt_slotsAt_congr U pr.W`; event: `BlockWinR` → `slotsWin_event` (W1, on the `opItems` chain of
   `blockOpsR`), completeness from `slot_alive` with `Q` = one absorb under a non-`scLabel` label
   (`WinFz.cRd_complete_of_absorb`), then `WinFz.allSt_ext`/`everSt_ext` with `WinAg.prW_agree_W1_lt` (event transfer: `jAllOps_eqR` = `allOpsR (jRootHdr ..)`,
   so the Sc chain's items `opItems 0 (slotsOps (blockOpsR ..))` are a prefix of `headsJ`'s items; agreement below
   `cM`; a frozen-reader agreement lemma `cRd R W (τ1 ++ τ2) = cRd R W' (τ1 ++ τ2)` when `W`, `W'` agree on `τ1` and
   the reader is complete after `τ1`; windows read the adversary's traced chain and the run log, not jcRep's logs) (`slotSubs` schedule, start `hdrLen + posH + 1`), its heads
   as a prefix of `headsJ` (`opItems` vs `stpHeads` on the same operations), the event cover from `BlockWinR`.
3. WinSq (generic `SqX` window core; no coarsening needed on block roots, see Finding 2's extent), then WinRel (nR layered windows), WinLk.
4. Stage IN-C / OUT-C windows (define draws, LogUp, slots) on the stage roots; IO.
5. hF per root via `WinF.hF_of_kinds` with `BK nR` / `sum_bkCap`, and the disjointness/sharing check against the tower and later-rung windows.

## Session 3 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (43dbba54c) and `claude/lean-j7-closure` (79bd06f3a); root import
lines only conflicted, both sides kept (6ec53639a, cb437268f).

### Gated pieces (session 3)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W7 `WinSc.lean`: generic slots' window at any `W` (`scSk`, `scEps`, `scW_win`, `scW_round`, `scW_stab`, `scW_start`); event on J's chain (`scStpOK_left`, `wAgree_opTrace`, `slotsLen_take_le`, `raSlots_len`, `scW_end_J`, `scW_end`); J's four-cut instance (`scJ_win`, `scJ_stab0`, `scJ_heads`, `scJ_event`); fixtures `sc_ok`/`sc_agree`, failure `sc_fail_ok`, `scEps_pos`/`scEps_lt_one` | 508f846a0 (+ 6c9efb689) | j7w-g6 PASSED, 4464 jobs, 269 witnesses, 1000 modules / 39,534 decls, 0 warnings | 9eabc07e4e91d4f685a96943b9b82df2392af257d26ccd0f3f15dd66387cb7b1 |
| W8 `WinSq.lean`: generic squeeze-run window at any `W` (`sqW_win`, `sqW_round`, `sqW_stab`, `sqW_start`); transfer `sq_a_le`, `sqW_end_ext`; J's chain `jChain_split`, `jHeads`, `sqW_end_J`, `sqW_end`; J's define draws `defJ_win`, `defJ_event` (also each relation layer); J's LogUp `lkJ_win`, `lkJ_event`; fixtures `sq_fix`, failure `sq_fail` | 99a787538 (+ d84191375) | j7w-g7 PASSED, 4465 jobs, 270 witnesses, 1001 modules / 39,556 decls, 0 warnings in WinSq | 58f3bbb6d443d2888f9c5254ddb975bb15229d12ac0094258e904eb5f3f9aef7 |

Window data (block `k`'s root, ruling (b), at any log `RL` with `proverLog A RL = (A.runLog G).2`, e.g. the run log via
`WinM.mW_proverLog`): heads `headsJ pr L o`, steps `stBJ pr L`, `inW = csIn s`, `hcov = WinCs.csW_cov`.
* Sc: `St = csSt pr.W (csAt U sched A) (·.1)`, `e = csE pr.W (scSk U sched) (scEps dmax) (·.1)`, `s = hdrLen + 11`
  (`posH = 10`), `hround = scW_round`, `hstab = scW_stab` with `scJ_win`/`scJ_stab0`, event `scJ_event` from `BlockWinR`
  at the four-cut `f`. NOTE: from `BlockWinR` (the sumcheck-level win), not from `evSc` at `atG` (`jsc_bound4`'s link
  goes through `SlotEval`).
* Define draws / each relation layer: `St = csSt pr.W (sqAt U (ks.map (defSqR (jRootHdr ..) J.P pr.hdrLen absOf Φ dg)) A)`,
  `e = csE pr.W (sqSk ..) (scEps dmax)`, `s = hdrLen + 11`, `hstab = sqW_stab` with `defJ_win`/`defSqR_stab`, event
  `defJ_event` from `DefWinR` (premise `0 < J.P.draws k` on `ks`).
* LogUp: `St = csSt pr.W (sqAt U [lkSqR (jRootHdr ..) pr.hdrLen absOf Alk T mlk] A)`, `e = csE pr.W (sqSk ..) (scEps e)`,
  `e = |ι| + 2|π| + 2|image T|`, `s = hdrLen + 1` (`posA = 0`), `hstab = sqW_stab` with `lkJ_win`/`lkSqR_stab`, event
  `lkJ_event` from `LkWinR`.

### Per-root cap table (A1, for `WinF.hF_of_kinds` / `BK nR` / `sum_bkCap`)

| Root | Kind | Window core | Per-step cap |
|---|---|---|---|
| block `k` | M | `WinM` | `maskEps (K := K) nFunctionals S` |
| block `k` | Sc | `WinSc` | `scEps dmax` = `dmax·fibC/|Dig|`, `dmax` the slot schedule's largest degree |
| block `k` | Rel (each of `nR` layers) | `WinSq` (`defJ_event`) | `scEps dmax_r` (`dg ≤ dmax_r` on the layer's `ks`) |
| block `k` | Lk | `WinSq` (`lkJ_event`) | `scEps (|ι| + 2|π| + 2|image T|)` |
| block `k` | IO | not yet | open |
| IN-C / OUT-C stage roots | defines, LogUp, slots | generic cores of `WinSq` / `WinSc` at the forest's rule | `scEps emax` per kind |

### FINDING 3 (forest data on block roots; for Neon and the closure lane)

The tower's first rung runs on the SAME block transcript after `M` (JBlockM's header: `finish_claims` and the compact
tower run after `M`; the tower lane's `wJ = wRuns cM (pr.ns ++ [wT, g] ++ ..)`, nest items `NItB` read through
`toTK offJ`, steps `stepsK`). So on a block root the forest has ONE encoding and ONE rule: the tower lane's nest chain
with `wJ`, not `chainEncB`/`headsJ`/`stBJ` with `pr.W`, which M, Sc, Sq are stated on (they read only up to `M`'s end).
What carries over unchanged: the generic cores (`scW_round`, `sqW_round`, `*_stab`, `*_start`) at ANY `W` and steps;
`wJ = pr.W` up to `cB` and `wJ = 1` below `cM` (`JTowerSound.Widths.wJ_lt`); `WinFz`/`sqW_end_ext` allow ANY extension.
What is needed: (1) the projection identity: on the block key (`offJ = 0` there) the nest chain's `toTK` items of the
block's operations are the `chainEncB` chain's items (`toTK` reads `std k (absorb l x)` as `absorb (keyBytes k ++ l) x`,
so the items' labels differ; whether the links coincide is to check; the squeeze counters agree at offset `0`); (2) the window events re-stated on the
nest chain's heads. Options: (a) state the block-root windows on the nest chain (re-prove `jChain_split` for the nest
encoding; the transfer lemmas are reused); (b) keep block-root windows on `chainEncB` and give the closure lane a
forest with TWO roots per block (`chainEncB` for M/Sc/Sq up to `M`'s end, the nest chain for the tower), if the
encodings' domains separate (keyed vs unkeyed labels); (c) the closure lane's own forest data decides. Recommendation:
ask the closure lane which encoding its `Wins` uses on block roots before re-stating.

### Plan (next session)
1. Neon's ruling on FINDING 3; then re-state the block-root window events on that root's encoding (only the event
   transfer changes).
2. Stage IN-C / OUT-C windows: the generic cores at the forest's rule on the stage roots; event transfer by
   `WinAg.everSt_agree` (with per-key offsets past the last non-unit counter the rule is `1` on the whole stage chain,
   so no frozen readers are needed), events from `Stages/RunFS` (`jcsf_sq_event`, `jcsf_sq_alive`) and the slots'.
3. IO window; then the cap table's IO row and the stage rows' numbers.

## Session 4 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (root import lines conflicted only, both sides kept) and
`claude/lean-j7-closure` (clean). Ruling on FINDING 3 (Neon 08:01:00Z; closure lane 07:59:22Z): option (a), the forest's
link on EVERY root (block and stage) is the nest encoding, key-restricted (`ForestJ.forestJ` on `ItF R Ks L`, closure
lane 08:06:19Z); steps the tower lane's `stepsK off W` with per-key offsets (`offJ = 0` at the run key).

### Gated pieces (session 4)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W9 `WinNest.lean`: generic related-chain transfer (`lastD_rel`, `chainFrom_rel`, `flatMap_rel`, `map_toTE_rel`, `cChain_rel`, `chainFrom_rel'`, `flatMap_take_len`); `toTO off o` (plain labels, squeeze at `c + off k - o`), `stepsK_okO`; `RlN`, `liftNK`, `liftNK_rel`, `nest_link_rel`, `toTO_rel`, `stepsK_rel`; **`cChainN_stps`** (nest chain of `std key0` heads = `opTrace`), `cChainN_take`, `liftNK_take_len`; fixture `wn_ok`, failure `wn_fail` (rekey-shaped absorb) | 64fac5ee3 (+ 8e1549031) | j7w-g8 PASSED, 4473 jobs, 278 witnesses, 1009 modules / 39,726 decls, 0 warnings | 65ac17614e3a966e12e5419bc2210df59b1c905eb40eebdf449e01a8455f6d35 |
| W10 `WinGd.lean`: `chain_rel`; guarded state `gSt` (first `s` entries related to a one-key chain, and `csSt`), `gW_round`, `gW_stab` (from the one-key `hstab0` of `csW_stab`), `gW_start`; stage windows `stW_trace`, **`stW_event`**; fixtures `gd_ok`, failure `gd_fail` (a hand-off item relates to no one-key item) | df8e11e63, 2e6de0a3a (+ 71c8695ed) | j7w-g9 PASSED on 71c8695ed + rename 2e6de0a3a, 4474 jobs, 279 witnesses, 0 warnings in WinGd | ff41e2d052dd9b4d42897459b1070ba3f869800d27597a1542ae52739dba9fe5 |

### How a window is stated on the forest (all kinds)

At a root of key `key0` with per-key offset `o = off key0` and forest rule `Wf`: window rule `Wf (· + o)`, reader
`toTO R L off o`, steps `stepsK off Wf` (`stepsK_okO` gives `csW_round`'s `StepsOK`), state
`gSt (RlN R L key0) s (Wf (· + o)) cs (toTO ..)` (`gW_round` from the unguarded round, `gW_stab` from the existing
one-key stability lemmas at `s` entries, e.g. `jcsf_defs_stab`, `jcsf_lk_stab`, the `hstab` premises of `sqW_stab`,
`scW_stab`, `mW_stab`), heads `liftNK R L key0 (stpHeads 0 ss)`. The event transfers through `cChainN_stps` (the
reading IS `opTrace`) and `WinAg.everSt_agree`. The key-restricted `ItF` of `ForestJ` adds one `Subtype.val` layer
(`RlN` composed with `.1`; `forestJ`'s link is `nestEncB`'s).

### Plan (next session)
1. Stage instances: `stW_event` with `sxs := stgDefsV …` (defines) and `[stgLkSqV …]` (LogUp); the `h1`/`h2` come from
   the `StgRd` event exactly as in `Stages.RunFS.jcsf_defs_bound` / `jcsf_lk_bound`'s first bullet (copy that mapping);
   `hstab0` from `jcsf_defs_stab` / `jcsf_lk_stab`; caps `scEps emax` / `scEps e`. Stage slots' sumchecks: the same with
   `WinSc`'s generic core.
2. Lift to `ForestJ.ItF` (relation `RlN` through `Subtype.val`) and re-state M / Sc / Sq on block roots (`o = 0`,
   `Wf = wJ`, `WAgree wJ pr.W` below `cB` via `Widths.wJ_lt` and the agreement on `pr.W`'s non-unit counters); the
   pre-`M` part of `jChain_split` is `cChainN_stps` at `ss = vSJ pr o` once `StpOK wJ 0 (vSJ pr o)` is shown.
3. IO window and its cap; plug-in structures (`IsMWin`'s shape) for Sc, Sq/Rel, Lk, stage, IO on the forest.

## Session 5 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (a6edfb718; root import lines conflicted only, both sides kept) and
`claude/lean-j7-closure` (03575bcfa, clean: `ForestJ.lean`).

### Gated pieces (session 5)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W11 `WinSt.lean`: forest adapter (`stepsF`, `contF`, `contN_nkey`, `stepsF_items_val`, `flatMap_stepsF_val`, `toTF`, `stepsF_ok`, `RlF`, `toTF_rel`, `forest_link_rel`); transfer (`liftF`, `liftF_val`, `valE`, `forest_chain_val`, **`gSt_val`**); generic squeeze-run window on a forest root (`sqF_round`, `stSqF_round`, `stSqF_stab`, `stSqF_start`, **`stF_event`**); stage instances (`stDef_h12`, `stLk_h12`, `stDL_h12`, `stDL_stab0`, **`stDLF_event`**, `stDLF_stab`); fixtures `stF_ok`, failure `stF_fail` | 69c72bea7 (+ cdb7bc40e) | j7w-g10 PASSED, 4481 jobs, 286 witnesses, 1017 modules / 39,960 decls, 0 warnings in WinSt | 26188a5dbe33c5f89f96682e203f90a18c22d42ad400fac37473d92c3de57125 |
| W12 `WinStP.lean`: the stage window's plug-in (`stSxs`, **`IsStWin`**, **`EvStJ`**, `stPlug_round`, `stPlug_e`, `stPlug_stab`, `stPlug_cov`, **`stPlug_ev`**); inhabitation `stWd`, `stWd_is` | f5d1dbfbf (+ 807247a14) | j7w-g11 PASSED, 4482 jobs, 287 witnesses, 1018 modules / 39,984 decls, 0 warnings in WinStP | 0637a8514fe76a52a8c41626cc1f4ba8ef5f04e3d793d0a96e7a5d7c9d6d616c |

### The stage window (IN-C, OUT-C) for the closure lane

One window per stage root, for its define draws and its LogUp run (joint list `stSxs = stgDefsV … ++ [stgLkSqV …]` at
the absorb reader `Block.absOfC (chainEncB kS domain hs L hL)`): forest `forestJ R Ks L st hinj hst`, steps
`stepsF R Ks L off Wf hW hW64`, root with `st root = (kS, startMsg domain)`, `inW = csIn s0`,
`St = gSt (RlF R Ks L kS) s0 (Wf (· + o)) (sqAt U stSxs (Ap.bind (ret ∘ f))) (toTF R Ks L off o)`, `s = s0`,
heads `liftF R Ks L kS hk (stpHeads 0 (opsStps (ops (f a))))`, `e = csE (Wf (· + o)) (sqSk stSxs) (scEps emax) toTF`.
`hround = stPlug_round` (premises `hR`, `he`), `hstab = stPlug_stab` (`off kS = o`, `VwLoc s0` of `Φ`, `Λ`, `hwin`),
`hcov = stPlug_cov`, cap `stPlug_e`, `hEv = stPlug_ev` at `Ev := EvStJ … (Ap.bind (ret ∘ f)) ops`.

### FINDING 4 (covers need side events; for Neon and the closure lane)

The per-window cover `hacc : InstAcc → ¬ jwGood w G → Ev w G` cannot be met with `Ev w` a window event alone for `M`:
J6's `evM` at a prover gives `EvMJ ∨ EvXJ` (`JBlockM.lean` `jM_bound`'s pointwise step, through `jm_alt`), where
`EvXJ` (the extraction failure at `M`'s columns) is not a round-by-round event of any window; it is bounded on its own
by `JBlockM.extract_fail_jm` (a collision term). The same holds wherever a J6 bound adds an extraction or decoder term.
Options: (a) generalize `run_sound_cover` / `jrun_sound_inst` with per-window side events `Xw` (`hacc : … → Ev w ∨ Xw`)
and add `Σ_w prH Xw` to the bound (each `Xw` bounded by its existing lemma at the run prover's projection);
(b) put `EvXJ` into the good predicate's complement handled outside the windows (the closure lane's `jwGood`).
Recommendation: (a); it keeps the window cores unchanged. Also the stage covers need, from acceptance with a true census
and a false `InSat`/`OutSat`, a reading with a doomed disjunct of `StgDoomAtV`; the slot sumcheck disjunct joins once the
stage slots enter the window (next item).

### Plan (next session)
1. Stage slots' sumchecks into the stage window (a joint CSub list: `sqAt U stSxs A P ++` the slot schedule's CSubs at
   `WinSc`'s generic core; `stF_event`'s proof extends through `WinGd.gSt` and `everSt` of a concatenation).
2. Block roots on the forest (`o = 0`, `Wf = wJ`): M (`IsMWin` on `ItF`), Sc, Rel, Lk via `gSt_val` / `liftF` at the
   run key and `WAgree wJ pr.W` below `cB`.
3. IO window and cap; the covers once FINDING 4 is ruled.

## Session 6 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (root import lines conflicted only, both sides kept) and
`claude/lean-j7-closure` (clean: `AlJ`, `ChgJ`). Ruling on FINDING 4: option (a) approved; the closure lane's
`RelInstR.run_sound_coverR` takes per-window covers `hacc : Acc → ¬ GoodW w → Ev w ∨ Xw w` and adds `Σ_w prH (Xw w)`.
Header docstrings of `WinF`, `WinNest`, `WinGd`, `WinSt` scrubbed of agent names and timestamps (47719af1a).

### Gated pieces (session 6)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W13 `WinStS.lean`: joint schedule `stCs` (squeeze runs ++ slots), `stCs_round`, `stCsF_round`, `stCsF_stab`, `stCsN_event`, `stCsF_event`; stage instance `stSl_stab0`, `stSl_win`, `stSl_deg`, **`stDLS_ever`** (all three disjuncts of `StgDoomAtV`), `stDLSF_event`, `stDLSF_stab`; plug-in **`IsStSWin`**, **`EvStSJ`**, `stSPlug_round/_e/_stab/_cov/_ev`; `stSWd`, `stSWd_is` | 7d0a917b6 (+ 66faa4a49) | j7w-g12 PASSED, 4488 jobs, 293 witnesses, 1024 modules / 40,143 decls, 0 warnings | c8a28d35a6f2f1005dc697502b75272417148d2512dfa11b9eeebe7f46301959 |
| W14 `WinBF.lean`: `opTrace_sqCtr`, `wRuns_app_pre`, **`prRule_agree`**, `vSJ_sq`, `bAgree`, `bStpOK`; `bsN_event`, `bsF_event`, `headsF`, **`bF_event`**; plug-in **`IsBWin`**, `bPlug_round/_e/_stab/_cov/_ev`; kinds' facts `mFacts`, `mStab0`, `scFacts`, `scStab0`, `sqFacts`, `sqStab0`; `evMJ_good`, **`EvMJF`**, **`mFPlug_ev`** | ff34a35d8 (+ 6b4ec8600) | j7w-g13 PASSED, 4489 jobs, 294 witnesses, 1025 modules / 40,188 decls, 0 warnings | 6f118a488f97856b5da297a61dd96a791a220f9398d8935a89b2b59d24575a06 |
| W15 `WinCv.lean`: `noRekey`, **`mCover`** (J6's `evM` gives `EvMJF ∨ EvXJ`) | 96a9ba008 (+ f35d89252) | j7w-g14 PASSED, 4490 jobs, 295 witnesses, 1026 modules / 40,194 decls, 0 warnings | 479221155955f4297074dd9e28db2f0fdca8469b6833041d6fa97648898634ac |

### Window data on the forest (all kinds)

* Stage roots (IN-C, OUT-C): ONE window per stage root, `IsStSWin` (supersedes `WinStP.IsStWin`): define draws, LogUp
  and the slot sumchecks; event `EvStSJ` = side conditions, a reading `StgRd`, `StgDoomAtV` at the prover's log (any
  disjunct), `StgDefAtV`, `StgLkAtV`, `StgTermAtV`; cap `scEps emax`, `emax ≥` every `dg_k`, LogUp's `e`, every slot
  degree. The stage cover needs no `Xw`.
* Block roots (`IsBWin`, rule `Wf` read at the block key's offset `o`, `hWr` discharged by `prRule_agree` at `o = 0`
  for any rule `wRuns cM (pr.ns ++ rest)`, e.g. `wJ`, `wJL`): M (`mCs`, `mSk`, `maskEps`, `s = hdrLen + 8`, event
  `mFPlug_ev` from `EvMJF`); Sc (`csAt U (blockSchedXR4 ..)`, `scSk`, `scEps dmax`, `s = hdrLen + posH + 1`, `hE` from
  `scJ_event.2`); each Rel layer (`sqAt U (ks.map (defSqR ..))`, `scEps dmax_r`, `hE` from `defJ_event.2`); Lk
  (`sqAt U [lkSqR ..]`, `scEps e`, `s = hdrLen + posA + 1`, `hE` from `lkJ_event.2`); IO = a Rel-kind window at
  `ks = [21, 22]`, `dg = 1`, cap `scEps 1` (`JRunChain.jio_bound` is `rel_of_definesJ_pos` at `ioDefSchedJ`).

### Covers (option (a))

* M: W15 `WinCv.mCover` (J6's `evM` at the block prover gives `EvMJF ∨ EvXJ`; `Xw = EvXJ`, bounded by
  `JBlockM.extract_fail_jm`; premise `hlab`: no absorb label of J's run through `M` is a rekey label). At the instance
  use `J := jcJpH J fH G`, `pr := jcPrH pr fH G` as `SharpM.jM_boundHS` does (`EvMJ` is the same event).
* Open: Rel / IO / Lk covers (J6's `evRel`/`evIO`/`evLk` to `DefWinR`/`LkWinR` through `cover_layersJ`, as
  `jio_bound`'s proof, plus the per-outcome facts; for Rel `JBlockRel.hcoverR_layersJ` already gives a layer `i < nR`
  with `DefWinJ`, to feed `WinSq.defJ_event` at that layer, no `Xw`); Sc cover (`evSc` to `BlockWinR` at the four-cut, NOT through the
  unsatisfiable `SlotEval`; check what `FourCut.Sc` offers); stage covers (acceptance, true census, false
  `InSat`/`OutSat` to `EvStSJ`: `RunRd.jcsr_inc_doom_run` / `jcsr_outc_doom_run` give `StgDoomAtV` at a reading).

### Plan (next session)
1. Rel / IO / Lk covers via `cover_layersJ`; then Sc via the four-cut's `BlockWinR`; then the stage covers.
2. The per-root caps for `WinF.hF_of_kinds` (block root: `maskEps + scEps dmax + nR·scEps dmax_r + scEps e + scEps 1`).

## Session 7 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (299b4d5ab) and `claude/lean-j7-closure` (65ed58a84), both clean.

### Gated pieces (session 7)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W16 `WinBU.lean`: `union_le`; `bF_start`; union plug-in **`IsBUWin`**, **`bUPlug_round`**, `bUPlug_e` (cap `n·εmax`), **`bUPlug_stab`**, `bUPlug_cov`, **`bUPlug_ev`**; fixture `bu_round`, `bu_mem`, `bu_lt_one` (two copies of `WinCs.c1Cs`, member digest 0, bound `2/64`). W17 `WinCvR.lean`: `goodOJ_acc`, **`EvDefF`**, `defCover`, `evDefF_app`, **`relCover`**, **`ioCover`**, **`EvLkF`**, **`lkCover`**, **`defFPlug_ev`**, **`lkFPlug_ev`**; fixture `cvr_idx`, `cvr_fail`. W18 `WinCvS.lean`: **`EvScF`**, **`scCover`** (through `SlotN.blockWinTR_blockWinRN`, `SlotEvalN`), **`scFPlug_ev`**; fixture `cvs_ok`, `cvs_fail`. W19 `WinCap.lean`: `jbwCap`, `sum_jbw`, **`sum_jbwCap`**; fixture `cap_rel_one`, `cap_zero` | 7f65c6a64 (+ 4a4389e6c) | j7w-g15 PASSED, 309 witnesses, 1040 modules / 40,436 decls, standard axioms only, 0 warnings in the new files | 518f52948115e275ef257fd41e435b3b14c67cc7680361ad263ba03385cd0782 |

### FINDING 5 (Lk needs two windows; for Neon and the closure lane)

J6's `evLk` splits (`JBlockRel.hsplit_twoJ`) into the helpers' event (some helper define layer `i < nH` wins, a define
window starting after `hdrLen + posH + 1 = hdrLen + 11` entries: the helper polynomials read the `H` root's cut) OR
LogUp's win (`LkWinR`: LogUp's three squeezes sit at `hdrLen + 7 .. hdrLen + 9`, BEFORE the `H` root at `hdrLen + 10`;
its window starts after `hdrLen + posA + 1 = hdrLen + 1`). One `Wins` window has ONE start `s` and one range `csIn s`:
a start after `hdrLen + 7` misses LogUp's rounds, a start at or before it breaks the helpers' stability (their state
reads the `H` cut, not yet logged). So `JBW.lk`'s cover cannot land in one window's event (`lkCover` gives
`EvDefF nH DH ∨ EvLkF`). Options:
(a) a new kind `JBW.hlp` (26 more windows): `jwGood (k, hlp) := ¬ EvHlpOfJ` at the instance, `jwGood (k, lk) :=
    ¬ (evLk ∧ ¬ EvHlpOfJ)`; the composition `jrelD_of_good` still holds (pure case split); covers: `hlp` by
    `lkCover`'s left branch (union window over `DH`), `lk` by its right branch (`EvLkF`, one LogUp window);
(b) NO new window: the helper layers join the `rel` union window (common start `hdrLen + 11`):
    `jwGood (k, rel) := ¬ evRel ∧ ¬ EvHlpOfJ`, `jwGood (k, lk) := ¬ (evLk ∧ ¬ EvHlpOfJ)`; covers: `rel` by `relCover` or
    `lkCover`'s left branch joined by `evDefF_app` (window over `nR + nH` layers, cap `(nR + nH)·scEps (max ddR ddH)`),
    `lk` by `lkCover`'s right branch;
(c) keep `JWin`: `Xw (k, lk) := EvDefF nH DH` bounded per block by the helpers' define bound (`rel_of_definesJ_pos`,
    a `q·ε` term per block, losing the run-level charge).
Recommendation: (b) (no new window, all lemmas exist: `relCover`, `lkCover`, `evDefF_app`, `defFPlug_ev`,
`lkFPlug_ev`). Either (a) or (b) changes `RelInst.jwGood` (the closure lane's file).

### The plug-in table (for the closure lane)

All block-root windows: forest `forestJ R Ks L st hinj hst`, steps `stepsF R Ks L off Wf hW hW64`, root `st root =
(key_k, startMsg domain_k)`, rule `Wf` at offset `o = off key_k` (`hWr` by `WinBF.prRule_agree` at `o = 0` for any rule
`wRuns cM (pr.ns ++ rest)`), block prover `Ap.bind (ret ∘ f k)` (`bi k`'s `A`). At the instance use
`bi := jcAtH (bi k) fH G`, `pr := jcPrH pr fH G` (the events read `J.P`, `srcA`, `srcH` and `pr`'s fields only).
Common cover premises at `G`: `hdec`, `hsq`, `hlab` (as `WinCv.mCover`), `hPm`, `hgt`, `hgeomL`, `hpr`.

| Kind | Plug-in structure (data) | Core lemmas (`hround`/`hstab`/`hcov`/cap) | Cover (`hacc`) | Event plug (`hEv`) | Side event `Xw` and bound | Cap |
|---|---|---|---|---|---|---|
| M | `WinBF.IsBWin` with `mCs`, `mSk`, `maskEps`, `s = hdrLen + 8` | `bPlug_round` + `mFacts`; `bPlug_stab` + `mStab0`; `bPlug_cov`; `bPlug_e` | `WinCv.mCover` (`evM` → `EvMJF ∨ EvXJ`) | `WinBF.mFPlug_ev` | `JBlockM.EvXJ`, `JBlockM.extract_fail_jm` | `maskEps 34 23` at J (`Budget97`: `jMEps 34 23`) |
| Sc | `IsBWin` with `csAt U (blockSchedXR4 (jRootHdr ..) J.P hdrLen jpos (absOfC ..) F4)`, `scSk`, `scEps dmax`, `s = hdrLen + 11` | `bPlug_round` + `scFacts`; `bPlug_stab` + `scStab0` (slot stability: `cut4_stable`, `cutO_stable` as `block_sumchecks_fs_knowledge_posR4`'s `hstab`) | `WinCvS.scCover` (`evSc` at `BlkInst4.atG` → `EvScF`; `SlotEvalN`) | `WinCvS.scFPlug_ev` (premise `hjpos`) | none | `scEps dmax` |
| Rel | `WinBU.IsBUWin` with `nR` schedules `sqAt U ((DR i).ks.map (defSqR (jRootHdr ..) ..))`, `sqSk`, `scEps ddR`, `s = hdrLen + 11` | `bUPlug_round` + `sqFacts` (`defSqR_rbr`, `dg ≤ ddR`); `bUPlug_stab` + `sqStab0` (`defSqR_stab`); `bUPlug_cov`; `bUPlug_e` | `WinCvR.relCover` (`evRel` → `EvDefF nR DR`) | `WinCvR.defFPlug_ev` (premises `hks`, `hdr1`, `hΦ`) | none | `nR·scEps ddR` |
| IO | `IsBUWin` at `n = 1`, `DS := fun _ => ioDefSchedJ ..` (`ks = [21, 22]`, `dg = 1`) | as Rel | `WinCvR.ioCover` (`evIO` at `Xb` → `EvDefF 1`; premise `hXs`) | `defFPlug_ev` | none | `scEps 1` |
| Lk (LogUp) | `IsBWin` with `sqAt U [lkSqR (jRootHdr ..) ..]`, `scEps (|ι| + 2|π| + 2|image T|)`, `s = hdrLen + 1` | `bPlug_round` + `sqFacts` (`lkSqR_rbr`); `bPlug_stab` + `sqStab0` (`lkSqR_stab`) | `WinCvR.lkCover` right branch (`EvLkF`); FINDING 5 | `WinCvR.lkFPlug_ev` | none | `scEps (|ι| + 2|π| + 2|image T|)` |
| Lk helpers | `IsBUWin` over `nH` schedules `DH` (or joined into Rel, FINDING 5 (b)) | as Rel | `lkCover` left branch (`EvDefF nH DH`) | `defFPlug_ev` | none | `nH·scEps ddH` |
| IN-C / OUT-C | `WinStS.IsStSWin` | `stSPlug_round/_e/_stab/_cov` | open (item 3 below) | `WinStS.stSPlug_ev` (`EvStSJ`) | none expected | `scEps emax` |

Per-root cap for `WinF.hF_of_kinds` with `κf (k, kind) = kind` on block roots: `WinCap.sum_jbwCap`
(`ε_F + ε_L + ε_M + ε_Sc + ε_Rel + ε_Lk + ε_IO`; under FINDING 5 (b) `ε_Rel = (nR + nH)·scEps (max ddR ddH)`).
Numbers at J recorded in the tree: `M`'s `nFunctionals = 34`, `S = 23` (`Budget97.jcTot_eq`); `nR`, `DR`, `nH`, `DH`,
`dmax` are NOT yet fixed at the installed instance (`Blocks.jcEpsRel_zero`'s flag: the final instance must fix them to
W16R2's schedules), so the remaining caps stay symbolic. Stage roots: one window each, cap `scEps emax`.

### Open (item 3, stage covers)

`EvStSJ` asks, besides the reading and `StgDoomAtV` (which `RunRd.jcsr_inc_doom_run` / `jcsr_outc_doom_run` give at a
transcript `τ` of J's operations), the ALIVENESS conjuncts `StgDefAtV`, `StgLkAtV`, `StgTermAtV` at the prover's log
and the trace, and the trace facts (`StpOK` under the forest rule at the stage key's offset, fits, no rekey, length).
Next: locate the stage acceptance lemmas that give the three `AtV` conjuncts on J's run (the `jcsf_*_bound` events in
`Stages/RunFS.lean` and `RunPv.jcsp_inc_doom_pv`'s prover transcript are the starting points), then state
`stCover` (IN-C/OUT-C acceptance with a true census and a false `InSat`/`OutSat` → `EvStSJ`).

## Session 8 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (4046d885a, Batch 30) and `claude/lean-j7-closure`, both clean.
Ruling on FINDING 5 (Neon 09:15:30Z): option (b) approved (helpers in the `rel` union window; the closure lane adds a
new-file twin of `RelInst.jwGood` / `jrelD_of_good`).

### Gated pieces (session 8)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W20 `WinCvSt.lean`: `wLog` (named log constant), `stFullOps_fit`, **`stInCover`** (IN-C: `RunEp.jcsr_inc_doom_run_cl` at the window log, fit and count by `RunPv.jcsp_fit0`), **`stOutCover`** (OUT-C: `RunRd.jcsr_outc_doom_run`, header length fixed by `hO`); fixture `wLog_query`, failure `wLog_ret`. W21 `WinCvH.lean`: **`EvHlpJ`**, `hlpCover`, **`relHCover`** (`evRel ∨ EvHlpJ` → `EvDefF (nR + nH)`), **`lkLCover`** (`evLk ∧ ¬ EvHlpJ` → `EvLkF`), `relLk_good`; failure `relLk_fail`. W22 `WinCapJ.lean`: `shieldSlots_dmax`, **`jPk_dmax`** (J's slot degrees ≤ 5), `w16r2RelH`, `w16r2RelH_dg` (escape counts 80), **`jbwCapJ`**, **`sum_jbwCapJ`**; fixture `shieldSlots_dmax_attained`, failure `shieldSlots_not_dmax4` | b9cf51fd3 (+ dac28163b) | j7w-g16 PASSED on dac28163b, 4515 jobs, 320 witnesses, 1051 modules / 40,584 decls, standard axioms only, 0 warnings in the new files | 1475f25d68576a3451881be397efd649a3fe6bbb7ddcf22cbd4a417ff68dbfa4 |

### The stage covers (W20)

Both stage windows sit on J's run root (`kS = key`, `Tr.newKeyed domain key`): the stage readings of `RunRd` / `RunEp`
are readings of J's operations from that root. Each cover takes ONE trace `T` of the accepted run
(`ZK60.J.accept_trace`) and lands in `WinStS.EvStSJ` at the window prover `A`, log `wLog A`:

* IN-C (`stInCover`): `hdrLen = |Rt.hdr| + 4`, `m = 15`, `Pof = fun ch => Vi.bp (incCtx Vi.pub ch)`, `bgaOf = 0`,
  `Φ = sshΦIC … (jCsIOI … endpointClaim)`, `dg = sshDgI`, `e = eI`, `Λ = jcsi_ΛI …`; refused relation
  `jcsInRel … (jcXr … (wLog A) …)` with the token words decoded at `wLog A G`, under `CloseIn` at `wLog A G`.
* OUT-C (`stOutCover`): `hdrLen = hdrO`, `m = 2`, `Pof = fun _ => Vo.bp`, `bgaOf = OutcV.bga`,
  `Φ = sshΦO … hdrO …`, `dg = sshDgO`, `Λ = shd_ΛO … hdrO`; refused `jcsOutRel … b (jcXr … (wLog A) …)`, `b ≤ 1`.
* Named premises at `G`: `hops` (the window prover's stage operations are J's operations up to the stage's end and a
  tail: the closure lane's replay run equation at its prover), `hok` (`Link.StpOK` of them under the forest rule at the
  run key's offset), `hlab` (no rekey label), `hs0` (start inside the stage header), OUT-C's `hO`
  (`|Rt.preOps mS T blocks| + 2 = hdrO`) and `hgeomL` (OUT-C slot geometry within `L`); the per-outcome facts `hDV`,
  `hLV`, `hTV` over the window log (the same facts `RunPv.jcsp_inc_bound` keeps in its event: they need the stages'
  `A`/`H`/`M` opening soundness on J). Side event: none.
* For the closure lane's `InSat` / `OutSat`: the cover needs the refused relation at the window log `wLog A`. If
  `InSat` is stated at the four-cut log `jcLg4` (as `RunBlk4N`'s `εIn`), the transfer is `RunPv.jcsp_close_ext` /
  `jcsp_rel_ext` given the window log as `jcLg4 G ++ Rx` (a run-log equation of the closure lane's prover).

### Option (b) covers (W21)

`jwGood (k, rel) := ¬ evRel ∧ ¬ EvHlpJ … HGd`, `jwGood (k, lk) := ¬ (evLk ∧ ¬ EvHlpJ … HGd)`;
`relLk_good` gives `¬ evRel ∧ ¬ evLk` from the two (for the twin of `jrelD_of_good`). Covers: `rel` by `relHCover`
(`EvDefF` over `nR + nH` layers `fun i => if i < nR then DR i else DH (i - nR)`, event plug `WinCvR.defFPlug_ev`);
`lk` by `lkLCover` (`EvLkF`, event plug `WinCvR.lkFPlug_ev`). `EvHlpJ` is the `AccTJ` outcome with failing helper
start claims `HGd` (the `HGd` of `lkCover` / `jlk_bound`).

### The plug-in table, updated (supersedes session 7's Rel / Lk / stage rows)

| Kind | Plug-in structure (data) | Core lemmas | Cover (`hacc`) | Event plug (`hEv`) | Side event | Cap at J |
|---|---|---|---|---|---|---|
| M | `WinBF.IsBWin`, `mCs`, `mSk`, `maskEps`, `s = hdrLen + 8` | `bPlug_*` + `mFacts`, `mStab0` | `WinCv.mCover` | `WinBF.mFPlug_ev` | `JBlockM.EvXJ`, `JBlockM.extract_fail_jm` | `maskEps 34 23` (`Budget97.jcTot_eq`) |
| Sc | `IsBWin`, `csAt U (blockSchedXR4 ..)`, `scSk`, `s = hdrLen + 11` | `bPlug_*` + `scFacts` (dmax 5), `scStab0` | `WinCvS.scCover` | `WinCvS.scFPlug_ev` | none | `scEps 5` (`WinCapJ.jPk_dmax`) |
| Rel (+ helpers) | `WinBU.IsBUWin`, `n = nR + nH`, layers `fun i => if i < nR then DR i else DH (i - nR)` (at J `WinCapJ.w16r2RelH`: `nR = 4`, `nH = 1`), `s = hdrLen + 11` | `bUPlug_*` + `sqFacts` (emax 80), `sqStab0` | `WinCvH.relHCover` | `WinCvR.defFPlug_ev` | none | `(4 + 1)·scEps 80` (`w16r2RelH_dg`) |
| IO | `IsBUWin` at `n = 1`, `ioDefSchedJ` | as Rel | `WinCvR.ioCover` | `defFPlug_ev` | none | `scEps 1` |
| Lk (LogUp only) | `IsBWin`, `sqAt U [lkSqR ..]`, `s = hdrLen + 1` | `bPlug_*` + `sqFacts` | `WinCvH.lkLCover` | `WinCvR.lkFPlug_ev` | none | `scEps (|ι| + 2|π| + 2|image T|)` (lookup lists; symbolic) |
| IN-C | `WinStS.IsStSWin` at `kS = key`, IN-C data above | `stSPlug_round/_e/_stab/_cov` | `WinCvSt.stInCover` | `WinStS.stSPlug_ev` | none | `scEps emax`, `emax ≥ sshDgI`, `eI`, IN-C slot degrees |
| OUT-C | `IsStSWin` at `kS = key`, OUT-C data above | as IN-C | `WinCvSt.stOutCover` | `stSPlug_ev` | none | `scEps emax`, `emax ≥ sshDgO`, `e`, OUT-C slot degrees |

Per-root cap at J (`WinCapJ.sum_jbwCapJ`): `ε_F + ε_L + ε_M + scEps 5 + 5·scEps 80 + ε_Lk + scEps 1`. Sources: J's
blocks are W16R2 Shieldstral `export_u1` (`JRunInst.jPk`, `jPk_slots`: `W16R2.shieldSlots`, max degree 5); the four
relation layers `CoverW16Inst.w16r2DR P (BlockAlgInst.algSp …)` and the helper layer `w16r2DH P
(BlockW16U1Help.spHU1 …)` with escape counts 80 (`schedOf … (fun _ => 80)`; degrees `algSp_dg`, `helperU1_dg`;
instantiated in `RunBlkU1Doom`). Open: `ε_Lk` (the lookup lists' sizes at J), the stage `emax`s.

### Plan (next session)
1. If the closure lane needs it: the four-cut transfer wrapper (`stInCover` from `InSat` at `jcLg4`, via
   `jcsp_close_ext` / `jcsp_rel_ext`) once its prover's run-log equation is fixed.
2. `ε_Lk` at J: the lookup lists' sizes (`|ι|`, `|π|`, `|image T|`) at `export_u1`.
3. Stage caps: `emax` at IN-C / OUT-C from `sshDgI`, `shdP_eI`, `sshDgO` and the stage slot shapes.

## Session 9 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` (25dfa7377, Batch 31) and `claude/lean-j7-closure` (a3bf28d05,
KeysQ), both clean (merge commits 0dfed3472, d8327666f). No log entry asks this lane for the four-cut transfer wrapper
(item 4): not built.

### Gated pieces (session 9)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W23 `WinCapLS.lean`: `lkSqR_u1_e` (the `Lk` window's squeeze run at J's `export_u1` index types `SgIxU1`/`PrIxU1`/`TbIxU1`, any root header, reader, table and multiplicities: `e ≤ 2^26`, by `he_u1`), `lkSqR_u1_rbr` (its `Rbr`, `lkSqR_rbr` + `hN_u1`), `scEps_mono`, **`jLkCap`** `= scEps (2^26)` with `jLkCap_pos`, `jLkCap_lt_one`, **`sum_jbwCapJU1`**; `sshDgI_le2`, `sshDgO_le12`, **`stInC_he`** / **`stInC_hd`** (IN-C at `dg = sshDgI`, `e = shdP_eI`, J's installed `shdP_P0in …` by `InstJ.jcsj_inc_deg`: `emax = 2^19`), **`stOutC_he`** / **`stOutC_hd`** (OUT-C at `sshDgO`, `shdP_eO`, `shdU1_P0out …` by `jcsj_outc_deg`: `emax = 2^16`), `stCap_pos`, `stCap_lt_one`; fixture `lkN_u1_gt` (the lookups alone exceed `2^25`), failure `lkE_u1_not_2pow25` | a14028fba (+ a3a46a705) | j7w-g17 PASSED on a3a46a705, 4518 jobs, 323 witnesses, 1054 modules / 40,667 decls, standard axioms only, no warnings in the new file | cbf5ecc4aaccc65e6bbc37390db41c35b5138013f98da24f39e03c581267125e |

### The caps at J (items 1 and 2)

* `Lk`: J's assembly instantiates the lookup index types at W16R2's `export_u1` (`AsmJ`, `AsmJR`: `SgIxU1 PrIxU1
  TbIxU1`), whose sizes are Lean facts (`BlockW16U1LookBase.card_sgIxU1 = 5,767,168`, `card_prIxU1 = 14,565,376`,
  `card_tbIxU1 = 262,144`; `he_u1`: `N + 2|image T| ≤ 35,422,208 ≤ 2^26`). The `Lk` window (`WinBF.sqFacts` at
  `emax = 2^26`, `he := lkSqR_u1_e`, `hR := lkSqR_u1_rbr`) has cap `jLkCap = scEps (2^26)`. No missing fact; no Rust
  size cited.
* IN-C: `WinStS.stSPlug_round` at `emax = 2^19` with `he := stInC_he`, `hd := stInC_hd`; cap `scEps (2^19)`
  (`stSPlug_e`). The LogUp count `shdP_eI = 2^19` dominates (define `≤ 2`, slot degrees `≤ 4`).
* OUT-C: `emax = 2^16` with `stOutC_he`, `stOutC_hd`; cap `scEps (2^16)` (LogUp `shdP_eO = 2^16`; define `≤ 12`,
  slot degrees `≤ 5`).
* `hR` of the stage windows (the define draws' and LogUp's `Rbr` at `sshΦIC` / `jcsi_ΛI`, `sshΦO` / `shd_ΛO`) stays
  a named premise of `stSPlug_round`; the closure lane's `RunFSJ.jcsf_inc_defs_bound` / `jcsf_inc_lk_bound` and
  `RunFSO` prove the same escapes inside their bounds but export no `Rbr` lemma.

### FINDING 6 (item 3, STOPPED): the joint stage window's per-outcome facts are not jointly available

`WinStS.EvStSJ` (one window per stage, W13) needs all three per-reading facts `StgDefAtV` (`hDV`), `StgLkAtV` (`hLV`),
`StgTermAtV` (`hTV`) at once: the window state is the conjunction of every sub-protocol's state, so its end must have
every define draw, LogUp and every slot alive (`stDLS_ever` via `csW_end`). The closure lane's own derivation of these
facts (`Stages.ComposeI`, `ComposeO`, `PerInC`) shows they are only CONDITIONALLY available after the opening facts:
`hTV` from `StgTrueAtC` (openings) alone (`jcspi_inc_termAt`); `hDV` only when every slot STARTS true
(`jcspi_inc_defAt` needs `StgSlotStartAt`); `hLV` only when every define draw is alive at its start (`jcspi_inc_zero`
feeds SIC_QZC/TZC into `jcspi_inc_lkAt`). So in the cases "a slot is doomed at its start" and "a define draw is
doomed" the joint window's end state cannot be established, and `hDV`/`hLV` cannot be discharged as unconditional
cover premises; side-eventing only the opening failures does not close them. Options:
* (a) [recommended] side-event the whole stage term: for `.inl .inS`, `Xw := RunAcc ∧ CensusOK ∧ ¬ InSat` (the window
  event unused), bounded by the closure lane's gated `Stages.InstJ.jcsj_hIn` (`εInOpen + slot + define-draw + LogUp`,
  every stage number discharged at J's installed IN-C); `.inl .outS` by `jcsj_hOut`. No new Lean beyond a one-line
  cover in the closure lane's twin; the stage windows (`IsStSWin`) drop out of the chain sum.
* (b) three windows per stage (slot, define, LogUp), each needing only its own fact, with ComposeI's case split as the
  cover and the opening failure as `Xw` (`εInOpen`): needs `JStW` extended in the closure lane's file and three
  plug-ins per stage here (W11/W12's `IsStWin` also joins define + LogUp and would need splitting); several sessions.
* (c) keep the joint window and add the slot-start and define-alive failures as side events at `RunSl.jcsf_sl_bound` /
  `RunFSJ.jcsf_inc_defs_bound`: sound, but the window then covers only the LogUp case, so (a) is simpler at equal cost.

### The complete per-kind table (supersedes session 8's)

| Kind | Plug-in structure (data) | Core lemmas | Cover (`hacc`) | Event plug (`hEv`) | Side event + bound | Cap at J |
|---|---|---|---|---|---|---|
| M | `WinBF.IsBWin`, `mCs`, `mSk`, `maskEps`, `s = hdrLen + 8` | `bPlug_*` + `mFacts`, `mStab0` | `WinCv.mCover` | `WinBF.mFPlug_ev` | `JBlockM.EvXJ`, `JBlockM.extract_fail_jm` | `maskEps 34 23` (`Budget97.jcTot_eq`) |
| Sc | `IsBWin`, `csAt U (blockSchedXR4 ..)`, `scSk`, `s = hdrLen + 11` | `bPlug_*` + `scFacts` (dmax 5), `scStab0` | `WinCvS.scCover` | `WinCvS.scFPlug_ev` | none | `scEps 5` (`WinCapJ.jPk_dmax`) |
| Rel (+ helpers, option (b)) | `WinBU.IsBUWin`, `n = nR + nH` (at J `WinCapJ.w16r2RelH`, `4 + 1`), `s = hdrLen + 11` | `bUPlug_*` + `sqFacts` (emax 80), `sqStab0` | `WinCvH.relHCover` | `WinCvR.defFPlug_ev` | none | `5·scEps 80` (`w16r2RelH_dg`) |
| IO | `IsBUWin` at `n = 1`, `ioDefSchedJ` | as Rel | `WinCvR.ioCover` | `defFPlug_ev` | none | `scEps 1` |
| Lk (LogUp only) | `IsBWin`, `sqAt U [lkSqR ..]`, `s = hdrLen + 1` | `bPlug_*` + `sqFacts` (emax `2^26`: `WinCapLS.lkSqR_u1_e`, `lkSqR_u1_rbr`) | `WinCvH.lkLCover` | `WinCvR.lkFPlug_ev` | none | `jLkCap = scEps (2^26)` (`WinCapLS`) |
| IN-C | `WinStS.IsStSWin` at `kS = key` | `stSPlug_round` (`he`, `hd`: `WinCapLS.stInC_he`, `stInC_hd`; `hR` named), `_e/_stab/_cov` | `WinCvSt.stInCover` (premises `hDV`/`hLV`/`hTV` OPEN, FINDING 6) | `WinStS.stSPlug_ev` | under FINDING 6 (a): the whole term, `InstJ.jcsj_hIn` | `scEps (2^19)` |
| OUT-C | `IsStSWin` at `kS = key` | as IN-C (`stOutC_he`, `stOutC_hd`) | `WinCvSt.stOutCover` (as IN-C) | `stSPlug_ev` | under FINDING 6 (a): `InstJ.jcsj_hOut` | `scEps (2^16)` |

Per-root cap at J: `WinCapLS.sum_jbwCapJU1`: `ε_F + ε_L + ε_M + scEps 5 + 5·scEps 80 + scEps (2^26) + scEps 1`
(`ε_F`, `ε_L` the tower lanes'; `ε_M = maskEps 34 23`).

### What remains (window cores lane NOT complete)
1. FINDING 6: Neon's ruling on the stage windows. Under (a) the lane's stage part is done (the closure lane writes the
   one-line cover; nothing left here). Under (b) or (c): new stage plug-ins / covers in this lane.
2. The stage windows' `hR` (only if the stage windows stay in the chain sum, i.e. not under (a)).
3. The four-cut transfer wrapper only if the closure lane asks.
Every block-root kind (M, Sc, Rel + helpers, IO, Lk) is complete: plug-in, core, cover, event plug, side event, cap.

## Session 10 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` and `claude/lean-j7-closure` (SrcSkip), both clean (merge commits
7b5690462, 06c60e54b). Ruling on FINDING 6 (Neon 09:38:00Z): option (b'), a 3-schedule DISJUNCTIVE union window on the
existing stage root (`RelInst.JStW` unchanged), mirroring `WinBU.IsBUWin` at `n = 3`; option (a) refused.

### Gated pieces (session 10)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W24 `WinStU.lean`: `stUSx`, `stUSc` (schedule `0` = slots, `1` = define draws, `2` = LogUp; each `WinStS.stCs U (stUSx i) (stUSc i)`), `stUSx_mem`, `stUSc_mem`, `stUSc_win`, **`stUF_start`**, `StUSl`, `StUDf`, `StULk`, **`stUSl_ever`**, **`stUDf_ever`**, **`stULk_ever`**, **`IsStUWin`**, **`EvStUJ`**, **`stUPlug_round`**, **`stUPlug_e`** (`3·scEps emax`), **`stUPlug_stab`**, **`stUPlug_cov`**, **`stUPlug_ev`**, `stUWd`, `stUWd_is`, `stU_scEps_mul`, **`stUCap_lt_one`**, `stUCap_pos`; fixtures `stU_round3`, `stU_mem3`, `stU_lt_one3` (failure side `WinCs.c1_tau0_not`). W25 `WinCvStU.lean`: `StInOpenFail`, `StOutOpenFail`, **`stInUCover`**, **`stOutUCover`**. W26 `WinStR.lean`: **`stInC_hR`**, **`stOutC_hR`**, `stR_lk_mem`, `stR_def_mem` | 6193d46a9, b29d2ab56, 9512efc22 (+ f30efed57) | j7w-g18 PASSED on f30efed57, 4524 jobs, 329 witnesses, 1060 modules / 40,832 decls, standard axioms only, 0 warnings in the new files | 64142b74e49e80a1aa014f2ff4ded77a3efcf0853c45cf39c834c4fe7a50f3e8 |

### The union window (W24)

`IsStUWin` (data equations only): root = the stage root, range `csIn s0`, state `∃ i < 3, gSt … (stCs U (stUSx … i)
(stUSc … i) (Ap.bind (ret ∘ f))) …`, heads `liftF … (stpHeads 0 (opsStps (ops (f a))))` (as `IsStSWin`), error
`∑_{i<3} csE … (stCsSk U (stUSx … i) (stUSc … i)) (scEps emax) …`. Plug-in premises are exactly `IsStSWin`'s: `hR`, `he`,
`hd` (round), `hws`, `hwk`, `hΦ`, `hΛ`, `hF` (stability), and for `stUPlug_ev` `U² = 7`, `L < 2^64`, `81 ≤ L`, `hoff`,
`StgSame`, `hgt`, slot geometry within `L`, `hhost`, `hws`, `hwk`. `EvStUJ` = the trace's side conditions (as `EvStSJ`)
and ONE branch with only its own fact: `StUSl ∧ StgTermAtV`, or `StUDf ∧ StgDefAtV`, or `StULk ∧ StgLkAtV`, each branch
with its own reading (`∃ hdr core ch rs, StgRd … ∧ doom`). `stUPlug_ev`: every schedule is not escaped at the first `s0`
heads (`stUF_start`, no event needed), the branch's schedule is escaped at the end (`WinStS.stCsF_event` with
`stUSl_ever` / `stUDf_ever` / `stULk_ever`).

### The covers (W25), and one deviation from the ruling's wording

`stInUCover` / `stOutUCover` take `WinCvSt.stInCover`'s / `stOutCover`'s premises WITHOUT `hDV`, `hLV`, `hTV`, plus the
instance facts `ComposeI` / `ComposeO` add (IN-C: `3 < |slots|`, `hN`, `hN64`, `lt = 12`, `n0 ≤ |hdr| + 4 + 20`; OUT-C:
`7 < |slots|`, `hN`, `hN64`, `lt = 12`, `ltab = 12`, `O.llo = O.ldo = O.ltab = 12`, `n0 ≤ hdrO + 8`, and `hpos8 :
Rt.rootPos < hdrO + 8`, a positional fact `ComposeO` derives from `JRt.rootPos` and `jpre_length`). The case split is
`ComposeI` / `ComposeO`'s, at the window log `wLog A G` and the stage trace of `ops (A.run G)`; the reading and doom come
from `RunEp.jcsr_inc_doom_run_cl` / `RunRd.jcsr_outc_doom_run` at the window log (slot polynomial `jcsfF0`, so
`jcsf_doom2` leaves define or LogUp). Window data at J: IN-C slots `stgFstIC … S (jCsIOI … endpointClaim)` hosted by
`stgHostIn`; OUT-C slots `stgFstO … S (jCsIOO …)` hosted by `stgHostOut P0`.

Side event: `StInOpenFail` = `¬ (JcsOpenInOk ∧ StgTrueAtC)` (OUT-C: `¬ (JcsOpenOutOk ∧ StgTrueAt)`) at the window log
and trace. The ruling wrote `¬ StgTrueAtC` only; the opening facts themselves are needed too: the LogUp branch's sum
facts come from `JcsOpenInOk`'s `lsc` conjunct (`ComposeI.jcsci_inc_sum`, `hok.1.2.2`; OUT-C `jcsc_outc_sum`), and
OUT-C's `StgDefAtV` needs `StgMAt` = `hok.2.1` (`jcspd_outc_defAt`). For the closure lane: `¬ JcsOpenInOk` at the
window prover is the opening event bounded by `εInOpen` (`OpenEv.JcsOpenBndIn`, here at the window prover), and
`StgTrueAtC` given `JcsOpenInOk` is deterministic from the census (`PerInC.jcspi_inc_trueAtC`; `ComposeI` moves the
census's `B_in` half from `jcLg4` by `jcsci_hout`, which must be redone at the oracle replay).

### Caps (W24, W26)

`stUPlug_e`: `3·scEps emax`; at J IN-C `3·scEps (2^19)`, OUT-C `3·scEps (2^16)` (`stU_scEps_mul`: `= scEps (3·2^19)`,
`≤ scEps (2^26) = jLkCap < 1`; `stUCap_lt_one`, `stUCap_pos`). `stUPlug_round`'s premises at J: `he`, `hd` by
`WinCapLS.stInC_he` / `stInC_hd` (emax `2^19`) and `stOutC_he` / `stOutC_hd` (emax `2^16`), and `hR` by `WinStR.stInC_hR`
(define draws `ssh_inc_rbrC`, LogUp `jcsi_lu_rbr`, `e = shdP_eI`) / `stOutC_hR` (`ssh_outc_rbr`, `stgLkOut_rbr`,
`e = shdP_eO`).

### The complete per-kind table (supersedes session 9's IN-C / OUT-C rows)

| Kind | Plug-in structure (data) | Core lemmas | Cover (`hacc`) | Event plug (`hEv`) | Side event + bound | Cap at J |
|---|---|---|---|---|---|---|
| M | `WinBF.IsBWin`, `mCs`, `mSk`, `maskEps`, `s = hdrLen + 8` | `bPlug_*` + `mFacts`, `mStab0` | `WinCv.mCover` | `WinBF.mFPlug_ev` | `JBlockM.EvXJ`, `JBlockM.extract_fail_jm` | `maskEps 34 23` |
| Sc | `IsBWin`, `csAt U (blockSchedXR4 ..)`, `scSk`, `s = hdrLen + 11` | `bPlug_*` + `scFacts` (dmax 5), `scStab0` | `WinCvS.scCover` | `WinCvS.scFPlug_ev` | none | `scEps 5` |
| Rel (+ helpers) | `WinBU.IsBUWin`, `n = 4 + 1`, `s = hdrLen + 11` | `bUPlug_*` + `sqFacts` (emax 80), `sqStab0` | `WinCvH.relHCover` | `WinCvR.defFPlug_ev` | none | `5·scEps 80` |
| IO | `IsBUWin` at `n = 1`, `ioDefSchedJ` | as Rel | `WinCvR.ioCover` | `defFPlug_ev` | none | `scEps 1` |
| Lk (LogUp only) | `IsBWin`, `sqAt U [lkSqR ..]`, `s = hdrLen + 1` | `bPlug_*` + `sqFacts` (emax `2^26`) | `WinCvH.lkLCover` | `WinCvR.lkFPlug_ev` | none | `jLkCap = scEps (2^26)` |
| IN-C | `WinStU.IsStUWin` (3 schedules) at `kS = key`, slots `stgFstIC … S`, hosting `stgHostIn` | `stUPlug_round` (`he`/`hd` `WinCapLS.stInC_*`, `hR` `WinStR.stInC_hR`), `_e/_stab/_cov` | `WinCvStU.stInUCover` | `WinStU.stUPlug_ev` | `StInOpenFail` (closure lane: `εInOpen` + census at the oracle replay) | `3·scEps (2^19)` |
| OUT-C | `IsStUWin` at `kS = key`, slots `stgFstO … S`, hosting `stgHostOut P0` | as IN-C (`stOutC_*`, `stOutC_hR`) | `WinCvStU.stOutUCover` | `stUPlug_ev` | `StOutOpenFail` (`εOutOpen` + census) | `3·scEps (2^16)` |

Per-root caps at J: block roots `WinCapLS.sum_jbwCapJU1`; stage roots `3·scEps (2^19)` (IN-C) and `3·scEps (2^16)`
(OUT-C). `WinStS.IsStSWin` / `EvStSJ` and `WinCvSt.stInCover` / `stOutCover` are superseded for the stage windows.

### FINDING 7 (STOPPED): one common start cannot serve LogUp and the define draws / slots of a stage at J

The union window (like the joint windows `WinStP.IsStWin` / `WinStS.IsStSWin` before it) has ONE start `s0` for all
schedules, and its plug-in needs, at that `s0`: every window after `s0` (`hws`, `hwk`) and the stability premises
`VwLoc s0` of `Φ`, `Λ`, `F` (`stUPlug_stab`, from `WinSt.stDL_stab0` / `WinStS.stSl_stab0`). At J's stage data these are
not jointly dischargeable:
* LogUp's window starts at the head: `(stgLkSqV m hdrLen e ..).a = hdrLen + 4` (`WinSt.stLk_h12`: the state is read at
  `τ.take (hdrLen + 4)`), so `hws` needs `s0 < hdrLen + 4`; the closure lane's LogUp bounds use `s = hdrLen + 1`
  (`RunFSJ.jcsf_inc_lk_bound`, `RunFSO.jcsf_outc_lk_bound`);
* the define polynomials read the head's claims: `RunFSJ.jcsf_vwLoc_ΦIC` / `RunFSO.jcsf_vwLoc_ΦO` give `VwLoc n Φ` only
  for `hdrLen + 4 + m < n` (`vwLoc_stgCsv`; IN-C `m = 15`: `n ≥ hdrLen + 20`, OUT-C `m = 2`: `n ≥ hdrLen + 7`); the
  closure lane's define bounds use `s = hdrLen + 20` / `hdrLen + 8`, the slot bounds `hdrLen + 4 + (7 + 15)` /
  `hdrLen + (7 + 2)` (the slot polynomial `F` reads the IO claims, `jcsci_vwLoc_FstIC` / `jcsc_vwLoc_FstO`).
No `s0` meets both; below `hdrLen + 4 + m` the define polynomial reads view positions whose log entries the stability
step does not fix, so `VwLoc s0 Φ` is not expected to hold there. (The block roots already separate these: `Lk` at
`s = hdrLen + 1`, `Rel` at `s = hdrLen + 11`, FINDING 5.) The W24-W26 lemmas are sound and generic; only the
instantiation of ONE `IsStUWin` per stage at J is blocked. Options:
* (a) [recommended] two windows per stage: the LogUp window (`IsStUWin`'s pattern at the one schedule `[stgLkSqV ..]`,
  `s = hdrLen + 1`) and the slots + define union window (two schedules, common `s` with `hdrLen + 4 + m < s` below every
  define and slot window, e.g. IN-C `hdrLen + 4 + (7 + 15)` if it is below the first define window, else the define
  bound's `hdrLen + 20` with the slots' locality re-checked); `JStW` grows by two windows (the closure lane's twin, as
  for FINDING 5); the covers here split unchanged (the LogUp branch lands in the LogUp window); about one session here.
* (b) side-event the stage LogUp branch (`StULk ∧ StgLkAtV` at the window prover) by the closure lane's
  `jcsf_inc_lk_bound` / `jcsf_outc_lk_bound` (a per-query `q·shdP_e/|K|` term per stage plus collision terms) and keep
  one stage window with two schedules (slots, define draws); smallest change here (drop schedule `2`), but a q-linear
  term per stage.
* (c) per-schedule starts inside one window (`∃ i, gSt s_i …`, window start `min s_i`): needs new generic window lemmas
  for chains shorter than a schedule's own guard, and the later schedules' stability on window chains between the two
  starts is not established (a step crossing `s_i` reads log entries outside the chain's queries); a spike first.

### What remains

1. FINDING 7's ruling; then the stage windows' instantiation at J under the chosen option (plug-in data and the
   positional premises `s`, `hws`, `hwk`, `VwLoc s` of `Φ`, `Λ`, `F`).
2. The closure lane (not this lane's files): the stage side events' bounds at the window prover and the oracle replay
   (`¬ JcsOpenInOk` by `εInOpen`; `StgTrueAtC` from the census, `jcspi_inc_trueAtC` / `jcspd_outc_trueAt` with the
   `B_in` / `B_out` half moved to the window log); OUT-C's `hpos8`, `hn0`, `hO`.
Every block-root kind (M, Sc, Rel + helpers, IO, Lk) remains complete; for IN-C / OUT-C the cover, event plug, side
event, round bound `hR`, `he`, `hd` and caps are done, the window's start is open (FINDING 7). The lane is NOT complete.

## Session 11 (2026-12-05)

Setup: merged `origin/perf/zk-batch-optimizations` and `claude/lean-j7-closure` (TermPos), both clean (merge commits
cd32aea47, a0c0ca690). Ruling on FINDING 7 (Neon 10:00:00Z): option (a), two windows per stage: a stage LogUp window at
`s = hdrLen + 1` and a 2-schedule [slots, define draws] union window at `hdrLen + 20` (IN-C) / `hdrLen + 8` (OUT-C); the
closure lane's `JStW` twin grows 2 -> 4 stage windows (185 -> 187 in all).

### Gated pieces (session 11)

| Piece | Commit (+ root import) | Gate | Output SHA-256 |
|---|---|---|---|
| W27 `WinStL.lean`: `lkSx`, `sdSx`, `sdSc`, `sdSx_mem`, `sdSc_mem`, `sdSc_win`; **`IsStLkWin`**, **`EvStLkJ`**, **`stLkPlug_round`**, `stLkPlug_e` (`scEps emax`), **`stLkPlug_stab`** (`VwLoc s0 Λ` only), `stLkPlug_cov`, **`stLkPlug_ev`**; **`IsStSDWin`**, **`EvStSDJ`**, **`stSDPlug_round`**, `stSDPlug_e` (`2·scEps emax`), **`stSDPlug_stab`** (`VwLoc s0` of `Φ`, `F` only), `stSDPlug_cov`, **`stSDPlug_ev`**; `stLkWd(_is)`, `stSDWd(_is)`; fixtures `stSD_round2`, `stSD_mem2`, `stSD_lt_one2` (failure side `WinCs.c1_tau0_not`). W28 `WinCvStL.lean`: `stRd_len`, `stSplit_good`, **`evStU_split`**, **`stInSCover`**, **`stInSDCover`**, **`stOutSCover`**; fixture `stSplit_fail`. W29 `WinStJ.lean`: `stLk_ws`, `stDef_ws`, `stDef_wk`, `stNoCommon_in`, `stNoCommon_out`, `vwLoc_FstIC_at`, `vwLoc_FstO_at`, `stIn_rootPos`, **`stInLk_hΛ`**, **`stOutLk_hΛ`**, **`stInSD_hΦ`**, **`stInSD_hF`**, **`stOutSD_hΦ`**, **`stOutSD_hF`**, **`stInLk_hR`**, `stInLk_he`, **`stOutLk_hR`**, `stOutLk_he`, **`stInSD_hR`**, **`stOutSD_hR`**, `stInSD_he`, `stOutSD_he`, `stInSD_hd`, `stOutSD_hd`, `stJ_scEps_pos`, **`stJCap_lt_one`**, `stJCap_pos`, **`stJStage_lt_one`** | 28d64e1fc, 634dcf74d, 4feffa1da (+ ca9fde18b) | j7w-g19 PASSED on ca9fde18b, 4539 jobs, 344 witnesses, 1075 modules / 41,154 decls, standard axioms only, 0 warnings in the new files | daa03654b836a95071655320b18331a49b88952c877d1d638e9ebb050844f660 |
| W28b `WinCvStL.lean`: **`stOutSDCover`** (OUT-C's `sd` window cover) | 869a228e2 | j7w-g20 PASSED on 869a228e2, 4539 jobs, 344 witnesses, 1075 modules / 41,155 decls, standard axioms only, 0 warnings in the new files | b010b91c8afc8d9e444638ead70b1abd5a943bb89abf8eabdef406d5afb0f948 |

### The two windows per stage (W27)

* **LogUp window** `IsStLkWin`: root = the stage root, range `csIn s0`, state `gSt … (stCs U [stgLkSqV m hdrLen e … Λ] [] …)`,
  error `csE … (scEps emax)`. Plug-in premises: `hR` (`SqX.Rbr` of the LogUp run), `e ≤ emax` (round); `VwLoc s0 Λ`,
  `s0 < hdrLen + 4` (stability, event). Event `EvStLkJ`: the trace's side conditions, `s0 ≤ |ops|`, `StULk ∧ StgLkAtV`.
* **Slots + define union window** `IsStSDWin`: state `∃ i < 2, gSt … (stCs U (sdSx … i) (sdSc … i) …)` (schedule `0` the
  slots `stSch …`, schedule `1` the define draws `stgDefsV …`), error `∑_{i<2} csE … (scEps emax)`. Plug-in premises:
  the define draws' `hR`, `he`, the slot degrees `hd` (round); `VwLoc s0` of `Φ` and `F`, `hws` (define windows after
  `s0`), `hwk` (slot windows after `s0`) (stability, event); as `WinStU.stUPlug_ev`: `U² = 7`, `L < 2^64`, `81 ≤ L`,
  `hoff`, `StgSame`, `hgt`, slot geometry within `L`, `hhost`. Event `EvStSDJ`: side conditions, `s0 ≤ |ops|`,
  `StUSl ∧ StgTermAtV` or `StUDf ∧ StgDefAtV`.

### The split covers (W28)

`evStU_split`: W24's `EvStUJ` at any start is `EvStSDJ` at any `s1 ≤ hdrLen + (7 + m)` or `EvStLkJ` at any
`s2 ≤ hdrLen + (7 + m)` (the length side condition from the branch's own reading, `stRd_len`). `stInSCover` /
`stOutSCover` = `WinCvStU.stInUCover` / `stOutUCover` at the start `0` (their `hs0` by `Nat.zero_le`), then the split;
premises exactly W25's without `s0`/`hs0`, plus `s1`, `s2` bounded by `hdrLen + (7 + m)` (IN-C `|hdr| + 4 + (7 + 15)`,
OUT-C `hdrO + (7 + 2)`). For the closure lane's `JStW` twin (`Ref` the refused stage relation):
`jwGood (stage, sd) := ¬ (Ref ∧ ¬ EvStLkJ)`, `jwGood (stage, lk) := ¬ (Ref ∧ EvStLkJ)`; `stSplit_good` gives `¬ Ref`
from both; `hacc (sd)` = `stInSDCover` / `stOutSDCover` with `Xw (sd)` = the
opening failure; `hacc (lk)`: `Ref ∧ EvStLkJ → EvStLkJ`, `Xw (lk)` = `False`. The opening failure is charged once per
stage (on the `sd` window).

### At J (W29)

| Window | Start `s` | `hws`/`hwk` | `VwLoc s` | `hR` | `he`/`hd` (`emax`) | Cap |
|---|---|---|---|---|---|---|
| IN-C LogUp (`H = |hdr| + 4`, `pos = Rt.rootPos`) | `H + 1` | `stLk_ws` | `stInLk_hΛ` (`pos < H + 1`: `stIn_rootPos.1`) | `stInLk_hR` | `stInLk_he` (`2^19`) | `scEps (2^19)` |
| IN-C slots + define | `H + 20` | `stDef_ws`, `stDef_wk` (`H + 20 < H + 22`) | `stInSD_hΦ`, `stInSD_hF` (`pos < H + 20`: `stIn_rootPos.2`; `n0 ≤ H + 20` = W25's `hn0`) | `stInSD_hR` | `stInSD_he`, `stInSD_hd` (`4`) | `2·scEps 4` |
| OUT-C LogUp (`H = hdrO`) | `H + 1` | `stLk_ws` | `stOutLk_hΛ` | `stOutLk_hR` | `stOutLk_he` (`2^16`) | `scEps (2^16)` |
| OUT-C slots + define | `H + 8` | `stDef_ws`, `stDef_wk` (`H + 8 < H + 9`) | `stOutSD_hΦ`, `stOutSD_hF` (`hpos8`, `hn0`, as W25) | `stOutSD_hR` | `stOutSD_he`, `stOutSD_hd` (`12`) | `2·scEps 12` |

Caps: `stJCap_lt_one`, `stJCap_pos`; per stage `scEps (2^19) + 2·scEps 4 < 1`, `scEps (2^16) + 2·scEps 12 < 1`
(`stJStage_lt_one`). `stNoCommon_in` / `stNoCommon_out` record FINDING 7 (no `s` with `s < H + 4` and `H + 4 + m < s`).

### The complete per-kind table (supersedes session 10's)

| Kind | Plug-in structure (data) | Core lemmas | Cover (`hacc`) | Event plug (`hEv`) | Side event + bound | Cap at J |
|---|---|---|---|---|---|---|
| M | `WinBF.IsBWin`, `mCs`, `mSk`, `maskEps`, `s = hdrLen + 8` | `bPlug_*` + `mFacts`, `mStab0` | `WinCv.mCover` | `WinBF.mFPlug_ev` | `JBlockM.EvXJ`, `JBlockM.extract_fail_jm` | `maskEps 34 23` |
| Sc | `IsBWin`, `csAt U (blockSchedXR4 ..)`, `scSk`, `s = hdrLen + 11` | `bPlug_*` + `scFacts` (dmax 5), `scStab0` | `WinCvS.scCover` | `WinCvS.scFPlug_ev` | none | `scEps 5` |
| Rel (+ helpers) | `WinBU.IsBUWin`, `n = 4 + 1`, `s = hdrLen + 11` | `bUPlug_*` + `sqFacts` (emax 80), `sqStab0` | `WinCvH.relHCover` | `WinCvR.defFPlug_ev` | none | `5·scEps 80` |
| IO | `IsBUWin` at `n = 1`, `ioDefSchedJ` | as Rel | `WinCvR.ioCover` | `defFPlug_ev` | none | `scEps 1` |
| Lk (LogUp only) | `IsBWin`, `sqAt U [lkSqR ..]`, `s = hdrLen + 1` | `bPlug_*` + `sqFacts` (emax `2^26`) | `WinCvH.lkLCover` | `WinCvR.lkFPlug_ev` | none | `jLkCap = scEps (2^26)` |
| IN-C LogUp | `WinStL.IsStLkWin`, `s = H + 1` | `stLkPlug_*` (`WinStJ.stInLk_hR`, `stInLk_he`, `stInLk_hΛ`, `stLk_ws`) | `Ref ∧ EvStLkJ → EvStLkJ` | `WinStL.stLkPlug_ev` | none | `scEps (2^19)` |
| IN-C slots + define | `WinStL.IsStSDWin`, `s = H + 20`, slots `stgFstIC …`, hosting `stgHostIn` | `stSDPlug_*` (`stInSD_hR`, `_he`, `_hd`, `_hΦ`, `_hF`, `stDef_ws`, `stDef_wk`) | `WinCvStL.stInSDCover` | `WinStL.stSDPlug_ev` | `StInOpenFail` (closure lane: `JcsOpenBndIn` + census at the oracle replay) | `2·scEps 4` |
| OUT-C LogUp | `IsStLkWin`, `s = H + 1` | `stLkPlug_*` (`stOutLk_hR`, `_he`, `_hΛ`) | `Ref ∧ EvStLkJ → EvStLkJ` | `stLkPlug_ev` | none | `scEps (2^16)` |
| OUT-C slots + define | `IsStSDWin`, `s = H + 8`, slots `stgFstO …`, hosting `stgHostOut P0` | `stSDPlug_*` (`stOutSD_*`) | `WinCvStL.stOutSDCover` | `stSDPlug_ev` | `StOutOpenFail` (`JcsOpenBndOut` + census) | `2·scEps 12` |

Per-root caps at J: block roots `WinCapLS.sum_jbwCapJU1`; stage roots IN-C `scEps (2^19) + 2·scEps 4`, OUT-C
`scEps (2^16) + 2·scEps 12`. Superseded for the stage windows: `WinStU.IsStUWin` (one start cannot serve both, FINDING 7),
`WinStS.IsStSWin`, `WinStP.IsStWin`.

### What remains

Window cores lane complete: every window kind (M, Sc, Rel + helpers, IO, Lk; IN-C LogUp, IN-C slots + define, OUT-C
LogUp, OUT-C slots + define) has its plug-in, core lemmas, cover, event plug, side event and cap at J. Not this lane's
files (the closure lane): the `JStW` twin (4 stage windows), the stage side events' bound (`JcsOpenBndIn/Out` at the
oracle replay with `StgTrueAtC` re-derived from the census), OUT-C's `hpos8`, `hn0`, `hO`, and the instance facts the
covers name (as W25).
