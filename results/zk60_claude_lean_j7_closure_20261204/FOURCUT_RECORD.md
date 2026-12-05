# D102 step 7, lane J7 closure: the FOUR-CUT LAYER (record)

Ruling: coordinator 2026-12-05T01:59:00Z, item 1, Option (1) (finding of 01:53:08Z). Branch `claude/lean-j7-fourcut`,
base `bd6a2d977`, main line merged at `74cf80cb0`. Owned: `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/FourCut.lean`,
`FourCut/*.lean`, this record. `JRunSound.lean`, `JRunChain.lean`, `JBlockRel.lean`, `Blocks.lean` untouched.

## The problem
J's per-block readings (`BlkInst.F`, `.csX`, `JcBlk.Xc`) are typed `Cuts3 L → RootsO → …`: they see the prover's log
cut at the block's three roots only. `cutAt` is the log BEFORE the first absorb of a root; an adversary that absorbs a
block root before anything about J's matrix makes that cut too short (fixture `Base.fc_blockcut`: empty), so no
three-cut reading returns J's matrix for every adversary (`Base.fc_counter`). `hXs`, `hcsIO` (via `withIO`) and `F` at
slots 21/22 (via `SlotEval`) all fail for that adversary.

## Design (as built)
* The fourth cut: `jr4 jpos A G = opAbs (A.run G).1.1 jpos` (the bytes the block header's operation `jpos` absorbs:
  J's root, at `|hdr| + 1` in the run's header) and `cut4 … jpos A G = cutO absOfC (jr4 …) (A.runLog G).2`.
* `BlkInst4` = `BlkInst` + `jpos`, with `F4`, `csX4` taking `(Cuts3 L) (fourth cut) (root bytes) (RootsO)`; `msX` and
  `xtE` stay three-cut (M and the block's own extraction do not read J's matrix). `.at c4 jr : BlkInst` fixes the cut;
  `.atG … G` reads it off `G`; `.base` for the predicates that read neither `F` nor `csX`.
* The fixed-cut trick, made precise: it is valid POINTWISE at the sub-protocol level, not on probability theorems as
  black boxes. A sub-protocol state (`SqX.St Lg hdr`, `SlotX.stmt Lg τ`) reads the log and the header/trace, so the
  fourth cut and the root bytes are functions of the state's own arguments; at those values the state IS the existing
  three-cut one. Round conditions, stability and the event lemmas then follow from the existing ones plus ONE new
  stability lemma, `Base.cut4_stable` (`cutO_stable` at entry `jpos < hdrLen + 11`, i.e. inside the frozen header).

## Proved (all only `propext`, `Classical.choice`, `Quot.sound`)
| module | what |
|---|---|
| `FourCut/Base.lean` | `opAbs`, `absAt_opTrace_eq`, `absAt_append_left4`, `opAbs_append_left`, `jr4`, `cut4`, **`cut4_stable`**, `BlkInst4` (+`.at`, `.atG`, `.base`), `AccTJ4`, **`jrel_bound4`**, **`jlk_bound4`** (existing FS layer with pointwise covers: their schedules read three cuts only; the fourth cut enters through `AccTJ4` in the per-outcome premises). Fixtures `fc_blockcut`, `fc_cut4`, `fc_counter`. |
| `FourCut/Def.lean` | `Φ4At`, `Gd4At`, `defSqJ4` (+`_St`, `_rbr`, **`_stab`**), `DefWinJ4`, `defWinJ4_event`, **`jblock_defines_fs_knowledge_pos4`** (same bound as the three-cut theorem), `ioPhi4`, `ioGd4`, **`jio_bound4`**, **`jio_bound_run4`** (same term as `jio_bound`; added premise `hjpos : jpos < hdrLen`, a deterministic instance fact). Fixture `jdef4_oneSlot_lt_one` (bound `≤ 2^-61` at every `q ≤ 2^64`). |
| `FourCut/Sc.lean` | `F4At`, `blockSlotXR4`, `blockSchedXR4` (+ counts), `slotsWin_congr`, `slotPre_blockOpsR_hdr`, `blockWinXR4_slotsWin`, **`block_sumchecks_fs_knowledge_posR4`**, **`jblock_terminal_knowledge_pos4`**, **`jsc_bound4`** (= `jc_evSc_bound`'s term at the four-cut instance). Fixture `jsc4_oneSlot_lt_one`. |
| `FourCut/Run.lean` | **`jrun_knowledge4`**: `jrun_knowledge` for `BlkInst4` blocks, events reading `F`/`csX` at `atG`, the rest at `base`; same bound. |

`jM_bound` needs no wrapper (`msX` is three-cut; `evM` at `base`). `evFirst` at `atG` reads `csX` only through
`TowerTrue` (the `.a`/`.h` claims): with `csX4 = withIO`-style on `.inp`/`.out` only, it equals the three-cut event of
the tower lane (to state when the endpoint is assembled).

## Commits and gates
* `b63347f6b` Base + Def; `8ae8065d6` root imports only. Gate j7f-g1: zk lean PASSED (67 owned typed witnesses; AXIOMS
  OK 798 modules / 34,300 declarations), output SHA-256 `230e41f026e4cebaaa7a72eca16c9e2b7d50edd5c742cb53bca924a27953490b`.
* `9af3aeb29` Sc + Run; `011521de9` root imports only. Gate j7f-g2: zk lean PASSED (69 owned typed witnesses; AXIOMS
  OK 800 modules / 34,320 declarations, only the three standard axioms; advisory skipped), output SHA-256
  `9b48d3ca7c6e29a2a1960ef52648fde23c2d6d7fb1cc0f5f340ee67cf8575f84`.
* Name scan: every new name once (renamed `absAt_append_left4`, `slotPre_blockOpsR_hdr` to avoid existing names).

## Fixtures and their limits
* `fc_counter` (Base, Run): concrete logs over `ℕ`, block root absorbed first: block cut empty for both data, fourth
  cut returns each log's data; no three-cut reading returns both. This is the old counterexample, closed.
* `jdef4_oneSlot_lt_one`, `jsc4_oneSlot_lt_one`: the new four-cut FS theorems applied to a non-empty one-slot schedule
  (`oneSlotP`), bound evaluated `≤ 2^-61 < 1` for any `q ≤ 2^64` prover. NOT a member of the bad event at an installed
  J block (no installed `BlkInst4` exists yet; same limit Astra noted for C2).
* `jrel_bound4`, `jlk_bound4`, `jio_bound4` reuse existing bounds unchanged; no separate evaluated fixture beyond the
  define-layer one above (their terms are `rel_of_definesJ_pos`/`lk_of_logupJ_pos`'s, already evaluated in J6).

## Session 2: the common log prefix and the endpoint
| module | what |
|---|---|
| `FourCut/Pfx.lean` | `runOps_key4`, `jOpsOC_append4` (replaying `a ++ b` = replaying `a`, then `b`), `absOfC_absorbMsg4`, `jOpsOC_bind_mem` (`bind_root` asks its root absorb, `99 ≤ L`); `jcPreR` (the replay up to and including `bind_root`, no block index) and `jcLg4` (the adversary's log, then `jcPreR`'s); **`jcRep_log_pre`** (every block's replay log starts with `jcPreR`'s, for every `k`, no trace needed); **`jcPreR_mem`** (`jcPreR`'s log holds a query reading as an absorb of the decoded root); `opAbs_preOps`, **`jr4_trace`** (on every trace `jr4 (|hdr| + 1) = some T.root`); **`cut4_trace`** (on every trace, block `k`'s fourth cut = the cut of `jcLg4 G` at J's root, for every `k`; `cutAt_append`); **`jcXr_four`** (`hXs` at the fourth cut: `xJ (cut4 …) (jr4 …) = jcXr xJ absOfC jcLg4 …`); `withIO4`, `xc4J`, **`withIO4_hcsIO`**, **`jcHcsIO4`** (`jrun_knowledge4`'s `hcsIO` on every accepted run). Fixtures `pf_common` (for every extension the fourth cut of `fcLog d ++ ext` is `[(0,7),(2,d)]`, the block cut `[]`), failure fixture `pf_needs_root` (a common log without J's root absorb: two extensions give different cuts). |
| `FourCut/End.lean` | `JcBlk4` (block `k`'s deterministic facts at the four-cut instance), its terms `eSc`, `eRel`, `eLk`, `eIO` (`jcEpsDef`, as `JcBlk`'s), `jcX4`, **`jrun_knowledge_4c`**: `jrun_knowledge4` at J's replayed blocks with `hcsIO`, `hSc`, `hRel`, `hLk`, `hIO` (its `hXs4` by `jcXr_four`) and the query bounds (`qa + (1 + (|hdr| + ((2 + inLen) + Σ_{j<k} qb j)))`) DISCHARGED. |

Added premises (named): `99 ≤ L` (the root absorb's hash input fits a query; J's `L ≥ 2^20`); `hjpos : ∀ k, (bi k).jpos =
|hdr| + 1` and `hcs : (bi k).csX4 = withIO4 … (xc4J xJ)` (construction equations, `rfl` for the constructed `bi`);
the replay's component equations as in `jcRep_run`. Still premises of `jrun_knowledge_4c` (as in `jrun_knowledge4`):
`hBr`, `hJ`, `hIn`, `hOut`, `hFirst`, `hLater`, `hM`, `hdec`, `hblk`; the matrix the conclusion reads is `jcX4` (the run's
reading at the common log `jcLg4`), which the census/stage lanes must take as their `X`.
Limit of the fixtures: `pf_common` is over `ℕ` logs (Base's `fcLog`), the abstract form of `cut4_trace`'s step; no
installed `JcBlk4`/`BlkInst4` exists, so no fixture is a member of an installed block's bad event.

Commits and gates (session 2): main merged (fast-forward to `f750a7dda`). `0048fa9f0` Pfx; `9a921d76d` root import only.
Gate j7f-g3: zk lean PASSED (87 owned typed witnesses; AXIOMS OK 818 modules / 35,035 declarations), output SHA-256
`1024cf07152d20c31ec3e20e9b5ffb44c3e99f1b347ff9fd3ca45a303ce25503`. `7c1b35467` End; `18b7958d1` root import only.
Gate j7f-g4: zk lean PASSED (88 owned typed witnesses; AXIOMS OK 819 modules / 35,106 declarations, only the three
standard axioms; advisory skipped), output SHA-256 `0d19926662642161a26aa45af688b58d009ca73ea9b8336e626d8f0eed2622c8`.
Name scan: every new name once.

## Remaining after session 2
1. **The matrix the other premises read**: `jrun_knowledge_4c`'s census, stage and chaining premises read `jcX4`
   (`jcXr` with `absOf := absOfC (chainEncB …)`, `Lg := jcLg4 …`). The lanes that discharge `hJ`/`hFirstJ` (J's
   opening), `hIn`, `hOut` must take that reading (their `Lg` is free, so this is an instantiation, to check there).
2. `evFirst` at `atG` = the tower lane's three-cut event when `csX4` changes only `.inp`/`.out` (`withIO4`): state and
   prove the equation when the tower endpoint is joined.
3. An installed `BlkInst4` (the closure lane's `bi` with `jpos := |hdr| + 1`, `csX4 := withIO4 …`) and its `JcBlk4`
   (the four-cut versions of `JcBlk`'s fields), to join `jrun_knowledge_4c` with `jrun_knowledge_rep`'s
   `hblk`/`hdec` discharges (R2c, `jcBlkRep_det`) into one endpoint.

## Remaining (first session's plan; items 1-3 done in session 2)
1. **hcsIO/hXs from the common log prefix** (the ruling's last item). With `bi k .A = jcProver Adv (rep k)`
   (`Adv.lean`), the block log is `Adv's log ++ replay's log` (`jcProver_log`); the replay `jcRep` (Replay.lean) is,
   for every `k`, the same computation up to and including `bind_root` (fresh transcript, header ops, segment-0
   decode, `bind_root`'s two absorbs). Needed: (a) `jr4 jpos (bi k).A G = some T.root` on traces (from `jcRep_run`:
   the output's header is `Rt.preOps … k`, whose operation `jpos = |hdr| + 1` is `bind_root`'s root absorb);
   (b) a common prefix `Lc G` of every block's log containing the root's first absorb or ending at it
   (`cutAt_append` / `cutO` of a prefix with the first occurrence), so `cut4 … (bi k).A G = cutO absOf (some T.root)
   (Lc G)` for every `k`; then `Xc4 := xJ` of the fourth cut gives `hXs4` with `X := jcXr`-style reading at `Lc G`.
   Watch: `cutAt` is the log BEFORE the absorb; if the adversary absorbs J's root bytes itself, the cut is inside
   Adv's log (still common to every `k`).
2. `withIO4` (IO semantics from `Xc4` at the fourth cut) and its `hcsIO4` lemma; `evFirst` at `atG` = the tower lane's
   three-cut event when `csX4` only changes `.inp`/`.out`.
3. The additive endpoint `jrun_knowledge_4c` = `jrun_knowledge4` with `hSc`, `hRel`, `hLk`, `hIO` discharged by the
   four wrappers and `hcsIO` by item 1 (a `JcBlk4` bundling the four-cut facts, as `JcBlk` does).
