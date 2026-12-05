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
