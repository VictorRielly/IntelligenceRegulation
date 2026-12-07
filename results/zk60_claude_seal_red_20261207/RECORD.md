# Seal lane, reduction (D108): record

Branch `claude/seal-red`, base `aafaeb40c`. Brief: discharge `hStmtReduce`, `hExtractSound` and the free fields of
`JDeployedConfig` in `JPrivacy/JDeployedSeal.lean`'s `jDeployed_sealed_d105`. The audit is
`results/zk60_claude_seal_audit_20261207/README.md`.

## Proved (gated)

`formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/QRangeJ.lean`
- `rhsJ_CBSegL_le_q100`: the right-hand side of J's run bound is at most `qa * 2^-100 + 2^-95` for every `qa < 2^100`.
  The only verifier-side premise is `bV + nV + 1 <= 2^63`. The guess term is taken in the form `guessJ_prob_le`
  proves, `T (T + 1) / |Dig|`.
- `digDiv_le_units` and `sq_le_units_q100` are the helper inequalities.
- Non-vacuity: at `qa = 2^70` the old `hq64` fails (`fx_old_fails`) while the new lemma applies, and its bound is
  strictly below 1 (`fx_bound_lt_one`). Failure fixture: at `qa = 2^100` the bound is at least 1 (`fx_q100_tight`).

## Findings

### 1. `hStmtReduce`: query range (settled) and adaptive statement (open)

**(a) The query range does not need to change.** `hq64 : qa + bV + nV + 1 <= 2^64` has exactly two consumers in the
chain (`FinJ4F.lean:847/1768`, `Stages/KnowJF.lean:925`):
- the two collision terms inside `rhsJ_CBSegL_le`;
- the guess term's `T <= 2^64` arithmetic (`hXgB`).

No window analysis reads it. `rhsJ_CBSegL_le_q100` absorbs all three quadratic terms into the per-query slack
(`2^28 - 41545240` units). The next step is mechanical: copy `jrun_JH4F_d105` and `KnowJF`'s closed theorem into new
files, replacing `hq64` with `qa < 2^100` and `bV + nV + 1 <= 2^63`, and swapping the final arithmetic step.
Nothing here needs Victor.

**(b) The adaptively chosen statement cannot be reduced black-box.**
- `hStmtReduce` asks that the adaptive bad-event probability be at most the probability for ONE fixed statement and
  adversary. Read that way, it is the adaptive result itself.
- Fixed-statement soundness does not imply adaptive soundness in general.
- The two black-box reductions cost a factor of `|ClsStmt|`, at least `2^256` from `inRoot` alone:
  - a union bound over statements;
  - guessing the statement.
- So the "explicit loss" route gives nothing usable.

Options:
1. **(Recommended) White-box adaptive J7.** Lift the RunFS window engine to a statement-indexed family: the window
   predicate reads the statement from the chain's header absorbs (`clsStart` absorbs `s` first).
   - Pointwise-in-`G` J7 facts transfer, because at each `G` the adaptive run is the fixed run at `s(G)`.
   - The probability premises `hCen` and `hSide` must be restated for the adaptive run.
   - First check that the forest roots `st` do not depend on `s`, so that `s` enters only through items.
   - Size: a lane of several sessions.
2. Restate `KnowledgeSound` for a statement fixed before the oracle is sampled. This weakens D63: the deployed prover
   chooses `inRoot`. Not recommended. **FOR VICTOR (decision needed):** only if option 1 is rejected.

### 2. `hExtractSound` is wrong-shaped and is not satisfiable as stated

- It quantifies over an ARBITRARY log `lg` and asks, pointwise in `G`, that `Ext lg (some s) fs` open the statement's
  input commitment at `G`. `Ext` cannot see `G`.
- Take two oracles `G1` and `G2` where the same constant frames satisfy `jDeployedRel`, but the commitment
  `s.inRoot` binds different inputs. Then no single `Ext` output opens at both. Hiding hash commitments allow exactly
  this.
- At an empty log the premise therefore fails, unless `jDeployedRel` is almost never true. In that case the J7 covers
  are unsatisfiable instead.
- `InSat` and `OutSat` in `JDeployedStmtRelParams` are free. Choosing `InSat := False` makes `hExtractSound` vacuous
  and the covers false, so the two premises trade content between them.

Which parts of `JRelD` are too weak, compared with `RunShapeProtocol.JointOkP` (`InOkP ∧ BlocksOkP ∧ OutOkP ∧ EpOkP`):
1. No `EpOkP`: nothing ties the IN-C token words to the opening of `s.inRoot` under `shdP_cin`. (`Stages/KnowJ.lean`
   says "`EpOkP` stays open".)
2. `InOkP`'s endpoint identity `epW = tokW` is missing.
3. Blocks: `BSat` uses `(bi k).Pb`, not pinned to `R.blks[k].pub` (needed for `BlocksOkP` / `runSatP_of_blocks`).
4. OUT-C: `jcsOutRel`'s verdict `b` is not pinned to `s.verdict` (`ypub`).

Recommended shape: the existing `JointExtractP` / `iopExtract_of_jointP` route. Use a log-reading extractor and a
probability bound `Pr[accept ∧ ¬ JointOkP(E(log))]`, proved as follows:
- the J7 run bound with `InSat := jcsInRel`, `OutSat := jcsOutRel`, `b := s.verdict` and `bi` pinned to `R`;
- plus an ROM log-extraction term (preimages absent from the log are guessed with probability at most `q / 2^256`
  each);
- plus `EpOkP` from the opening lane's `JcsOpenBndIn`.

### 3. `JDeployedConfig`: what pinning needs

- `localReadyAt` is analysis data only: `InstalledCover28Base.shieldReceipt_irrel_ready` shows the receipt does not
  depend on it. Any value works for prove and verify; the canonical one is `installedLocalReady` with a cover.
- `key` and `stageTag` are pinnable from `KeySepJ` (`litRunJ`, `jMaskTagJ`).
- The remaining fields are values taken from the deployed build, not constants in the tree: `embeddingDigest`,
  `weightsDigest`, `embeddingFold`, `checkOpening`, `statementDigest`, `blockDigest`, `towerTags`, `blockKey`,
  `jointKey`, `R₀` (load, passed, stageOk, layout flags), `domain`, `hw`, `hdr`, `baseEntry`. They need a pinned export
  of the deployed statement. Not done this session.

### 4. Rust checks at `classify_run.rs:961-1016`

These checks ARE modelled, as guards in `JRunAccept.accept` over fields of `Entry`. In the deployed config those
fields come from the free `cfg.baseEntry`, so they are unpinned:

| Rust check | `Entry` field | Value to pin |
|---|---|---|
| `rulings_are_built` | `rulingsBuilt` | |
| `cp.tier.check` | `tierOk` | |
| floor-bits policy | `floorBits` (`floorBits ≥ minBits`) | 97 at J |
| verifier policy minimum | `minBits` | runtime `--min-bits`, default 95, `classify_serve.rs:701` |
| block and segment counts | `blockCount` (`= l`, `segs = l + 2`; joint: 28 segments, 26 blocks) | |
| `fits_the_ntt_tables` | `fitsNtt` | |
| `check_tables` | `tablesOk` | |
| stage-shape pass | `legacyStack` | |
| `is_joint` | `isJoint` | |

- **Gap:** `tablesOk` is a bare `Bool`. That the tables are bound to the trained statement is not modelled, and the
  relation never reads the tables.
- **Cheap next step:** a predicate `JEntryPinned base` with these values, threaded through the pinned config.

## Plan for the next session

1. `jrun_JH4F_d105_q100` (copy of `FinJ4F:629-848` with the new final step), then the `KnowJF` closed twin, then the
   deployed twin of `jDeployed_verifyH_closed_d105_le`.
2. Wait for the coordinator's ruling on finding 1(b). Then start the adaptive lift: first check whether the forest
   roots `st` are statement-free.
3. `JEntryPinned` and a partially pinned config (key, stage tag, entry flags, `localReadyAt`), with the
   `localReadyAt`-independence of `jDeployedShieldProtocol`.
