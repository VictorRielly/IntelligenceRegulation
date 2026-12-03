# D98 Lean lane, milestone 10: the wider axioms gate, D102 dedup, step-local stability on the code chain (2026-12-03)

Branch `claude/lean-first-rung-m10`, base `2d9fc0644` (perf/zk-batch-optimizations, after milestone 9's merge).

## 1. The axioms gate (`ops/zkp-mvp/gpu-metal/checks/src/main.rs`)

- `cargo zk lean`'s axioms check now covers more than the J modules (`B6b*`, `J*`). It adds:
  - the generic modules the J chain is built on (`FSPath*`, `CodeHandoff*`, `ExecCompose*`, `CountW16*`);
  - every module these import under `formal/ZK60Formal`: the import closure, read from the `import ZK60Formal.…`
    lines.
- Modules defining `main` (the corpus checkers) keep their own axioms files, as before. The suite's `about` text and
  the doc comment are updated.
- The checks crate was built under the guard (`f177285c6704`).
- **Measured (guard records):**
  - The axioms step covers **546 modules, 23,289 declarations**, all `AXIOMS OK`: only `propext`,
    `Classical.choice`, `Quot.sound`. No module fails.
  - It ran in **4.2 s at 4.03 GiB peak RSS** (guard `52125ca7c41a`). The cost is small: the files the check imports
    load the same environment as before.
  - The whole-tree build step took 206.6 s at 12.15 GiB peak (guard `cec73abb3bec`, after the `FSPathWide` change).
  - J5 is `08236ca49186` and J4 is `8deb2b48b652`.
- An earlier run (guard 72004) was stopped by SIGTERM for Astra's 06:23:09Z NOTICE, as you directed.

## 2. D102: one proof of the sharper count

- `chain_sound_wide_seq_step` now lives in `FSPathWide.lean`, with milestone 9's proof.
- `chain_sound_wide_seq` is its corollary: the strong premise gives the step-local one at `ext = []` and at one step.
  Its statement is unchanged for existing callers.
- `FSPathWideStep.lean` is deleted and its import line removed.

## 3. Step-local stability on the code's chain (`formal/ZK60Formal/CountW16ChainStep.lean`, generic)

- `everSt_congr_prefixes`: `everSt` reads the schedule only through `allSt` on prefixes.
- **`fs_code_chain_ever_log_pos_step`** and **`fs_code_chain_sound_sched_log_pos_step`** keep the bound unchanged:
  `q·εmax + Σ_c n_c·ε_c + collBound T + collBound (T + 1)`.
  - The new premise: for a logged chain `τ` (at least `s` entries), `allSt` is stable on every prefix of `τ`, and of
    `τ` followed by one step.
  - A sub-protocol may now read the log at a point the chain fixes inside its window. An example is the W2 message,
    read at the W2 root's absorption before the positions' squeezes. The old premise required all reading to be fixed
    before every window.

## Open

- The first rung's schedule on these theorems: the bind, the rung with `gYlog`, `hstab` via `gYlog_stable_of_cRd`.
- (e): `fs_code_handoff_log_pos` re-stated on the step-local versions, and its first-rung instance.
- The Audit M lift.
- (c), (b), (a).
- No `hFirst` or `hFirstJ` use is discharged.

## Gates

- `cargo zk lean` PASS (the guard ids above).
- No `sorry`.
- Name scan: 0 duplicates by fully qualified name (`CountW16ChainStep.lean`, `FSPathWide.lean`); 0 base-name hits for
  the 3 new names.
- `rfl` closes: none between different fold functions.
- **Pause:** PAUSED posted at 06:23:35Z for the 06:23:09Z NOTICE; the build was stopped by SIGTERM at your request
  (06:32:14Z line). Resumed after END at 06:51:46Z, with a heads-up line at 06:52:19Z.

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- `checks/src/main.rs`: the axioms selection now seeds `B6b*`, `J*`, `FSPath*`, `CodeHandoff*`, `ExecCompose*`,
  `CountW16*` and follows `import ZK60Formal.*` lines to the closure; `main`-defining modules keep their own files.
  Read in full. One limit: an `import` line naming two modules would follow only the first; the tree uses one module
  per line today.
- No remaining reference to the deleted `FSPathWideStep`; `chain_sound_wide_seq` keeps its statement as a corollary.
- `CountW16ChainStep.lean`: no `sorry`, no `rfl` closes.
- Result taken from the lane's runs: 546 modules, 23,289 declarations, axioms OK; axioms step 4.2 s at 4.03 GiB.
