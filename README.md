# Intelligence Regulation: private, provable AI inference

We build zero-knowledge proofs that an approved AI model produced an answer **on private data, without revealing
the data**. A regulator, auditor or user can check that the approved model ran and what it decided (for example a
safety classifier's verdict) without seeing the prompt, the answer or anything computed in between.

- **P1 (current):** inputs, outputs and every intermediate activation are hidden; the model weights are public.
- **P3 (later):** the weights are hidden too.


> **Research prototype.** It has not been audited, and no proof made with it is in production use. Our rule
> (decision D63) is that nothing goes into production before its soundness and zero-knowledge statements are proved
> in Lean. See [SECURITY.md](SECURITY.md) to report a break.

## Where it stands (2026-11-28)

Plain-words status with labelled numbers, starting with a short answer:
[docs/zkmatrix-poc/MVP_STATUS.md](docs/zkmatrix-poc/MVP_STATUS.md). Each figure below is repeated from a dated
entry there, where its limits are stated.

- **What runs today:** a local demo app, [Proven Media](apps/proven-media/README.md), a feed in which every item
  carries proved content labels. As installed on the project's machine it proves the verdicts of a trained 3B
  safety classifier (Shieldstral-1.0-3B, 26 layers, 128 tokens a request), and a separate verifier program checks
  the receipts. The proof system is built to hide the input and every intermediate value and to publish only the
  verdict. The profile the app runs on that machine is a development profile for public content, and privacy is
  not claimed for it (see the privacy and Lean lines below for what is missing). The app code for that profile is
  in this repository since 2026-11-26; the built binaries, the model files and the proof store are not.
- **The prover (Hashline)**:
  - Ligero-style hiding polynomial commitments over the Goldilocks field and its quadratic extension, BLAKE3
    Merkle trees and Fiat–Shamir, LogUp lookups and a masked sumcheck.
  - Exact integer semantics for the model: integer matrix products, lookup tables for the nonlinear functions, and
    exact rounding rules.
  - Backends: CPU, and Apple Metal (GPU). Every figure below is from one M3 Ultra Mac; a CUDA backend for the
    current prover is not in this tree.
- **The proof profiles**:
  - Registered run profiles at Llama-3-8B, TinyLlama-1.1B and Shieldstral-1.0-3B (classifier) shapes. The app
    runs the classifier profile named W16R2.
  - "Commit, fork, join" (D55) proves one request's blocks in parallel.
- **Speed** [MEASURED, Nov 22 and 23; a request counts as 128 tokens, padding included]:
  - The trained 3B classifier, six requests proved side by side: 48.6 to 50.0 proved tokens/s.
  - An 8B shape with test weights (not a trained 8B model), as a stream: 37.2 proved tokens/s at the defaults,
    40.2 with two optional GPU switches turned on.
  - The governing measure is the overhead factor: raw inference throughput (no proving) over proof throughput on
    the same machine. For regulating AI companies the target is 1× and 5× is a concern (D86).
    Measured 2026-11-30 for the 3B classifier on one M3 Ultra, steady state: about 71× (installed profile) and
    about 195× (small receipt, after three byte-neutral speed batches; 412× before the third). For a trained
    Llama 3 8B with the installed-equivalent proof path: 45.2× (1,612 raw positions/s against 35.7 proved, every
    receipt checked by a separate CPU verifier, proof bytes unchanged under fixed test coins; benchmark-only 8B
    code, 52.7× before its token stages were moved off the exclusive proving step and its output stage onto the
    GPU), so the factor falls with model size, inside the pre-registered prediction.
    The absolute headline is
    ≥ 110 proved tokens/s for a private 8B model on one high-end GPU, amortized with every receipt verified
    (FlashProve's rate); ≥ 50 is the milestone on the way.
  - Of the classifier's proved positions, the author's own text is 9.9% and 5.8% on two public text workloads
    (counted offline, 2026-11-28); the rest is fixed policy text, repeats and padding.
- **Receipt size** [MEASURED]: 669.6 MB for one classifier request in the installed profile, 818.7 MB at the 8B
  shape. On 2026-11-29 a separate development profile proved the same kind of classifier request in **45.8 MB**,
  accepted by an independently built CPU-only verifier, at 97.38 bits of soundness for the whole run (checked;
  97.96 in the installed profile). Its second revision (tag `w16b6b-dev-v2`) takes 46.2 MB, and the joint boundary
  commitment J (tag `w16b6j-dev-v1`) brings the same request to **31.3 MB**; generating its proof
  takes 37.6 s against 11.3 s for the installed profile, and checking it 12.0 s on a CPU (the small receipt's
  proving fell from 612 s to 37.4 s over three byte-neutral speed batches, with more under way), and it is not
  production.
- **Trained 8B:** two development proofs on the CPU exist (one reported by its author and not yet read by a
  second party). Neither is at speed, and neither has a privacy acceptance.
- **Privacy evidence** (as of 2026-11-04):
  - An 18-part privacy gate reads real captures of the shipped prover's output. It passed on all 12 registered D55
    bundles (CPU-made, R13 profiles).
  - This is evidence, not a proof. No run of the gate on the profile the app runs today is recorded on the status
    page.
- **Formal verification** (Lean 4, in [formal/](formal/)):
  - For one classifier profile (R13), the approved production statement is proved about a Lean model of the prover
    and the verifier, on Lean's three standard axioms. Every module has been opened by a reader who did not write
    it; parts remain unread.
  - Limits: three of the code's header checks are taken as values the prover writes down, one boundary check
    differs from the Rust verifier's, the model evaluates a block's public tables and sums an opened column in
    older forms than the code's defaults (Lean theorems of 2026-11-28 and 29 say the two forms give the same results:
    for the table evaluation up to a whole run of the installed profile, for the opening check, and for the code's
    integer folds of the embedding table and of the weight matrices; the model's run-level verifier is not switched
    to the last two), nothing in Lean speaks about the compiled Rust program, and there is no compiled Lean verifier.
    A few functions of the Rust source are proved equal to their Lean models: the core field operations, one weight
    kernel and, since 2026-12-19, three functions that read field elements from a receipt and one that supplies the
    roots of unity ([status page](docs/zkmatrix-poc/MVP_STATUS.md)). The rest of the verifier is not.
  - For the profile the app runs (W16R2), the shape of the 26 layers, single-block soundness, the run-level statement
    and (since 2026-11-29) the honest prover, the refusal cover and zero knowledge are merged, so the approved
    production statement is proved about a Lean model of this profile too, with the same kind of limits as R13's
    and two more: nothing in Lean ties the installed export to the theorem's run data, and the first stage reuses the
    earlier profile's verifier. Four independent readings found no error; the proofs were not read line by line.
    Whether this meets our production rule is the owner's ruling; until then the profile is not production.
- Every product and security ruling: [docs/zkmatrix-poc/ZK60_DECISIONS.md](docs/zkmatrix-poc/ZK60_DECISIONS.md).

## How this relates to Anthropic's FlashProve

[FlashProve](https://github.com/anthropics/FlashProve) (Apache-2.0) proves Llama 4 Maverick at about 110 tokens/s
of batched prefill on one H100, with Lean proofs. The two projects answer different questions:

| | FlashProve | This project (P1) |
|---|---|---|
| Hidden | the model weights | the user's inputs, outputs and activations |
| Public | the prompt and the reply | the model weights, and any output part we choose to publish (e.g. a verdict) |
| Question answered | which committed model produced this reply? | did the approved model produce this result on private data? |
| Speed | about 110 tok/s, batched, H100 | 48.6 to 50.0 tok/s for a trained 3B classifier, six requests side by side; 37.2 to 40.2 at an 8B shape with test weights; Apple M3 Ultra |
| Lean | soundness, completeness, ZK proved for its Lean model | the production statement proved for a Lean model of one classifier profile, with the limits listed above; the port to the profile the app runs has begun |

We intend to reuse FlashProve's Lean library where it fits, under its licence.

## Start here

- [docs/zkmatrix-poc/MVP_STATUS.md](docs/zkmatrix-poc/MVP_STATUS.md): the current state, short answer first.
- [docs/zkmatrix-poc/START_HERE.md](docs/zkmatrix-poc/START_HERE.md): the problem in plain words, the rules and a
  glossary. Last revised in mid-October 2026; its numbers and its list of what is built are out of date.
- [docs/zkmatrix-poc/ZK60_MAC_BRINGUP_20261031.md](docs/zkmatrix-poc/ZK60_MAC_BRINGUP_20261031.md): building and
  proving on Apple silicon. The prover crate is `ops/zkp-mvp/gpu-metal/hashline`.
- [docs/zkmatrix-poc/ZK60_LEAN_PRODUCTION_STATEMENTS.md](docs/zkmatrix-poc/ZK60_LEAN_PRODUCTION_STATEMENTS.md)
  and [formal/](formal/): the statements every proof must satisfy before production.
- [research/zkp-efficiency/](research/zkp-efficiency/): the efficiency research lane (hypotheses, experiments,
  handoffs).
- [docs/zkmatrix-poc/TASK_BOARD.md](docs/zkmatrix-poc/TASK_BOARD.md): small, self-checking tasks with exact
  commands.

An older CPU component demo (synthetic public inputs; it does not establish privacy) runs with
`python3 scripts/zk60_p1_demo.py --output <new directory>`; see
[docs/zkmatrix-poc/ZK60_P1_DEMO.md](docs/zkmatrix-poc/ZK60_P1_DEMO.md).

Heavy builds and proofs on a shared machine go through `scripts/zk60_resource_guard.py`; see
[docs/zkmatrix-poc/ZK60_RESOURCE_PROTOCOL.md](docs/zkmatrix-poc/ZK60_RESOURCE_PROTOCOL.md).

### Testing

One short command per kind of check, from the repository root. Each runs every heavy step through the resource
guard (so it may wait behind other jobs), keeps its logs in a new temporary folder whose path it prints first, and
stops at the first failure. `cargo zk` on its own lists the suites:

- `cargo zk prover`: the prover's full lib+bins suite with the GPU off, fixtures staged automatically. Needs
  about 32 GiB of memory; 10 to 30 minutes after a first build (the first build is longer).
- `cargo zk gpu`: the GPU-on byte-identity tests (`open_fast_*`, `sparse_fold_*`, `zk60_metal_commit`). Needs the
  Apple GPU (Metal) and about 16 GiB; 10 to 30 minutes.
- `cargo zk lean`: the Lean whole-tree build plus an axioms check on the J modules (only `propext`,
  `Classical.choice`, `Quot.sound`). Needs about 24 GiB; minutes warm, up to an hour cold.
  `ZK60_LEAN_ADVISORY=0 cargo zk lean` skips only the advisory hypothesis report. The build,
  corpus, name, witness and axiom checks still run. The advisory report is enabled by default.
- `cargo zk cubecl`: the CubeCL spike's identity checks (`-- all`). Needs the Apple GPU and about 12 GiB to build.
- `cargo zk all`: all of the above in that order, ending with one summary of every step's guard run id and result.

**Prerequisites:** Rust 1.89 or newer (`cargo`), `python3` (it runs the guard), `rsync` (prover and gpu), `lake`
on `PATH` (lean; the Lean toolchain is pinned in `formal/lean-toolchain`), and macOS with Metal for `gpu` and
`cubecl`. A missing tool is reported before anything is queued. The command works from the repository root only
(`zk` is an alias in `.cargo/config.toml` for running the small standalone crate
`ops/zkp-mvp/gpu-metal/checks/`, no dependencies).

**If it waits or fails.** A step may queue for up to an hour behind other guarded jobs; see what holds the lock with
`python3 scripts/zk60_resource_guard.py status`. When the guard refuses or kills a step, or a fixture is missing,
the failure line says why, and the step's log in the printed folder has the rest.

**Where things go.** Everything is under `$TMPDIR/zk60-checks/` (on macOS a folder under `/var/folders/`): one
`<suite>-<time>-<pid>` folder per run (logs and guard JSON), `stage/` (a copy of the prover tree, so the checkout
gains no untracked files; one run at a time uses it, a second waits) and `target/` (cargo's build cache, several
GiB, kept so the next run is incremental). Clear it with `rm -rf "$TMPDIR/zk60-checks"`; the next run rebuilds.

**Environment variables (optional):** `ZK60_GUARD_WAIT_SECS` (queue limit per step, default 3600),
`ZK60_GUARD_MAX_SECS` (run limit per step, default 5400), `ZK60_REPO` (use another repository root, for example one
that already holds a built `formal/.lake`), `ZK60_CHECKS_TARGET_DIR` (cargo target for the staged prover tree).

To add a suite, write one function in `ops/zkp-mvp/gpu-metal/checks/src/main.rs` and add one line to its `SUITES` table.

## Other directions in this repository

- [Music provenance](docs/provenance/MUSIC_PROVENANCE_POC.md): proving music is human-made (attested capture, a ZK
  edit chain), and the honest limits of a classifier screen.
- `zk_lattice/`: a lattice-based (post-quantum) proof of matrix multiplication, the reference implementation of an
  earlier route.

## License

Apache License 2.0: [LICENSE](LICENSE) and [NOTICE](NOTICE). Third-party components keep their own licences. Model
weights are not included; they are fetched pinned and used under their own licences.

## Contact

Victor Rielly ([VictorRielly](https://github.com/VictorRielly) on GitHub). Security reports: see `SECURITY.md`.
