# D96: `HL_A26_VERIFY_ONCE` on, with pinned and unmodifiable blocks

Ruling D96 (`docs/zkmatrix-poc/ZK60_DECISIONS.md`, amending D72 and D74 for one repeat) lets the
classifier verifier skip, over a resident source, its stage loop's repeat of the pre-header
CS-1 / CS-4 / CS-6 checks on the very object it checked and hashed in the same call. This lane
(branch `claude/verify-once`, Claude) implements it and turns it on by default
(`HL_A26_VERIFY_ONCE=0` turns it off). Paths below are under `ops/zkp-mvp/gpu-metal/hashline/src/`.

## Condition (i): no way to modify a resident block

Where resident blocks come from and how they are handed out:

| path | what it is | can it write the block? |
|---|---|---|
| `private_block/token_io/classify_serve.rs:73-84` `ResidentClassifier.blocks: Vec<Arc<KeptBlock>>` | the classifier server's blocks, built once at startup (`:129-146`, `KeptBlock::new`) | no: the struct is built once (`:146`) and only borrowed afterwards (`&srv.res`); no `&mut` to it or its vector after construction |
| `private_block/token_io/classify_serve.rs:773` `verify_classify_run_with(.., &mut KeptResidentBlocks(&r.blocks), ..)` | the checker server's verification over the resident blocks | the `&mut` is to the source wrapper (a slice reference), not to any block |
| `private_block/token_io/run.rs:833-848` `KeptResidentBlocks(&[Arc<KeptBlock>])` | the resident source; `block(k)` hands `BlockRef::Borrowed(kb.block())`, `pin(k)` a clone of the `Arc` | no: `&` only |
| `private_block/token_io/run.rs:811-823` `ResidentBlocks(&[BlockPublic])` | a plain resident slice (`verify_classify_run`, tests only) | no: `&` only; it gives no pin, so it never takes the skip |
| `private_block/run_fork.rs:2532-2574` `KeptBlock` | block + startup digest + passed shapes; fields private to `run_fork` | no: `block()` returns `&BlockPublic`; no method takes `&mut self`; the one `Arc::get_mut` (`:2550`) writes only the digest and shapes of a new, unshared `Arc` before any other reference exists |
| `private_block.rs:835-846` `BlockPublic`, `:561` `AttentionPublic`, `:743` `FeedForwardPublic`, `private_block/accuracy_public.rs:68` `AccuracyPublic` (and its parts in `accuracy_precision.rs`, `accuracy_groups.rs`, `accuracy_tables.rs`) | the block's words | no: all fields private; no inherent method takes `&mut self` (the one `mut self`, `with_accuracy`, consumes an owned block before it is placed); no `&mut BlockPublic` / `&mut KeptBlock` anywhere in the crate; no `Arc::make_mut` |
| `unsafe` reaching block memory | `gpu/metal.rs:7399-7426` `page_view` / `weight_buffer`: a no-copy Metal view of a weight matrix's pages for the prover's witness product; kernels take `device const char *` (`:6967`, `:7074`) | read-only by the kernels' types. Every other `unsafe` near block words reads them (`gpu/mod.rs:619`, `accuracy_fold.rs` NEON loads, `classify.rs` NEON loads) and writes only its own buffers |

**Interior mutability: one cell, recorded.** `BlockPublic::lookup_digest`
(`private_block.rs:845`) is a `std::sync::OnceLock<Digest>`: the HOST-FAST-W2 lookup-table cache
key, written once with a pure function of the block's own private words
(`lookup_tables_digest`, `:879`), read only by the prover's sealed-histogram match
(`protocol.rs:801`, `:2597`), never by `check_for_shape`, `digest` or `verify_core`. It cannot
change any word CS-1 / CS-4 / CS-6 or the verifier reads. It is interior mutability in the
letter of D96 (i); removing it would change the prover's HOST-FAST-W2 path, not the verification
algorithm. **For the security owner:** confirm this reading, or rule that the cache moves out of
`BlockPublic`. No other `Cell` / `RefCell` / `Mutex` / `RwLock` / atomic / `OnceLock` /
`OnceCell` / `LazyLock` / `UnsafeCell` is held by a block type, `KeptBlock` or `Shape`.

The test `d96_resident_block_types_offer_no_write_path` (`classify_r16_tests.rs`) keeps this
true by source scan: a new cell or a `&mut self` / `unsafe` inherent method fails the build's suite.

## Condition (ii): pinned

Before: the pre-header pass recorded `passed[k]` as a raw address
(`&*blk as *const BlockPublic as usize`) and the stage loop compared addresses; nothing kept the
object alive, so a source that freed it could hand a different object at the same address.

Now (`classify_run.rs`): the pass first takes `blocks.pin(k)` (`TokenBlocks::pin`, default
`None`; `KeptResidentBlocks` returns a `BlockPin`, an owned clone of the block's `Arc<KeptBlock>`),
then the block, checks and hashes it, and records `VerifyPassed { pin, shape }` only if the pin
names that very object (`VerifyPassed::of`, pointer equality while both are alive). The record,
and so the `Arc`, is held in `passed` until the verification returns. The stage loop
(`verify_stage_block`, also in the joint path `classify_joint_run.rs:63`) takes the pass only if
`a26_verify_once_takes_the_pass`: the block it is handed is at the pinned object's address (the
pin keeps that allocation alive, so equal address means that object) and the stage shape equals
the recorded one. A source with no pin (a plain slice, every loading source) never skips.

## Conditions (iii)-(v)

(iii) `p.shape == *ssh` by `Shape: PartialEq`; any other shape runs the check.
(iv) A check that runs is `stage_block_is_the_statements_at` at the stage shape, the same
function, order and refusal strings as before.
(v) The pre-header pass (every non-legacy profile) checks and hashes every block once per
verification whatever the switch; on legacy profiles there is no pass and the stage loop checks
every block, as before.

## Tests (vi)

In `private_block/token_io/classify_r16_tests.rs`, at the R13 rung (a profile that runs the
pre-header pass):

- `d96_verify_once_skips_only_the_pinned_repeat_and_refuses_identically`: honest receipt verifies
  over a plain slice and over pinned kept blocks, switch off and on; stage-loop repeats counted
  (pinned + on: 0 of 2; every other case: 2 of 2); a tampered receipt refused with one string
  across switch and source; REPLACED blocks (a source handing other objects at the stage loop than
  at the pass, pinning the first or the other): equal copies get the full check and verify,
  swapped blocks are refused at the first stage-loop check by `block 0`'s own refusal,
  identically on and off.
- `d96_the_pass_is_taken_only_for_the_pinned_object_at_an_equal_shape`: the decision itself;
  another stage's shape (another gate denominator) re-runs the check and refuses with the same
  string as with no record; an equal-content copy and no record re-run the check; a pin is never
  recorded for an object it does not name.
- `d96_resident_block_types_offer_no_write_path`: the source scan of (i).

The A26 test in `classify_r14_tests.rs` now uses the thread-local override and adds the pinned
source; its rung is a legacy profile, so it never exercised the skip (before or now).

The Lean model follows the default path (D96); the formal lane should note the default changed.

## Gate and timing (2026-12-01, Claude; logs outside the repository)

Gate on commit `bc6db18a3` (prover tree extracted with `git archive`, fixtures staged), each step
under the resource guard: `gpu-metal` test build no-run (run `1b6417347e01`, exit 0);
`--no-default-features` test build no-run (`213f9a94109b`, exit 0); full lib + bins suite with the
GPU off (`48d390a757b8`): **1,076 passed, 0 failed, 165 ignored**. The four D96 / A26 tests alone
on `6245b217b` (`3b2c028d5097`): 4 passed.

Timing [MEASURED, this Mac, not quiesced]: `d96_time_the_resident_verifier_with_verify_once_off_and_on`
(guard `ead29a98297b`, class cpu, 8 rayon threads), the checker server's startup over the installed
W16R2 verifier export (26 blocks, 29.1 s), then the retained receipt `6a8ff87cb1ec6e17fcdf4e9c04ae1cb3-c0`
(read in place; the receipts' listing is unchanged before and after) verified five times each way,
alternating order. The head verifies the installed receipt.

| switch | verifications | stage-loop checks each | verify time, s (each) | mean, s |
|---|---|---|---|---|
| off | 5 | 26 | 3.871, 3.827, 3.821, 3.835, 3.834 | 3.838 |
| on | 5 | 0 | 3.189, 3.176, 3.178, 3.191, 3.189 | 3.185 |

DERIVED: 0.653 s (17.0%) less per verification of this receipt at eight threads. Only the
resident checker (`check-serve`) gains; the CLI `verify` loads blocks per stage and gives no pin.
