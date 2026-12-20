# Serial verification of one J v2 slot

The serial Rust verifier starts with the `pb-slot` absorb after the scheduled slot checks pass and the enclosing reader supplies a decoded proof. The Lean refinement relates the extracted `slot_ir_eval.verify` to `ZK60.Exec.Slot.slotVerifyW`. Both return the exact transcript state after `pb-term` on success or at the first refusal. On success, the comparison includes `c`, `claimed`, `fin`, `rhoFull`, the table values, the polynomial value, and the mask value. On refusal, it includes the rejection reason and, for a round width or sum failure, the first rejecting round.

`StepGeometry` states the caller's scheduled bounds for positive degree, byte counts, native lengths, the transcript counter, hosted indices, table slices and sizes, and IR references. `HashAgrees` relates the supplied hash implementations on the optional key and the exact byte preimage. The field implementation and transcripts use the pinned native field and the existing Lean word model.

The public-table evaluator uses plain MLE. The installed ordinary verifier uses an unmasked transcript. The prover installs the round masker, and one transcript test also uses that setter. Where the native transcript can parallelize hashing an absorb, it writes the same byte sequence and computes the same digest. [Native transcript](../../ops/zkp-mvp/gpu-metal/zkp-core/src/transcript.rs)

For the next step, the wrapper returns the post-`pb-term` transcript, `c`, the full challenge list, and the mask value. The caller splits the challenges at the scheduled main-round count and already owns the decoded scalar and private terms, the table and hosted descriptors, the accumulator, and the joint-lane selection. Together they determine the claim and accumulator updates.

## Replay

Run `bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME` from the repository. The inputs and tool pins match the [serial sumcheck replay](../zk60_cpu_sumcheck/README.md). The script rebuilds the wrapper with the already-reviewed [sumcheck](../zk60_cpu_sumcheck/README.md), [terminal](../zk60_cpu_slot_terminals/README.md), and [IR](../zk60_cpu_slot_ir_eval/README.md) kernels, compares both generated Lean files byte for byte, and checks the refinement and its axiom reports.

The replay uses the recorded keyed L11 slot 5 for acceptance, with a 512-entry public table, one private terminal, and ten sumcheck rounds. The refusal fixtures check zero `c`, wrong terminal count, wrong round count, the earliest wrong width ahead of a later wrong sum, a first wrong sum, and both zero and one extension challenges. They compare the stopping transcript as well as the refusal. Scripted hash replies exercise the rare challenges in the refusal fixtures.
