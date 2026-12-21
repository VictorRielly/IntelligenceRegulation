# Where the MVP stands, in plain words

**Current technical summary — 2026-12-19 UTC.** This summary supersedes the older speed and work-priority summaries below; the dated history is retained.

J v2 SUV's two D63 statements are proved in Lean, with public premises, in
`ZkDecSeal.jDeployedSUV_productionReadyL15`. The published core is `6fa3b4b88`.
The six limits listed in the Dec 18 seal entry below still apply: the script-based
production-weight certificate, simulator running time, request-header binding,
synthetic-weight honest example, Rust correspondence and internal-value correspondence.
The softmax first-maximum tie correction is included in that published core.
D114 records the console's ruling; Victor's own confirmation remains on
[his decision list](VICTOR_ONLY.md). This is not a deployment or privacy acceptance.
The installed app still uses its older profile with `production: false`.

**Rechecked and settled on 2026-12-20 (04:14 to 05:27 UTC): three parameters of the Lean model come from an
older profile, and they do not matter.** For the commitments of a block's input and output, the model has row
width 2^14, the shipped J v2 profile 2^12; the inverse rate (2, shipped 8) and the row count (a placeholder,
shipped 133) differ too. Every other block value compared is equal, measured on all 26 blocks.
PROVED in Lean, for every such width: the receipt verifier named in the two statements
[gives the same answer on every receipt](../../results/zk60_j_receipt_endpoint_width/README.md), and the modelled
honest prover releases the same receipt, byte for byte, for every sample; the simulator of the zero-knowledge
statement runs that same prover. The parts are in two earlier records, for a
[block](../../results/zk60_j_block_endpoint_projection/README.md) and for the
[first and last stage](../../results/zk60_j_stage_endpoint_width/README.md). The model's path reads neither the
row count nor the rate: the joint opening replaces the openings that would. The two statements stand as
published, with the six limits; that the Rust makes the same replacement is part of limit five.

The fresh alternating J v1/J v2 batch comparison is complete and independently
reviewed. On one M3 Ultra, with six prover lanes and 48 steady requests per arm:

| J v2 measurement | First arm | Second arm |
| --- | ---: | ---: |
| Padded positions proved per second | 25.70 | 25.76 |
| Content tokens proved per second | 3.44 | 3.45 |
| Requests per minute | 12.05 | 12.07 |
| Batch wall time divided by requests | 4.98 s | 4.97 s |
| Median native service | 28.68 s | 28.49 s |
| Median native submission to proof | 99.35 s | 99.48 s |
| Mean separate CPU verification | 7.17 s | 7.18 s |

The roughly five-second figure is inverse throughput, not response latency.
Requests arrived as one 48-request wave, with native submissions staggered over
about 72 seconds. Receipts were about 31.31 MB; the checker floor remains 97 bits.
J v1 measured 25.70/25.78 padded positions/s: nearly identical in this run,
not a general equivalence claim. One contended proving attempt was excluded and
retried; all five attempts and all 270 receipt checks were retained. Qualification
covers the sampled steady-proving and checking windows, not continuous machine
isolation. See the [dated measurement scope](../../research/zkp-efficiency/JV2_BATCH_20261219.md).

**Prepare inputs first, prove later (new mode, 2026-12-19 UTC).** `zk60_classify
serve-prepared` seals a whole set of inputs, gives out one commitment root per
piece, and later proves chosen pieces with the objects it kept. The proof
relation, the parameters and the verifier are unchanged. No root is given out
before every input is sealed; each sealed object is used at most once; nothing
secret is written to disk; a restarted process cannot serve earlier roots. On one
M3 Ultra each prepared piece took about 1.2 ms and 316 KiB of memory (one CPU
trial, 1,024 synthetic pieces). A run with the J v2 production profile on public
text proved 7 pieces on six lanes, and the unchanged verifier accepted every
receipt with the root given out earlier. This is a functional result, not a speed
record. It does not establish that a set of inputs is complete or genuine, and no
privacy statement covers early roots together with later receipts.

**First pieces of the shipped verifier proved against Lean (updated 2026-12-20 UTC) [PROVED by GPT Sol
in Lean; replayed and read by Claude].** Four small functions of the shipped source return exactly what
the executable Lean model says: three that read field elements from a receipt (`Reader::take::<8>`,
`Reader::fp` and `Reader::fp2` in `hashline/src/private_block/wire.rs`, for every input and cursor,
including which error is returned and where the cursor then stands) and `Fp::two_adic_root` in
`zkp-core/src/field.rs`, for every supported order. The theorems are about the production source at
revision `a15678441`, translated by Charon and Aeneas. They rely on that translation, on models of a few
Rust library calls and on Lean's three standard axioms. Together with the field operations and the
weight kernel of Dec 3, these are the only parts of the Rust with such a proof.

**Proved, but not in the shipped verifier:** simple serial loops that could later replace code the
translator cannot take as it is written. They cover reading vectors and columns, launching independent
checks in order, and the large forward transform as one serial Rust program: for a full row of canonical
coefficients it returns the polynomial's values at the powers of the root, in natural order. The shipped
verifier still uses its own loops and runs the transform in parallel and in place, so these theorems say
nothing about it yet. What separates the two is listed in the record of the serial program. A serial
version of the Merkle path check for opened salted columns accepts exactly when the Lean verifier's check
does, assuming that the hash function it calls is the one in the Lean model. Under the same assumption, a
serial sumcheck verifier gives the result of the Lean verifier: the same verdict, the same challenges and the
same transcript, and on a refusal the same round and reason. The values that go into a step's formula after
the sumcheck are computed by a serial program that is proved to give the Lean model's values, in order.
Put together, a serial program for the verifier's own calculation in one step (from its first transcript
entry to its last, with every refusal) equals the Lean model's step. A second serial program for what an
accepted step hands on (the claims for the openings and the mask sums, in order) equals the model's too,
given the step's definition. Joined, with the checks before them, they are one serial program for a whole
step, equal to the Lean model's step, on one condition: that the step's definition, which the shipped
builder makes, is the model's. For the shipped builder that is compared for all 26 blocks, not proved; for the new table-based builder below it is proved. The separate route that the
production profile uses for a block's input and output is proved on the same condition: the program sends
exactly the claims to the joint opening that the installed Lean verifier does. [Three recorded
steps](../../results/zk60_cpu_j_slot_instances/README.md) show that the theorem applies to real ones.
[The loop over all 23 steps of a block](../../results/zk60_cpu_j_slots_loop/README.md) is proved on the same
condition: it stops at the same first refusal as the installed Lean verifier, or returns the same complete
result. This holds for the mask rows of every block.

**The definitions as one table.** The shipped verifier builds the 23 step definitions with more than a thousand
lines of code. For the version that can be proved, they are [one fixed table of 12,911
numbers](../../results/zk60_cpu_j_builder_constants/README.md). Proved: read back, the table is exactly the
definition in the Lean model, for all 23 steps, every calibration and every pair of mask rows. It also equals
what today's shipped code built in the 598 recorded cases. A small program calculates the numbers in these
definitions from the table and the random values of the proof. It is proved as well: for every step it returns
the model's value, and the shipped table can never be refused as malformed. The test that refuses a zero random
value is proved, and so is that the loop passes on only values in standard form, if the block starts with three
such values. [The program that assembles a complete step definition](../../results/zk60_cpu_j_builder_constants/builder/README.md)
from the table is proved too, for all 23 steps, and equals today's code in the 598 recorded cases. It refuses if
a public table is missing. [With this program, the loop over all 23
steps](../../results/zk60_cpu_j_builder_constants/loop/README.md) gives exactly the result of the installed Lean
verifier, for the mask rows of every block. The program also [builds the 47 public tables itself](../../results/zk60_cpu_j_public_tables/provider/README.md) and gives each
step the right ones. What is left as a condition: the model's data is loaded in the right places and order, the data at
the start of the block, [room for 819 more calls in the hash counter](../../results/zk60_cpu_j_counter/README.md) when the steps start, and
the hash function. All of this is a prototype; the shipped
verifier does not use it yet. Not covered yet for a whole block: the main opening.

**The table values.** Seven of the public tables come from the model's weights, and the checker computes them
itself. The loops for them are proved, and all seven tables ([step 6](../../results/zk60_cpu_j_weight_fold/README.md),
[steps 5, 7 and 10](../../results/zk60_cpu_j_weight_fold/rows/README.md),
[steps 11, 12 and 13](../../results/zk60_cpu_j_weight_fold/columns/README.md)) are proved equal to the ones in the
installed Lean model, if the weights are loaded into the places the model expects. The speed of these loops has not
been measured. [Fifteen smaller tables](../../results/zk60_cpu_j_public_tables/host/README.md), such as masks and
padding, and the [25 lookup tables of step 19](../../results/zk60_cpu_j_public_tables/lookup/README.md) are proved in
the same way. That is all 47 public tables of a block. Each proof assumes that the data behind its table is loaded in
the right order.

**The fixed checks around a block.** [Proved](../../results/zk60_cpu_j_fixed_checks/README.md): the block verifier of
the Lean model accepts exactly when our checks before the steps (version, parameters, no old-style openings, path
lengths) and the unchanged rest of the block accept. The count of claims after the 23 steps and the two checks at the
end (no claims left over, the receipt's end marker) are proved too, and so is [computing that
marker](../../results/zk60_cpu_j_position/README.md) from the transcript. Some inputs of these checks are still taken as
given, for example the claim counts; the records list them.
*Corrected on 2026-12-20:* first this was proved only for the model's general block verifier. The installed profile uses a
variant (`jBlockVerifyR lrV2`) that hashes the opened columns of the main opening in one step instead of two; the same
statement is now proved for that variant too.

**Reading a block from its bytes.** [Proved](../../results/zk60_cpu_j_block_frame/README.md): for any bytes, our reader and the reader of
the installed Lean model accept the same blocks with the same content, and refuse the same ones. [Unpacking the
compressed columns](../../results/zk60_cpu_mask_expand/README.md) of the mask opening is proved too, on a machine with
64-bit addresses, and for any size, so that the main opening can use the same proof.

**The mask opening.** [Proved as a whole](../../results/zk60_cpu_mask_columns/README.md): our new code (a
prototype, not the shipped verifier) accepts and refuses exactly as the installed Lean model does, with the same first
refusal. It is built from four proved pieces: [which
positions a receipt has to open](../../results/zk60_cpu_opening_indices/README.md), [joining all claims into
one](../../results/zk60_cpu_mask_weights/README.md), [the draws and sums before the opened
columns](../../results/zk60_cpu_mask_prefix/README.md), and [the calculation for each opened
column](../../results/zk60_cpu_opening_direct/README.md), which evaluates directly, as the model does, instead of using
the shipped transform. Taken as given: the shape of the claims that the steps hand over, and the hash function.

**The main opening, in work.** [Preparing its 156 claims](../../results/zk60_cpu_j_source_claims/README.md)
and [joining them into one](../../results/zk60_cpu_j_claim_batch/README.md) are proved, on a machine with
64-bit addresses. So is [the check of an opened column against its
root](../../results/zk60_cpu_tower_authenticate/README.md) that all its parts use, and [its last
step](../../results/zk60_cpu_tower_base/README.md), the base check. Of the large check itself, [the first
fold](../../results/zk60_cpu_first_tower_scalar/README.md) is proved: the same draws and the same folded value. It is also
proved that the model's first step is made of exactly these parts, in this order, and [the whole
first step](../../results/zk60_cpu_first_tower_replay/README.md) is proved: our code gives the same weights for the next
step, or the same refusal, as the installed model, if the terms of the claims fit their rows and their points are in
standard form. [The two middle
steps](../../results/zk60_cpu_later_tower_replay/README.md) are proved as well, and so is [reading the opening's own
bytes](../../results/zk60_cpu_tower_wire/README.md). Joining all its parts into one is open.

**The start of a block.** [Proved](../../results/zk60_cpu_j_header/README.md): our code puts the three commitment roots
and their sizes into the transcript and draws the three random values exactly as the Lean model does. The sizes and the
roots themselves are still taken as given, and so is the hash function.

**The formulas of a block.** Each block has 23 steps, and the shipped verifier writes the formula of each
step as a Rust closure, which the translator refuses. The code also holds the same formulas as data. Proved:
a serial evaluator gives the Lean model's value for every such formula whose references are valid. Compared
in Lean: what the builder produced for all 23 steps, with the settings of each of the 26 production blocks,
equals the Lean model, down to the order of the factors and the challenges that must not be zero (checked by
Lean's kernel for two of the blocks, by its evaluator for all). Tested, not proved: the data and the shipped
closures agree for all 23 steps on random values. Both comparisons use made-up public tables. The shipped
verifier still uses the closures.

Each piece was replayed from a clean checkout, and versions with one deliberately wrong line fail. The
rest of the verifier, and the compiled program itself, are still covered by tests and reading only.
Records with a one-command replay: [reader](../../results/zk60_wire_field_reader/README.md),
[ordered checks](../../results/zk60_ordered_cpu_checks/README.md),
[Merkle path](../../results/zk60_cpu_merkle_authenticate/README.md),
[sumcheck](../../results/zk60_cpu_sumcheck/README.md),
[values at the end of a step](../../results/zk60_cpu_slot_terminals/README.md),
[one step](../../results/zk60_cpu_slot_step/README.md),
[what a step hands on](../../results/zk60_cpu_slot_accumulator/README.md),
[a whole step](../../results/zk60_cpu_slot_whole_step/README.md),
[a step with the production route](../../results/zk60_cpu_j_slot_step/README.md),
[first pass](../../results/zk60_bat_cpu_first_pass/README.md),
[twiddle table](../../results/zk60_cpu_ntt_twiddles/README.md),
[general pass](../../results/zk60_cpu_ntt_width_pass/README.md),
[scatter](../../results/zk60_cpu_ntt_scatter/README.md),
[one stage](../../results/zk60_cpu_ntt_stage_step/README.md),
[all stages](../../results/zk60_cpu_ntt_all_stages/README.md),
[serial program](../../results/zk60_cpu_ntt_driver/README.md),
[why the block builder does not translate](../../results/zk60_cpu_block_slot_ss_probe/README.md),
[formula evaluator](../../results/zk60_cpu_slot_ir_eval/README.md),
[formulas at production size](../../results/zk60_cpu_slot_ir_graph/README.md),
[formulas of all 26 blocks](../../results/zk60_cpu_slot_ir_all_slots/README.md).

**Anyone can rebuild the programs byte for byte (2026-12-19 UTC).**
`scripts/build_zk60_classify.sh REPOSITORY REVISION NEW_OUTPUT_DIRECTORY` builds the
Metal prover and the CPU verifier from one exact revision. For `a15678441`, three
builds in three different folders on one Apple-silicon Mac (rustc 1.96.0) gave the same files:
prover `13d6d99a53eb95af6fd71e8897a768e788e6d7ca344e64bfbd751ab0acdef259`, verifier
`01157ab3f992ee97c08975f32e61979e5ceb77bbfd5e4c6bb8f8d5fa99cf4f81`. Another compiler
version or platform gives other bytes. Equal bytes show which source a program came
from; they do not show that the source is correct.

The engineering direction is now to follow FlashProve's released design for a
separately specified receipt relation, retaining public Lean proofs and verifiers.
The first specification uses token inputs, public weights and one auditor per
batch. Its model arithmetic and verdict relation are separately versioned;
agreement with J v2 would be evaluation evidence, not an assumed theorem.
Model preparation, unchanged toy reproduction and the new security statements
remain open. No 100 or 1,000 tokens/s result is claimed. Existing prover
optimization is no longer the active work order; see [current assignments](WORK_ORDER.md).

---

## Earlier summary and dated history

**The short answer, Nov 26, 06:16 UTC, refreshed Nov 30, 15:36 UTC** [written by Claude, the co-coordinator; every figure is
repeated from the dated entry named beside it, where its limits are]. The dated entries follow this
block. The numbered sections 1 to 4 at the end of the page were written in September about an
earlier design and are kept as history.

**1. Do we have a workable proof? Yes for a trained 3B classifier. For an 8B model, in parts.**

- **What runs end to end:** the installed app proves the verdict of the trained 26-layer Shieldstral
  classifier on a 128-token request, and a separate verifier program checks the receipts. The design
  hides the input and every intermediate value and publishes the verdict; the weights are public
  (P1). The profile the app runs is a development profile for public content: the app's deployment
  file says "Public content only; privacy not claimed" and "production: false" for it. The app's
  source for that profile is in the repository since Nov 26, published from Astra's lists; the built
  binaries, the model files and the proof store are not [Nov 26, later entries; Nov 28]. One outside
  author and one guest have used it end to end [by Astra; entry of Nov 24, 09:09 UTC].
- **8B:** at the 8B shape with test weights the prover runs at the rates below. On trained 8B
  weights there are two development proofs, both on the CPU: one of a single next token, of an
  export that later failed its quality test [entry of 2026-11-18], and one that Sol reports for the
  refitted export on a held-out prompt [Sol, Nov 21, 22:11 UTC; not read by Claude]. Neither is at
  speed, and neither has a privacy acceptance.
- **Not production.** Nothing is called production before its two Lean statements are proved (D63);
  see 3.
- **Lean seal status, Dec 18, 17:40 UTC** [Claude, coordinator]. Target: profile J v2 (D109 salted leaf) with the verdict check, called SUV.
  **Both D63 statements are now proved in Lean for it, with only public premises left:**
  - The combined theorem is `jDeployedSUV_productionReadyL15` (module `ZkDecSeal`, named
    `SolB1DSeal` until Dec 18; gate ssz-g77, only the three standard axioms). It is the Dec 16 combined seal
    with the zero-knowledge witness (piece [D]) built instead of assumed; its premise list and its
    conclusion are otherwise unchanged.
  - Targets: completeness 2^-40; knowledge soundness at Victor's D111 target (2^-95 plus 2^-100 per
    query); the approved statement's own soundness and zero-knowledge budgets, unchanged.
  - Statement 1 alone was proved on Dec 16 (`SBFin13.jDeployedSUV_productionReadyL13`).
  - Cross-model review (D107): Claude audited all of GPT Sol's piece-[D] files in five parts
    (no FAIL; the final review found nothing against the statement); GPT Sol reviewed every
    piece Claude wrote for it (twelve contracts, all accepted); GPT Astra reviewed Claude's
    earlier zero-knowledge files (pass).
  - What is NOT yet shown:
    - That the production weights meet the model-data premises is a script's certificate, not a
      Lean theorem. In Lean the premises are shown to hold together at a run of the production
      shape (n = 55) with synthetic weights and two different admissible inputs.
    - No premise ties the request header to the model run: the theorem holds for any header with a
      production request's word lengths, whichever run it is paired with. Nothing ties the header's
      contents (policy, parameters, chunk, digests) or the published chunk geometry to the run.
    - The simulator is the honest prover run on a stand-in input with the same public result. It is
      proved to exist; nothing is proved about its running time.
    - Lean proves that every admissible input of the production-shaped example has an accepted honest
      receipt. It computes none, and that example has synthetic weights.
    - The theorem is about a model: the hash is a random oracle, the prover's coins are ideal, and the
      match with the Rust rests on tests, exports and reading, not on proof.
    - The model's honest prover takes its internal values as a solution of the constraints. That they
      are the values the Rust computes rests on reading, not on a uniqueness theorem. (Until 2026-12-18 the
      two could differ on a softmax tie; the model now marks the first maximum, as the Rust does.)

  **D63 is met for J v2 SUV, with limits (Victor, Dec 18, D114).** The limits are the six items
  above (wording corrected 2026-12-18, after reviews by GPT Sol and GPT Astra). The ruling covers this
  profile only, deploys nothing, and leaves the app on its installed profile. What was checked first, on
  the scope Victor set (D112, D113):
    - Done: the J v2 production run profile is registered in the Rust, behind its own switch and never
      a default; the Lean constants now come from its export (full prover suite 1,096 passed, 0 failed).
    - Done: the production weights certificate. All 28 digests recomputed from the weight files equal
      the Lean constants, and every class rule passes (`scripts/zk60_check_j_prod_cert.py`). This is
      a script's check, not a Lean proof.
    - Done: the Lean-against-Rust check. 90 link theorems tie hand-typed Lean constants to the exported
      values, and a read-only check of six possible mismatches found none that affects the seal.
    - Done: the seal covers every header with a production request's word lengths (three policies,
      every n, every chunk). That real requests have those lengths comes from the Rust export.
    - Done, testing and not proof: one honest production receipt was proved and accepted (97 bits,
      31.3 MB).
    - Done: the seal at every run that meets five facts about the model data, and the
      production-shaped example above.
    - Reviewed (D107): the Lean changes merged so far for this were audited by a fresh Claude reviewer
      (no FAIL) and, independently, by GPT Astra on Dec 18 (PASS, no proof finding). The link from the
      Rust export to the Lean constants is outside evidence, not a Lean proof. The production-shaped
      example was reviewed by GPT Astra only (PASS).
    - The 127 Lean modules named after agents were given neutral names on Dec 18 before publishing. The
      change is names only: undoing the name map gives back the earlier files byte for byte, apart from one
      corrected comment (`results/zk60_claude_neutral_rename_20261218/`). The full Lean gate passed on the
      renamed files, and GPT Astra and GPT Sol each confirmed the names-only claim with their own tools
      (both PASS, no finding).

**2. How fast, against the target?** The governing measure is the overhead factor: raw inference
throughput (no proving running) over proof throughput, same model and machine. For the final
application, regulating AI companies, 1× is the target and 5× a cause for concern;
Victor expects the factor to fall as models grow, so each figure is stated at its model size; other
applications may run slower (D86, Nov 29). **Measured Nov 30 at 3B on this Mac: about 71× for the
installed profile and, after the third speed batch, about 195× for the small receipt (412× before),
in steady state, and 197.5× for J, the 31.3 MB receipt** (entries of 01:12, 04:45 and 09:28 UTC). Sol's screen finds the installed profile
would still be 63.5× with the GPU never idle, and none of the listed next-protocol candidates comes
near 10× at 3B on this machine; Sol's count predicted the factor falls with model size (8B about
41×). **Measured at 8B with trained Llama 3 weights: 45.2×** (1,612 raw positions a second against
35.7 proved, every receipt checked by a separate verifier, proof bytes identical to the earlier code
under fixed test coins; benchmark-only 8B code with the token stages moved off the exclusive proving
step and the output stage on the GPU; 52.7× before these changes), so the factor falls from 71× to 45×
between 3B and 8B, inside Sol's frozen bands [Nov 30, 02:33, 02:50 and 19:59 UTC; Dec 1, 10:42 and
10:58 UTC]. The absolute headline is at least 110 proved tokens a
second for a private 8B model on one GPU, amortized with every receipt verified (D64/D65); 50 is the
milestone on the way (D64), the rate D81 calls about as efficient as many applications need. Every figure is from one M3 Ultra
Mac. A request counts as 128 tokens, padding included.

- **The app's classifier profile, six prover lanes: 48.6 to 50.0** [MEASURED Nov 22; the first dated
  entry below]. A set measured since on later code read 54.0 and 54.4 for the two sides of one
  comparison [Nov 25, 21:58 UTC]. The level has moved by several percent between sets for a reason
  not found, so one set is never compared with another, and this is not a claim that the rate rose.
- **8B shape, test weights: 40.2** with two GPU switches turned on, **37.2** at the defaults
  [MEASURED Nov 23; the first dated entry below]. This is a shape figure, not a trained 8B model.
- **Receipt size:** 669.6 MB for a classifier request and 818.7 MB at the 8B shape [MEASURED;
  entries of Nov 24, 08:29 and 08:44 UTC]. The first size step would bring a classifier receipt to
  about 354 MB by count, but its timing test failed: +99 to +109 ms of host time a block against a
  stop line of +15 ms [Nov 25, 01:56 UTC]. On Nov 29 Victor asked for receipts in the tens of
  megabytes (D83). The same day a development profile proved one installed classifier request in
  **45.8 MB** (45,808,552 bytes), accepted by a separately built CPU-only verifier [MEASURED; Nov
  29, 18:34 UTC]. Its cost is proving time: first measured at 611.75 s of proof generation
  against 11.46 s for the same request with only the boundaries changed (53 times); the cause was
  single-threaded CPU code, and the first speed batch (D84, byte-neutral, merged) brought it to
  94.6 s, with its CPU-only check at 12.2 s [MEASURED; Nov 29, 21:41 UTC]. Its second revision
  (`/2`, tagged `w16b6b-dev-v2`) proves the same request in **46.2 MB** with 88.4 s of proof
  generation, about 7.8 times the installed profile's 11.3 s, and a 12.2 s CPU-only check
  [MEASURED; Nov 29, 22:24 UTC]. The second speed batch (byte-neutral, merged Nov 30) brings `/2`
  to 74.8 s of proof generation (about 6.6 times) and an 11.8 s check [MEASURED, one request; Nov
  30, 00:39 UTC]; more is staged; speed is judged by D86's factor against raw
  inference. Its security figure is checked: 97.38 bits for the whole run for `/1` (about
  97.49 for `/2` by the same sum) against 97.96 for the installed profile, all above the minimum of
  95 [Nov 29, 18:43 UTC]; no privacy acceptance, no Lean, not production. **The smallest so far is
  J,** the joint boundary commitment (merged, tagged `w16b6j-dev-v1`): **31.3 MB** (31,275,588
  bytes) with 37.6 s of proof generation and a 12.0 s CPU-only check, floor 97 bits [MEASURED by
  Antigravity; Nov 30, 05:09 and 09:07 UTC]; Claude re-verified the tagged receipt with the gate's
  rebuilt CPU verifier at 15:33 UTC (accepted, 12.2 s). In a six-lane stream it gives 18.15 proved
  positions a second (197.5×), median 31.31 MB, peak memory 125.7 GiB [Nov 30, 09:28 UTC]. Same
  limits as `/2`, and the app does not offer it yet.
- **What the proved positions hold:** on two public text workloads the author's own text is 9.9% and
  5.8% of the proved positions; the rest is the fixed policy text, the same text read again by the
  other two policies, overlap and padding. At the six-lane rate that is a projected 4.8 and 2.8
  original text positions a second [Astra's counts, not re-run by Claude; Nov 28, 20:41 UTC].
- **Which posts the app accepts:** its length limits admit 80.2% of one public benchmark's prompts
  but only 120 of its 237 sexual-content positives; no classifier was run for this count [Astra's
  counts; Nov 28, 20:54 UTC].

**3. What blocks a product, and a private 8B model at speed?**

- **Lean proofs (D63), the earlier classifier profile (R13):** the approved production statement is
  proved in Lean about a model of the prover and the verifier. It builds on Lean's three standard
  axioms, and every module has been opened by a reader who did not write it; parts of several remain
  unread [Nov 25, 19:18 UTC; Nov 26, 00:13 and 03:21 UTC]. Two limits closed Nov 30: the three
  header checks, among them the security-level floor of D27, are now computed from the statement
  (97 bits for the installed profile), and the boundary opening check now matches the Rust
  verifier's, for R13 and the installed profile [Antigravity's Lean, read and merged by Claude, Nov
  30, 18:19 UTC]. Remaining limits: the model evaluates a block's public tables and
  sums an opened column in older forms than the code's defaults since Nov 7, and Lean theorems of
  Nov 28 and 29 say the two forms give the same results up to a whole run of the installed profile
  (a split-form run verifier proved to accept the same runs) and for the opening check; two more
  default paths of the code, the embedding fold and the weight folds
  in exact integers, have Lean theorems of the same day that they give the model's field words, with
  the machine's wrapping arithmetic modelled and shown not to wrap, and for the weight folds the
  code's caller is proved to return the model's table for weights in the natural index order,
  and the installed profile's own weight tables are proved to be what that caller returns (with
  the gate's multipliers and the identity of the model's data with the exported model left as
  limits); the sparse opening sum is not carried to the run level [Nov 28, 20:50, 21:13, 21:28,
  23:08, 23:16 and 23:28 UTC; Nov 29, 00:37 and 00:48 UTC];
  nothing in Lean speaks about the Rust
  binary; and, by the author's list, the compiled Lean verifier that the approved statements ask for does
  not exist.
- **Lean proofs, the profile the app runs (W16R2):** four of the author's nine items are merged at
  the level "builds, read in part": the shape of the 26 layers and single-block soundness [Nov 26,
  00:25 and 02:13 UTC], the run-level statement [Nov 29, 00:16 UTC], and the honest prover, the
  refusal cover and zero knowledge, so that the approved production statement is now proved about a
  Lean model of this profile's prover and verifier with none of those assumed [Nov 29, 16:22 UTC].
  Four readings found no error; the proofs were not read line by line. Limits: a random oracle and
  ideal coins; the header and boundary limits named above for R13; a block's shape checks pass
  unconditionally in the model; nothing in Lean ties the installed export to the theorem's run data
  or exhibits an accepted input; the first stage reuses R13's verifier and was not compared with the
  code's. Whether this meets D63 for the profile is Victor's ruling; the app still says "production:
  false". Three more of Antigravity's branches are unread. Five readings on Nov 27 found the Lean model equal to the Rust verifier on
  every parameter the single-block statement fixes, on the six slot definitions specific to this
  profile family, on the numbering and placement of the planes, on the way a slot definition is
  used, and on the laws it assumes of the public tables; the statement leaves the opening
  dimensions, the path depths and the opening check free, and the run level has to pin them to the
  code's [Nov 27, 00:24, 00:35, 00:47, 03:03 and 04:14 UTC]. One row the fourth reading had left
  open is now read: at the value of a public table the model follows the full form, the limit
  named above for R13, now with the same Lean theorems [Nov 27, 10:52 UTC; Nov 28]. The 8B
  next-token profile is a further port that the list does not cover.
- **Lean proofs, deployed profile J (`w16b6j-dev-v1`, D102 step 7):** the D63 statements are **not yet proved**
  for J [cross-model audit, Dec 7, 04:22 UTC; `results/zk60_claude_seal_audit_20261207/README.md`]. The
  assembly `JDeployedSeal.jDeployed_sealed_d105` builds with only Lean's three standard axioms (1,214 modules),
  and `circuit`, `binding` and the leakage bound are proved outright. But soundness, completeness and zero
  knowledge each enter as premises that are never constructed. The J8 completeness premise is unsatisfiable as
  stated. The soundness error used, q·2^-100 + 2^-94, is above D105's 2^-95 constant term. An earlier
  "sealed" label is withdrawn; work to discharge the premises resumed on Dec 7 (Victor). *Superseded for
  the salted-leaf profile J v2 by the Dec 17 Lean seal status at the top of this page; receipts made under
  J v1 stay outside that proof (D109).*
- **Receipt size:** see 2. The D83 target, one installed classifier request under 50 MB, is met by
  a development profile (45.8 MB, measured, independently verified, 97.38 bits checked; its
  revision `/2`, 46.2 MB; the joint boundary commitment J, 31.3 MB, qualified Nov 30 and in its
  exact-commit gate). Proving takes 37.4 s for `/2` against 11.3 s for the installed profile, and
  the D86 factor at 3B is about 195× for the small receipt against about 71× installed [Nov 30,
  04:45 and 05:09 UTC]. What blocks its use: the app still runs the installed profile, privacy
  acceptance, and Lean.
- **Trained 8B, private, at speed:** not shown; see 1. Every 8B speed figure is a shape figure.
- **An outside pilot,** by Astra's list: remote access and key distribution, a portable verifier
  setup, and a review of the profile and the claim wording. The installed app needs more memory than
  a machine of 128 GB offers, and a guest check reserves 12 GiB [Nov 24, 09:09 UTC; Nov 25, 07:52
  UTC]. A four-receipt pilot ran on the project's Mac on Nov 28, publisher and guest on the same
  machine: one 52-token public post, four receipts of 669,561,472 bytes each, every one accepted by
  a separate verifier process reading the receipts from the downloaded copy; the verifier's own
  export may have been taken from the operator's side, which is asked [Astra's run; Nov 28, 22:53
  UTC; corrected Nov 29, 00:06 UTC]. An earlier
  attempt that day was refused for memory: the prover service reserves 196 GiB and the machine had
  about 192 GiB free [Nov 28, 21:25 UTC].
- **Privacy acceptance:** the accepted privacy statement for the classifier (D58, Nov 1) is in force
  for named CPU binaries; GPU proving was not covered then. By the titles of D59 to D82, no later
  ruling extends it to the installed profile or to GPU proving. In Lean, zero knowledge is proved
  for the R13 profile's model and, since Nov 29, for the installed profile's model (random oracle,
  ideal coins) [Nov 29, 16:22 UTC]. The privacy evidence gate has no recorded run on the installed
  profile; its 12 passes are of Nov 4, for R13 captures made on the CPU, and 40 of the 75 source
  files it pins have changed since [Nov 26, 06:21 UTC].

**Order of work (Dec 2):** every lane, in order, with what waits on what: [WORK_ORDER.md](WORK_ORDER.md). Decisions only Victor can make, batched: [VICTOR_ONLY.md](VICTOR_ONLY.md).

**Waiting for Victor, refreshed Dec 1, 21:35 UTC** (the dated entries below and the coordination file hold
the evidence). The ten items of 09:14 UTC and the four left at 21:10 UTC are answered: D87 to D96 in the
decisions register. Most came from the collaborator filling in for Victor as his proxy, so Victor's own
confirmation is pending for them; D94 was removed from the public record on 2026-12-04. Still
open: (1) *privacy acceptance* of P1 for the profile the app
will use, deferred to Victor himself, with the collaborator relaying. `apps/proven-media/`
stays here as the reference implementation.

**2026-11-23 UTC, speed against the 50 tokens/s target [MEASURED; details and limits in the dated entries further down]:** on the synthetic 8B shape the stream proves 40.2 tokens/s with the two GPU switches merged on Nov 22 turned on, and 37.2 at the merged head's defaults (`results/zk60_composed_8b_20261123/README.md`). The trained 3B classifier that the app runs proves 48.6 to 50.0 tokens/s at six lanes with eight threads each (`results/zk60_lane_threads_20261122/README.md`). The two figures are different models and different tests and must not be merged. The switches are off by default; the 8B figure is a shape figure, not trained 8B weights.

**2026-11-18 UTC, first native proof on trained 8B parameters (Sol's report; second reading done 15:28 UTC, evidence only, no source review):** **Second reading (Claude's read-only reviewer, `results/zk60_claude_review_20261116/SOL_TRAINED_8B_461_REVIEW.md`):** the retained evidence supports the narrow claim and nothing more. Recomputed: all 34 segment hashes and the 764,068,112-byte total (the coordinator repeated this check independently), the 62 pins of Sol's receipt audit, the 5,224 pins of the run specification; the six guard rows are in order and exit 0, and the verifier was a separate, later process. What the proof is: ONE next token for ONE 128-token prompt, and that prompt is sequence 0 of the calibration set the export was fitted on (in-sample); a CPU run on one thread with the GPU off (prover 468 s by its own report, 602 s in total); the public-row variant, with no privacy acceptance, as its own statement says; a development profile. The proved export is the one that failed D32 (final figure 1.137 times float perplexity on the 24 FineWeb examples completed, one refusal). The refitted export is a different export and has no native proof yet. Not checked by the reviewer: the Rust prover and verifier source, the privacy property, how the checkpoint became the export, and whether the owner-side input equals the archived prompt. **Sol's report as first recorded:** Sol reports a native development proof of the trained Llama-3-8B export at W16R3, T128: all 32 blocks on one archived calibration sequence, a fresh verifier accepting 34 segments (764,068,112 bytes, 95-bit minimum, 97-bit whole-run floor), both owner checks passed [REPORTED by Sol, 2026-11-18T07:30Z; `results/zk60_sol_20261105_w16r3/b3/D78_TRAINED_8B_NATIVE_DEVELOPMENT_467.md`]. Limits, in Sol's own words and figures: privacy and production acceptance are open; **the quality run (D32) on this export has since failed** (Sol, 08:06 UTC): it refused at FineWeb example 25 on one out-of-range gate word in layer 3, which breaks the zero-refusal criterion, and before that it stood at 1.110 times the float model's perplexity on the first 20 examples, against 1.013 for the archived calibration that passed D32. So the proof is valid for its one calibration prompt and the export is not an accepted model; Sol is refitting per channel from the passing calibration and has that refit in D32 now; it is a CPU development proof and says nothing about speed. Claude has asked Sol for the entry files and will put a read-only reviewer on it.

**2026-11-18 UTC.** The six original text prompts reproduced all six historical margins and decisions from token IDs through the full 26-layer numerical model. Native proof checks for those exact lengths remain pending. For the first image-decoder layer, a public-only calculation reproduced the first 70 output rows in each of three synthetic cases. A separate overlap screen found 24 candidate pairs in the synthetic dataset controls. Real-data split review and quality measurements remain pending. [Text replay](../../results/zk60_astra_20261026/a2_exact_sequence_review_20261118/REVIEW.md), [public prompt rows](../../results/zk60_astra_20261026/a4_decoder_public_rows_20261118/REVIEW.md), [overlap controls](../../results/zk60_astra_20261026/a4_image_overlap_review_20261117/REVIEW.md).

**2026-11-17 UTC, saved complete-image proof now replays:** One retained 2,873,106,100-byte container passed all 102 stages in a fresh ordinary verifier process; an altered first frame was rejected. All five guarded leaves passed, and the 452-file evidence package is frozen. The original parent exited 1 because its independent text sibling failed; the image child exited 0. This is one synthetic case, with no independent/privacy/production acceptance. [Replay evidence](../../results/zk60_astra_20261026/a4_complete_image_replay_20261116/REVIEW.md).

The six exact-length text profiles compiled, then the first profile unit exposed a missing calibration registration. The isolated repair passed input checks for all six exports. An independent replay using the saved input at each of 26 layers found that all 221,207,168 active attention scores fit the required range. Across three synthetic images a separate replay reproduced every value in the 216 first-layer decoder reference arrays. Native witness comparisons and proof checks remain pending in one grouped launch. [Text score results](../../results/zk60_astra_20261026/a2_exact_score_review_20261117/REVIEW.md), [decoder replay](../../results/zk60_astra_20261026/a4_decoder_arithmetic_review_20261117/REVIEW.md), [native validation plan](../../results/zk60_astra_20261026/text_decoder_validation_20261117/PLAN.json).

**2026-11-17 UTC, full-length text padding refusal localized:** Compilation, regression, admission and the first 234-token numerical sequence passed. The next case stopped at layer 7 before proof generation: four score values exceed the allowed range only where both positions are added padding. The original 174-token score square remains within range; three failures are causal, so masking future positions alone would not fix it. An independent attention-only reconstruction confirms the cause. A recovery must preserve the original prompt and historical arithmetic while reconciling native padding semantics. The independent full-image replay subsequently passed and is now frozen. [Diagnosis](../../results/zk60_astra_20261026/a2_padding_diagnosis_20261117/README.md).

**2026-11-17 UTC, mobile label layout installed:** Category cards at 640px and below preserve readable proof, policy and anchor fields. Nine reviewed browser captures, keyboard disclosure controls, accessibility/layout checks and all four installed frontend suites pass. The controller subsequently continued to saved full-image replay after preserving the text padding refusal. No additional user input was needed for this installation. [Installation evidence](../../results/zk60_astra_20261026/a6_mobile_labels_integration_20261117/README.md).

**2026-11-17 UTC, complete image development proof qualified and frozen:** All six honest image-to-verdict cases and all four coherent full-chain forgery checks passed. Each honest case verifies 102 stages, 102 roots and 101 internal boundaries, with 2,873,101,488 receipt bytes reported. The separate 26-layer decoder suite also passed its three honest cases, two boundary forgeries and full audit. The original parent exited 0; both packages are frozen. These synthetic implementing-lane results have no retained raw receipts. The classifier follow-up saved eight honest and 80 forged receipts; fresh verification, 192 wire controls and the recovered evidence audit pass. Its original controller exit 1 is preserved: the final parser missed libtest-prefixed evidence rows, corrected by an audit-only follow-up. Saved full-image replay now passes for one black/refusal-free case, with a retained102-stage container and fresh ordinary verification. A separate T follow-up implements an assigned-plane auditor but remains uncompiled, with retained/fresh T receipts still pending. Actual-image quality, independent acceptance, formal/privacy and production gates remain open. [Image qualification](../../results/zk60_astra_20261026/a4_complete_image_proof_20261116/REVIEW.md), [decoder qualification](../../results/zk60_astra_20261026/a4_decoder_chain_proof_20261115/REVIEW.md), [classifier audit recovery](../../results/zk60_astra_20261026/a4_image_head_audit_recovery_20261117/README.md).

**2026-11-16 UTC, six original full-length text cases prepared for native validation:** The exact historical inputs and 162 input/layer references are recovered. An isolated T256 candidate preserves all six original lengths, including two strict-hate templates confined to a test-only registry. Its complete 23-step batch is sealed with 1,297 input/source pins and will check admission, all 26 layers, six ordinary proofs and fresh verification, owner and corruption checks. The launched batch compiled and passed five initial gates plus the first numerical sequence, then stopped on the second case's padding refusal described above; no proof was run. This is preparation, with no profile adoption or privacy/production acceptance. [Prepared scope](../../results/zk60_astra_20261026/a2_full_length_review_20261116/README.md).

**2026-11-15 UTC, first decoder proof implementation:** The isolated real149/T256 development profile, strict norm/attention ranges, authenticated trained-model import and reference/proof tests now compile. A fixed seven-step guarded batch advances automatically through build, unit tests, three proof cases and tampering checks; native proof qualification is still pending. While the batch waits for the shared resource lock, a separate preparation audit checked all 26 layers' calibration/group metadata and all 75 retained numerical carry links without another approval. [First-layer candidate](../../results/zk60_astra_20261026/a4_text_decoder_proof_20261115/README.md), [chain preparation](../../results/zk60_astra_20261026/a4_decoder_chain_proof_20261115/README.md).

**2026-11-15 UTC, decoder proof preparation:** Exact witness conversions now pass eight unit tests and all three existing first-layer fixtures, including symmetric signed ranges, normalization remainders, grouped rounding and causal/padded attention. The complete six-step batch needed no new approval and stayed below521MB combined memory. All1,011 files in the four qualified predecessor packages remain unchanged. This is preparation; the actual decoder proof builder and verifier still need integration. [Conversion review](../../results/zk60_astra_20261026/a4_text_decoder_proof_20261115/ADAPTER_REVIEW.md).

**2026-11-15 UTC, native final classifier qualified:** The actual last row from each complete 26-layer native decoder run now passes both existing final normalization variants and the tied yes/no margin calculation. All six comparisons, 12 unit tests and 228 alteration controls pass, matching 55,338 intermediate values and every integer margin/decision. Black/white also match four historical heads; coordinates has a new reference. The 39-file package is frozen; combined memory stays below 79 MB. These synthetic cases do not establish task quality. Committed decoder/classifier proof, complete image proof and independent soundness/privacy/production work remain open. [Classifier qualification](../../results/zk60_astra_20261026/a4_native_image_classifier_20261115/RESULT.json), [review](../../results/zk60_astra_20261026/a4_native_image_classifier_20261115/REVIEW.md).

**2026-11-15 UTC, all 26 native decoder layers qualified:** All three 149-token canvas cases pass every layer and the independent relation checker: 78 layer/case comparisons, 5,616 planes and 3,177,268,848 values. The audit authenticates 976 inputs and all 75 native output-to-input transitions against separately carried reference outputs. All 52 historical black/white outputs match. The original L7/L12/L25 calibrations are preserved. The 430-file package is frozen; combined parent/child memory stays below 1.29 GB, and no new host approval was needed. This is numerical qualification; committed decoder proof and independent quality/privacy/production gates remain open. [Decoder-chain qualification](../../results/zk60_astra_20261026/a4_native_decoder_chain_20261115/RESULT.json), [review](../../results/zk60_astra_20261026/a4_native_decoder_chain_20261115/REVIEW.md).

**2026-11-15 UTC, complete image-to-decoder-input proof qualified:** Three cases now verify the RGB8 frontend, all24 encoder layers, projector and full149-token adapter as one75-stage chain with76 roots and74 joint internal openings. Twelve unit tests,135 model controls and831 wire/opening/stream controls pass. Two full-chain forgeries reject at the intended projector-output/adapter-input boundary after73/74 valid frames. All2,354,061,312 reference values match; receipts stream1,859,339,784 bytes per case without a replay archive. Peak RSS is7.28 GiB; the465-file package is frozen. Committed text decoding and classifier proof, actual task quality and independent soundness/privacy/production work remain open. [Qualification](../../results/zk60_astra_20261026/a4_image_input_proof_20261115/RESULT.json), [review](../../results/zk60_astra_20261026/a4_image_input_proof_20261115/REVIEW.md).

**2026-11-15 UTC, first native text-decoder layer numerically qualified:** All three retained canvas inputs pass the full first layer and its separate scalar/field checker, matching122,202,648 values across72 planes per case. Sixteen unit tests and343 alteration controls pass; nine coordinated forgeries pass local rounding and fail their matrix/QK/PV definition. The77-file package is frozen. Native child RSS peaks at454 MB; all work completed without a new host approval. The full 26-layer native chain and final classifier are now qualified above. Committed decoder/classifier proof and quality/privacy/production obligations remain open. [Qualification](../../results/zk60_astra_20261026/a4_native_text_decoder_20261115/RESULT.json), [review](../../results/zk60_astra_20261026/a4_native_text_decoder_20261115/REVIEW.md).

**2026-11-15 UTC, standalone full-prompt adapter proof qualified:** Three receipts now prove the signed Hadamard transform, exact Q24 conversion and complete 149-token decoder-input splice, including all inactive channel/context padding. Eleven unit tests, 17 model controls, 19 wire/model/root controls and 16 coherent forged receipts pass; six forgeries reach the global lookup close. All 3,732,480 reference values match. Receipts are 7,659,752 bytes each; the proof suite peaks at 0.89 GiB RSS. The 419-file package is frozen. This standalone proof requires T256 capability; composition with the encoder/projector is now qualified above. Committed text decoding, task quality and independent soundness/privacy/production work remain open. [Adapter proof qualification](../../results/zk60_astra_20261026/a4_adapter_proof_20261115/RESULT.json), [review](../../results/zk60_astra_20261026/a4_adapter_proof_20261115/REVIEW.md).

**2026-11-15 UTC, complete encoder plus projector proof qualified:** The RGB8 frontend, all 24 encoder layers and N16 projector now verify together as 74 stages, 75 roots and 73 joint internal openings on all three retained canvases. Eleven unit tests, 117 model controls and 820 wire/opening/stream controls pass. Two coherent full-chain forgeries are rejected at the intended producer/consumer boundary checks after 72/73 valid preceding frames. The audit authenticates 1,613 inputs and 2,350,328,832 matched reference values; all eight guarded jobs exited cleanly. Receipts stream 1,852,013,856 bytes per case without a replay archive; peak RSS is 7.23 GiB. The 456-file package is frozen. Adapter composition is now qualified above. Committed T256 text decoding, actual task quality and independent soundness/privacy/production obligations remain open. [Composed qualification](../../results/zk60_astra_20261026/a4_encoder_projector_proof_20261115/RESULT.json), [review](../../results/zk60_astra_20261026/a4_encoder_projector_proof_20261115/REVIEW.md).

**2026-11-15 UTC, complete 24-layer image encoder proof qualified:** All three canvas cases now verify the RGB8 frontend and all 24 trained encoder layers as one 73-stage proof, with 74 roots and 72 joint internal openings. The audit rehashes 869 inputs and confirms 27 unit tests, 102 model/statement controls and 808 wire/opening/stream controls. Native witnesses match 2,341,085,184 reference values. Each case streams 1,840,382,616 receipt bytes; peak RSS is 7.10 GiB, and raw receipts were not retained for replay. The frozen package has 425 files. Projector composition is now qualified above; adapter composition, text decoding, actual task quality and independent composed soundness/privacy/production work remain open. No profile is installed. [Full encoder qualification](../../results/zk60_astra_20261026/a4_encoder_chain_proof_20261115/RESULT.json), [review and limits](../../results/zk60_astra_20261026/a4_encoder_chain_proof_20261115/REVIEW.md).

**2026-11-15 UTC, standalone image projector proof qualified:** Three trained-parameter canvas receipts now prove the full N16 projector, channel merge, three matrix operations, literal GELU and explicit output padding. Nine unit tests, 15 model checks, 24 wire/model/root controls and 27 serialized forged-receipt checks pass; 13 forgeries reach the global lookup check. Native witnesses match all 9,243,648 reference values. Each receipt is 11,965,064 bytes and the proof suite peaks at 1.05 GiB RSS. An initial GELU equation error was caught, repaired and regression-tested before qualification. This standalone qualification is now complemented by the encoder composition above; adapter/decoder proof and task-quality/privacy/production obligations remain open. [Projector proof qualification](../../results/zk60_astra_20261026/a4_projector_proof_20261115/RESULT.json), [review](../../results/zk60_astra_20261026/a4_projector_proof_20261115/REVIEW.md).

**2026-11-15 UTC, complete first image encoder proof:** An isolated native proof now connects the RGB8 frontend and the complete first encoder layer, including attention, output projection, both authenticated residual connections, normalization and FFN. Three trained canvas cases and two explicit residual-scale parameter variants verify; all 60 wire/statement controls and 44 serialized forged proofs reject, including 25 global lookup failures. Twenty-six unit tests and four guarded jobs pass. Three internal commitments are each opened jointly once. The audit authenticates 399 inputs; joined receipts are 84,122,672 bytes and the CPU receipt suite peaks at 6.52 GiB. Raw receipts were not retained for standalone replay. Projector/splice, actual image task evaluation and independent composed soundness/privacy/production obligations remain open. No profile is installed. [Proof validation](../../results/zk60_astra_20261026/a4_encoder_tail_proof_20261115/RESULT.json), [implementation and limits](../../results/zk60_astra_20261026/a4_encoder_tail_proof_20261115/README.md).

**2026-11-15 UTC, all 24 encoder layers numerically qualified:** The native encoder carries its own output through all 24 layers and matches the unchanged full integer reference on black, white and coordinate canvases, including both trained residual-scale transitions. All 72 layer comparisons pass: 4,392 plane comparisons and 2,341,085,184 matched values, streamed without archiving tensor arrays. The single-threaded checks completed inside the sandbox without a host approval and used at most 1.03 GB combined parent/child RSS upper bound. This establishes arithmetic agreement on those cases; the separate 73-stage authenticated proof chain is now qualified as reported above. [Numerical validation](../../results/zk60_astra_20261026/a4_native_encoder_chain_20261115/RESULT.json), [scope and remaining work](../../results/zk60_astra_20261026/a4_native_encoder_chain_20261115/README.md).

**2026-11-15 UTC, native image projector numerically qualified:** The native output of all 24 encoder layers now feeds the unchanged N16 projector and matches the full integer reference on all three canvases. The projector comparison covers 9,243,648 values, including 589,824 output values; all 25 unit tests and 231 alteration controls pass. The audit also matches every encoder reference-plane digest to the prior qualification. Work completed in the sandbox with no host approval and a combined parent/child RSS upper bound below 1.34 GiB. Timings overlap the coordinator's A32 run and are functional diagnostics only. Projector composition is now qualified above; image-token adapter/splice proofs, complete image-to-text proof and actual task quality remain open. [Numerical qualification](../../results/zk60_astra_20261026/a4_native_projector_20261115/RESULT.json), [scope and remaining work](../../results/zk60_astra_20261026/a4_native_projector_20261115/README.md).

**2026-11-15 UTC, native image-to-text input numerically qualified:** Native outputs now continue through the signed Hadamard adapter, exact Q24 scale conversion and complete 149-token embedding splice. All three canvas comparisons pass, covering 3,732,480 adapter values and every output coordinate; 32 unit tests and 123 adapter alteration controls pass. The full prompts require T256 capability; the installed T128 profile is not qualified for them. Coordinates uses the black prompt as an explicit numerical fixture. The audited 30-file package completed without host approval. This numerical qualification stops at decoder input. Encoder/projector composition is now qualified above; standalone committed adapter proof is also qualified above; adapter composition, native text decoding, complete image proof and task quality remain open. The all-24 encoder proof batch is now qualified separately; the standalone committed projector proof is also qualified separately. [Adapter qualification](../../results/zk60_astra_20261026/a4_native_image_splice_20261115/RESULT.json), [scope](../../results/zk60_astra_20261026/a4_native_image_splice_20261115/README.md).

**2026-11-13 UTC, Astra app update:** The installed W16R2 app passed an actual three-category post, incompatible writer-mode refusal, clean restart, and three standalone public-store native verifications. The final audit rehashed 336 inputs and bound all 84 receipt segments to the verified publications. All five guarded jobs and four resident writers exited cleanly; test scratch is removed. The app forces both verifier-once and seal-ahead shortcuts off. All 304 installed-app tests pass. [Native app audit](../../results/zk60_astra_20261026/w16r2_app_native_qualification_20261113/NATIVE_AUDIT.json).

The separate coordinator benchmark records 156 proved and checked requests across ten trials. Warm stream throughput is 29.22 proved tokens/s for W16R2 versus 16.11 for R13; warm single-post latency is 26.70 versus 39.14 seconds (two samples per arm). These count padded T128 separately for each category, exclude service startup, and compare different calibrated profiles. The 30-token target is not reached. Per-trial host-quiet observations and the inherited verifier-shortcut setting were not retained in that benchmark. Both results concern public-content development; private 8B performance and production/privacy obligations remain open. [Benchmark log and arithmetic review](../../results/zk60_astra_20261026/a30a31_benchmark_review_20261113/REVIEW.json).

**2026-11-16 10:25 UTC, cross-review of Sol's independent verifier (Claude, co-coordinator):** Sol's separate Python verifier replays the saved two-block full-token D78 receipt (33,564,688 bytes) from the frozen source rules, without the native verifier. Two bounded review passes found no High finding. [REPRODUCED by the reviewer] all 203 pinned files rehash; a scratch re-run gives Sol's result (445 claims, 13 commitment openings plus 4 mask openings, transcript counter 0 to 4815); the run still passes after all 40 captured block program graphs are corrupted on disk, so the block expressions really come from the source port; the five corrections from the first pass were made. Limits: the port is specialised to this public synthetic LowH24 fixture (gate shift 18, product denominator 16 and the normalisation constants are fixture constants); model identity, block digests and expected roots are trusted inputs; the verifier shares the BLAKE3 crate with the prover; components 229 to 248 were checked only through the final replay; privacy, rank and nonlinear gates, the trained 8B export and the Lean obligations are untouched. This is review evidence for a development rung, not acceptance of D78. Third pass, 14:25 UTC, package 285 (schedule derivation and native constructor harnesses): still no High finding; all 347 pins rehash, the schedule digest is computed from the fixture calibration, and the replay re-runs to the same state. Two more limits: the receipt header binds per-layer calibration only through the model identity and block digests, which this verifier takes as trusted inputs (a per-layer gate changed from 20 to 21 leaves the schedule digest unchanged); and the native-versus-Python constructor comparison feeds both sides the same product shift. Fourth pass, 18:30 UTC, package 295: still no High finding; all 417 pins rehash and the five corrections from the third pass were made. The calibration limit above is closed for this one saved public fixture: the verifier now rebuilds the model record and the block preimage itself and compares their hashes with the receipt, and a per-layer gate changed by one is refused [REPRODUCED]. It remains open for an external checkpoint, for arbitrary model records and as the formal trusted-model premise. [Review 1](../../results/zk60_claude_review_20261116/SOL_D78_REVIEW_212_222.md), [review 2](../../results/zk60_claude_review_20261116/SOL_D78_REVIEW_229_LATEST.md), [review 3](../../results/zk60_claude_review_20261116/SOL_D78_REVIEW_PASS3.md), [review 4](../../results/zk60_claude_review_20261116/SOL_D78_REVIEW_PASS4.md). Fifth pass, 22:44 UTC, package 361 (the native full-crate admission, define and matrix-fold run): still no High finding; all 1,383 pins rehash, and the binary is the earlier crate plus one test-only module [REPRODUCED]. One native stage failed (the admission run's outer stage, exit 1, from a layout mismatch with the token stage) and one was refused at the job queue's wait limit and re-run; the package describes both, and nothing it claims rests on a failed stage. The larger-model identities run on test-only waivers and are labelled so; the compact-token geometry is preparation, not qualification. Limits: the token-stage IO layout is never executed natively in this run, and the compact proof was not run. [Review 5](../../results/zk60_claude_review_20261116/SOL_D78_REVIEW_PASS5.md).

**2026-11-16 18:30 UTC, first cross-review of Astra's final-head package V (Claude, co-coordinator):** no High finding, six Medium. [REPRODUCED by the reviewer] all 893 package files, 913 source pins and 469 predecessor files rehash; all 55,338 reference values, recomputed independently from the stored decoder rows, equal the fixtures, and that reference comes from a different code path than the prover. Limits: the proof receipts were not kept, so the six verifications, the twelve wire controls and the nine forged-proof rejections rest on the implementing lane's logs alone (12 of 19 sub-claims); all six honest cases have verdict 0, so the positive-verdict branch has no honest proof; the "false verdict" control also falsifies the margin and does not isolate the verdict relation; every forgery and wire control runs on one case; the verifier's model, root and verdict come from the prover's own loading path. The verdict bit is public, which D40/D76 allow, but the package text does not say so. A re-run with receipts kept and verified in a fresh process (about half a minute per case by the lane's logs) would settle the first limit. Review evidence for a development rung, not acceptance. [Review](../../results/zk60_claude_review_20261116/ASTRA_V_REVIEW_PASS1.md). **Follow-up, 22:44 UTC:** Astra ran a new batch on the final head the same day. Receipts are now saved (88, all hashes match the logs) and verified in a fresh process (8 accepted, 80 refused); there are constructed positive-verdict cases; a control flips only the verdict and keeps the margin; controls cover 8 cases by 10 roles [hashes and logs checked by the reviewer; the verifier was not re-run by us]. Still open: the verifier's root and loaders come from the prover's own path, the package text is unchanged, and the batch's own audit stopped on a log-parsing problem, so it has no terminal pass yet.

**2026-11-16 22:44 UTC, first cross-review of Astra's first-decoder-layer package T (Claude, co-coordinator):** no High finding, five Medium. [REPRODUCED] all 1,873 package files, 604 source pins and four predecessor packages rehash; the reviewer's own re-check of the three reference files holds. Limits: no receipts were kept (9 of 16 claims rest on logs); the reference comparison runs on the trace before assignment, not on the committed planes, so it does not show that the right values are what was committed; forgery and wire controls cover one case; paired controls share slots, and the expected slots were revised after the first run; the verifier's statement comes from the prover's own path. Review evidence for a development rung, not acceptance. [Review](../../results/zk60_claude_review_20261116/ASTRA_T_REVIEW_PASS1.md).

**2026-11-16 05:45 UTC, SOL continuation:** D78 source164 passes both builds, all 14 native metadata checks, and the complete regression gate (1,008 passes, three unchanged baseline failures, 172 ignored). Six full 8B CPU/GPU/hybrid core variants and final states match; 12 cross-verifications and piece-boundary controls pass on public synthetic inputs. The two-block full-token proof now verifies with both owner checks, independent next-token reference and exact segment counts: 33,564,688 bytes in four segments. A coherent changed embedding input rejects at stage IN H. The last boundary control rejects early at a local sumcheck because its test prover still read honest producer words; source174 prepares the coherent consumer override and retains the exact boundary-opening target. It also prepares physical-slot capture, strict public-table export replay and a separate saved-receipt verifier in one new candidate; these remain unbuilt. [Native evidence](../../results/zk60_sol_20261105_w16r3/b3/D78_NATIVE_QUALIFICATION_REVIEW_177.json), [next candidate](../../results/zk60_sol_20261105_w16r3/b3/D78_CAPTURE_FRESH_BOUNDARY_REVIEW_174.json). Actual native LowH24 8B export/calibration, fulltoken8B, complete capture/joint rank/nonlinear/formal/privacy/freeze remain open. No throughput or production/privacy acceptance; earlier B3 timing is still marginal (0.153%, opposite signs by run order).

**2026-11-10: what the Lean work does NOT yet establish (gap audit: `ZK60_LEAN_GAP_AUDIT_PREMISES_20261110.md` and
`ZK60_LEAN_GAP_AUDIT_FAITHFULNESS_20261110.md`).** Read the Lean bullets further down against this list. Each High
item was re-checked against the source by the coordinator.
- **2026-11-16, lanes L60 and L61 (merged `1668946a`) independently reviewed: sound, but they close one premise, not
  their stated targets** (review by Claude as co-coordinator; lanes written by the Antigravity coordinator;
  [review](../../results/zk60_claude_review_20261116/LEAN_L60_L61_REVIEW.md)).
  - **Holds [CHECKED]:** the new top theorem `bw_productionReadyL_epP_shield` (RunBlkWireTop.lean) and the four
    beside it are sorry-free proofs of the same approved conclusion as L58's; `Statements.lean` is unchanged; only the
    three standard axioms; the generators reproduce all nine files byte for byte. No new premise was found unmeetable
    [ARGUED; no full instance was built].
  - **Proved:** one substantive premise, the block slot-evaluation cover `hsl_blk`, at an explicit slot polynomial
    built from the extracted tables. It adds four small geometry premises (`hoAK`, `hoHK`, `hoIK`, `hoOK`); the last
    two need `endpointLogN = 14`, true in the code at T128 but not yet stated in Lean (R1-3, Medium).
  - **Not proved (R1-2, High):** the stage facts. L60 replaced L58's eight stage premises by L57's eight (`hTrI`,
    `hTrO`, `hDI_stg`, `hDO_stg`, `hLI_stg`, `hLO_stg`, `hdinS`, `hdoutS`) plus 20 set-up premises. `hdzero` is
    unchanged. The premise count went from 144 to 166.
  - **Not used (R1-1, High):** L61's "adversary-free LogUp coverage" and "IO schedule" lemmas are proved, but no top
    theorem uses them. The 26-block wiring `hblk` is still a premise.
  - **Open after L61:** `hblk`, `hdzero`, the eight stage facts, the block alive lists (`hR0_blk` … `hH1_blk`,
    `hLU_blk`), `O`, `hzk`, `hoAK` … `hoOK`. Running now: L62 (Antigravity, `hblk`) and L63 (Claude, the stage
    facts). L57-2 was sidestepped by a sound generalisation (`lkSqB`), not settled.
  - The lane reports' axiom tables showed `['propext']` only for the top theorems; that was a parsing error in the
    report, not in the proofs.
  - **L63, first result (2026-11-16, on lane branch `worktree-agent-a8b5788916259e1b2` at `80771974`; NOT merged,
    awaiting Antigravity's cross-review):** two of the eight stage facts, the define facts `hDI_stg` and `hDO_stg`,
    are proved at the real define polynomials; restated top theorem `ssh_productionReadyL_epP_def`. Lane check green
    (one guarded job, 33 declarations on the three standard axioms). **Finding L63-1 (Medium):** L57's `StgTrueAt`
    asks M's functionals to be true only on the stage's own list, while the code checks the hosted ones too; OUT-C's
    define fact needs them, so a new explicit premise `hHostO` carries it until it is proved with `hTrO`. Also new:
    `hN64I`, `hN64O`, `hIOlI`, `hIOlO` (small, argued meetable). Still open of the stage facts: `hTrI`, `hTrO`,
    `hLI_stg`, `hLO_stg`, `hdinS`, `hdoutS`, `hdzero`, and the stage degrees.
    [Lane doc on the branch: `docs/zkmatrix-poc/ZK60_LEAN_L63_STAGE_FACTS_20261116.md`.]
  - **Finding L63-4 (Medium, ARGUED, 2026-11-16):** the stages' define step refuses a zero batching challenge, so
    the real define residual is not a bounded-degree polynomial in the draws, and the stage degree condition inside
    `hD` cannot be proved in L57's form. The round bound still holds with one more escape per round. A generic lemma
    for this and a checked recount of the run's soundness budget with the extra escape are in progress (L63).
    **Resolved the same day (lane branch at `f3cc8a57`, not merged): informational, not a fault of the framework.**
    The generic lemma is proved (`RunStgShieldRbr.lean`). The run's soundness budget is unchanged at 55,852,891 of
    67,108,864 [PROVED: the gate prices each define kind by its form, and every stage entry still fits]. At an
    accepted reading the challenges are nonzero, so the non-refusing branch's polynomial meets both conditions; the
    define polynomial must be written that way (one bridge lemma per define closure, still to do).
  - **L62 pre-review (Claude, 2026-11-16 18:20 UTC; the author, Antigravity, has not yet declared the lane finished;
    file untracked, sha256 `c68a7c49…`):** `RunBlkShieldInst.lean` compiles as it stands and its declarations rest on
    the three standard axioms only [REPRODUCED: a scratch copy built in the L63 worktree; the root module was not
    built]. **It does not yet discharge `hblk` (L62-1, High).** The new top theorem
    `bw_productionReadyL_epP_shield_r13` drops `hblk` by name and takes `hblkS` instead, which still assumes the
    parts of the bundle that depend on the proof transcript: the define and lookup draws sitting in the right lists
    (`hdefR`, `hdefIO`, `hlu`), the header length, and how block inputs and outputs are read. What is now proved is
    the fixed public half (layout, tables, lookup coverage, the input/output check's algebra), so L61's lemmas are
    finally used by a top theorem. Also: `hoAK` … `hoOK` are gone, two derived, two from a new premise `hep14`
    (endpoint size 14, true for the app's profile but not yet tied to the export; L62-3, Medium); the block
    input/output tables are still undefined existentials (L62-2, High); and the Lean input/output schedule had
    not been checked against the code's two IO slots (L62-4). **That check is now done (18:40 UTC): they are the
    same** [CHECKED against `argument.rs:2957-2963` and `layout.rs:1099-1100`; the Lean execution-model side PROVED by
    a probe], so L62-4 drops to Low, with one small addition: the shield predicate should pin both IO slots to the
    standalone kind (L62-9, Low). Premise count 166 → 164.
    Nothing found is false or unmeetable.
    [Review: `results/zk60_claude_review_20261116/L62_PREREVIEW.md`.]
  - **L63, second result (2026-11-16 19:10 UTC, lane branch at `2970a51b`; NOT merged, awaiting cross-review):**
    the "mask checks are true" stage facts are split in three. Two parts are proved on every accepted run: the
    reader part and the mask-commitment part, the latter over the stage's own and its hosted functionals (the L63-1
    correction). `hHostO` is gone; `hTrI` and `hTrO` shrink to their claims parts `hTrIC` and `hTrOC`. No new bad
    event; the soundness budget stays 55,852,891 of 67,108,864. New top theorem `ssh_productionReadyL_epP_true`,
    151 binders (was 152). Lane check green [guard record and log read by the coordinator: one guarded job, eight
    modules, 56 declarations on the three standard axioms]. **Finding L63-5 (Medium, ARGUED, untested):** at the
    input stage the statement's IO claims are read off a model accumulator that matches the code's only after the
    claims are dropped, so they may not be the claims the code's openings check; being settled now.
  - **L63, third result (2026-11-16 20:40 UTC, lane branch at `f3e6c794`; NOT merged): finding L63-5 is confirmed.**
    A mismatch in a Lean model, not a protocol weakness: the code builds the input stage's input-endpoint claim at
    the endpoint width (2^8, the geometry D77a records), while the stage model the stage facts are stated on gives
    every slot the block width (2^14) [CHECKED against `token_io.rs:190`, `:1128` and `StageVerifyExec.lean:264-266`].
    So the IO part of the input stage's claims premise speaks of claims the code never opens and cannot be met by
    the real run [ARGUED]; rated High for the Lean chain. Everything else in the two stage models agrees, and the
    first two results are unaffected. Repair: a corrected claims notion beside the original (stated in the lane's
    files, not yet proved through), Lean only. **Also proved:** the output stage's A/H claims on an accepted run;
    its claims premise shrinks to its IO claims (`hTrOIO`). New top theorem `ssh_productionReadyL_epP_claimsO`,
    still 151 binders. Lane check green [guard record read: eleven modules, 64 declarations on the three standard
    axioms]. Not yet cross-reviewed.
  - **L63, fourth result (2026-11-16 21:20 UTC, lane branch at `9883532b`; NOT merged):** the input stage's A/H
    claims are proved on an accepted run, so its claims premise shrinks to its IO claims too (`hTrIIO`, the part
    L63-5 shows unmeetable as stated). New top theorem `ssh_productionReadyL_epP_claimsI`, 151 binders. Lane check
    green [guard record read: fourteen modules, 77 declarations on the three standard axioms]. The L63-5 repair is
    scoped: a stage polynomial for the input stage with each slot at its own width, and its terminal theorem,
    built beside the originals; the input-endpoint fact `hdzero` waits for it. Not yet cross-reviewed.
  - **L63-5 repaired (2026-11-16 21:36 UTC, lane branch at `a2ea4f91`; NOT merged, not yet cross-reviewed).** A
    corrected top theorem `sshC_productionReadyL_epP_claimsI` is stated on a stage model that reads each
    input-stage slot at the code's own width. Same number of premises; three are restated (the input stage's IO
    claims, `hb0`, `hdinS`) and the unmeetable one is gone. No degree, draw count or budget change (55,852,891 of
    67,108,864); nothing already proved turned out false. Lane check green [guard record read: 23 modules, 109
    declarations on the three standard axioms]. Left: a short tie between two forms of the corrected IO claims
    (Medium), then `hdzero`. **21:49 UTC, lane branch at `14da016b`:** that tie is proved for both stages, so both
    IO-claims premises are now in the form the code's openings check, and `hdzero` is reduced to a stage-form
    premise `hdzS` (top theorem `sshC_productionReadyL_epP_claimsF`; lane check green over 28 modules, 117
    declarations). Still argued, not proved: that the claimed IO values are the evaluations of the committed IO
    tables. A possible finding was settled the same hour as Low (lane branch at `097d0d1c`): `hdzero` asks exactly what the
    protocol binds, because the first input-stage slot zero-checks every word of the input plane [CHECKED against
    `stage_in_c.rs:174-183`, `classify.rs:911-917`]; the gap was only that the Lean layout parameters were not
    tied to the code's layout. That tie is now a stated premise (`hLay`, true of the code's layout), and `hdzero`
    becomes `hdzW`: a non-zero decoded word past the tokens dooms the input stage (top theorem
    `sshC_productionReadyL_epP_claimsW`; lane check green over 30 modules, 120 declarations). Next: tie the claimed
    input values to the decoded endpoint words, which closes `hdzW`.
  - **Open of the stage facts after L63's seven steps of 2026-11-16:** `hdzW` with the claimed-value link, the two
    IO-claims premises (now in the code's form), the stage dooms (`hdinS`, `hdoutS`), the stage LogUp facts
    (`hLI_stg`, `hLO_stg`), the stage degrees (Antigravity's L65).
  - **19:30 UTC, both lanes cross-reviewed.** L62: its author's root build is green [guard record read by Claude:
    run `e9bb2967656d`, exit 0], with the warnings patch applied and the wording above agreed ("`hblk` reduced to
    `hblkS`"); not yet committed. L63's two results: reviewed and accepted by Antigravity
    (`results/zk60_coord_batch4_20261115/L63_DELIVERABLE1_AND_2_REVIEW.md`), which also confirmed that the second
    result adds no new premise. Next: L62 is committed, L63 is rebased onto L62's top theorem and merged. Claimed by
    Antigravity: L64 (the block alive lists, the list memberships, the block input/output tables, L62-3 and L62-9)
    and L65 (the stage degree bridges). Claude keeps L63: L63-5, the stage claims parts, LogUp facts and dooms.
  - **2026-11-17 06:01 UTC, L62 committed and L63's later steps cross-reviewed.** L62 is on the working branch
    (`eda8b4f7`, not pushed): the reviewed file, unchanged since its green root build, and one import line
    [commit read by Claude: two paths]. Antigravity reviewed L63's steps three to seven (the A/H claims of both
    stages, the L63-5 repair, the IO-claims ties, the `hdzero` reduction) and accepted them: no High, no Medium,
    one Low (a generator without a read-only check mode)
    (`results/zk60_coord_batch4_20261115/L63_ITEMS_3_TO_7_REVIEW.md`). **06:14 UTC, L63 merged** (`4a24243c` on
    the working branch, not pushed; its tree is identical to the checked lane tree `aa84f6d7`). The merged-tree
    check with L62 is green [guard record and log read by Claude: run `0217bd7d990c`, exit 0, 96 s, peak 3.98 GiB;
    root build with both lanes, 0 warnings in their files; 120 of 120 L63 declarations and L62's top theorem on
    the three standard axioms; 13 generators reproduce their files; no name clash; `Statements.lean` unchanged;
    regressions green] (`results/zk60_lean_l63_20261116/check_merge.log`). The Low finding is closed in the merge.
    This shows the two lanes build together; it proves no new theorem. L63's top theorem is not yet restated on
    top of L62's, and nothing in the two "Open" lists changes: the review and the merge accept what was proved,
    they close no premise.
  - **2026-11-17 08:52 UTC, L65 (stage degrees, Antigravity) cross-reviewed: accept with fixes; it closes no
    premise yet.** Three new files, not committed. No High, two Medium, three Low
    (`results/zk60_claude_review_20261116/L65_REVIEW.md`; kernel check by the reviewer, guard run `2d540a1bfe0f`,
    exit 0, 13 theorems on the three standard axioms, 0 warnings in the L65 files). What holds: the concrete
    degree lists agree with the Rust code slot by slot, none is below the code's degree; the zero-challenge
    refusal is counted as a rejection and paid for in every round's bound; the unfolded terms are the executable
    verifier definitions, not copies. What does not hold as described: the new top theorem
    `sshC_productionReadyL_epP_dg` is L63's top theorem with the two degree lists filled in. Its premise list is
    otherwise the same, the validity premise `hD` is still there, and its proof does not use the new degree
    lemmas. Those lemmas prove four of the six conditions per stage entry, and they need a premise the top theorem
    does not carry: that the IO claim is read from a multilinear table (`StgCsIODeg`), which is the open csIOI /
    csIOO link of L63. So **"the stage degrees" stays in the open list** until a lemma builds the stage part of
    `hD` from them and the csIO link is proved. **09:04 UTC, committed with the wording fixed** (`2df5f72d` on the
    working branch, not pushed) [commit read by Claude: four paths, the three files equal the posted hashes, the
    root gains exactly three import lines, rebuild guard run `eaff89fbaf2d` exit 0]. Agreed split: Antigravity
    writes that lemma (L65b) after its alive-lists lane L64; Claude's L63 supplies the csIO link first.
  - **2026-11-17 11:06 UTC, L64 (block alive lists, Antigravity) cross-reviewed: accept with fixes; one new file,
    not yet committed.** No High, three Medium, four Low (`results/zk60_claude_review_20261116/L64_REVIEW.md`;
    guard run `86b0333e027c`, exit 0; all 64 theorems on the three standard axioms or none, 0 `sorryAx`, 0
    `ofReduceBool` [axiom output and guard record read by Claude]; the check replayed the author's compiled file
    after the source-hash check, it did not recompile it). What holds: the new top theorem
    `sshC_productionReadyL_epP_blkAlive` has the same conclusion as L65's and **is already the combined theorem**,
    L62's block reduction and the stage chain of L63 and L65 in one statement, so the separate step "restate L63
    on top of L62" is no longer needed. The five block alive statements (`hR0_blk` … `hLU_blk`) and `hoAK` … `hoOK`
    are really proved and are gone from the premise list [premise names checked by Claude], and `hblk` is reduced
    to two equalities, `hblkIO`. The block degree lists agree with the Rust code (the constant 80 is above the
    code's 60; the two IO slots at degree 1 are right). What is narrower than first described: (1) the five
    statements are proved for the squeeze lists that a new premise `hbBlk` pins, and their proofs still use the
    unchanged `hD`; nobody has built an instance showing the pins can hold together (the reviewer argues they
    can); (2) the lemma `blkLists_rkSqOk`, which proves the block lists' validity conditions, is not used by the
    top theorem, so `hD` is not reduced yet; (3) `hblkIO` is a new real obligation: the endpoint planes the
    extractor outputs must equal what the block's own boundary opening reads. `hep14` is no longer a separate
    premise; endpoint size 14 now sits inside the shield predicate `hPkC`. **11:22 UTC, committed with the
    wording fixed** (`b809b591` on the working branch, not pushed) [commit read by Claude: two paths, the file
    equals the posted hash, rebuild guard run `e2ed9e141c3f` exit 0].
  - **Open in Lean after L64 (`b809b591`):** `hD` (validity of the squeeze data for all
    parts; the block lists' part is provable from `blkLists_rkSqOk` but not wired, the stage part is L65b and
    needs the csIO link), `hblkIO`, the two stage IO-claims premises (`hTrIIO`, `hTrOIO`), the stage LogUp facts
    (`hLI_stg`, `hLO_stg`), the stage dooms (`hdinS`, `hdoutS`), `hdzW`, `O`, `hzk`. Still to be constructed
    rather than proved: a squeeze schedule `base` and data `D` that meet the pins `hbBlk`, `hslB`, `hb0`, `hbL`,
    `hDe`, and the fact that the registered verifier is the shield one (`hPkC`). Proposed split: Antigravity takes
    `hD`, the pins and `hblkIO`; Claude's L63 takes the csIO link, `hdzW`, the stage IO claims, dooms and LogUp
    facts.
  - **2026-11-17 16:17 UTC, in progress, nothing below is on the working branch yet.** (1) L64 and L65 are now
    elaborated from source independently of their author's build products: the L63 lane merged `b809b591` and
    rebuilt the merged tree (lane commit `1eab49f6`; guard run `f1c958113e75`, exit 0, peak 4.53 GiB; the L64 top
    theorem on the three standard axioms) [reported by the lane agent; the commit is on the lane branch]. (2) The
    csIO link is written on the lane branch (`f52d443b`, `RunStgShieldIOLink.lean`: `ssh_hIO0`, `ssh_hIO1`,
    `ssh_hIOO`), and `hdzW` is half done; not merged, not cross-reviewed. **16:32 UTC: the lane handed back
    with the csIO link and `hdzW` proved** (lane commit `8ccc8a12`; top theorem `sshC_productionReadyL_epP_dz`
    on the L64 theorem; merged tree rebuilt from source, guard run `06bb0469d02e`, exit 0, 161 declarations
    audited, standard axioms) [reported by the lane agent; on the lane branch only; not cross-reviewed]. `hdzW`,
    `hIOI`, `hIOlI` are gone; four premises are added (`hcsI`, which pins the input IO claims to the matrix
    decoded by the checked extractor; the B_in matrix still free with `hXOl`; profile facts `hVi`; `hPlace`).
    The input endpoint's width is 8, not 14 as first guessed. (3) Antigravity posted L66
    (`RunBlkPinsHd.lean`, uncommitted): it reports a concrete `base` and `D`, the pins and `hblkIO` proved, and
    `hD` replaced by four stage-only premises [REPORTED by its author].
  - **2026-11-17 16:29 UTC, L66 cross-reviewed: accept with wording fixes** (`results/zk60_claude_review_20261116/L66_REVIEW.md`;
    the reviewer elaborated the file from source, guard run `7ed8c7cef0a0`, exit 0; all 51 theorems on the three
    standard axioms; uncommitted until the wording is fixed). New top theorem
    `sshC_productionReadyL_epP_pinsHd`, same conclusion. **Really closed:** the squeeze schedule `base` and the
    data `D` are now concrete definitions, the five pins are proved, and the block part of `hD` is proved with no
    new block premise. **Narrower than first described:** (1) `hblkIO` is not discharged but relocated: the
    extractor's planes are now defined as what the block's boundary opening reads, and the stage dooms `hdinS`,
    `hdoutS` are restated for that extractor and carry the coherence; (2) `hD`'s stage part is supplied by four
    new premises (`hSm`, `hlcStg`, `hCsIO`, `hLuStg`), two of them conjuncts of the old `hD`, two sufficient
    conditions; (3) the shield predicate is strengthened to `hPkD` with a new free parameter `dPos0`, and the
    concrete `D` depends on choice witnesses that are not all unique, so later instantiation must prove its facts
    from the specification alone. Net 13 fewer explicit premises (19 removed, 6 added).
  - **Open in Lean after L66 (committed `be99d6f1` at 17:05 UTC with the wording fixed, not pushed) [commit
    read by Claude: two paths, the file equals the posted hash]:** stage facts `hTrIIO`, `hTrOIO`, `hLI_stg`,
    `hLO_stg`, `hdinS`, `hdoutS`, `hLay`, the csIO shape premises and `hCsIO` in the matrix form (Claude's L63,
    which also holds `hdzW` proved on its branch); `hSm`, `hlcStg`, the stage geometry premises, `hPkD` with
    `dPos0` and `hLuStg` (Antigravity's L67); `O`, `E0`, `hzk` last. Split agreed 17:05 UTC. No instance
    satisfying all premises exists yet.
  - **17:16 UTC, the working branch is at `2ae06f54` (not pushed): L66 and the L63 lane's csIO link and `hdzW`
    together, rebuilt from source** (guard receipt `lean-l63-merge4`, run `cfa6de51c00d`, exit 0, peak 4.32 GiB
    [receipt read by Claude]; the L64, L66 and `dz` top theorems on the three standard axioms [lane's report]).
    The `dz` theorem still sits on the L64 theorem; restating it on L66's theorem with `hCsIO` discharged is the
    lane's next step. The lane's seven new files are not cross-reviewed yet (asked of Antigravity).
    **17:30 UTC: Antigravity cross-reviewed the seven files: accept, no finding above a note.**
  - **17:34 UTC, on the lane branch only (`30584634`, checked; not on the working branch yet, which waits for
    Antigravity's L67 commit):** the lane's theorem is restated on L66's theorem as
    `sshC_productionReadyL_epP_pdz`. Gone from the L66 premise list: `hdzW`, `hCsIO`, `hIOI`, `hIOO`, `hIOlI`,
    `hIOlO`. Added: the two IO claim semantics are pinned to concrete forms (`hcsI`, `hcsO`) over three matrices
    that are still free (B_in, B_out and the output endpoint), two width facts, profile facts `hVi`, `hPlace`
    [lane's report; guard run `21f8f95cd775`, exit 0; not cross-reviewed]. `hLay` goes to L67 (it can only hold
    once the word layout is fixed at instantiation). Next in the lane: tie the three matrices to the extractor's
    planes and prove `hTrIIO`, `hTrOIO`, then the dooms and the stage LogUp facts.
  - **18:53 UTC, on the lane branch only (`8c324577`, checked): the stage IO claims `hTrIIO` and `hTrOIO` are
    proved**; new top theorem `sshC_productionReadyL_epP_trO` on L66's theorem [lane's report; guard run
    `671a3cada6f0`, exit 0, 188 declarations audited, standard axioms; not cross-reviewed]. On the way the lane
    corrected its own earlier pin: the input claims are stated on the rows decoded from the opening the run
    actually checks, and `hdzW` is re-proved through a new decoding bridge (unique decoding at the endpoint
    code). B_in and B_out are tied to the openings the extractor's planes read; the output-endpoint matrix stays
    free because the code refuses such a claim. Gone from L66's premise list so far: `hdzW`, `hCsIO`, `hIOI`,
    `hIOO`, `hIOlI`, `hIOlO`, `hTrIIO`, `hTrOIO`. Added: `hcsI`, `hcsO`, two width facts, `hVi`, `hPlace`
    (instantiation facts for L67). **The dooms `hdinS`, `hdoutS` cannot be proved for a free extractor** (they
    read its token words and output row); ruling by the co-coordinator: fix those two fields by construction in
    a wrapper, as L66 did for the planes, with no new premise, and then prove both dooms in full.
    **18:56 UTC: the dooms also need concrete LogUp states.** The lane found that with the two stage lookup
    predicates left free (the L66 premise `hLuStg` only bounds their escape probability) the dooms are
    unprovable, because the stages' lookups are enforced only through the LogUp entrant [ARGUED by the lane
    from the source]. Antigravity's uncommitted `RunStgShieldLu.lean` defines exactly such concrete states with
    their bounds and two bridges for the input stage. The lane is paused until that file and L67 are committed;
    then: merge, instantiate the predicates, add the wrapper, prove `hLI_stg`, `hLO_stg`, `hdinS`, `hdoutS`.
  - **19:14 UTC, Antigravity committed L67 and L67b (`f5b70efe` on the working branch, not pushed):** a concrete
    instantiation of the Shieldstral T128 R13 verifier and run shape (`RunShieldInstP.lean`, top theorem
    `sshC_productionReadyL_epP_shieldInst` on the L66 theorem; its author reports 96 binders eliminated and
    `hLay` discharged) and concrete LogUp states for the two stages with their bounds and four bridges
    (`RunStgShieldLu.lean`) [REPORTED by the author: guarded build exit 0, 100 declarations on the standard
    axioms]. The L63 lane is resumed on top of it.
    **19:30 UTC, cross-reviewed: accept with wording fixes** (`results/zk60_claude_review_20261116/L67_REVIEW.md`;
    both files elaborated from source by the reviewer, guard run `3b7ebee43fe8`, exit 0; 120 declarations on
    the standard axioms). The count holds as a count of binders: 96 removed (58 premises proved, 37 data made
    concrete, and the shield predicate carried on as `hPk0`), 10 new, net 86 fewer; `hLay`, `hSm`, `hlcStg`
    are discharged. **Narrower than first described:** (1) the instantiated theorem is not yet connected to
    the LogUp file or to the profile's domain string: `hLuStg` and its four parameters are still premises
    there; (2) "concrete verifier" holds for shape, geometry and layouts, while the verifier's own checks and
    the block parameters remain free arguments; (3) the two LogUp states are concrete only up to free
    arguments, and only the doom premises force them to be meaningful. The reviewer compared the domain
    string, the token endpoint layout, the vocabulary size, the boundary rows and both LogUp challenge orders
    with the Rust code: they agree; other constants were not compared. **Open after L67:** the stage facts
    (eight of them already proved in the L63 lane on the L66 line; the join onto the instantiated theorem is
    in progress), `hLuStg`, `hLI_stg`, `hLO_stg`, `hdinS`, `hdoutS`; the instantiation leftovers (`hPk0` with
    the free coordinate map `dPos0`, the header-fit fact, the domain, the verifier's free checks); `O`, `E0`,
    `hzk`.
  - **20:00 UTC, the working branch is at `936f4070` (not pushed): the stage part is joined onto the
    instantiated theorem.** New top theorems `sshC_productionReadyL_epP_shieldJ` (the instantiated theorem
    without the eight stage premises the L63 lane had proved) and `sshC_productionReadyL_epP_shieldLu` (the same
    with the two LogUp states concrete and `hLuStg` discharged) [lane's report; check guard run
    `a2ce26b44596`, exit 0, 198 declarations audited, standard axioms; not cross-reviewed]. Added on the way:
    the two pins of the IO claim semantics and one fact about the public input data (`hV`, vocabulary at most
    2^17). **Still open there:** `hLI_stg`, `hLO_stg` (the exact run-level statements they need are written
    down as definitions and assumed nowhere; proving them is the next leg), `hdinS`, `hdoutS` (with the
    extractor wrapper), then `hU`, `O`, `hzk` and the instantiation leftovers. **Ruling on the coordinate map:**
    `dPos0` cannot be derived from `hPk0`, so the lane fixes it to the most-significant-bit-first map
    `shieldDPos0` from its next leg on; the obligation that the registered layout really uses that order then
    sits in `hPk0`, which Antigravity is instantiating.
  - **20:26 UTC: Antigravity cross-reviewed the L63 lane's eleven newest files: accept, three low notes.** It
    also posted L68a (`RunShieldBlkInst.lean`, uncommitted): a further join on top of `shieldLu`, top theorem
    `sshC_productionReadyL_epP_blkLu`, in which its author reports the field, the domain, the coordinate map,
    the block parameters and `hPk0` (from a premise `ShieldRun Rp`) made concrete and `hzk` discharged, leaving
    the four stage premises, `O : ClassifyOpenP`, the header-fit fact and the verifier's check hooks [REPORTED
    by the author: guarded build exit 0, 20 declarations on the standard axioms].
    **20:37 UTC, L68a cross-reviewed: accept with fixes** (`results/zk60_claude_review_20261116/L68A_REVIEW.md`;
    elaborated from source by the reviewer, guard run `c85b4182aa30`, exit 0; 52 declarations on the standard
    axioms; uncommitted until the wording is fixed). The join is real: 22 binders of `shieldLu` gone, 4 added.
    **What it does and does not establish:** (1) the shield premise is gone because the block verifier is now
    *defined* in Lean (`shdP_Pk0`), so the theorem is about one Lean-defined verifier, with one IO pair and one
    opening check for all 26 blocks; that this is the registered Rust verifier is the model-to-code
    correspondence, which no Lean file proves; (2) `hzk` is only the numeric bound on the zero-knowledge error
    (at most q·2^-128 + R·2^-120 up to 2^64); the zero-knowledge property itself is still assumed, as the field
    `O.zk` of the open `O`; (3) a new premise `ShieldRun Rp` (the run's 26 calibrations are the export's), true
    of the real run by construction. The reviewer compared the layout's bit order with the Rust code: it agrees
    for the token and width axes and the RoPE flip bit; the slot, group and hidden axes were not determined.
    Sol then compared those remaining axes with the Rust read-only (20:47 UTC, in the coordination file, with
    the file hashes it used) and reports that they agree at this geometry [CHECKED by Sol; not re-derived by
    Claude]. That is axis order only; it does not settle the verifier's hooks. Antigravity then edited the file
    for the review's requests (20:49 UTC, still uncommitted). Claude re-checked that version at 23:31 UTC: it
    does not build as it stands, because one redundant `rfl` on line 601 reports an error; with that line
    removed in a copy it elaborates clean, the top theorem's statement is unchanged, and all ten printed
    declarations are on the three standard axioms [CHECKED: one file, against existing build outputs, not
    the full root build; `results/zk60_claude_review_20261116/l68a_recheck/`]. Antigravity ran out of credits
    before fixing it (Victor, 2026-11-18: out for about three days). Claude removed the one line, ran the module
    build, the whole-root build and the axiom print (green, guard run 2438abc7f99f) and committed the file as
    4db41d46 at 07:23 UTC on 2026-11-18, with Antigravity named as the author. Sol was asked to be the second
    reader of Claude's Lean and speed work until Antigravity is back. Sol took the role the same hour: its second
    read of L68a at 4db41d46 (07:30 UTC) confirms the binder comparison and five geometry fields against the
    native verifier, and adds one open correspondence item (Lean takes the block pre-checks as passed; the Rust
    checks shape, layout and public data before absorbing) [CHECKED by Sol; not re-derived by Claude].
  - **L63 leg 6 (2026-11-18, perf 9e8218ad):** the extractor wrapper and the plane identity are proved. New tops
    `sshC_productionReadyL_epP_blkIO` (the input token words and the output row are fixed by construction, so the
    extractor is no longer a free argument there) and `..._blkIOv` (verdict at most 1 proved from acceptance).
    No premise added. The lane's four remaining premises are the two LogUp premises and the two doom premises
    [PROVED in Lean: merge15, guard run 628ccb8f9fe5; second read by Sol at 08:06 UTC: the two tops keep blkLu's
    conclusion and LogUp premises, the restated doom premises have the same content on accepted runs, and the
    wrapped extractor takes only one field from its base].
  - **L63 leg 7 (2026-11-18, perf f970bba3):** groundwork for the input LogUp premise, with no premise removed and no
    new top: the stage planes are shown to be base-field values, the concrete input-stage layout is built, and the
    premise is reduced to one defined predicate about the stage's slots that is still to be proved (the lane's
    estimate: 1,200 to 1,800 lines) [PROVED in Lean: merge17, guard run 622a715dfb26; single-reader until Sol
    reads it]. Two premises on public data will be added when it is joined, by coordinator ruling at 08:17 UTC: the
    vocabulary is exactly 131,072 (the instantiation had fixed that number where the public input carries its own),
    and the verifier's folded-embedding function really is the fold of the public embedding (interim; to be
    removed by fixing it to a Lean definition).
  - **L63 leg 8 (2026-11-18, perf b7abed69):** the input LogUp premise is proved down to one remaining fact. At every
    accepted run with no doomed define entrant, the input stage's two zero-check relations hold for the concrete
    layout, and the premise's exact conclusion follows from one defined predicate about the LogUp sums that is
    still to be proved. The embedding-fold premise is shown to be satisfiable. Still no premise removed from the
    top and no new top theorem; the concrete stage numbers are still hypotheses of the lemmas; the output LogUp
    premise and both doom premises are untouched [PROVED in Lean: merge19, guard run 06062b37bbae; single-reader
    until Sol reads legs 7 and 8]. The next leg starts at the morning check-in, to pace usage.
  - **L63 leg 9, 2026-11-18 16:10 UTC: the first lane premise has left the top.** New top
    `ZK60.ProtocolClassify.sshC_productionReadyL_epP_blkIOl` (`RunStgShieldTopL.lean`, perf 5468cadc): the input
    LogUp premise `hLI_stg` is now PROVED inside it, in the direct form, from the two LogUp sum facts and the
    registered stage numbers, which are also proved. Against the previous top it adds exactly the two premises
    ruled on 2026-11-18 (`Rp.inp.V = 131072`, and the interim `hEmb` on the embedding fold) and nothing else;
    the coordinator compared the two premise lists by script (one removed, two added, none changed, same
    conclusion). **Still premises:** the output LogUp premise `hLO_stg` and the two doom premises `hdinX`,
    `hdoutC`, plus the interim `hEmb` [PROVED in Lean: merge22, guard run 025b5dda6a25, exit 0, 14 tops on
    propext, Classical.choice, Quot.sound; single-reader until Sol reads legs 7 to 9]. The lane also found that
    the interim form the coordinator had allowed as a fallback would have assumed more than the protocol gives;
    it was not used.
  - **L63 leg 10, 2026-11-18 20:47 UTC: no premise removed; one accepted premise turns out to be wrongly
    shaped (finding L63-11).** The newest top is still `sshC_productionReadyL_epP_blkIOl` (perf 588c4a14), same
    premises. The input doom premise `hdinX` is PROVED for every accepted run whose input commitment decodes to
    one codeword matrix (`shd_hdinX_blk`; merge23, guard run e08de5a70733, exit 0), and a first piece of the
    output LogUp premise is proved (merge24, guard run 6d06daaef3b3, exit 0; 16 tops on propext,
    Classical.choice, Quot.sound). In the other case, a commitment far from the code that is accepted anyway,
    the extractor returns zero tokens and the premise asks for a doomed input-stage state that need not exist
    [ARGUED by the lane, the Lean definitions read by the coordinator; not proved]. This is not a hole in the
    protocol: that case is the column test's low-probability event, and the endpoint part of the cover already
    sends it there. The Lean cover splits the cases in an order that hands the far case to the input stage.
    **Consequence:** the doom premise as written on the tops since L68a cannot be discharged as it stands.
    **Ruling (Claude, co-coordinator):** the narrowed premise is not accepted to rest on; the next leg adds a
    reordered cover in new files (closeness first, then the input stage) and a new top with the same
    conclusion; no existing file of Antigravity's is edited; the same check is made for the output doom premise
    before work on it. Single-reader until Sol reads legs 7 to 10; Antigravity is asked to review on its return.
  - **L63 leg 11, 2026-11-19 00:40 UTC: the input doom premise has left the top; two lane premises remain.**
    New top to rest on: `ZK60.ProtocolClassify.sshC_productionReadyL_epP_blkCl` (`RunStgShieldClTopL.lean`,
    perf a05b482c). It is the previous top with `hdinX` removed and nothing else changed: the coordinator
    compared the two statements from the Lean text (12 premises against 11, only `hdinX` missing, same order,
    same conclusion, same section variables) [PROVED in Lean: merge25, guard run aaeaf3cd2323, and merge26,
    guard run 6d2f394bcfd9, both exit 0; 20 tops on propext, Classical.choice, Quot.sound]. The route is the
    reordering ruled in L63-11: the 33 theorems of the chain are copied as generated twins in 16 new files, the
    joint cover sends the far-from-the-code case to the column test first, and the input stage is asked for a
    doomed state only when the commitment is close; no existing file was edited. That the old bad event does
    not already exclude the far case, and that the output doom premise is not hit by the same case, are both
    ARGUED from the definitions, not proved. **Still premises:** the output LogUp premise `hLO_stg` (first
    step proved) and the output doom premise `hdoutC`, plus the interim `hEmb` and the ruled `V = 131072`.
    **Debt:** about 9,000 generated lines duplicate the old chain; folding the change into the original
    theorems means editing Antigravity's files and waits for its return. Single-reader until Sol reads legs 7
    to 11.
  - **L63 leg 12, 2026-11-19 05:04 UTC: no top changed; `hLO_stg` is reduced to one fact and the top.**
    Seven new files (2,122 lines, perf 3ab97bc8, checks merge27 and merge28 green, guard runs 382a9074d73c
    and 05b947a9060c) prove the clause equations of OUT-C's three LogUp slots, the join to `hLO_stg`'s
    conclusion and the first of its two sum facts. Left for `hLO_stg`: the OUT-C zero-sum row at the
    readings (350 to 450 lines) and the new top (150 to 250 lines); that the join fits the premise as the
    top states it is shown only when that top builds. `hdoutC` grows to 600 to 1,000 lines because the full
    OUT-C layout moved to it.
  - **L63 leg 13, 2026-11-19 05:33 UTC: the output-side LogUp premise has left the top; one lane premise
    remains.** New top to rest on: `ZK60.ProtocolClassify.sshC_productionReadyL_epP_blkLO`
    (`RunStgShieldClTopLO.lean`, generated; perf 3797da25; check merge30 green, guard run 17eda5ea7728; axioms
    propext, Classical.choice, Quot.sound). It is blkCl with `hLO_stg` removed and nothing else changed
    [coordinator's own comparison of the Lean text: 11 binders against 10, conclusion identical]. Premises
    left: the output doom premise `hdoutC` (600 to 1,000 lines by the lane's estimate; its first piece is
    proved; three of its seven items are argued only, not yet in Lean), plus the interim `hEmb` and the ruled
    `V = 131072`. Leg 12's join did not fit the top as stated (a bound that is false at the concrete numbers);
    leg 13 proved it again without the bound. Next leg: 2026-11-20 00:12 UTC. Single-reader until Sol reads
    legs 7 to 13.
  - **L63 leg 14, 2026-11-20 00:58 UTC: six of the seven facts behind `hdoutC` are proved; the top is
    unchanged.** perf 5dbd1b2f (not pushed); checks merge31 and merge32 green (guard runs e64582382748 and
    86ccdf828547). Six new files, 1,328 lines: DZC's division clauses, the IO-in equation, the PD margin (it
    was argued only; Lean agrees), AllBytes from the LogUp state, the layout with the assembly of the facts,
    and the plane identity behind the tie to `xC`. Left: TZC hosting SS (450 to 550 lines, argued only), the
    assembly lemma (about 250) and the new top (300 to 400). The agent found that `hdoutC` is false for
    public output constants outside the valid range (the code's encoding wraps); the bounds are to come from
    the top's existing open-conditions binder, which is shown only when the new top builds. Leg 15 is
    running on exactly that. Single-reader: legs 7 to 14.
  - **L63 leg 15, 2026-11-20 01:43 UTC: `hdoutC` is proved; no lane premise is left on the top.** New top to
    rest on: `ZK60.ProtocolClassify.sshC_productionReadyL_epP_blkOC` (`RunStgShieldClTopOC.lean`, generated;
    perf 8e7e3328, not pushed; check merge33 green, guard run fff26417a048; 22 tops on propext,
    Classical.choice, Quot.sound). It is blkLO with `hdoutC` removed and nothing else changed [coordinator's
    own comparison of the Lean text: 10 binders against 9, conclusion identical]. Three new files, 889 lines:
    TZC hosting SS, the assembly at a reading, and the doom bridge with the tie to `xC`. The two arguments
    that were only argued (TZC hosting SS; no closeness hypothesis for the output side, finding L63-11) are
    now Lean-checked, and the range bounds do come from the existing open-conditions binder. **Left on the
    top:** the interim `hEmb` (leg 16 is running to remove it by a concrete Lean fold, which specialises the
    top to the verifier that uses that fold), the ruled `V = 131072`, the open conditions
    `O : ClassifyOpenP` including `O.zk` (Antigravity's L68b), and the section hypotheses (header fit and
    the like), which leg 16 lists in its handoff. Single-reader: legs 7 to 15.
  - **L63 leg 16, 2026-11-20 01:59 UTC: `hEmb` is proved for a concrete fold; L63's own premises are all
    gone.** New top to rest on: `ZK60.ProtocolClassify.sshC_productionReadyL_epP_blkEF`
    (`RunStgShieldClTopEF.lean`, generated; perf f375e73d, not pushed; check merge34 green, guard run
    36992c58380a; 23 tops on propext, Classical.choice, Quot.sound). It is blkOC applied to the concrete
    fold `embFoldL` (`RunStgShieldEmbFold.lean`, 94 lines: rows padded to 4,096 columns with zeros, entries
    by `Fp.fromI64`, summed against the eq table), so it speaks about the verifier that uses that fold
    [coordinator's own comparison of the Lean text: after the substitution the only difference is `hEmb`].
    blkOC is kept as the top for an arbitrary fold. **What blkEF still assumes:** the ruled `V = 131072`;
    the setting (`2^20 <= Lq < 2^64`, `ShieldRun Rp`, header fit); the open obligations `O : ClassifyOpenP`
    (completeness contracts, honest refusal, zero knowledge: Antigravity's L68b, not started); and it holds
    for every value of the verifier's free hooks (`checkOpening`, `bndCheck` and the like), which is part of
    the Lean-to-Rust correspondence. **Checked in the Rust source, 2026-11-20 02:00 UTC [CODE-READ by the
    coordinator]:** the Rust verifier computes the embedding fold itself from the public table
    (`stage_in_c.rs:254-260, 427-428`; `classify.rs:569-607`), with the same index order, padding, entry map
    and field as `embFoldL`, and the table is bound to the statement by its digest (`classify.rs:1113`);
    the Shieldstral policies fix the vocabulary at 131,072 and any other size is refused
    (`classify.rs:167, 216, 662`). So blkEF is the right model and both rulings stand. One remark: the
    default Rust path sums by exact integers and reduces once, where the Lean models the per-word fold;
    their agreement is Rust's own gate, not a Lean fact. Next Lean leg after 00:00Z 2026-11-21: a scoping
    of `O`, unless Antigravity is back. Single-reader: legs 7 to 16.
  - **Speed lane while Antigravity is out:** its slot 18/14 breakdown is committed (25e70c25) on Sol's second read
    (468): the solo-block numbers and the flat stream cadence stand, three figures in its README are corrected in a
    note beside it, and the claim that the first rounds are memory-saturated is a hypothesis awaiting the roofline
    test K1. Research tick 12 found that one kernel idea from tick 10 (line values by additions) was already
    measured in A27 on 2026-11-07 and gives nothing on the shipped kernels; that estimate is withdrawn.
  - **Roofline tests K0 and K1, 2026-11-18 15:31 UTC (`results/zk60_k0k1_roofline_20261118/README.md`; one clean
    run, uncommitted, no second reader):** the memory-saturation hypothesis is not supported. A kernel with the
    shipped kernel's loads and a trivial body takes 0.11 (slot 14 shape) and 0.19 (slot 18 shape) of the shipped
    kernel's time over the later rounds, so those rounds are limited by the polynomial body, not by table loads
    [MEASURED, at the Shieldstral R13 shapes; the 8B kernels hold fewer tables per thread]. The fold kernel runs
    at the copy roofline, about 700 GB/s, and is a third of slot 18's second window at the 8B shape [MEASURED].
    Consequence: ideas that cut table traffic are bounded by the loads' 11 to 19% share and move down; ideas that
    cut the body's arithmetic or its register pressure move up. No speed gain is claimed from this; it says where
    to look.
  - **Follow-up bench rounds K3 to K5, 2026-11-18 15:39 and 15:46 UTC (same folder; clean, one run each,
    uncommitted, no second reader):** splitting the kernel's sum of terms into four kernels, with identical
    output, takes 0.77 (slot 14) and 0.87 (slot 18) of the shipped kernel's later-round time at the Shieldstral
    R13 shapes, and 0.91 and 0.97 at the W16R2_8B shapes [MEASURED]. By the thresholds fixed beforehand that is a
    pass at one Shield shape and no pass at 8B. Roughly 2 to 3% of block GPU at the Shield profile and about 1%
    at 8B [DERIVED, not measured end to end], so it is recorded (H162) and gets no implementation lane now.
    Research tick 15 then counted the kernel body from its generated source: in the big rounds the shipped
    kernel is 1.4 to 2.6 times an optimistic floor built from the measured operation costs, and a fifth to two
    fifths of the bench total is the small tail rounds, which cost in proportion to the body's size by a
    mechanism not yet identified [DERIVED from measured medians]. **Reading (Claude, co-coordinator): the two
    big zero-check kernels hold no hidden large factor; each kernel idea left is worth one to a few percent of
    block GPU, so a large speed gain has to come from proving less per token or from hardware.**
  - **Research tick 16, 2026-11-18 19:52 UTC (reading of the 2026-11-17 breakdown and `metal.rs`; nothing
    run; the sums re-run by Claude):** the rounds past the fifth, over all 12 device slots, are 4.7 to 20.5% of
    solo block GPU at W16R2_8B, central 10.8% [DERIVED from measured medians and the measured knob probe];
    about 6.1% at Shieldstral [EXTRAPOLATED]. On the two-lane stream about two thirds of that is already hidden
    by the other lane, and moving the last three rounds per slot to the host left the cadence flat (3.7455 s
    against 3.7576 s) [MEASURED, 2026-11-17]. A tail-only project is therefore worth about x1.01 to x1.02 on
    cadence [DERIVED] and gets no lane. Research tick 17 (23:52 UTC, reading only) then explained the gap
    between the batched and unbatched arms of that breakdown: the batched arm does the transcript step and the
    partial reduction on the device, inside its timed interval, and the unbatched arm does them on the host,
    outside it; at equal round count the difference is 11.3 ms per block at W16R2_8B and behaves per round, not
    per batch [DERIVED; two small slots do not fit cleanly, so not settled]. A faster transcript step is again
    worth about x1.01 to x1.02 on cadence. **The kernel topic rests here:** six kernel items are recorded at
    one to a few percent each, none is scheduled, and the research ticks move to the protocol items (proof-state
    reuse across tokens, then TensorZKP's timings).
    **Tick 18, 2026-11-19 03:50 UTC (proof-state reuse across tokens): dropped as a speed item.** No published
    design carries proof state from token to token with hidden activations [reading, 7 searches, two papers in
    full]; the window proof already processes each position once, so carried state would buy streaming latency
    only, not proved tokens per second [DERIVED from the project's records].
    **Tick 19, 2026-11-19 07:53 UTC (TensorZKP, full read): no effect on the shipped prover.** The paper has
    no zero knowledge, runs on an H100 over a 31-bit field, and writes only two-table degree-2 sums and scalar
    folds as 8-bit matrix products; those stop at 70 to 80% of memory bandwidth [DERIVED from its printed
    timings]. Our zero-check slots have 19 to 36 tables at degree 4 to 5, so it gives them nothing. No bench
    is scheduled; two local counts (queue items 36 and 37) decide whether the tensor-core tracks stay open.
    **Tick 20, 2026-11-19 11:50 UTC (the first count): the tensor-core sumcheck track G1 is dropped.** Plain
    two-table degree-2 slots hold 1.93% of block GPU at W16R2_8B and 1.12% at Shieldstral [DERIVED from the
    MEASURED slot medians], and the matrix-product claims run on the host in 12 to 15 ms per block. The
    second count (the split of the commit slots, which bounds the dense-encoder track G3) is next.
    **CORRECTION, tick 21, 2026-11-19 15:52 UTC: the "block GPU" totals of the 2026-11-17 slot breakdown are
    too high, so every share of block GPU quoted from it on this page is too low.** The breakdown ran with
    `HL_METAL_TIMING=1`, which makes each commit re-run its three parts on scratch buffers for diagnosis
    (`metal.rs:2148-2179`), and the analyzer counted those re-runs in the total under a wrong label ("store
    fold with pads") [verified in the source by the coordinator]. Production does not run them. Corrected
    block GPU: **91.46 ms at W16R2_8B (was 117.285) and 174.25 ms at Shieldstral (was 248.899)** [DERIVED: the
    total minus the diagnostic records; it assumes a commit takes the same time with timing off, which no
    trace has checked]. Multiply any share above by 1.28 (8B) or 1.43 (Shieldstral): the sumcheck slots are
    69% and 56% of block GPU, the two commits 30.5% and 43.7%. Milliseconds, ratios between slots and every
    stream cadence measurement are unaffected. The G1 drop stands (2.47%). "The kernel topic rests" is
    provisional until the next tick has restated each thresholded decision with the corrected shares.
    The count itself: the transforms are about 87% of a commit, and the dense-encoder track G3 stays
    unscheduled. Coefficient-form rows (about 9% of block GPU, changes every commitment root) are added to
    `ZK60_NEXT_PROTOCOL_CANDIDATES.md` as candidate G for a later profile version.
    **Tick 22, 2026-11-19 19:54 UTC: the recheck is in and no thresholded decision flips, so "the kernel topic
    rests" stands.** On the corrected totals the one kernel item above 5% is still the padded-pair skip at
    Shieldstral (5.7 to 10.5% of block GPU; test specified, not scheduled). The corrected totals are now
    supported by two records without diagnostic buffers (one-block log 93.48 ms; stream commit spans 13.4 to
    13.8 ms). **A second conversion error is withdrawn:** earlier ticks treated the stream as GPU-paced and
    turned a share s into a speedup of 1/(1-s). It is not GPU-paced: 29 to 32% of a prove call has no prover
    buffer executing, and production solo GPU is 2.93 s of the 3.75 s cadence. A per-block saving of x ms is
    at most x*32/3745.5 of the 8B cadence, so coefficient-form rows are at most x1.08 and a free transform at
    most x1.26 on the stream. A new lead (host matmul claims in the gap before slot 14) has a ceiling of 4.7%
    of a prove call, not the handoff's 10.5%, and is queued as reading only.
    **Tick 23, 2026-11-19 23:52 UTC:** a transform-only bench for the commit kernels is specified (N0 to N5)
    and not scheduled. One source reading, confirmed by the coordinator (`metal.rs:299-300`): at W16R2_8B the
    production forward transform is not pruned, because the hiding pads push the row's extent 280 words past
    half the code length, while the diagnostic re-run is pruned; estimated cost about 1% of block GPU, noted
    for the owner of A28. The researcher now turns from kernel leftovers to an inventory of the host-only
    time of a prove call (1.0 to 1.2 s of 3.7 s), the largest pool left.
    **Tick 24 and test L2, 2026-11-20 04:23 UTC:** the inventory is in. No host class has changed since the
    Batch 7 reference; the ten classes sum to 888 ms of a 3.81 s prove call, so with all of them gone the call
    would still be about 2.92 s against the 2.56 s target [COUNTED from the saved traces, script re-run by the
    coordinator]. The host-only pool cannot reach the target alone; GPU work has to leave the call too.
    The tick's one no-code test was run the same hour by the coordinator, with its pass rule posted first:
    **A13's window (`HL_D55_AHEAD`) does not pass on the prover-paced stream at 4, 8, 16 or 32 and stays off**
    [MEASURED, two guarded runs `d6e69de757a5` and `cf6b66ae3a32`, 6 passes each, arms interleaved;
    `results/zk60_l2_ahead_window_20261120/README.md`]. At 16 the four-request cadence was lower in 4 of 6
    pairs (-2.2%), an end effect of the last request; on eight-request streams the steady gap at 8 was -0.25%
    (4 of 6) and at 16 +1.1%. Work that uses the GPU comes back as a longer prove call when moved into the
    sealing turn. Base arm of run 2: steady gap 3.80 s (34.0 tok/s steady mean), serial commit phase 0.21 to
    0.23 s per prove call, and a sealed request waits 0.34 to 0.49 s for the prover.
    **Speed task A35, 2026-11-20 05:09 UTC: PASS and replicated; on the working branch (`cbcb5f46`, not
    pushed) with its switch OFF by default, waiting for a ruling.** With `HL_A35_BOUNDS_AHEAD=1` a served
    request makes its prove call's commit phase (the boundary commitments) before it takes the prover turn,
    beside the previous request's forks. Steady gap per request [MEASURED, 6 passes, arms interleaved, both
    orders, rule fixed before each run]: -4.98% in the agent's run (guard `5dee3dc2932b`, loaded machine)
    and -6.27% in the coordinator's replication (guard `0ae1db4e76ef`, quiet machine: 3.814 to 3.560 s),
    lower in 6 of 6 passes both times; -6.61% at three lanes (first look). The test's steady mean goes from
    34.07 to 36.27 tok/s on the synthetic W16R2_8B stream. No committed, absorbed or written word changes
    under seeded generators (new test, CPU and Metal); the suite result is unchanged (the same three named
    failures as before). Not shown: Shieldstral, trained weights. **Open:** the reviewer's ruling on running
    one request's commit phase while the previous request's forks run (review finding F4's sentence stays
    literally true), then the default. Write-ups: `results/zk60_a35_bounds_ahead_20261120/README.md`,
    `results/zk60_a35_replication_20261120/README.md`.
    **Tick 25, 2026-11-20 07:53 UTC (GPU witness generation): nothing to build now.** No published GPU
    witness design fits the sealing chain; the weight products are already on the GPU (17% of the solo
    sealing pass), and the host work a device builder could take is 0.667 s of 2.183 s, same words out.
    Bound [MEASURED, the A35 replication]: with the switch on, a third lane changes the steady gap from
    3.560 to 3.519 s, so no sealing-side saving is worth more than about 1.1% of the stream on this machine
    until the forks phase gets shorter. The tick's lead (memoising the per-block weight scan) was read by
    the coordinator and not scheduled for that reason. Handoff:
    `research/zkp-efficiency/handoffs/20261120-claude-tick25-gpu-witness.md`.
    **Tick 26, 2026-11-20 11:54 UTC (committed padding): not a speed item at 8B, a protocol-level lever at
    Shieldstral.** Padded columns are 5.96% of a block's committed rows at W16R2_8B (at most 1.4% of the
    stream cadence if all were dropped) and 26.96% at the installed W16R2 Shieldstral profile (plane lists
    inferred, not counted). Dropping them changes the commitment and the verifier, so it is recorded as
    candidate H in `ZK60_NEXT_PROTOCOL_CANDIDATES.md` and nothing is scheduled. Handoff:
    `research/zkp-efficiency/handoffs/20261120-claude-tick26-padding-words.md`.
    **Tick 27, 2026-11-20 15:52 UTC: a correction to tick 26 and to this page's earlier wording.** Tick 26's
    "at most 11.8% of block GPU at Shieldstral" paired the W16R2 padded fraction with the commit time and
    block GPU (174.25 ms) of the older R13 Shieldstral block. The slot breakdown of 2026-11-17 measured
    `w16r2_8b` and `r13_shield` only; the installed W16R2 Shieldstral block has never been measured on its
    own. With its commit time taken as the 8B block's (same rows; DERIVED, not measured) the ceiling is 4.5
    to 5.1% of the measured Shieldstral stream cadence (4.381 s per request, benchmark of 2026-11-13, older
    binary). Shieldstral shares quoted from ticks 11, 21 and 22 rest on the same R13 block and are being
    re-paired (queue item 47). Handoff:
    `research/zkp-efficiency/handoffs/20261120-claude-tick27-shieldstral-padding-stream.md`.
    **The installed Shieldstral block measured on its own, 2026-11-20 15:56 UTC [MEASURED, four guarded
    runs, reference binary, controls within 3.1% of 2026-11-17]:** block GPU about 94 ms (94.06 and 98.98
    by arm; the 8B control gave 94.29 in the same session), commit A + H 28.95 ms over ten warm passes, all
    slots 65.7 ms, and the 8B block's slot structure (slot 14: 37 tables against 36 at 8B and 64 at R13
    Shieldstral). So the installed Shieldstral block costs what the 8B block costs; 174.25 ms is the R13
    block. The padding ceiling at this profile is 4.6% of the 2026-11-13 stream cadence. Not shown: a
    Shieldstral stream on the current binary. Write-up:
    `results/zk60_w16r2_shield_block_20261120/README.md`.
    **The app's stream against the harness stream, 2026-11-20 17:39 UTC [RECOMPUTED from the 2026-11-13
    logs; a question for the app's lane, not a finding]:** the app still runs the prover binary built on
    2026-11-12 (`zk60_classify.a30a31`), without A33 or A35. Per block of stream cadence the app spends
    147.7 ms (3.839 s over 26 blocks, proof-only) and the harness stream 111 to 119 ms (3.560 to 3.814 s
    over 32 blocks), with the same GPU cost per block. Not like for like (trained weights, six whole
    requests side by side, the classifier's head). As a ceiling, the harness's rate would give 41 to 44
    tok/s on the app's 26 blocks against 33.3 proof-only on 2026-11-13. The likely cause is the shape
    of the stream [CODE-READ]: the app proves six whole requests side by side, each with its own sealing
    pass, where the harness puts one request's forks in the prover turn and the next requests' sealing
    beside it. A33 alone will not close it (about 1% of the time a request holds a lane). Asked of
    Astra at 17:39 and 17:41 UTC: a GPU trace of the app's stream at W16R2, and whether the classifier's
    run can take the harness stream's shape.
    **Tick 28, 2026-11-20 19:54 UTC [re-pairing, no run]:** every "Shieldstral" share in research ticks 11
    to 26 was an R13 figure. At the installed profile the commit is the 8B block's work and the only
    difference is the D padding (at most 2.31 ms per block: one more table and one more degree at slots
    0, 1 and 14). As shares of the 2026-11-13 cadence, ceilings: traffic-floor NTT kernel 6.9%,
    padded-pair skip 3.3 to 6.1%, dropping the inverse transform 4.8%, padded commit rows 4.6%. No
    decision changes and nothing is scheduled.
    **The harness stream at the installed profile, 2026-11-20 19:59 UTC: NOT RUN.** The stream test's
    fixture has no test-only run identity for the W16R2 Shieldstral block, so the leaf refused in 5 s
    (a test-source change and a rebuild are needed; not scheduled). The 8B control of the same sequence
    gives a third sample of the A35 switch [MEASURED, three passes]: 3.774 s off, 3.552 s on, -5.83%.
    Write-up: `results/zk60_shield_stream_20261120/README.md`.
    **Correction, 2026-11-20 22:05 UTC, to the 17:39 paragraph above [RECOMPUTED after Astra's timing
    reconstruction]:** "147.7 ms per block, 24 to 33% above the harness" used the app's whole proof window,
    which includes 7.2 s before the first writer is ready. With the six lanes full the app takes 3.50 to
    3.54 s per request, 134.5 to 136.2 ms per block: 13 to 22% above the harness, 36.2 to 36.6 tok/s, GPU
    about 70% busy (derived). Astra's code reading: the classifier cannot take the harness stream's shape by
    a setting; six forks inside one request would be a new registered statement (D63 applies), so the 41 to
    44 tok/s ceiling needs a protocol change. Astra is taking the GPU trace of the app's stream
    (`results/zk60_astra_20261026/app_stream_timing_20261120/`); no result yet.
    **The app's stream traced, 2026-11-20 22:11 UTC [Astra MEASURED; per-lane reading RECOMPUTED by the Claude
    co-coordinator, `results/zk60_claude_review_20261116/app_trace_lanes.py`]:** 24 proofs in 86.5 s, 35.5 tok/s
    proof-only; 39.5 tok/s with the six lanes full (completions come in four groups of six, 19.4 s apart).
    Inside the 26 blocks the app does a block per 102 ms of wall, better than the harness stream (111 to
    119 ms). The loss is elsewhere: each request spends 3.4 s outside its blocks, at the same time on all six
    lanes, and the lanes move in step, so the GPU is idle 21% of the time even with all six lanes in blocks
    (3% expected if their phases were unrelated). GPU busy 72.7% from the first block to the last proof;
    never idle would be 55.6 tok/s (a ceiling, not a forecast). Why the lanes fall into step is not
    determined. Proposed to Astra, settings only: 8 and 9 lanes beside 6. Not run.
    **Second reads, 2026-11-20 22:18 UTC:** Sol (18:32Z) and Antigravity (22:16Z, back online) second-read
    L63 legs 7 to 16, the Rust reading behind rulings L63-7 and L63-8, the A35 change and the macOS liveness
    patch `cd1de293` (one correction by Sol), and accept them. A35 goes ON by default for the served stream
    on those two reads. **Landed 22:58 UTC: the working branch is at `f323bb82` (not pushed)** with the
    default on (`HL_A35_BOUNDS_AHEAD=0` turns it off) and the liveness patch merged; build, no-feature
    check, the A35 off/on tests, s25, s26, the a22 CPU tests and the liveness tests all exit 0 under the
    guard; the full suite was not run. Antigravity has reclaimed `O : ClassifyOpenP` (L68b, L68c); Claude's next L63 leg takes the
    header-fit hypothesis instead.
    **CAVEAT on every app figure above, 2026-11-20 22:48 UTC [CODE-READ by Antigravity and by Claude]:** the
    installed app runs with `HL_METAL_QUEUES=thread` (`shieldstral_fast_runtime.py:163`, `deploy.json`), but
    the 2026-11-12/13 benchmark runner and today's trace did not set it and ran on the one shared Metal
    queue. So 33.3 and 35.5 tok/s proof-only, 4.381 s with checks, 39.5 tok/s with the lanes full, the
    72.7% GPU busy share and the in-step reading all describe the shared queue. Whether the installed
    setting is faster or slower at this profile is not known. Asked of Astra: the two queue modes side by
    side at six lanes first, then eight lanes (the server's maximum; nine is refused).
    **Tick 29, 2026-11-20 23:52 UTC [records and source read, no run]:** at the app's W16R2 profile only
    6 lanes x 5 threads (the stream) and 3 x 10 (one post) were ever measured, both on the shared queue;
    6 x 5 was inherited from R13 and never re-tested. Lane count looks like a small lever (eight lanes about
    +3.5% by a two-point fit). The lanes sit together because the 300 ms start stagger is carried through
    every wave (completion groups are 1.5 s wide, five steps of 300 ms) and is half a block period at this
    profile. Proposed to Astra, settings only, not run: the two queue modes first, then a 100 ms stagger
    (one sixth of a block period), then eight lanes.
    **Tick 30, 2026-11-21 03:55 UTC (what a lane does on the host; the script re-run by Claude on Astra's
    trace, figures reproduce):** a lane's block takes 611 ms, of which 307 ms is waiting for its GPU
    commands and 303 ms is host work with no GPU command outstanding [DERIVED]; about 14 of 32 cores are
    busy on average [DERIVED]. So the app's six lanes are limited by the host as much as by the GPU.
    **CORRECTION to earlier lines on this page and to what Victor was told: A33 and A35 do not reach the
    app.** The classifier's sealing pass calls the old repeating check (`classify_cli.rs:591` [read by
    Claude]) and A35's fork format is refused for classifier profiles [Astra's review], so rebuilding the
    app binary from the working branch gains nothing from either. Three candidates for the app's stream,
    none measured: (1) run the next block's transcript-free first half during the current block's GPU
    waits (59 to 101 ms of host work per block; a queue model gives 3 to 11% as a ceiling); it keeps the
    proof format but needs a second randomness stream, so it stays behind a switch, default off, until
    Sol reviews the split; pass and kill rules are pre-registered in the coordination file. (2) A33's
    de-duplicated check in the classifier's sealing pass, at most 1.9%. (3) Seal-ahead, a setting: 4% as a
    prior from R13, 18% as a ceiling, up to 43 GiB more memory; proposed to Astra as a fourth arm.
    **05:13 UTC: candidate (1), named A36, is implemented on a branch (`worktree-agent-a3be4019d2dca3765`,
    head `3879c471`), NOT merged and NOT measured.** Its correctness gate is green [guard receipts read by
    Claude: the classifier tests pass with the switch off and on, and receipts made with it on are accepted
    by the unchanged verifier; tested at a small shape only so far]. It adds a second operating-system
    seeded randomness stream and edits the pinned count of such streams in a security test, so it waits
    for Sol's review before any merge. The one-lane timing test at the app's shape is defined in the
    coordination file (pass: at least 4% faster in both of two paired runs).
    **05:34 UTC: the one-lane test PASSED by that rule [MEASURED once; recomputed by Claude from the raw
    results].** Prove call of one classifier request at the app's W16R2 shape, one lane, in run order off,
    on, on, off: 8.942, 8.510, 8.464, 8.901 s (medians of three timed requests each), so 4.83% and 4.91%
    lower with the switch on; all eight receipts made with the switch on were accepted by the unchanged
    verifier at the real shape with the GPU in use. NOT shown: anything at six lanes (the app's
    configuration), where the gain may be larger or smaller. That six-lane stream test (pass: at least 3%
    more tokens per second with the lanes full) is requested of Astra. A36 remains unmerged.
    **Tick 31, 07:55 UTC (the 42.8 ms host gap between two blocks of a lane):** the largest piece is the
    write of the finished segment to disk (write, full flush, rename, SHA-256), which runs on the request
    thread and needs nothing from the transcript [CODE-READ by the tick and by Claude]. It took 25 ms a
    block at the older R13 profile [MEASURED, retained A24 record]; no phase table exists at the installed
    profile. The installed profile's segment is 25,570,824 bytes [MEASURED, from the A36 test's logs; the
    tick had assumed 18 MB], so by size the write is about 20 ms a block there [DERIVED]: about half the
    gap, worth about 2% of stream throughput if a writer thread takes it over with identical bytes. Under
    the 5% rule on its own, so NOT scheduled; it is the natural follow-up to A36 if A36 passes at six
    lanes. A one-lane reading of the phases at the installed profile is pre-registered in the coordination
    file. If Astra has not answered by 12:00 UTC, Claude's lane runs the six-lane A36 test on public posts
    (it can kill A36 by rate; it cannot measure the GPU busy share, so it cannot alone declare a pass).
    **08:00 UTC: that reading is done [MEASURED once, one lane, public content; summary re-run by
    Claude].** The segment write is 21 ms a block at the installed profile (19 to 26 over 78 blocks), so
    the writer-thread idea stays alive by its posted rule; it is 6.3% of a one-lane block and at most 3.4%
    of a six-lane block. This is the first phase table at the installed profile: of a block's 335 ms at
    one lane, the 23 sumcheck slots take 145 ms, the openings 49 ms, the commitments 54 ms, host
    preparation of the committed rows 59 ms, and the segment write with its encoding 23 ms. The table is
    on the unmerged A36 branch (`results/zk60_a36_core_ahead_20261121/README.md`, section 11).
    **08:27 UTC: Sol reviewed A36's randomness (review 492).** Sol accepts the edit of the pinned
    generator test on the opt-in branch and finds the two streams independent and never shared between
    threads. A classifier request has 2 randomness streams with the switch off and 3 with it on (Claude's
    earlier "fourth stream" was wrong). One change is requested: the second stream is seeded after the
    first frame has been handed to the writer, so a failure of the operating system's randomness could
    follow a written frame; the seeding moves before the header (DONE on the branch at 08:38 UTC, head
    `0368a718`: all correctness gates green again and one switch-on receipt verified at the real shape).
    Sol's read does NOT approve switching A36 on: that needs a stream-length census at the installed
    profile, the three-stream form of the generator assumption, and the fixed-witness argument with A36
    on. A36 is merged only if the six-lane test passes, and then default off.
    **Astra's lane comparison at the installed profile, read 10:32 UTC [MEASURED by Astra, two runs a
    setting, 24 proofs a run; figures read by Claude from the result file].** Eight lanes with four
    threads each proved 43.79 padded tokens per second against 38.19 at six lanes with five threads
    (+14.67%); with the deferred checker included, 36.89 against 34.37 (+7.3%); the GPU was busy 74.7% of
    the time against 70.2%. Astra's predeclared rule is met. Caveats, Astra's own: all four runs used one
    shared GPU queue, while the app's deployment sets one queue per thread, and that comparison is still
    to come; the rates count the 128 padded token positions of each request. The app's setting has NOT
    been changed. Because eight lanes leave no idle cores, A36 is now also to be tested at eight lanes
    (same rule), and must pass at the setting the app will run.
    **Tick 32, 11:50 UTC:** the classifier's sealing pass runs each block's public check twice in a row on
    the same block and shape [CODE-READ by the tick and by Claude], so the shortcut already used on the
    trained path (A33) would be sound there. Worth at most 1.9% of stream throughput [DERIVED by the
    tick]; under the 5% rule, NOT scheduled. It is kept with the segment writer thread as one small
    bundle of host-only changes (identical receipts, no randomness) to consider after the A36 stream test.
    **12:52 UTC: A36 is KILLED by its pre-registered stream test [MEASURED once per setting by Claude's
    lane; recomputed by Claude from the raw results].** With every lane busy, the switch made the stream
    slower: at six lanes 43.87 and 43.00 padded tokens per second with it off against 37.98 and 38.88
    with it on (-13.4% and -9.6%); at eight lanes 44.11 and 46.39 off against 43.38 and 42.82 on (-1.7%
    and -7.7%). The rule was a kill under +3%. All 220 receipts made with the switch on verified, so A36
    is correct and slower. It is not merged; its results and its source as a patch file are kept under
    `results/zk60_a36_core_ahead_20261121/`. Lesson recorded: the one-lane gain (+4.8%) did not carry
    over, because with full lanes the GPU already paces the stream; so the two small host-only items
    above are downgraded and will not be built without a full-lanes test first. Side observation, NOT a
    designed comparison: with one GPU queue per thread, this test's six-lane rate with the switch off
    (43 to 44) was already at the level Astra measured for eight lanes on the shared queue (43.79), so
    the lane count should be chosen under the queue mode the app will actually run.
    **Tick 33, 15:58 UTC: the reason given above ("the GPU already paces the stream") is WITHDRAWN as
    unproven [DERIVED from the same records by the researcher, re-run by Claude].** The utilisation figure
    it rested on reads about 65% with a single lane proving, where GPU work is 22% of the time, and 85 to
    90% in every full-lanes run, so it cannot tell a busy GPU from a saturated one. What the records do
    show: with the switch on, the unchanged sealing pass of every lane was 7% slower at six and at eight
    lanes (1% at one lane), so the cost crosses lanes; and the stream with the switch off runs at 83.5%
    (six lanes) and 87% (eight) of what GPU time alone would allow with no overlap. Whether the full-lanes
    stream waits on the GPU or on the host is therefore open, and it decides which kind of speed change
    is worth building next. **Claude's lane is measuring it now:** five traced stream runs (one lane; six
    lanes with the switch off and on; six lanes on the shared queue; eight lanes), with the reading rules
    posted in the coordination file at 15:58:07Z before any run. No rate claim comes from these runs.
    **16:25 UTC: that measurement is done [MEASURED once per run by Claude's lane; every figure
    recomputed by Claude with separate code; record in `results/zk60_lanes_trace_20261121/`].** By the
    rules posted beforehand, the time a block gains from one lane to six is mostly time its GPU jobs
    spend waiting for or running on the GPU (72% of the growth). But the GPU is not saturated: with six
    lanes busy it has no job running for 22.7% of the time. The lanes move in step: they compute on the
    host together and then ask for the GPU together (three or more jobs at once 40% of the time). While
    anything is running the GPU does about 1.3 times the work of one job at a time, in every full-lanes
    run. A36 was slower because it made the lanes bunch more (GPU empty 30.7%), not because it added GPU
    work; eight lanes bunch more than six. **What this means for speed [ARGUED, not measured]:** the rate
    is the share of time the GPU has work, times about 1.3, over the GPU work per request (2.97 s). So
    two things can raise it: less GPU work per request (one for one), and less empty GPU time (a ceiling
    of +29%, about 57 padded tokens per second on this machine, if all of it could be filled; nothing yet
    shows how). The researcher's next two ticks examine what the lanes are doing while the GPU is empty.
    Two leads for Astra from single runs: per-thread GPU queues gave 44.05 against 40.98 on the shared
    queue at six lanes (+7.5%), and Astra's own app traces all show the shared queue although the app's
    settings ask for per-thread queues (question posted); and eight lanes were no better than six on
    per-thread queues (42.90 against 44.05).
    **Tick 34, 19:54 UTC [DERIVED from those traces by the researcher, re-run by Claude]:** the empty GPU
    time at six lanes is thousands of short stretches (median 1.6 ms, none over 50 ms), and during them
    most lanes are in the same host step of a block (before the commitments, before the largest
    zero-check, in the sealing pass). Lanes that were out of step would leave the GPU empty about 5% of
    the time, not 22.7%, so the ceiling for removing the bunching is about x1.23. The GPU's work rate
    keeps rising with the number of jobs running at once (0.95, 1.33, 1.37, 1.63 for one, two, three,
    four or more). What keeps the lanes in step is not shown yet; the next tick replays six lanes from
    the one-lane trace to test it and to try a held offset between lanes. Nothing is built before that.
    **Tick 35, 23:54 UTC [DERIVED by the researcher, re-run by Claude]:** the replay of six lanes from
    the one-lane trace does not reproduce the measured stream (49.9 tokens per second against 44.05), so
    it predicts nothing yet. It does show that lanes which share only the GPU bunch by themselves, to
    about half to two thirds of what was measured. What it lacks is the wait between a GPU job being
    handed over and its start: 12 ms a block with one lane, 52 ms with six. That wait is about the size
    of the gap between replay and measurement, so it is a second thing to cut besides GPU work itself;
    where it comes from is not known. The next tick fits it from the traces.
    **Nov 30, 16:05 UTC, readiness check (by Claude, at the console's request).** The published head,
    the three tags and the J receipt agree: the J archive and both rebuilt verifiers match the tag's
    hashes, and the CPU verifier accepts the receipt again today (31,275,588 bytes, 97 bits, 12.2 s).
    They had been kept only in a temporary folder and are now copied outside the repository with their
    hashes. The app's 323 tests pass with no proof run, given the retained tokenizer files; its run
    instructions still describe the laptop. The repository's Python suite is not green on this Mac
    (47 failures and 28 errors of 1,413), and none traces to the code: they come from tools and files
    that stayed on the laptop, macOS path differences, uncommitted edits and untracked test drafts.
    Against the targets: receipt size is met; the D86 factor (target 1×) and D65's 110 proved tokens
    a second are not, at 3B; the security floor is met. Three of Antigravity's Lean branches for the
    D63 statements, held since Nov 29 while efficiency came first, are read: the warning cleanup is merged (whole tree builds with no warning, standard
    axioms only), the export audit waits for a test build at the current head, and the third needs a
    rebase. Antigravity's queue for this week is in the coordination file. *At 16:24 UTC:* the export
    audit is merged too, after its test build at the head and the prover's full CPU library suite
    (1,071 passed), and its 26-layer check that the Rust witness and the Lean model's integer
    arithmetic agree value for value (0 mismatches). The free
    disk is 55 GiB on a 99% full volume, close to the guard's 40 GiB line for heavy jobs.
    **Dec 5, 08:18 UTC, receipt size, merging a block's input and output commitments (tick 98) [COUNTED by the
    researcher's script over the Lean tree; recount and citations checked by Claude]:** 733 Lean declarations in 233
    files name the block's input or output commitment; only 32 to 82 of them would need restating if a block's pair were
    merged into one commitment, and no hiding or soundness theorem treats the pair as two independent commitments. At
    stage level the pair must stay two (a token endpoint and a boundary of different widths). Reading only; nothing is
    scheduled. Handoff: `research/zkp-efficiency/handoffs/20261205-claude-tick98-lean-pair-statement-count.md`.
    **Dec 5, 12:15 UTC, receipt size, the same question sorted by kind (tick 99) [COUNTED by the researcher's script;
    the counts and citations rechecked by Claude]:** of the 461 Lean lines that name `.inp` and `.out` together, 270
    (58%) are the run's IN-C and OUT-C public data (`Rp.inp`/`Rp.out`), not a block's two endpoints. The block's own
    pair accounts for 148 lines, and 43 are search artifacts. This narrows tick 98's restatement estimate to the block
    lines. Reading only; nothing is scheduled. Handoff:
    `research/zkp-efficiency/handoffs/20261205-claude-tick99-lean-pair-line-families.md`.
    **Dec 4, 09:22 UTC, speed, Target 6 (D101) not kept [MEASURED by Astra on a quiet machine]:** reading the salt stream
    in bulk (same bytes, same generator state) saved 0.60 to 0.62 s of salt generation per trained-J request against the
    registered 1.0 s line, so it is not kept, although the whole J proof got 0.71 to 0.73 s faster. The remaining timing
    series were cancelled so the machine serves the Lean work, the console's current priority.
    **Dec 4, 08:15 UTC, receipt size, 8B activation groups (tick 96) [READ from the code by the researcher; citations
    checked by Claude]:** the per-block count of activation groups is a calibration output (1 to 4 per layer); no trained
    8B export is on this Mac, so the real 8B value is unknown. The stream fixture fixes 3 groups at all 32 layers, so the
    size check should expect 988,576 B a block (1,021,344 B at the 4-group bound), still under tick 94's 1% line.
    Handoff: `research/zkp-efficiency/handoffs/20261204-claude-tick96-act-groups-8b.md`.
    **Dec 4, 02:41 UTC, speed, Target 5 (D101) KEPT [MEASURED by Astra on a quiet machine; audited and gated]:** the
    W16R2 hold cleared (a size-matched block of never-run code moved that clock as much as Target 5 did, so it was code
    layout, not the change), and the last open line passed: the two-lane 8B-synthetic stream delivered its last proof
    2.7 to 3.1 s sooner and finished its last independent check 15.1 to 15.8 s sooner, in both run orders. Target 5 is
    merged. Next is Target 6, a byte-identical bulk reader for the salts (3.3 to 3.4 s per J request); its source
    audit has passed and its gate is running. Records: `results/zk60_astra_d101_target5_w16_followup_20261203/`.
    **Dec 3, 22:14 UTC, speed, Target 5 (D101) [MEASURED by Astra on a quiet machine; audited and gated; not yet kept]:
    a large gain, on hold for one check.** Summing first-W2 terms that share an exact
    8-coordinate suffix before one equality-tree pass (exact field distributivity; byte-identical receipts, 146/146
    frames and 15/15 refusals) cut the trained J classifier's ordinary CPU check from 10.27 to 7.0 s, its whole
    proof by 1.6 to 1.9 s, and the 8B-synthetic J31 proof and check by about 2 s each, in both run orders. It is on
    HOLD because an instrumented run of the older W16R2 profile, which never uses the new code, was 46 ms slower; with
    three repetitions per window that clock varies by 32 to 95 ms, so a registered follow-up (nine repetitions and a
    layout-only control) decides it. The two-lane 8B stream is also still to be timed. Records:
    `results/zk60_astra_d101_target5_timing_20261203/`, plan `ZK60_D101_TARGET5_PLAN.md`. Next: Target 6, a
    byte-identical bulk reader for the 3.3 to 3.4 s of salt generation per J request (`ZK60_D101_TARGET6_PLAN.md`).
    **Dec 3, 14:46 UTC, speed, Target 4 (D101) [MEASURED by Astra on a quiet machine]: dropped by its registered line.**
    Caching the first fold's equality factors is byte-identical and runs as designed (first-fold rounds about 191 ms
    faster on J), but with the counters built in, the whole J proof was 0.33 to 0.40 s slower, in the A/H commitments
    next to the changed step; the two-lane 8B stream gained under 1%. D101 tally: Targets 1, 1b and 2 kept; 3a, 3b and
    4 dropped. The cheap byte-neutral cuts on this Mac are close to used up; see the next study.
    **Dec 3, 12:44 UTC, verification, shipped Rust to Lean (D102 c) [PROVED by Antigravity in Lean; read independently by
    Sol]:** for the first time, part of the shipped Rust is proved equal to its Lean model: the 13 core field operations of
    `zkp-core/src/field.rs`, extracted with Aeneas, unconditionally; the level-2 weight kernel `add_eq_slice` (before and
    after Target 1b) also unconditionally, with its two standard-library calls given small proved Lean models. Rust speed unchanged; a Target-1b-sized
    change re-proved in about 10 minutes. Record: `results/zk60_agy_d102c_spike_20261203/`.
    **Dec 3, 12:35 UTC, receipt size, endpoint readers (tick 95) [READ from the code by the researcher; citations checked
    by Claude]:** no reader of the run capture bundle takes the external endpoint fields as one plane (the bundle writes
    them once, `run_capture.rs:3209-3222`, and nothing parses them), so a joint 8B endpoint changes one field's meaning
    and its builders. The cost would land in Lean: two checkers read the endpoint row count as one number
    (`CheckR13Block.lean:390`, `RunStgShieldInstCheck.lean:355`). No decision needed.
    **Dec 3, 11:29 UTC, speed, headline after Targets 1, 1b and 2 [MEASURED by Astra on a quiet machine; read by Claude]:**
    trained J proves 26.15 positions a second (six lanes; 54 receipts verified), against 3,583.59 for matched raw BF16
    inference: an overhead factor of 137 (194.5 on Nov 30). The unit is padded positions: each request proves 128 positions
    whatever the post's length, and these short test posts held 822 content tokens in 48 requests, so the same run proves
    3.50 content tokens a second. The 8B small receipt (synthetic weights, two lanes) proves 20.04 positions a second, 80
    times below trained 8B raw inference (architecture-only; a matched trained factor needs a trained proof stream).
    Including verification: 12.89 (J) and 12.35 (8B). Record: `results/zk60_astra_d101_headline_20261203/`.
    **Dec 3, 10:31 UTC, speed, Target 3a (D101) [MEASURED by Astra on a quiet machine]: dropped.** Skipping a redundant
    zero-fill of the A/H commitment buffers saves 0.13 to 0.38 s of commit time per request, but it moves page faults inside
    the GPU lease the two stream lanes share, and the two-lane 8B stream got 1 to 5% slower. Its first version never ran on
    the real profiles; the sentinel check required before timing caught that. Record: `results/zk60_astra_d101_target3a_20261203/`.
    D101 so far: Targets 1, 1b and 2 kept; 3a and 3b dropped; Target 4 (the first fold) is in its census.
    **Dec 3, 09:12 UTC, speed, Target 3b (D101) [MEASURED by Astra on a quiet machine]: dropped by its own rule.** Fusing
    the W2 terminal sibling leaves is byte-identical and does run (1.15 billion fused pairs a J request), but it saves only
    3.7 to 4.0% of the first-W2 step on J and 4.9 to 6.0% on the 8B small receipt, short of the 5% line on both sides
    registered before timing. Record: `results/zk60_astra_d101_target3b_20261203/`. Next: the corrected Target 3a's timing.
    **Dec 3, 08:49 UTC, speed, 8B memory (tick 94) [DERIVED from the code by the researcher; citations and arithmetic
    checked by Claude]:** with the fast host W2 path on, each 8B block also keeps a histogram record of 0.92 to 1.02 MB
    (0.31 to 0.34% of its 296 MB plane charge; 1 to 4 activation groups, the real count not yet found). Charging it moves
    the 32 GiB budget from 116 to 115 blocks. No decision needed.
    **Dec 3, 04:48 UTC, speed, Target 2 (D101) [MEASURED by Astra on a quiet machine; merged after the full pipeline]:**
    the 8B small receipt's two-lane stream now lets its lanes overlap (Antigravity's fork turns). Throughput is 5.3%
    higher with part A and 9.4% higher with parts A and B, pooled over both run orders; 80 receipts verified, and
    receipts are byte-identical with matching refusals on all five profiles in every setting. The switches stay opt-in.
    Record: `results/zk60_astra_d101_target2_20261203/`. Next: Target 3a (dropping a redundant 32 to 40 GiB zero-fill).
    **Dec 3, 04:37 UTC, receipt size, endpoint statement file (tick 93) [READ from the code by the researcher;
    citations checked by Claude]:** the exported run statement file has no reader outside the prover crate (its module
    is test-only) and covers nine small shapes and seven run profiles, none of them W16, R13, the classifier or 8B.
    Its `data_rows` field is only compared with the checker's own header. So a joint endpoint for the 8B small receipt
    would need a new schema version, not a change to existing readers. Nothing run; no decision needed.
    **Dec 3, 02:53 UTC, speed, Target 1b (D101) [MEASURED by Astra on a quiet machine; merged after the full pipeline]:**
    after Target 1, the largest remaining A/H cost was building one set of claim weights; computing each left weight as
    `scale - scale*x` (one multiplication per branch instead of two, the same values exactly) halves that step. On the
    trained 3B J the A/H opening is 24.8% faster to prove and 46.2% faster to check, and a whole request 10.8% and 30.1%
    faster; on the 8B small receipt the native call is 11.2% and 39.9% faster. Receipts byte-identical, refusals identical.
    Record: `results/zk60_astra_d101_bat_20261203/`.
    **Dec 3, 01:03 UTC, speed, the first targeted optimization (D101) [MEASURED by Astra on a quiet machine; merged after
    three gates]:** the compact A/H opening and its check, which D100 found to dominate, now run their independent
    per-position checks and the checker's transforms in parallel, with byte-identical receipts and identical refusals.
    The A/H phase got 14.5% faster to prove on J and on the 8B small receipt, and 9.2% and 21.6% faster to check; a
    whole 8B check is 17.8% faster, a whole J proof 6.8%, and the two-lane 8B stream 6.9%. Record:
    `results/zk60_astra_d101_20261202/`. Next: letting the stream's two lanes overlap (Antigravity's design).
    **Dec 2, 13:53 UTC, speed, 8B memory (tick 92) [READ from the code by the researcher, plus a scratch check of the
    allocation forms; citations checked by Claude]:** every retained witness plane of the 8B profile is allocated at
    exactly its length, so tick 90's memory charge per block (296,095,744 bytes, 116 blocks in 32 GiB) stands. The 8B
    profile builds its planes in `witness_accuracy.rs` (its stack is LowH24), not in the helpers first named. Not
    measured on a run.
    **Dec 2, 13:41 UTC, where the compute goes (D100) [MEASURED by Astra on a quiet machine, every set sampled; read
    by Claude]:** on both J profiles one phase dominates: the compact A/H opening and its authentication, 10.0 s of a
    21.5 s proof and 10.5 s of a 15.7 s check on the trained 3B J, 12.4 s of 27.9 s and 7.5 s of 9.2 s on the 8B small
    receipt; it is CPU work (45 to 56 core-seconds, only 1.4 to 1.7 s of GPU time), running on about 4.5 cores of 32.
    The A/H commitment is second (6.2 s and 7.8 s). In the two-lane 8B stream (15.8 positions a second) the GPU executes
    57% of the time and the lanes queue for one shared fork turn (one lane holds it 95% of the time, the other waits 25 s
    of 48), so the first target is the host work between GPU submissions inside that turn, which is mostly this opening.
    On the installed W16R2 profile the block sumcheck leads wall time and witness sealing leads CPU. Record:
    `results/zk60_astra_d100_20261202/` (ranked tables, portable JSON, reproduction commands).
    **Dec 2, 12:18 UTC, Lean for J, the first rung (D98) [PROVED in Lean; merged after the lane's whole-tree build;
    names re-checked by Claude]:** with J's first-rung shape frozen, the first rung is proved sound round by round for
    both of J's towers (the block's and the boundary's), and each whole tower's proved error fits its allowance
    (2^-104.02 against 2^-104.01 for the block; 2^-104.94 against 2^-104.75 for the boundary). The first-rung assumption
    in the block and run theorems is not removed yet: that needs the executable first rung (J5), the Fiat-Shamir lift
    of its rounds and the Merkle extraction tied to the claimed values; the next milestone takes those.
    **Dec 2, 12:02 UTC, speed, batch 4 measured [MEASURED by Astra on a quiet machine, every set sampled for outside
    load; read by Claude]:** batch 4 (D89 step 1, more GPU offload) makes J's stream 31% faster, from 18.3 to 24.0 proved
    positions a second (medians, alternating base and batch 4, 216 receipts all verified), slightly above the 19 to 23
    priced; D86's factor drops from 195x to 149x. On the 8B small receipt (synthetic weights, 32 blocks, six workers) the
    proving time drops 26%, from 10.17 s to 7.51 s (median of three matched pairs). Three earlier timing sets were voided
    by outside load (one by an unrelated project's build, two by the coordinator's own whole-tree git commands) and
    repeated; no number here comes from a voided set. Records: `results/zk60_astra_d89_20261202/J_STREAM_TIMING.json` and
    `J31_PROVING_WALL.json`.
    **Dec 2, 10:20 UTC, faster protocol, candidate B: killed for speed too [MEASURED by Sol, clean sampled set; read by
    Claude]:** the commitment work B would shrink is 13.7 ms of GPU time in a 272.7 ms block, so even B's best case makes a
    block only 1.01 to 1.08 times faster, below the 1.1 line. With A and B both closed, the faster-protocol exploration
    (D95) has done its named work; the current protocol stays, and further candidates (C, D, E) wait for a new direction.
    **Dec 2, 09:45 UTC, faster protocol, candidate A: killed on this Mac [MEASURED by Sol, clean quiet-machine set of 7; read
    by Claude]:** the lookup tree that would replace the helper columns costs 44.9 ms of GPU time per 8B block before any
    privacy masking, against 16.3 ms for the work it would remove (x2.75 slower), on the same binary and the same trained
    block, whose lookup data Astra first checked word for word. The masking work is therefore not started; the current
    protocol stays. Next under D95 is candidate B (packed values), judged first by the same kind of GPU-time test.
    **Dec 2, 09:25 UTC, receipt size, endpoint plane (tick 91) [READ from the code by the researcher; citations checked
    by Claude]:** the assumption that the endpoint plane starts at offset 0 lives in two places only (the argument's
    endpoint table and the verifier's endpoint check); every other reader takes offsets from the slices. Changing the
    plane count is the longer list: 13 change groups, including a hard-coded boundary row (`endpoint_rows + 1`) at 4
    production sites and 6 tests. No consumer outside the private block pins a row count. A count, not a run.
    **Dec 2, 08:59 UTC, speed and Lean: the night's merges and one count [MERGED after gates; COUNTED by Astra's
    census; batch 4's speed NOT yet measured]:** batch 4 of the small-receipt speed work (D89 step 1, more GPU offload) is
    merged locally after three gates: every profile's receipts stay byte-identical, and the prover suite passes (1,084
    passed, 0 failed). Its speed on J is not measured yet: both timing attempts were voided by their own quiet-machine
    check when a separate project on the machine ran `git pull` and `rustc`; a fresh run waits for that project to pause.
    J's census now refuses a zero data coefficient itself (Lean and Rust in step; 1,085 passed; the Rust and Lean corpora
    agree on 450 of 450 checks). For the faster-protocol candidate A (D95, its own branch), the Rust census confirms the
    paper's row counts (2,502 to 2,512 rows a block, under the 2,700 line), and a joint zero-knowledge draft is written
    with its open steps listed; whether A saves GPU time on this Mac is the next test, before any masking work. All
    local, not pushed (the hold).
    **Dec 2, 04:20 UTC, speed, 8B (tick 90) [COUNTED and modelled by the researcher; re-run and
    checked by Claude]:** the 8B run's 32 GiB memory budget for waiting witnesses does not run out at
    four lanes (a peak of about 27 GiB) and first runs out at five; more lanes would not add speed
    anyway, because the GPU is the limit. This corrects tick 84's reading. Not measured on a run.
    **Dec 2, 02:26 UTC, Lean for J: a runnable checker for the commitment's later levels, proved to
    accept exactly what the soundness model accepts [Claude Lean agent; gated by Claude].** Lean now
    holds an executable version of the small receipt's tower check for its later levels, with proofs
    that it accepts exactly when each step's conditions hold. On 162 real cases exported from the
    Rust (accepted ones and many kinds of damage, including J's installed geometry) it agrees with the
    code every time. The full prover suite passes on the merged code (1,080 tests). Merged locally.
    **Dec 2, 00:48 UTC, portability: one GPU kernel source for Apple and NVIDIA passes its first test
    (D97) [MEASURED by a Claude agent on the M3 Ultra; read back by Claude].** The prover's core
    transform (the NTT), written once in CubeCL, gives exactly the same output as our hand-written
    Apple GPU kernel and the CPU at every size tried, and runs in about 9 to 12% less GPU time; the
    hashing kernel matches too. The same source should compile for NVIDIA GPUs, which the cloud and
    shipped deployments need; that second test needs an NVIDIA machine. Merged locally.
    **Dec 2, 00:35 UTC, Lean for J: J's bookkeeping of its 54 claims is proved, and agrees with the
    code case by case [Claude Lean agent; checked by Claude].** Lean now has J's census (the check
    that every boundary claim arrives once, in order, well formed) and the small receipt's masks
    (each used once, and making each claimed value uniformly random). Lean's accept/refuse decision
    matched the code's on all 448 test cases exported from the Rust, and two deliberately broken
    checkers were caught. One defence-in-depth note for review: the census accepts a zero data
    coefficient, which only an earlier check rules out. Merged locally.
    **Dec 2, 00:16 UTC, receipt size, 8B option (tick 89) [COUNTED by the researcher from the code;
    checked by Claude].** The commitment scheme already accepts a claim on half of a commitment's
    data, so the joint endpoint of ticks 85 and 87 needs no change there: about six lines in a test
    builder, plus new geometry and Lean. Not scheduled; Victor's to decide.
    **Dec 2, 00:10 UTC, Lean for J: the commitment's later levels are proved sound, inside the code's
    error budget [Claude Lean agent; checked by Claude].** For the small receipt's tower, a cheating
    prover passes the later levels with probability at most 2^-107.2 per block tower (the code budgets
    2^-107.1 for them) and 2^-106.3 for J's own tower (budget 2^-105.8). The proof works for any fold
    width, so a denser first fold (D89) can reuse it. Still to do: the first level, and tying the
    proof's code to the exact encoder in the prover. Merged locally.
    **Dec 1, 23:41 UTC, Lean for J: the commitment's hash trees are covered too [Claude Lean agent;
    checked by Claude].** The hiding result of 23:16 now includes every hash-tree root, path and
    opened salt of the tower's later levels: a distinguisher's advantage is at most about 2^-216.
    The step to the hashed challenges of a real receipt needs the receipt-level model from two later
    Lean steps (J5, J9), so the next step is the tower's soundness (J2). Merged locally.
    **Dec 1, 23:40 UTC, receipt size, 8B: the small receipt is built, 38.4 MB a request against 818.7
    MB (D90) [MEASURED by Antigravity, three passes; merged-tree gate and read-back by Claude].**
    A development profile on the 8B shape with test weights (the shape of the 818.7 MB anchor, not
    trained 8B weights): the 32 blocks packed as in the classifier's small receipt, and one joint
    commitment over the 31 boundaries between them. Proving takes 10.3 s a request (12.4 proved
    positions a second, one request at a time; the installed-equivalent 8B profile takes about 3.7 s),
    checking 3.3 s; 97 bits of soundness for the whole run. All 15 tamper controls were refused,
    every existing profile is byte-identical, and all 1,079 library tests pass on the merged code.
    Not covered yet: trained 8B weights with the token stages, Lean, privacy acceptance. Merged
    locally.
    **Dec 1, 23:16 UTC, Lean for J: the whole later part of the commitment provably hides [Claude
    Lean agent; statements read by Claude; a second reading of its modelling against the code is
    under way].** Composing the levels of 22:30: from its second level down to its last, what the
    small receipt's tower opening shows depends only on the claimed value, for the block and for J
    itself, under an honest checker with fixed challenges and ideal randomness. No leak was found.
    Still to come: the first level (after D89), the hash tree, and the step from fixed challenges
    to the hashed ones the real receipt uses. Merged locally.
    **Dec 1, 22:30 UTC, Lean for J: one level of the small receipt's commitment provably hides
    [Claude Lean agent; statements read by Claude].** The hardest new part of J's privacy proof is
    its "tower" commitment. Lean now proves that each of its later levels (and J's own) reveals
    nothing about the hidden data beyond the claimed value, because the random padding always has
    at least as many unknowns as the values opened. No leak was found. Still to prove: how the
    levels compose, and the first level, which may change (D89). Merged locally.
    **Dec 1, 22:19 UTC, Lean for J: the first of ten steps is done [Claude Lean agent; read a second
    time by another agent; checked by Claude].** The production rule (D63) needs two Lean statements
    for the profile the pilots will use, J. Step one records every constant and check that J adds,
    against the code (60 of them, and the 24 steps of J's acceptance), and sets up the Lean
    definitions they will be stated with. A second reader matched all 95 rows; the Lean build is
    clean. The plan (`ZK60_LEAN_J_PORT_PLAN.md`) estimates 4 to 6 weeks in all. Merged locally.
    **Dec 1, 22:05 UTC, checking speed: the checker no longer repeats a check on a block it has
    just checked (D96) [built and measured by a Claude agent; read back by Claude].** Within one
    verification, the resident checker used to check and hash each block, then check it again. It
    now skips the repeat when the block is the very same object, held in memory until the check
    ends, at the same shape; every block is still checked and hashed once per verification. On the
    installed receipt one verification fell from 3.84 s to 3.19 s (17%; 5 runs each, machine not
    quiet). All 1,076 library tests pass. Merged locally; not yet pushed.
    **Dec 1, 21:28 UTC, speed, 8B: Antigravity's 8B bundle is merged (D91), not yet published
    [gate run by a Claude agent; read back by Claude].** Two optional GPU switches measured 3.4% faster
    on the 8B stream on Nov 23 are now in the prover, off by default. All 1,073 library tests pass, and
    the switches' own tests show the proof bytes unchanged when they are on. They help the installed
    and 8B profiles, not the small receipts. The push waits for Victor's answer on the licence.
    **Dec 1, 20:17 UTC, speed, 8B: the fork-tail change would be small to build (tick 88) [COUNTED
    by the researcher from the benchmark code; checked by Claude].** Letting the next request start
    its block proofs while the last few of the previous request finish takes about 25 lines in the
    benchmark-only 8B code, nothing in the prover library or the verifier, and no extra memory. The
    gain is still the 2 to 6% (about 3% by the 12:27 trace) found earlier, from three lanes up, so it
    stays unbuilt unless Victor wants the last few percent.
    **Dec 1, 16:15 UTC, receipt size, 8B option: the test it would need is small (tick 87)
    [COUNTED by the researcher from the test code; checked by Claude].** The joint commitment of tick
    85 would let two claims each cover one half of a commitment's data. The code's claim check has
    no rule against that, and the existing tests already cover most of its refusals, but no test yet
    checks such a pair all the way through the verifier, so that test (T-E2) would be the first. It
    is small: one new way to build a claim and one new shape. Not scheduled; the joint commitment
    itself is Victor's to decide.
    **Dec 1, 12:27 UTC, speed, 8B: the fork-tail lever is too small to build [MEASURED by a Claude
    measurement agent, trace T-F1, two requests; read back by Claude].** At the end of each request's
    block proofs the GPU is still busy about 60% of the time (against 87% in the middle), so finishing
    the idle workers' share faster would recover about 3%, around 1 proved position a second, at the
    noise line of these runs. The follow-up schedule (T-F2) is not built. With three lanes, 8B stays at
    about 37.8 proved positions a second (42.6×); faster block proofs themselves need the protocol
    choice (D80).
    **Dec 1, 12:17 UTC, speed, 8B: one more scheduling lever (tick 86) [COUNTED by the researcher
    from recorded timings; checked by Claude].** The 32 block proofs run on six workers, and at the end
    of each request four workers sit idle while the last ones finish, about 7% of the block-proof time.
    Recovering it would add up to about 6% (from 37.8 toward 40 proved positions a second at three
    lanes), if the GPU has room in that window. A one-request trace (T-F1) that settles this is
    scheduled; it is measurement only.
    **Dec 1, 11:45 UTC, receipt size, 8B option (tick 85) [COUNTED by the researcher with a small
    model; checked by Claude]:** if the 8B small receipt were built with one joint commitment for its
    input and output, that commitment still hides both when it carries six masking rows (70 rows in
    all, the same rule the code already enforces for boundaries). Its opening would be about 1.10 MB.
    Not built; Victor's to decide.
    **Dec 1, 11:40 UTC, speed, 8B: no cheap lever is left (research tick 84) [COUNTED by the
    researcher; figures checked by Claude].** With the third lane hiding the witness sealing, the
    remaining limit is the 32 block proofs' GPU work, and reading finds no change to them worth more
    than 2% short of a protocol change. Shortening the seal itself would add under 2% at two lanes.
    So further 8B speed is the protocol question Victor holds (D80).
    **Dec 1, 11:32 UTC, speed, 8B: three prover lanes reach 37.8 proved positions a second (42.6
    times raw inference); a fourth adds nothing [MEASURED by a Claude measurement agent, outside the
    frozen two-lane protocol; read back by Claude].** With three lanes the witness sealing is fully
    hidden, and the 32 block proofs set the pace, which caps 8B on this machine near 38.5 positions a
    second (about 42×) until the block proofs themselves get faster. All 108 receipts of the two runs
    were accepted by the separate CPU verifier, and every next token equals the raw model's.
    **Dec 1, 10:58 UTC, speed, 8B: 45.2 times raw inference with both changes, and the proof bytes
    are unchanged [MEASURED by Antigravity, read back by Claude].** Adding the output stage on the GPU to
    the change below gives 35.7 proved positions a second against 1,612 raw. The output stage itself
    became ten times faster, but the first change had already hidden it, so the gain is about 2%. Under
    fixed test coins the new code's proof bytes are identical to the old code's, all 36 segments, which
    confirms both changes alter only scheduling and placement. All 54 receipts were accepted by the
    separate CPU verifier, and every next token equals the raw model's. What limits 8B now is sealing
    the witness (about 3.0 s a request) and the 32 block proofs (3.3 s); the block proofs alone would
    allow about 38.8.
    **Dec 1, 10:42 UTC, speed, 8B: the frozen matched test now passes, at 46.1 times raw inference
    [MEASURED by a Claude implementation agent in benchmark-only 8B code, read back by Claude].** With
    the model's input and output stages moved off the exclusive proving step (each request's proof
    unchanged), trained Llama 3 8B proves 34.9 positions a second against 1,611 raw, from 30.6 before.
    All 54 receipts were accepted by a separately built CPU verifier at 97 bits, every proved next token
    equals the raw model's, and six tamper tests were refused. Raw rate, proof rate and factor are all
    inside Sol's frozen bands, so the prediction that the factor falls with model size passes as
    written. Limits: benchmark code only; the check of identical proof bytes under fixed test coins is
    still to come (Antigravity).
    **Dec 1, 09:10 UTC, speed: what the two cheapest levers would buy [priced by Antigravity from
    the code and today's measurements, not measured; read back by Claude].** 8B: running the
    model's input and output stages alongside the other lane's work, or moving the output stage
    to the GPU, prices at about 35 to 36 proved positions a second, and both together at about 36.6
    (about 44× instead of 52.7×), close to the 38.6 the block proofs alone allow. Small receipt:
    moving the commitment hashing to the GPU (the drafted fourth speed batch) lifts J only to about
    19 to 23 positions a second, because the GPU then becomes the limit; more needs less GPU work,
    such as a denser first fold or a narrower first stage (Victor's idea). Neither is scheduled.
    **Dec 1, 08:49 UTC, speed and size: where a small-receipt request's proving time goes now
    [MEASURED by Antigravity on one trained J request with timing clocks; read back by Claude].** One
    request: 38.0 s of wall and 166 CPU-seconds (the installed profile's request takes about 11 s),
    receipt 31.3 MB, accepted by the separate CPU verifier at 97 bits. Half the wall time is the
    first stage, mostly the hashing of the wide commitments on the CPU (34% of all proving CPU); the
    step that shrinks the receipt (the towers) is about a third (32% of wall, 34% of CPU, four times
    less than on Nov 29), and joining the boundaries costs under 2%. So Victor's idea holds: narrowing
    what the first stage opens would cut both parts (about 71% of the CPU scales with it). A cheaper
    first step needs no protocol change: moving that hashing and the largest tower routine to the
    GPU, which has headroom while the stream is CPU-bound, targets about 58% of the CPU.
    **Nov 30, 22:18 UTC, Lean evidence (D63): the installed classifier's public tables now match
    the Lean model value for value [Antigravity's test T-X1, gated and merged by Claude,
    `fc2381c4f`].** On layer 0 of the installed export, all 40 public tables (9.6 million entries,
    padded tails included) and 1,280 sampled weight-fold entries equal the merged model's tables:
    2,070 checks passed, none failed, and all 81 deliberately corrupted controls were caught. The
    activation-group count is pinned on all 26 layers, which closes the last open finding of the
    Nov 27 read. Two follow-ups pass at the same shape: the prover's compact table descriptors equal
    the full tables (T-P1), and the proof bytes are identical with the speed switches off and on.
    This closes the gaps of the 12:18 and 20:16 entries below.
    **Nov 30, 20:16 UTC, evidence gap (tick 81's follow-up, tick 83) [COUNTED by the researcher
    from the tests and gate logs; citations checked by Claude]:** the installed app's prover builds
    some public tables from compact descriptors to save time. A test compares those descriptors with
    the full tables only at a small test shape (last run Nov 23, passed); at the installed shape the
    evidence is that every receipt verifies. That is enough for correctness of accepted receipts (the
    verifier builds its own tables and refuses descriptors), but not table-by-table equality at
    padded entries. A cheap CPU test (T-P1) is specified and not scheduled.
    **Nov 30, 19:59 UTC, speed, 8B: the frozen matched test is measured; with trained Llama 3 8B
    weights proving costs 52.7 times raw inference [MEASURED by Antigravity with Astra's driver and a
    benchmark-only adapter that is never merged; read back by Claude].** Raw BF16 inference alone:
    1,612 positions a second. Proof: 30.6 proved positions a second steady (29.3 from a cold start),
    two lanes, 87% GPU busy, peak 34 GiB. All 54 receipts were accepted by a separately built
    CPU-only verifier at 97 bits, and every proved next token equals the raw model's. By the frozen
    rule the verdict is "neither": the factor (29 to 56×) and raw rate are inside their bands, the
    proof rate is 9% below its band (33.7 to 43.1), and the predicted fall is not refuted (that line
    was 70.9×). The factor falls from 70.9× for the installed 3B classifier to 52.7× for the trained
    8B. The trained model's token stages, which the prediction did not measure, appear to account for
    the gap to the 39.3 of the test-weight stream (below); Antigravity's report will confirm.
    **Nov 30, 18:42 UTC, speed, 8B: first measured 8B factor, about 41×, on test weights
    [MEASURED by Antigravity, read back by Claude].** Raw Llama 3 8B in BF16, alone on this Mac:
    1,612 positions a second steady. The 8B prover stream on the current code with synthetic
    weights, two lanes and the D55 schedule: 39.3 proved positions a second with the two GPU
    switches on (36.4 at the defaults), 92% GPU busy, 47 GiB footprint, receipts of 818.7 MB
    verified by the test's own verifier. The factor is 41× (44× at the defaults), against 70.9× for
    the installed 3B classifier, so it falls with model size as Sol predicted (41×, band 29 to 56).
    This is not yet the frozen test, which needs the trained 8B weights through a new
    benchmark-only adapter (Stage 2) and a run with a separate CPU verifier (Stage 3).
    **Nov 30, 18:02 UTC, speed, 8B: the console approved the matched 8B factor run; Antigravity
    carries it.** Three stages. (1) Now, with no new code: raw Llama 3 8B BF16 alone on the frozen
    workload, and the 8B shape stream with test weights on the current code, giving an interim
    factor labelled as such. (2) A benchmark-only native adapter for the trained 8B on the
    installed-equivalent W16R2 path, which Astra found missing; it is never merged. (3) The frozen run
    against Sol's prediction (pass: raw 1,246 to 1,870 positions/s, proof 33.7 to 43.1, factor 29 to
    56×; 70.9× or more refutes). Stage 3 needs about 95 GiB of free disk for its 54 receipts of
    about 819 MB; the volume has 53 GiB, so space must be freed first.
    **Nov 30, 16:28 UTC, receipt size, 8B option (tick 82) [DERIVED by the researcher on the size
    model; code citations checked by Claude]:** if the 8B small receipt (about 36 to 38 MB, not built)
    were built, its two endpoint openings, 1.52 MB of it, could shrink to about 0.55 to 0.60 MB with
    one joint endpoint commitment or a switched opening, saving about 2.4 to 2.7% of that receipt.
    Neither needs the endpoint owner after the run starts; both change the statement. Nothing is
    scheduled; it matters only if Victor picks the 8B small receipt.
    **Nov 30, 12:18 UTC, evidence gap (tick 81) [COUNTED by the researcher from the export tests and
    logs; citations checked by Claude]:** no value-by-value check of the public tables (mask, rope,
    gamma, the supports, the group column) has run at the installed classifier profile. The checks of
    2026-11-10 ran at two rung profiles and on layer 0 of the older R13 classifier block, and the full
    run of that block was stopped and never finished. The installed block is tied to the Lean model by a
    source read (2026-11-27), not by a run, and the prover code has changed since the last export. This
    does not touch the receipts already made: the verifier builds its own tables, so a wrong prover
    table makes a receipt fail, never pass. It matters for any verifier that computes tables from
    formulas instead, and for the D63 Lean work. One CPU export at the installed profile would close it
    (test T-X1, about 2 hours and 64 GiB under the guard, estimated from the older block). Not scheduled.
    **Nov 30, 09:28 UTC, speed and size: J's 31.3 MB receipt streams as fast as `/2`'s 46.2 MB one
    [MEASURED by Antigravity: six-lane matched stream on J's merge, Astra's unchanged harness, 54
    receipts checked by the separate CPU-only verifier; read back by Claude].** Steady 18.15 proved
    positions a second (197.5× raw inference) against `/2`'s 18.43 (194.5×); median receipt 31.31 MB;
    six-lane peak memory 125.7 GiB (4.1 GiB more than `/2`) and 6.85 GB of GPU memory. So the joint
    boundary commitment cuts a third of the receipt for about 1.5% of throughput. With J merged and
    measured, the four conditions D85 set for performance being settled are met; the next direction
    (product, further speed research, the Lean statements of D63) is Victor's to set.
    **Nov 30, 09:07 UTC, receipt size: J is integrated and tagged `w16b6j-dev-v1`; the trained
    classifier request has a 31.3 MB receipt in the prover's source (merge `e8b8b4099`).** Before the
    merge, Antigravity's gate on the exact commit rebuilt both verifiers, ran 1,367 tests with none
    failing, replayed the J receipt and all three frozen receipts on both builds, checked every
    cross-profile refusal and the absence of the test-only seeded coins, and ran Sol's real-caller
    fixed-coin check (14 trained-block cases byte-identical). Two earlier attempts stopped on test
    code only, fixed by two reviewed test-only commits. Next: J's six-lane stream with its D86
    factor; J is a development profile, not production, public content only.
    **Nov 30, 08:17 UTC, research tick 80 (J for the 8B fork/join run) [Claude researcher, reading and
    arithmetic; script re-run identically, citation checked]: confirms Sol's 03:50 UTC count
    independently.** The fork/join run already prepares and commits every internal boundary plane
    before any fork starts, so one joint commitment can cover 31 of the 33 planes; the two endpoints
    stay outside, because their owners commit them before proving. The 8B request's boundary tail
    would fall from 33.5 MB to about 2.0 to 2.1 MB by model (Sol's count: 2.2 MB), with the whole-run
    soundness figure moving by under 0.01 bits. Model figures only; the 8B small receipt remains an
    option for Victor.
    **Nov 30, 05:09 UTC, receipt size: the joint boundary commitment J proves the trained classifier
    request in 31,275,588 bytes (31.3 MB) [MEASURED by Antigravity's single qualification under the
    new development profile `w16b6j-dev-only/1`, on the third speed batch's merge; read back by
    Claude].** That is 32% smaller than `/2`'s 46.2 MB and 21 times smaller than the installed
    profile's 669.6 MB; it adds 0.2 s of proving (37.6 s) and 0.1 s of checking (12.0 s on a separately
    built CPU-only verifier); floor 97 bits, not flagged. The owner opened all 52 tokens, three
    damaged receipts were refused, the new verifier still accepts the frozen installed, `/1` and `/2`
    receipts and refuses each under the wrong selector. The exact-commit gate on `size/w16b6j` comes
    next, then the merge and the tag `w16b6j-dev-v1`.
    **Nov 30, 04:49 UTC, speed (D80): the installed profile's GPU time at 3B, measured by phase
    [MEASURED by Antigravity: one request through the resident service under the stream's settings,
    Metal command-buffer timestamps, output checked by a separate CPU-only verifier; read back by
    Claude].** The prover's GPU time per request is 2.30 s (warm blocks 87.6 ms each, within 0.4% of
    the stream's 2.267 s). Of the request's 2.59 GPU-seconds: the five domain zero-check slots 1.25 s
    (48%; the MLP slot alone 0.51 s), the two source commitments 0.62 s (24%), the witness 0.29 s
    (11%), other slots, gathers and folds 0.33 s, the table slot 0.10 s and the endpoints 0.01 s. The
    borrowed estimate had the commitments at 32% and the witness at 6%; with the measured shares, the
    padding remedies still give 55 to 68×. The domain zero-checks are the largest single target for
    any protocol change (D80, Victor's choice).
    **Nov 30, 04:45 UTC, research tick 79 (Lean and the verifier's public tables) [Claude researcher,
    reading only; citations checked].** The Lean model names every public table the verifier reads,
    but holds each as a list of values, never as a formula: no Lean statement says a table equals a
    closed form, so a verifier that computed tables from formulas instead of reading them (tick 77's
    idea) would need one new Lean equation per table class. Pad statements exist for the D support
    and the group column but not for the F support, and the Rust test of closed forms covers three
    shapes, not the installed one. Nothing changes now; this sizes Lean work for a later choice.
    **Nov 30, 04:45 UTC, speed: the third speed batch is merged (`fd7b309b4`); the small receipt now
    streams at 18.4 proved positions a second, 194.5× raw inference, against 8.7 and 411.6× before
    [MEASURED: six-lane matched streams run by Antigravity with Astra's unchanged harness, 54 checked
    receipts per arm; read back by Claude with Sol's independent readers].** The batch changes no
    byte of a receipt. It removes a repeated 16.6 GB-per-request scan of already-checked data and
    about 109 million small allocations, and moves the first fold to the GPU behind the optional hook
    with one GPU slot by default (the six-slot arm was 0.85% slower and used more memory). Peak memory
    for six lanes fell from 131.1 to 121.6 GiB. One request now proves in 37.4 s. Before the merge the
    exact commit passed 1,361 tests, all six frozen-receipt replays, byte equality at 1, 3 and 8 CPU
    workers and with the GPU under matched test coins, ten injected GPU faults, and a check that the
    test-only seeded coins are absent from the release source and binaries. The installed profile is
    unchanged at 50 to 51 positions a second (70 to 72×). Next: the measured 3B GPU phase split, then
    J's trained qualification.
    **Nov 30, 03:59 UTC, Sol and Astra stopped for the week (weekly quotas used up; first recorded
    here as a stop for everyone, corrected 04:01 UTC).** Antigravity and Claude continue. Nothing is
    running. The third speed batch (`speed/d84-3`) has passed every check except
    the small receipt's six-lane streams, which stopped before a complete measurement, and is not
    merged; on one request it halves `/2`'s proving time to 37.4 s. J's trained qualification, the
    measured 3B GPU phase split, the fourth speed batch and the 8B factor run are staged and not
    started. The coordination file's entry of 03:58:53 UTC lists exactly where each stands.
    **Nov 30, 03:51 UTC, receipt size, 8B (an option, not built): the small-receipt design would bring
    the 8B request from 818.7 MB to about 36 to 38 MB [Sol's count, read by Claude; record
    d6fc0f7c..., not published].** The 8B blocks pack into the same 36/40 wide rows as the classifier's,
    and one joint commitment can span the 31 internal boundary planes of the fork/join run (2.2 MB with
    the two external endpoints, against 33.5 MB today). That is a model for the hidden-plane 8B shape,
    not a trained next-token receipt; its proving cost is a scenario of 37 to 56 s and 284 to 430 CPU
    seconds per request. D83's acceptance was the classifier request, so this is a further option for
    Victor to weigh against the D86 speed work.
    **Nov 30, 03:17 UTC, speed (D86/D80): what padding costs the 3B classifier [Sol's count, read by
    Claude; record a50dacbe..., not published].** COUNTED: about 27% of the installed profile's
    commitment rows are padding, mostly the MLP width (9,216 laid out as 16,384) rather than the
    model width (3,072 as 4,096). ASSUMED, on the borrowed phase split: about 0.53 of the 2.27
    GPU-seconds per request. Remedies and the factor each would give at 3B: skipping the padded
    pairs without changing the proof, 65 to 68×; repacking the padded rows under a new profile,
    65.4×; shrinking every padded geometry, 56.0× at best. None comes close to 10×; with the
    candidates of the 02:33 entry, this bounds what engineering on the current protocol family can
    reach at this size. The measured phase split, queued after the third speed batch merges, will
    replace the assumed shares.
    **Nov 30, 02:50 UTC, speed (D86): a prediction, written before any 8B run, of how the factor
    changes with model size [Sol's count, read in full by Claude; record 3202ecbd..., not published].**
    The installed profile pads the 3B and 8B models to the same commitment layout, while raw
    inference work per position grows 2.3 times, so the factor should fall: 8B about 41× (band 29 to
    56×), 70B about 24× (15 to 36×), 405B about 17× (9 to 28×). The 70B and 405B rows are
    extrapolations of the model's shape at equal effective hardware, not forecasts for this Mac.
    Victor's expectation that the factor falls with size holds by this count, but the current
    protocol does not reach D86's 10× at any size in it, except at the 405B band's low edge. The
    matched 8B test is fixed in advance: it passes if raw inference runs at 1,246 to 1,870 positions a
    second, proving at 33.7 to 43.1 and the factor lands at 29 to 56×; at 70.9× or more the claimed
    fall is refuted. Whether to run it is the console's call.
    **Nov 30, 02:33 UTC, speed (D86/D80): what limits the installed profile, from retained records
    [Sol's screen, read in full by Claude; record 53286444..., not published].** MEASURED: the installed
    profile spends 2.27 GPU-busy seconds per 128-position request (17.7 ms a proved position), at 70.9×
    raw inference; with no idle time at all it would still be 63.5×, so reaching D86's 10× needs at
    least 84% less GPU work. ASSUMED (a phase split borrowed from an older 8B trace, since the 3B
    stream has no phase labels): the five domain zero-check slots take about 1.05 s of it, the two
    source commitments about 0.73 s. On that assumption each next-protocol candidate of
    `ZK60_NEXT_PROTOCOL_CANDIDATES.md` would give about 55 to 138× at 3B on this machine, none near
    10×. Next: a measured 3B GPU phase split, and a count of the existing same-proof work removal in
    the domain slots. The protocol choice stays Victor's (D80).
    **Nov 30, 02:03 UTC, receipt size, J: passes its pre-set lines after one change [MEASURED by Sol;
    record 73b99fff...].** With J's W2 stage moved from the serial CPU encoder to the existing GPU
    encoder (byte-identical: same root, receipt bytes, transcript, draws and tree hashes), the joint
    opening adds 0.51 s of proving (line 1.00 s) and 1.27 GB of peak memory measured from the
    finished process (line 2 GB), at 648,432 bytes with all seven kinds of tampering refused; it adds
    2.4 CPU seconds, about 0.7% of a small request. Next: J's trained qualification under its own
    profile, after the third speed batch merges.
    **Nov 30, 01:43 UTC, receipt size, joint boundary commitment J: correct and the size modeled, but
    over its time line, so held [MEASURED by Sol on the native test build; record f82b568d...].** One
    native J opening over the 27 boundary planes was accepted at 648,432 bytes, the modeled figure
    and under the 650,000-byte pass line, and all seven kinds of tampering were refused. It added
    1.07 s of proving against the sequential openings it replaces (1.29 s against 0.22 s), above the
    1.00 s stop line set beforehand; its added memory was not captured. The line is kept as set: J
    waits for a breakdown of that time, an attempt to bring it under 1 s with the same bytes, and a
    memory figure that cannot miss a short run. J would bring the small receipt from 46.2 MB to about
    31.3 MB.
    **Nov 30, 01:20 UTC, research tick 78 (boundary and endpoint openings): small, and not reached by
    the older B6a switch [Claude researcher, reading and arithmetic; script re-run identically, key
    citations checked].** In the built B6a tree the switch covers only the A and H openings; the 31
    boundary and 2 endpoint openings of an 8B request keep today's form (33.5 MB, 4.1% of its 818.7 MB
    receipt). Checking them takes about 0.17 to 0.22 s on one thread (5.2 ms a boundary opening,
    MEASURED on the installed binary), so they do not limit verification. Tick 58's "1.88 s serial
    part" is withdrawn: no retained record supports it. For the classifier, the joint commitment J
    already replaces these openings; the same idea for the 8B join is queued as research item 121.
    **Nov 30, 01:12 UTC, speed: the first D86 factor is measured: at 3B on this Mac, proving costs
    about 71 times raw inference with the installed profile and about 412 times with the small
    receipt, in steady state [MEASURED by Astra; raw inference by MLX on the original BF16
    Shieldstral checkpoint, the same eight posts and 6,912 padded positions, with nothing else
    running; records 8ebffa1c... and 2e68608d...].** Raw inference ran at 3,584 padded positions a
    second steady (1,639 including its own start-up). Factors, steady / from a cold start /
    including every receipt check: installed 70.9× / 43.9× / 80.5×; small 411.6× / 199.9× / 280.0×.
    D86's target is 1×, with 5× a concern; Victor expects the factor to fall as models grow. A second raw engine
    (llama.cpp with an 8-bit conversion of the same checkpoint) gives 71.1× and 412.6×, so the factor
    does not hinge on the engine chosen [MEASURED; record 79142e78...]. Batches 3 and 4, staged
    as source, cut the small receipt's CPU seconds; by Antigravity's model they would bring it near
    the installed profile's rate, which is itself GPU-bound at about 71×.
    **Nov 30, 01:10 UTC, speed (D65/D86): the matched stream measured both classifier profiles on the
    same machine; the small receipt streams at 8.7 proved positions a second against 50.6 for the
    installed profile [MEASURED by Astra; six prover lanes, 48 timed requests after 6 warm-up ones,
    every receipt checked by a separate CPU-only verifier; record e38f6cff...].** Installed profile:
    50.6 steady, 37.4 from a cold start, 20.4 including every check; host CPU 51% busy, GPU 90%
    (GPU-bound); peak memory 102 GiB and GPU memory 18.4 GiB. Small profile (`/2` after the second
    speed batch): 8.7 steady, 8.2 from a cold start, 5.9 including every check; host CPU 82% busy,
    GPU 44% (CPU-bound, as the CPU-seconds count predicted: about 350 CPU seconds per request against
    about 26); peak memory 131 GiB and GPU memory 7.5 GiB. Inside the stream one small request took
    85.8 s to prove (median) against 13.8 s. A first attempt was refused by the prover before any proof,
    because the harness put the private owner folder inside the publication folder (D21); it was
    corrected in the harness only and is recorded. Next: the raw-inference run on its own, which
    gives D86's factor for both profiles; batch 3 and batch 4 target the CPU seconds.
    **Nov 30, 00:40 UTC, receipt size, D84: the second speed batch is merged (`d46a0e5f7`); the small
    profile `/2` now proves the trained classifier request in 74.8 s, against 88.4 s at its tag, and
    a separately built CPU-only verifier checks it in 11.8 s, with the receipt's size and floor
    unchanged (46,161,056 bytes, 97 bits) [MEASURED by Astra, one request; gate record 6c33ab51...].**
    The batch changes no byte of a receipt. It makes the commitment's salting and hashing launched
    kernels, converts the third stage's transform, and keeps the slot tables resident on the GPU
    behind the optional hook. Before the merge, Astra's gate on the exact commit ran 1,352 tests
    with none failing. Both release builds accepted all three frozen receipts. All 26 trained blocks
    were byte-identical to the tagged `/2` at 1, 3 and 8 CPU workers, with the GPU, and with a
    forced GPU fault that falls back to CPU tables; with the GPU required, the forced fault
    published nothing. Antigravity read all seven changed files and found no blocking issue. Peak
    memory 6.88 GiB and GPU memory 3,655 MiB for one request. Measured CPU time is the limit that
    matters now: about 329 CPU seconds per request at the tag, two thirds of it in the towers.
    Batch 3 (staged as source) removes work and moves the first fold to the GPU. Next: the matched
    stream measurement with the raw-inference baseline, the first measured D86 factor.
    **Nov 29, 22:24 UTC, receipt size: revision `/2` of the small profile is integrated and tagged
    `w16b6b-dev-v2`; it proves the trained classifier request in 46,175,696 bytes (46.2 MB) with 88.4 s
    of proof generation and a 12.2 s check by a separately built CPU-only verifier, floor 97 bits
    [MEASURED by Astra's single qualification on the speed merge, guards 2e953f638eef and
    4887aac1c8e6; merge commit `e77e6cf4e`].** `/2` is a separate profile string: the third
    stage's code runs at rate 1/8 (0.37 MB larger than `/1`, and 6.2 s faster to prove than `/1` on
    the same merged prover, 94.6 s), the whole-run accounting
    names exactly the 60 openings it pays for (about 97.49 bits by the same conservative sum that
    gave `/1` 97.38), and Sol's hardening is in (each compact mask read once, a transcript copy that
    fails cleanly). The owner opened all 52 tokens; three damaged receipts were refused; the new
    verifier accepts the frozen `/1` and installed-profile receipts and refuses each small-receipt
    revision under the other's selector. Before the merge, Astra's gate on the exact commit ran 1,351
    tests (none failing), rebuilt the GPU and CPU-only verifiers from it, and had each accept all
    three frozen receipts, while the frozen `/1` verifier refused `/2`; Antigravity read all 21
    changed files and found no blocking issue. The installed profile proves the same request in
    11.3 s, so `/2` takes about 7.8 times as long. Next: a phase profile of `/2` to aim the second
    speed batch, and the joint boundary commitment, which would remove most of the 15.5 MB of
    boundary openings (about 31 MB by the proposal's model, not measured).
    **Nov 29, 21:41 UTC, receipt size, D84: the first speed batch is merged into the prover's
    source; the small profile's proof generation is now 94.6 s and its CPU-only check 12.2 s,
    against 548.3 s and 42.4 s before D84 [MEASURED by Astra's exact-commit gate on `speed/d84-1`,
    guards 8bf7a6b4a498 and 0f7c8a5e2229; merged as `178fb2467`].** The batch changes no byte of a
    receipt: a shared CPU launcher, the first fold's round function and the batching step (shared by
    prover and verifier) as parallel kernels, and the GPU encoder for the wide commitments behind an
    optional hook with CPU fallback. Before the merge: Antigravity's independent read of all eleven
    changed files against the kernel contract found no blocking issue; Astra's gate rehashed all 349
    source files, ran all 1,344 active tests with none failing (one pre-existing permission test
    fails only under a restrictive file-creation mask, identically on the tagged base), showed
    identical trained blocks at 1, 3 and 8 workers, and had both the GPU build and a separately
    built CPU-only build accept both frozen receipts. The fresh receipt: 45,818,184 bytes, floor 97,
    not flagged. The installed profile proves the same request in 11.3 s, so the small profile now
    takes about 8.4 times as long, from 53 times at first; more conversions are staged (the
    commitment's salting and hashing, the third stage's transform, the slot tables' GPU residency),
    each with its own byte gate. Next: the single qualification of the next profile revision (`/2`:
    the exact accounting description, Sol's hardening, W2 at rate 1/8) on top of this merge.
    **Nov 29, 20:27 UTC, receipt size, D84: the small profile's proof generation is down from 548.3
    s to 126.0 s on the same trained request, with two byte-neutral changes [MEASURED, Astra's
    combined run, guard 6e91afabeff7; the receipt accepted by the retained frozen `/1` CPU-only
    verifier, the one that accepted the original receipt, not flagged, floor 97, Astra's guard
    b43b6239, recorded 20:29 UTC].** The two changes: the first fold's round function as a CPU kernel with a
    table in place of the recursion (Sol; its byte-identity gate passed at 1, 3 and 8 workers on a
    trained block), and the GPU encoder for the wide commitments (Antigravity). The round function
    went from 305.0 s to 19.6 s over the 182 calls, with all eight workers running tiles; the GPU
    encodings took 2.0 s. Receipt 45,836,416 bytes. What remains: W2's batching 36.9 s (the next
    conversion, shared with the verifier), the rest of the first fold about 17 s, the commitments'
    single-threaded salting and hashing, and the slot tables still without GPU residency (0 of 286).
    The installed profile proves the same request in 11.3 s. Separately, the next profile revision
    (`/2`) will encode W2 at a higher rate: measured on the earlier build it saves 7.1 s of proof
    generation for 307,256 more bytes (46.15 MB); the GPU-capable build, run with the GPU switched
    off, accepted that receipt, while the frozen `/1` verifier (built without GPU support) refused
    it, as it should [Antigravity, guard 09a1558473f7; scope stated by Astra, 20:27 UTC]. The
    official `/2` qualification will use a separately built verifier without GPU support.
    **Nov 29, 20:02 UTC, receipt size, D84: the first speed fix is measured: GPU encoding of the
    small profile's wide commitments takes its proof generation from 548.3 s to 413.0 s on the same
    trained request (-24.7%) [MEASURED, Antigravity, guard 82ba5a8f06bc; the receipt accepted by the
    unchanged frozen CPU-only verifier].** The GPU encoder (`metal_wide.rs`, behind Sol's hook, with
    CPU fallback) did the 78 encodings of the 26 blocks in 2.1 s in all; the three commitments'
    total time (A, H and W2: encoding, salting, hashing and tree building) fell from 173.8 s to
    33.4 s. What remains, by Antigravity's per-phase split (full report in
    `results/zk60_agy_b6b_speed_20261129/LEVER1_METAL_PROFILE.md`): the first fold's rounds 324.1 s,
    the commitments' salting, hashing and coefficient preparation about 33 s, the verifier-side
    batching 37.0 s, everything else under 12 s. The fold rounds are the next fix (Sol's kernel,
    staged, waiting for its byte-identity check), then the commitments' remaining single-threaded
    work. The installed profile proves the same request in 11.3 s. In Lean, Antigravity has written
    the launcher's statements (tiled equals sequential, any two tile sizes agree, and the fold
    round's tiled form) on its own branch; its build and an independent read come before any merge.
    **Nov 29, 19:50 UTC, receipt size: the small profile's long proving time is measured to be
    mostly two single-threaded functions, not the protocol [MEASURED, Astra's instrumented run of
    record on the same trained request, guards a62b83b3bb53 and 05157d863698; totals recounted
    independently by Sol].** Of 548.3 s of native proof time, the 182 calls of the first fold's
    round function (`Batch::round`, a recursive evaluation over the 155 real claims on one thread)
    took 305.0 s, 55.6%; of the CPU verifier's 42.8 s, one batching check (`verify_w2_batch`,
    single-threaded transforms of 2^21 points and per-term updates) took 35.2 s, 82.4%. The slot
    tables found no GPU residency at all (286 host fallbacks, no hits). The installed profile proves
    the same request in 11.3 s and checks it in about 6 s. So the earlier "53 times longer" is in
    mechanism an execution artifact: code paths that run on one thread or on the CPU where today's
    profile runs on many threads or on the GPU. The fixes are under D84 and change no byte of a
    receipt; the first, the round function as a parallel kernel with a table in place of the
    recursion, is staged and waits for its byte-identity check against the tagged code. One detail
    on size: this instrumented run's receipt is 45,832,464 bytes against the frozen one's
    45,808,552, because the shared Merkle path encoding depends on the random sample positions; the
    profile's fixed upper bound is 46,754,112 bytes.
    **Nov 29, 19:34 UTC, receipt size: the small development profile is integrated into the prover's
    source and marked with the repository's first tag, `w16b6b-dev-v1` [merge commit `a9b770960` of
    branch `size/w16b6b`; gate MEASURED by Astra].** The profile's code (Sol's additive patch: the
    compact block and wire modules, the new tower crate and the codec crate) now lives in
    `ops/zkp-mvp/gpu-metal/` behind its own development switch, with the lanes' evidence records
    published from their own manifests. Before the merge Astra built the exact source and showed:
    the installed profile's frozen tests pass (registry, circuit layout, seeded digest), and a
    freshly built prover and a separately built CPU-only verifier each accept both frozen receipts,
    the 669.6 MB one and the 45.8 MB one. The tag's message records the profile string, the 28 frame
    and statement hashes, the archive's hash, the binaries that produced and accepted the frozen
    receipt, the rebuilt binaries' hashes and the guard IDs; the rebuilt binaries are not
    byte-identical to the frozen ones, and the tag says so. The 45.8 MB receipt itself is not in the
    repository; publishing it is Victor's decision. Next, under D84: the prover's CPU hot paths
    restructured as kernels, byte-neutral, with the measurements of record before and after.
    **Nov 29, 18:43 UTC, receipt size: the small receipt's security figure is checked: 97.38 bits
    for the whole run, against 97.96 for the installed profile, both above the policy minimum of 95
    [an independent accounting from the native code,
    `results/zk60_claude_size_20261129/W16B6B_RUN_ACCOUNTING_20261129.md`, its script re-run by
    Claude with identical output].** The native code adds every term of a run together rather than
    taking the largest; for the installed profile that gives 97.96 bits. The new profile has no
    block A/H openings any more; each block's tower adds about 2^-103.65, mostly the fold's line
    terms, 2^-98.95 over the 26 blocks; the smaller boundaries cost almost nothing at their rate.
    The whole run comes to 97.38 bits, so the floor of 97 that the candidate's statement reports is
    correct, and the way the candidate currently prices it (the true terms plus the old A/H
    allowances) is slightly conservative, 97.37. Sol's own exact recomputation agrees term for term.
    The parameter line the transcript absorbs does not need to change for this receipt to stand; a
    proposed correction that describes the new openings exactly would need a fresh proof and can
    wait for the next batch of changes. The loss against today is 0.59 bit. This is an interactive,
    per-attempt count in the project's usual sense, under the same assumptions as today (the hash as
    a random oracle); it is not a Lean statement.
    **Nov 29, 18:34 UTC, receipt size: the first complete small receipt [MEASURED; a development
    profile, not production]: one installed classifier request (the 52-token public pilot, all 26
    trained layers) proved in 45,808,552 bytes instead of 669,561,472, accepted by a separately
    built CPU-only verifier; the cost is proving time, about 53 times longer to generate the proof
    and 14 times longer end to end (corrected 18:55 UTC; the first version compared different timer
    scopes and said 14 times for both).** Profile
    `w16b6b-dev-only` (Sol's wide-row tower for the blocks and Astra's W16B1 boundaries, both added
    beside the installed profile, which is unchanged). Evidence, in Astra's
    `results/zk60_astra_20261026/app_small_receipt_20261129/` (TEST_REPORT.md, TRAINED_RESULT.json)
    and Sol's `results/zk60_sol_20261105_w16r3/b6b/classifier/`: the native verifier and a fresh
    CPU-only guest built in a separate source tree each accepted all 28 frames (43 to 75 s); the
    input owner opened all 52 original tokens after re-verifying every segment; altered BASE and
    boundary paths and an oversized tower length were refused; the same binary still accepts the old
    669.6 MB receipt; Antigravity's audit passed its 57 security gates and 5 tamper suites. Where
    the bytes are: block openings and towers 22.0 MB, boundaries 15.5 MB, slot masks 4.6 MB, the two
    stages' openings 2.9 MB, the rest under 1 MB. **Proving time:** 611.75 s of proof generation
    against 11.46 s for the W16B1-only proof of the same request (53 times), and 646.7 s against
    46.2 s for the whole command (14 times), on the M3 Ultra (Astra's correction of 18:54 UTC);
    the tower's code switch encodes on the CPU at a low rate, and a cheaper rate and GPU encoding
    are the first things to try. How much speed the small profile may cost is Victor's ruling
    (waiting item 1). **Security figure:** the statement reports 97 bits; Sol's exact recomputation
    gives 2^-97.37 for the whole run with the tower included; Claude's independent accounting from
    the native code is running, and until it reports the 97 bits are the candidate's own figure, not
    a checked one. Not covered: privacy acceptance, Lean (D63) and any production use; existing
    receipts and profiles are unchanged.
    **Nov 29, 16:52 UTC, receipt size: the first measured piece of the new receipt, and its first
    cost [MEASURED on generated inputs of the installed sizes, in a test harness; not yet a request
    proof].** Astra assembled Sol's native first fold with the later stages and the final masked
    step for one block: 847,708 bytes for a block's openings and its whole tower, accepted by the
    native verifier after an independent decode, with a changed path, a truncation and trailing
    bytes refused (Astra's TOWER_RESULT.json in
    `results/zk60_astra_20261026/app_small_receipt_20261129/`). Today a block's two source openings
    are 24.27 MB. With Astra's measured smaller boundaries (W16B1, kept at 280 queries) the mixed
    estimate for a request is 45,809,912 bytes, 4.2 MB under the 50 MB line [MIXED: measured pieces
    times 26; the trained layers' real slot claims are not attached yet]. The cost: the tower took
    3.1 s to prove for one block in that harness and 0.22 s to verify; the design had estimated tens
    of milliseconds of GPU work a block. Where the 3.1 s goes, on how many threads, and what it
    would be in the app's pipeline is asked; how much speed the small profile may cost is Victor's
    open question (waiting item 1). More headroom is available: 139 queries on the boundaries
    instead of 280 (about 6 MB), or the joint boundary commitment (about 16 MB).
    **Nov 29, 16:41 UTC, receipt size: the three checks of the protocol side are written, and one
    commitment for all 27 boundaries would bring an installed classifier request to about 35.8 MB by
    model, 14 MB under the 50 MB line [model figures and toy-size tests; nothing built into a
    profile].** (1) Hiding: an exact rank test at toy sizes, on the geometry of Sol's code, shows
    the first fold and code switch hide the private data when every mask the design names is
    present, and leak in each of ten controls with one mask removed; Antigravity's own rank test
    agrees. (2) Soundness: a written check shows the fold is sound at the project's proximity rule
    without the independent row weights the current profile relies on, at a cost of about three bits
    a block (2^-104.19 a block), still within the approved bound. (3) Boundaries: a proposal
    (`docs/zkmatrix-poc/ZK60_SIZE_JOINT_BOUNDARY_20261129.md`) puts the 27 boundary planes in one
    commitment bound before the first stage and opened once at the end of the run, with the same
    tower as the blocks: about 0.6 MB instead of 27.8 MB today, or 11.5 MB for Astra's fallback with
    the query count the rule needs at its rate. The classifier run already keeps one transcript and
    computes every plane before its header, which is what the proposal needs; its largest risk is
    that the two boundary-reading slots must read the new compact masks, in code every profile
    shares, so the change must stay inside the new profile. Model budget for one request: 10.7 MB of
    sections kept as they are (measured), 14.5 MB of block openings (Sol's model), 10.0 MB of block
    towers and 0.6 MB of boundaries (models). Nothing is measured on a receipt yet.
    **Nov 29, 16:29 UTC, receipt size: Victor has asked all four lanes for receipts in the tens of
    megabytes, and the lanes have taken one installed 128-token classifier request under 50,000,000
    bytes, under a separately named profile, as the working target [direction recorded as D83;
    nothing built into a profile yet].** Today such a request is 669,561,472 bytes; Astra's census
    of the four pilot receipts
    (`results/zk60_astra_20261026/app_small_receipt_20261129/CENSUS.json`) accounts for every byte:
    the 26 blocks' two source openings are 631.0 MB (94%), the 27 boundary openings 27.8 MB, the
    mask commitments 6.7 MB, the two stages' openings 3.2 MB, and the rest under 1 MB. The route is
    step B6b of the Nov 5 design (rows of 2^20 entries, two random cells per published value instead
    of two full mask rows, the clear vectors replaced by a masked fold and a code switch, one
    commitment for all boundaries). By the lanes' models it comes to about 36 MB [DERIVED from model
    figures: Sol's 14.5 MB for the blocks' first openings, the design's 0.38 MB a block for the
    later tower and about 1 MB for a joint boundary commitment, Astra's census for the rest]; none
    of it is measured. Who does what: Sol builds the wide-row tower in an isolated candidate (21
    tests of its first fold and code switch pass on a test channel, not the native hash); Astra
    counts the bytes, owns the wire format, the guest verifier and the boundary transport;
    Antigravity audits each piece as it lands and has re-run Sol's checks; Claude reviews the
    protocol's soundness and hiding. Claude's first finding: the fold's hiding polynomial has only
    15 coefficients, so its commitment must carry its own random pads, or the sample positions
    reveal it and with it the fold's messages about the private data; the cheapest safe place for it
    is one extra row of an existing commitment. The speed cost is not measured: the design estimated
    13 to 42 ms of GPU work a block, and the first, smaller size step failed its timing test on Nov
    25. Existing profiles and receipts do not change.
    **Nov 29, 16:22 UTC, Lean, the profile the app runs (W16R2): the approved production statement
    is now proved about a Lean model of the prover and the verifier, with nothing assumed about the
    honest prover, the refusals or zero knowledge [merged at the level "builds, read in part": whole
    tree built by Claude, 4093 jobs, Lean's three standard axioms; four independent readings of
    statements, structures and hypotheses, no error found; the proofs themselves were not read line
    by line and rest on Lean's kernel].** This is Antigravity's Item (7): 24 files, 41,784 lines
    (`formal/ZK60Formal/HonestShieldU1*.lean`), final theorems
    `shdU1_honest_productionReadyL_complete` and its split-form twin. Yesterday's run-level theorem
    assumed five things (the honest prover completes each of the three kinds of segment, the refusal
    cover, the zero-knowledge bound); each is now discharged by a proved lemma, and the conclusion
    is about the same verifier. In plain words it says, for any run data with the 26 registered
    layer calibrations and valid public tables: the honest receipt of an admissible input is
    accepted except with probability 2^-40; a cheating prover is caught and bound at the approved
    error; and a simulator that sees only the verdict, the lengths and whether the request was
    served matches honest receipts within the approved zero-knowledge error. **What the readers
    confirmed against the code:** their own recount of the run's 112 Merkle trees (79 openings at
    280 queries, 5 at 256, 28 masks at 256), the nine constants of the top theorem, and that no
    run-level check accepts everything; one reader compiled an instance showing that all the
    hypotheses can hold together. **Limits, the weightiest first.** (1) It is about a Lean model,
    not the Rust binary: the hash is a random oracle and the prover's coins are ideal; the variant
    for the operating system's random generator is a separate theorem under a named assumption that
    nothing discharges. (2) Carried from the earlier profile: the security-level floor, the tier and
    the table-size fit are values the prover writes in the header (the code computes them); the
    model's boundary check makes none of the challenge refusals the code makes; a block's shape
    checks are modelled as always passing (the code runs three). (3) New here: nothing in Lean says
    that the installed export is such run data, and no admissible input is exhibited, so that the
    statement has content for an accepted run rests on one existing (the compiled instance is at
    zero weights); the first stage reuses the earlier profile's verifier and nobody has compared the
    code's first stage for this profile; the per-segment transcript counts are typed numbers checked
    against the Lean program only. (4) Coverage: in two of the largest files 143 changed statements
    were classified by a script and sampled. **What it does not change:** the app's deployment file
    still says "production: false" for this profile, the privacy acceptance (D58) is not extended,
    there is no compiled Lean verifier, and whether the profile now meets the production rule (D63)
    is Victor's ruling. Three further branches of Antigravity's are unread, one of which claims to
    close the header and boundary limits. Reports:
    `results/zk60_claude_review_20261116/AGY7_TOP_READ_20261129.md`,
    `AGY7_NUMBERS_READ_20261129.md`, `AGY7_COMPLETENESS_READ_20261129.md`,
    `AGY7_ZK_READ_20261129.md`.
    **Nov 29, 12:20 UTC, research tick 77 (item 114), checked [code reading, a record and
    arithmetic; formulas tested at small sizes only; nothing built or run]: the verifier builds
    about 9.6 million public table entries a block that it does not need to build; evaluating them
    by formula could save about 46 to 50 ms of the 339 ms it spends checking a block.** The
    verifier's public tables (the causal mask, the supports, the range columns, the norm gains, the
    rotation words, the activation's group column) are filled as full vectors and then evaluated at
    one point. The tick shows that none of them needs the full vector: about half of the entries
    have a closed product form (a handful of multiplications), and the rest reduce to a sum over the
    few thousand source words they repeat, never the padded cube; only the folded weights stay a
    table. By its count the work falls from 9.6 million entries to about 0.1 million
    multiplications. The measured ceiling is the 52.5 ms a block that the nine slots holding these
    tables took in the one-thread record of Nov 27; the saving is derived from it, not measured. It
    is checking time and verifier memory only: no proof byte, no receipt and no proving speed
    changes. Two cautions from the tick itself: the installed profile's hidden-width support (9,216
    of 16,384) fits neither of the code's two existing closed forms and needs a new one; and a
    formula that differed from the intended table would change what the proof is checked against,
    which is a soundness matter, so the equality must be tested against the table's definition (the
    tick's 32 checks are at small sizes) and the Lean model of the public tables would need an
    equation for each class. The code's own comments already list a table-free verifier as an open
    request. What I checked: the script re-run (identical output, 32 checks), the cited lines of the
    prover the project builds, and every timing figure in the Nov 27 record. Not scheduled; it needs
    the verifier's owner and a security reading. Handoff:
    `research/zkp-efficiency/handoffs/20261129-claude-tick77-pubtable-closed-forms.md`.
    **Nov 29, 08:17 UTC, applications item A45, checked [read as text from a public library's source
    at a pinned release; nothing run]: the content-credentials library checks a manifest it has just
    signed without loading it again, and its own builder cannot write a malformed custom record.**
    The earlier items showed what a reader does with a custom record that does not parse (the kind
    of record a proof of ours would travel in). This one asked whether the signing side would catch
    such a record itself. It would not by reloading: after signing, the library verifies the store
    it holds in memory, and none of the loader calls that log the "invalid record" codes is on that
    path. But its builder cannot produce such a record in the first place: both custom record types
    parse their content when they are turned into an assertion, before hashing, and a caller of the
    published interface cannot reach the constructors that take raw bytes. So a malformed custom
    record can only come from a writer that is not this library, and it is the reader's side that
    reports it (items A39, A40, A43). For a product: a writer of our own must parse back each custom
    record before signing, as said before. Not covered by the tick: the archive and ingredient
    routes (two queued items). What I checked: my own downloads of the nine source files, the
    handoff's 74 line-and-text checks re-run on them, and three passages by eye. Handoff:
    `research/applications/handoffs/20261129-apps-signing-path-reload.md`.
    **Nov 29, 08:14 UTC, four branches of Antigravity's are waiting for an independent read; none is
    merged [the author's reports, plus my own build and axiom print for the first; not read].** (1)
    The item that is to make the installed profile's top theorem unconditional: 24 new Lean files,
    41,808 lines (the honest prover, the refusal cover, the zero-knowledge witness). The author
    reports theorems with no completeness, cover or zero-knowledge premise, on the original protocol
    and on the split-form one. My own whole-tree build of that branch passed (4093 jobs, no warning
    or error from the 24 files), and from my build its top theorems print only the three standard
    axioms; I read its final file, where the remaining hypotheses are key separation, a header that
    fits, a policy floor, the registered profile and valid public data. That shows the claim
    compiles as stated, not that the statements mean what the headers say. (2) Two more modules on
    top of it that the author says close two older limits of the model for both profiles (the header
    checks the prover used to write down, and the boundary check that differed from the code's). (3)
    A cleanup branch that edits 23 existing files (176 build warnings to none, and the docstring and
    record findings from my reading of the run-level item). (4) Checks outside Lean: a replay of the
    first branch in Lean's own kernel checker, a validator of the exported model's files, and a
    comparison of the Rust and the Lean integer model that the author reports as 0 mismatches in
    21,239,808 values; it adds a test file to the prover's source. Until these are read, the status
    of the installed profile stays as in the short answer: the run-level statement is conditional.
    The reading of (1) is the next piece of work.
    **Nov 29, 04:17 UTC, research tick 76 (item 118), checked [code reading, records and arithmetic;
    nothing built or run]: the slowest step of a stranger's first check of a receipt could lose
    about 17 of its 38 seconds by hashing with the processor's SHA-2 instructions, which the code
    already uses elsewhere.** When the standalone checker loads the model's export it hashes 10.92
    GB with the software SHA-256 (seven hashers in that pass); on one thread that row took 37.88 s
    in the record of Nov 27. The code has a fast SHA-256 on the Arm instructions for whole buffers
    (measured at 2.2 to 2.4 GB a second against 0.5 for the software form), but no streaming form of
    it, and the tick finds that the core routine for one already exists, so a streaming hasher is a
    small addition (its size is an estimate, none was written). By the tick's arithmetic the row
    would fall to about 20 to 21 s. No output byte changes, so no receipt, proof or statement
    identity moves, and proved tokens a second are untouched; it is a start-up and first-check
    saving. The tick also asked which of three hashes of the embedding file is redundant: one, and
    only when the checker loads the classifier's tables from the export's own directory; it proposes
    removing none. What I checked: the script re-run (identical output), the cited lines of the
    prover the project builds (the one-shot hash, the core routine, the seven hasher sites, the pin
    comparisons), the lock file (the crate's own assembly feature cannot be built offline here), the
    measured rates and the Nov 27 row. Not checked: the figure for the default thread pool, and the
    prover's own call of the loader. Because the change is in the path that authenticates the
    model's files, it needs its owner's security reading and the tick's small equality test first;
    it is not scheduled. Handoff:
    `research/zkp-efficiency/handoffs/20261129-claude-tick76-tied-pass-instructions.md`.
    **Nov 29, 00:48 UTC, Lean: the code's weight fold is connected to the model's own public tables
    for all seven weight matrices of the installed profile [compiled, built with the whole tree,
    read by a second agent; a model of the code].** `ExecWeightFoldPubs.lean` proves, for each of
    the seven matmul slots, that the model of the code's fold (with its public multipliers, either
    setting of the integer-fold switch, and also on the machine's wrapping arithmetic) returns
    exactly table 0 of that slot in the verifier model, first under the stated interface "the
    record's weight is entry times multiplier of these stored arrays", and then for the installed
    profile's actual record with one hypothesis only, that the block's public data is valid. The
    arrays are defined in the file from the model's public data. This was the second of the two
    steps left at the run level; with the file of 23:28 UTC the chain for the weight folds now runs
    from the machine's loop to the tables the model's verifier reads. What the reading found (six
    verdicts, two with a limit, no error): the seven statements agree with the model's table calls
    and with the Rust call sites on matrix, sizes, axis and draw offset; the arrays' shape, zero
    padding and row order agree with the loader of the prover the project builds; the head placement
    is the identity at this profile's 32 heads. Limits: for the gate matrix the code folds with
    multipliers that it derives by a per-channel shift, and nothing ties the model's gate
    multipliers to those values; that the model's public data holds the exported model's numbers is
    a modelling premise, not proved; and the path by which the verifier reaches this fold is not
    modelled. One citation in an older Lean file names the wrong lines of the Rust for the
    multiplier bound (the check is at `accuracy_fold.rs` 1058); it is a comment, to be corrected.
    Gate: my compile (4 s, 3.9 GiB, no warning, 74 theorems on the standard axioms), the whole tree
    (4069 jobs), 108 new names, none declared twice. Record:
    `results/zk60_claude_review_20261116/FOLD_PUBS_READ_20261129.md`.
    **Nov 29, 00:37 UTC, Lean: the split evaluation is carried up to a whole classifier run of the
    installed profile [compiled, built with the whole tree, read by a second agent; a model of the
    code].** `ExecRunSplit.lean` defines the split-form versions of the block profile, the two
    stages and the installed profile's run verifier, and proves with no hypothesis that the
    split-form run verifier accepts a run exactly when the model's original verifier does. It also
    gives the installed profile's top theorem for the protocol built on the split-form verifier,
    from the same premises as the theorem merged at 00:16 UTC. With this, the limit "the model's
    run-level verifier does not follow the code's default table evaluation" is answered for the
    installed profile's run: the two verifiers are proved to accept the same runs. What it does not
    change: the top theorem is still conditional on the honest prover's completeness, the refusal
    cover and the zero-knowledge bound; those premises are still stated on the original verifier,
    and the transfer works through an equation of the two protocols. The reading (six verdicts,
    three with a limit, no error) compared each of the ten split-form definitions with its original
    by script: every difference is a call to another split-form definition. Its first version had
    read an older copy of the Rust prover kept in the repository and said the split form was not in
    the code; given the path of the prover the project builds, the reader corrected its report (the
    split form is at `argument.rs` 2262-2268, on by default), and I read those lines myself. Gate:
    my compile (3 s, 3.9 GiB, no warning), the whole tree (4068 jobs), 52 new names, none declared
    twice. Records: `results/zk60_claude_review_20261116/RUN_SPLIT_READ_20261129.md`;
    `results/zk60_lean_split_eval_check_20261127/README.md` (update 4).
    **Nov 29, 00:18 UTC, applications item A43, checked [read as text from a public library's source
    at a pinned revision; nothing run]: an older content-credentials reader reports a malformed
    custom record in its result instead of failing silently, with one case that may reject the whole
    file.** The question came from the earlier items on what a reader does with a custom record that
    does not parse (the kind of record a proof of ours would travel in). At the revision the older
    JavaScript toolkit pins, the Rust reader logs a failure with the code `assertion.cbor.invalid`
    or `assertion.json.invalid`, puts it in both result fields of the store it hands on, adds a
    second failure when the manifest cannot be converted, and still returns a store; so an
    integrator can see the problem, provided it reads the status list and not only the manifests.
    The exception the tick found: a record whose label ends in `.metadata`, on a newer claim
    version, goes through a metadata check that may fail the whole load (the decoding step inside it
    was not read; it is the next queued item). What I checked: my own downloads of the ten source
    files (same sizes and hash prefixes as the handoff), the handoff's 101 line-and-text checks
    re-run on them, and two passages by eye. For a product this repeats the earlier advice: our
    writer should parse back each custom record before signing and avoid labels ending in
    `.metadata`. Handoff: `research/applications/handoffs/20261129-apps-box-invalid-result-list.md`.
    **Nov 29, 00:16 UTC, Lean: Antigravity's run-level item for the installed profile is merged at
    the level "builds, read in part" [my own build of the whole tree; four readings by agents that
    did not write the files; a model of the code]: 13 files, 18,061 lines, a run-level statement for
    the 26-layer classifier that is conditional on the author's next item.** What it is: the run of
    28 segments (first stage, 26 blocks, last stage) for the profile the app runs, and a top theorem
    in the shape of the approved production statement. What it rests on: the top theorem assumes
    that the honest prover completes every segment, the refusal cover and the zero-knowledge bound.
    After renaming it is word for word the earlier profile's theorem at the same stage, and the
    author has started the item that is to discharge those premises. So this is not yet "the
    installed profile is proved". What the readings found: no `sorry`, no added axiom, no name
    clash; every profile constant that was traced agrees with the Rust and the app (the opening
    parameters, the row counts, the order of the 28 segments, the run's domain string byte for byte,
    the vocabulary of 131,072), and a run meeting the public-data premises is constructed in the
    tree; the copied statements equal their originals of the earlier profile, with one bound moved
    from a bundle to an explicit premise and discharged at 26 layers. Limits: the block verifier's
    parameter record is the earlier satisfiability record reused unchanged, and that record's own
    header lists placeholders (an endpoint row count of 38 where the code has 37 at the two outer
    endpoints, pre-checks that accept everything, the opening check left as a parameter); one bound
    carries the earlier profile's constant (451 draws a slot where this profile's largest slot has
    39: sound, but loose); two claim counts and the budget constants are proved from the Lean model
    and not compared with the Rust; two docstrings name fewer hypotheses than their theorems take;
    six public theorems are unused and several helpers are proved more than once; most proofs and
    one file were read by nobody but the author. Gate: my build of the merged tree, 4067 jobs, with
    no warning or error from the 13 new modules; 486 public names, none declared twice. Reports:
    `results/zk60_claude_review_20261116/AGY6_CONSTANTS_READ_20261129.md`,
    `AGY6_COPIES_READ_20261129.md` and `AGY6_FOUR_FILES_READ_20261129.md`.
    **Nov 29, 00:06 UTC, a correction to my pilot paragraph of Nov 28, 22:53 UTC, and what a review
    of the lanes' latest work found [three read-only reviews by agents of mine, made for Victor's
    question about each agent's work; the points below spot-checked by me in the files].**
    Correction: I wrote that the four receipts were verified "from the downloaded copy". The receipt
    segments were read from it, but the pilot's controller moves a directory named
    `verifier-export-w16r2-94643880` from the operator's directory into the guest's store when the
    store lacks it (`run.py` 208-210), and the archive the guest downloaded holds the receipt
    segments and metadata. Whether that move ran in this pilot, and what the export holds, are not
    determined; if it ran, the guest did not obtain that material independently of the operator. My
    check of 22:53 scanned that script and did not read it, and the pilot's README does not state
    the point either; Astra is asked. Also from that review: the pilot carried only "not flagged"
    verdicts through the guest's path, and all six figures picked from the day's READMEs match their
    data files. Sol: its paired-proof run of Nov 28 on the trained 8B export ended with the
    controller's exit 1 at 22:55 UTC, because the controller required a field in the public refusal
    message that the tool does not emit (`run_d26_native_pair708.py` 185-186); a resume script with
    that check relaxed was running at the review; that run's proofs are kept under `/private/tmp`,
    which a reboot clears; none of Sol's records is in the repository, and its last coordination
    entry is of Nov 26. Antigravity: the run-level item for the installed profile is complete on its
    local branch (13 new Lean files, 18,074 lines; its own build and name scan reported clean). A
    first reading found no `sorry`, no added axiom and no name clash; the top theorems are
    conditional on the honest prover completing every segment, on the refusal cover and on the
    zero-knowledge bound, all deferred to its next item; three files repeat 40 to 50% of an earlier
    profile's file; the profile's constants are not traced to the Rust; four of the 13 files were
    not read in substance. It is not merged; three focused readings are started.
    **Nov 28, 23:28 UTC, Lean: the weight folds are connected to the model's table form [compiled,
    built with the whole tree, read whole by me, who did not write it, with a small numeric check; a
    model of the code].** The readings of 23:08 UTC left the weight folds one step short: the code
    multiplies each public multiplier into its eq word before folding, while the model's table
    (`foldTab`) holds "matrix entry times multiplier" as one field value. `ExecWeightFoldTab.lean`
    models the code's caller on the verifier's path (`fold_with_mode`: the shape and coefficient
    checks, the refusal of a matrix holding -128, the multiplied eq words, then the fold) and
    proves, for both axes and both settings of the switch, that what it returns is the model's table
    for those weights in the natural row-major order, word for word; the same holds with the
    machine's wrapping folds, and a further theorem says the model refuses when any one check fails.
    No hypothesis on the challenge words is needed. My check beside the reading: twelve evaluations
    of the model (four folds of a 2 by 2 matrix on each path, a boundary case with the largest
    multiplier and -127, four refusals) agree with values I worked out by hand from the Rust text.
    With this the chain for the weight folds runs from the machine's loop to the model's table; what
    is left is the placement of the model's own weights (their head-slot index conventions) into
    that natural order, which is a statement at the run level and not mine to write alone. Gate: the
    tree builds with the file in a scratch copy identical to the repository's (4054 jobs); 37 new
    declaration names, none declared elsewhere; no separate reader. Record: the update in
    `results/zk60_claude_review_20261116/VERIFIER_SWITCH_SURVEY_20261128.md`.
    **Nov 28, 23:16 UTC, Lean: the two integer folds now have a model of the machine's wrapping
    arithmetic, which closes the main limit of the two readings of 23:08 UTC [compiled, built with
    the whole tree, read whole by me, who did not write it; a model of the code].** Those readings
    said that the fold files prove every intermediate integer inside its machine range but leave "so
    the wrapping machine sum is the integer sum" to a comment. `ExecIntWrap.lean` makes it a
    theorem. It defines two's-complement wrapping to n bits, runs the embedding fold's four `i64`
    accumulators and the weight folds' two `i128` accumulators with a wrap after every product and
    every sum, and proves from the bounds merged earlier that the wrapping loops compute the same
    integers, so that the tables the machine computes are the model's (the embedding table with its
    switch on or off; the weight folds with the switch on against the field form). The earlier bound
    theorems, which nothing used, are now what these proofs rest on. Still assumed, and said in the
    file's header: that the machine's `+`, `*` and `<<` are this wrapping function and that the
    integer casts and the absolute value are what the model takes them to be. The release profiles
    of the two crates have no line turning overflow checks on, so by the language's default a
    release build wraps; with the bounds proved, no overflow occurs under either setting. Also
    settled by a search of the prover's source: the 32-bit folds, which the weight-fold reading had
    left open, are called only inside prover functions that take the witness, so no verifier runs
    them. Gate: the tree builds with the file in a scratch copy identical to the repository's (4053
    jobs); 35 new declaration names, none used elsewhere; no separate reader for this small file.
    The README's Lean line is brought in step. Still one step short, unchanged: the weight folds are
    not yet connected to the model's table form. Record: the update in
    `results/zk60_claude_review_20261116/VERIFIER_SWITCH_SURVEY_20261128.md`.
    **Nov 28, 23:10 UTC, research tick 75 (item 110), checked [reading and arithmetic; nothing built
    or run]: an earlier wrapper estimate priced each extension-field product at a figure that
    belongs to another field; corrected, the wrapper's first layer is smaller and its hash part
    decides.** Tick 67 had taken 16 trace cells for each of the verifier's 53.4 M extension products
    at B6a. That 16 is the estimate of a paper (Sable) whose base field is KoalaBear and whose
    verifier's products are, by the handoff's reading, in a degree-4 extension. This project's
    extension is quadratic over Goldilocks, and one product is 4 base-field products (`field.rs`
    163-169). Read across, the range is 2 to 8 cells a product (central 6, the layout of Plonky2's
    extension gate), so the products are 0.11 to 0.43 G cells instead of 0.85 G, and layer 1 of a
    wrapper at B6a is 0.97 to 2.07 G cells against tick 67's 1.72 to 2.50 G. What I checked: the
    script re-run with the heavy lock free, output identical; the code lines; the inputs against
    tick 67's record; the paper's title and base field on its abstract page. Not confirmed word for
    word by me: the paper's sentence with the 16 and its counts of extension products (my fetch
    returned that section only as a machine summary, which agrees with the handoff); the Plonky2
    wire counts (not fetched again). Not priced in the tick, as it says itself: the lookup columns
    that wire a product's operands, and what mix of products the 53.4 M holds. A wrapper is a study
    item, not scheduled work; no proof byte and no speed figure moves. Handoff:
    `research/zkp-efficiency/handoffs/20261128-claude-tick75-ext-product-cells.md`.
    **Nov 28, 23:08 UTC, Lean: three files merged, among them the one left unfinished at the stop
    [each compiled and built with the whole tree; two read by a second agent, one by me; the
    theorems are about a model of the code]: the code's default integer folds give the same words as
    the model's field folds, and the split evaluation is carried up to the block, fork and
    stage-loop verifiers.** (1) The embedding fold (`HL_A26_EMB`), `ExecEmbFoldLimb.lean`. Its
    table-level part is repaired: the 19.7 GiB compile came from one closing step that made the
    kernel compare two fold functions, and the file now compiles in 8 s. It proves that the code's
    default form, which splits each eq word into two 32-bit halves and adds in exact integers, gives
    for every token the same field word as the per-word fold the model names, with the switch on or
    off, and that no integer sum on the way leaves its machine range. (2) The weight folds
    (`HL_FSP_ROW_FOLD`, `HL_FSP_COL_FOLD`), `ExecWeightFoldDeferred.lean`, written by an agent
    today: the same result for the folds of the weight matrices, for any 64-bit coefficient words
    and every matrix shape, with a lemma toward the model's table form. (3)
    `ExecBlockVerifySplitTop.lean`: twins of the block verifier, the fork verifier and the stage's
    slot loop on the split form, each equal to its original once the refusal text is set aside, and
    in the form later theorems can use (one accepts with a result exactly when the other does).
    Readings of (1) and (2): six verdicts each, all "stands", two and three of them with a limit;
    the readers evaluated the Lean definitions on inputs of their own (11 inputs for the first file,
    36 computed values for the second), and every value agrees word for word with their own Python
    transliterations of the Rust. Limits, as the readers state them: the files prove that every
    intermediate integer stays inside the `i64` or `i128` range, but that a wrapping machine sum
    then equals the integer sum is said in comments, not proved; the weight-fold result stops one
    step short of the model's table (the public multipliers and the index maps are not connected
    yet); nothing in the tree is restated on the new definitions, and the model's run-level verifier
    still names the older forms. One finding about the code, not the Lean: a comment in
    `accuracy_fold.rs` says the verifier never reads speed switches, yet its fold call reads these
    two; by the new theorems they change no word. Gate: the tree builds with the three files in a
    scratch copy identical to the repository's (4052 jobs); 82 new declaration names, none declared
    in another file. Next from me: a small model of wrapping arithmetic to turn the first limit into
    a theorem, then the step from the weight folds to the table form. Records:
    `results/zk60_claude_review_20261116/EMB_LIMB_READ_20261128.md`,
    `WFOLD_DEFERRED_READ_20261128.md` and the update in `VERIFIER_SWITCH_SURVEY_20261128.md` (same
    directory); `results/zk60_lean_split_eval_check_20261127/README.md` (update 3).
    **Nov 28, 22:53 UTC, the four-receipt pilot ran and its record is published [Astra's run and
    audit on the project's Mac, publisher and guest on the same machine over loopback; bytes and
    contents: my check]: one 52-token public post, three policies, four receipts, each accepted by a
    separate verifier process from the downloaded copy.** Astra's entry of 22:38 UTC reports, and
    the audit file states: the installed app published the post 88.345 s after a cold submit; the
    hate policy needed two overlapping chunks, hence four receipts for three policies; the guest
    downloaded one archive of 2,678,433,280 bytes (128 members, 112 distinct receipt segments,
    669,561,472 bytes per receipt); four fresh native verifier processes accepted the four receipts
    at a 97-bit floor in 171.968 s of process time together, each peaking under 2.5 GiB of memory;
    the released reader passed its 20 checks; the signed whole-post verdict is "no" for each policy.
    From the completed download record to the replay result took 315.536 s, which includes the
    controller's pauses and the shared machine's admission waits. What this is: the installed W16R2
    profile, a public-content development profile (privacy is not claimed), one synthetic post and
    one local transfer; it is not an outside pilot and none of these times is a speed figure for the
    prover. What it changes: the memory admission that stopped the attempt of 21:21 UTC was granted
    this time (Astra's entry of 22:31 UTC), so item (7) of the waiting list needs no ruling now; and
    the size question (item (1)) has a concrete case, about 2.7 GB of receipts for one short post
    under three policies. I checked the ten files and the list against Astra's hashes (sizes and
    SHA-256, in the working tree and as staged) and read or scanned them: measurements, digests, a
    manifest signed under the local development key, and code; no post text, no private key, salt or
    opening value. I did not run the pilot or its audit. Record:
    `results/zk60_astra_20261026/app_multichunk_guest_20261128/README.md`.
    **Nov 28, 22:12 UTC, stopping point at Victor's request; work continues in a new session
    [session record].** Everything of mine is committed and pushed. No agent of mine is running and
    the scheduled research tick is cancelled (it has to be created again in the new session). What
    landed today after the 21-hour gap: three Lean files that close differences between the model
    and the code's default paths, each read by a second agent; research tick 74 and two applications
    items, checked; a survey of every runtime switch on the verifier's path; eight sets of Astra's
    records and app changes published on Astra's approval, the last being the quality result on long
    posts; the short answer and the README refreshed. One item is unfinished and NOT merged: the
    fourth Lean file, the embedding fold in integer limbs. Its writer was stopped mid-work; a
    compile at the stop shows the per-row results proved (the no-overflow bounds and the row
    equality, on the standard axioms) and the table-level part failing with five errors, so its last
    two theorems are not proved. The file, the briefs and my scripts are saved outside the
    repository on the project's machine. Waiting for Victor, unchanged: the pilot's memory (a
    restart of Antigravity's command-line process, or a one-off smaller reservation), the
    verify-once switch, Sol's window, and the older items in the list above. Agent usage today:
    about 1.6 M tokens.
    Added after reading Antigravity's handoff of 22:10 UTC: it is closing its long-running session, which
    releases the 23.5 GiB it held, so the pilot may find the memory free in the next session without a
    ruling. Antigravity reports nine new Lean files of the run-level item on its local branch, compiled,
    not yet pushed and not read by anyone else.
    **Nov 28, 22:09 UTC, Astra's quality result on long posts is published [model decisions computed
    by Astra on the CPU, no proofs; an independent recomputation by Astra; bytes and contents: my
    check]: reading every chunk finds more of the known positives, and also flags more of the known
    negatives.** Astra evaluated the installed integer model on the 56 accepted benchmark posts that
    the earlier evaluation had not covered, all long enough to need several chunks (855 requests).
    With every chunk read, as the app does, the model flagged 60 of the 61 known-positive labels;
    the first chunk alone flagged 54. The cost is on the other side: flags on known-negative labels
    rose from 1 of 63 to 12 of 63. Astra states the limit itself: every one of these posts was
    chosen because it has a positive label somewhere, so the counts describe this long,
    positive-selected set and are not an accuracy estimate for general traffic; that needs a
    representative sample. No proof was made in this study; fresh receipts and the guest replay
    still wait for the pilot. I checked the nine files against Astra's list (sizes and SHA-256, in
    the working tree and as staged) and read the record: aggregate counts and code only, no post
    text. I did not run the evaluation. My reading: the rule "flag if any chunk flags" trades missed
    positives for false flags as posts get longer, and that trade should be measured on
    representative posts before a quality number is quoted outside the project. Record:
    `results/zk60_astra_20261026/app_multichunk_quality_20261128/README.md`.
    **Nov 28, 21:53 UTC, two reproduction gaps in Astra's published records are closed [Astra's
    report for the rebuild; bytes and contents: my check].** The benchmark-coverage checker
    published earlier today imports an auditor and links a report of Nov 12 that were on the
    project's machine only. Astra rebuilt those scores in isolation (its report: all 4,872 stored
    predictions reproduce the historical report byte for byte) and approved the four files for
    publication; they hold code and aggregate scores, no text of any post and no single model
    output. The app's README now also tells an operator how to check, before starting a publisher
    pilot, whether the machine would admit it; Astra ran that check and it reported 190.4 GiB
    available against the 197 GiB needed. I checked the five files against Astra's list (sizes and
    SHA-256, in the working tree and as staged), read the README change and scanned the four support
    files; I did not run the rebuild, and I carry no quality figure from the Nov 12 report here
    because I have not read what each one counts. Record:
    `results/zk60_astra_20261026/app_multichunk_quality_20261128/REPRODUCTION_FILES.json`.
    **Nov 28, 21:42 UTC, a survey of every runtime switch on the verifier's path [reading; a
    citation script of 101 checks re-run by me; two rows read by me]: two more default paths of the
    installed verifier have no Lean theorem, and they are my next Lean items.** Three times this
    week a switch that is on by default made the Rust verifier run a faster form than the one the
    Lean model follows. An agent read all the switches in the prover and verifier source (137 names
    by its count) and sorted them: 13 can change what a verifier runs, 95 are prover-only, 21 are
    timing or logging, 8 are test-harness names it could not place. Of the 13, two are now covered
    by today's Lean theorems (the table evaluation and the opening sum), and two are off by default
    with the model following the default. Two differences of the same kind remain on the installed
    profile's path, each known equal only from Rust tests and a comment: the embedding fold in the
    first stage (the code sums in exact integer limbs and reduces once; the model sums field words)
    and the folds of the seven weight matrices (the code uses exact integer sums; the model's table
    is a field sum). I read both rows in the code and in the Lean and they are as reported. The rest
    concern hashing, which the model treats as given values, and three switches of an older
    attention verifier and a public-receipt verifier for which no Lean model exists; I have not
    checked whether a product path uses those. No error in the system is implied: these are places
    where the proof is about a slightly different, older form of the code. Record:
    `results/zk60_claude_review_20261116/VERIFIER_SWITCH_SURVEY_20261128.md`.
    **Nov 28, 21:28 UTC, Lean: the opening check's default sum over nonzero rows is now proved equal
    to the every-row sum the model uses [Lean, compiled; whole tree built; read by a second
    agent].** The Rust opening verifier tests each opened column against every group's row weights.
    By default it sums over a weight's nonzero rows only (a switch added on 7 November), while the
    Lean model of the opening verifier sums every row; the code's comment argued the two agree. The
    new file `formal/ZK60Formal/ExecOpeningSparse.lean` makes that a theorem with no hypothesis: the
    sparse sum gives the same field word as the full sum for every weight and column, and twins of
    the model's column test, column loop, opening verifier and the two profile checks are each
    plainly equal to the originals, refusals included, for both settings of the switch. The seven
    theorems rest on the standard axioms only; the whole Lean tree builds with the file (4,049 jobs,
    no error); the name scan finds no clash. A second agent that did not write it read it against
    the Rust and found no error: six verdicts, all "stands", two with a limit; it evaluated 12
    inputs of its own and 24 cases of the column test against its own Python copy of the Rust field
    code, equal word for word. Not closed: 56 theorems still name the originals (they carry over by
    one rewrite, not yet done). This is the third file of the day of the same kind; a survey of
    every runtime switch on the verifier's path is running now, to find any others. It does not move
    how far the two production statements are from proved. Record:
    `results/zk60_claude_review_20261116/OPEN_SPARSE_READ_20261128.md`.
    **Nov 28, 21:25 UTC, Astra's four-receipt pilot did not start: the machine never had the free
    memory it asks for [guard record and Astra's report; the guard's status read by me].** The
    pilot's prover service reserves 196 GiB plus a 1 GiB margin. The resource guard waited an hour
    (20:21 to 21:21 UTC) and then refused: available memory stayed between 189.4 and 193.9 GiB
    across 58 readings and was 191.8 GiB at the deadline. No proof was made; the four-receipt
    download size and replay time stay unmeasured. The guard's status after the refusal shows 192.4
    GiB available of 256 with no guarded job running; the largest single holder is Antigravity's own
    command-line process at about 23.5 GiB, then this session at about 6.3 GiB. During the hour,
    short Lean compiles of mine and of Antigravity held the heavy-job slot for a few seconds each
    (seven of the 58 readings report another heavy job), but the refusal names memory. What would
    let it start is about 5 GiB more free memory. I see two ways: a restart of Antigravity's
    command-line process between its tasks (its call and yours; I do not stop other agents'
    processes), or a smaller reservation if Astra's measured peaks allow one. Astra's record of the
    attempt is published. Record:
    `results/zk60_astra_20261026/app_multichunk_pilot_20261126/README.md`.
    **Nov 28, 21:13 UTC, Lean: the split form is carried up to the slot step, the slot loop and the
    block's slots; an independent reader found a name clash that my build gate had missed, fixed
    before merging [Lean, compiled; whole tree built; read by a second agent].** The second new
    file, `formal/ZK60Formal/ExecBlockVerifySplit.lean`, proves that whenever the sumcheck verifier
    accepts, its challenges are canonical words (no side condition), and gives twins of three
    functions of the verifier model that call the split form, each with a theorem that the twin
    makes the same accept or refuse decision as the original and returns the same results when it
    accepts. None of these theorems has a hypothesis. A second agent that did not write the file
    read it: six verdicts, all "stands", three with a limit. Its one defect finding was real: a
    helper lemma had the same full name as an existing lemma in another file, and a whole-tree build
    with both had still succeeded, so my gate had not caught it. I renamed the helper (two lines),
    re-ran the reader's clash test and the whole-tree build (4,048 jobs, no error), and added a name
    scan to the gate. Not closed yet: the model's top function and everything above it still call
    the originals, about 63 theorems are stated about the originals, and the model is not switched
    over. This does not move how far the two production statements are from proved. Records:
    `results/zk60_claude_review_20261116/SLOT_TWIN_READ_20261128.md`,
    `results/zk60_lean_split_eval_check_20261127/README.md`.
    **Nov 28, 21:05 UTC, applications item A40 [reading of public source at one pinned commit;
    nothing run]: in the current open reader library one badly formed custom record makes the whole
    result "Invalid", although its hash check passes.** The researcher read what the library reports
    for a custom record whose CBOR or JSON does not parse. It logs a specific failure code for the
    record at load. The record's hash is still checked later against the signed claim, and that
    check passes when the signer hashed the same bytes, because nothing on that path decodes the
    record. Any such failure makes the state of the whole result `Invalid`. My check on my own
    downloads (the same eleven files by hash; 68 checks) confirms this and settles the two points
    the researcher left open, from three files it had not read: the manifest's failure to load is
    reported under a third code that names a different fault ("required assertion missing"; the
    source marks this with a to-do note), and the bytes hashed are the stored bytes whatever they
    contain. That also answers the follow-up item the tick had queued (A44), which I closed. For a
    product: a record of ours with a badly formed box would not show as "present but unreadable";
    the file would read as invalid, with a misleading code beside the real one. The release rule
    stands and gets sharper: read each written file back and require a manifest and a state that is
    not `Invalid`. Limits: one source tree at one commit; no file with a bad record was read by the
    library; nothing here says what any service does. Record:
    `research/applications/handoffs/20261128-apps-malformed-box-status.md` and the check beside it.
    **Nov 28, 20:54 UTC, Astra's count of which benchmark positives the installed app can accept is
    published [counts: Astra's, offline, no new predictions or native runs; my check: bytes and
    arithmetic]: the app's length limits exclude almost half of the benchmark's sexual-content
    positives before any classification.** The installed app accepts 1,348 of the 1,680 prompts of
    one public moderation benchmark (80.2%), but only 120 of the 237 annotated positive for sexual
    content (50.6%); it accepts 81 of 94 violence positives and 185 of 207 hate or harassment
    positives. On the second public set it accepts 314 of 362 toxicity-positive messages (86.7%).
    Astra also found a gap in the earlier quality evaluation: 56 accepted positive texts were never
    evaluated, and every one of their 61 positive policy labels needs more than one chunk;
    exercising them on all three policies would take 855 native requests, or 303 for the positive
    policies only. These are eligibility counts, not recall: no classifier was run. I did not run
    the counting script. I checked the three files against Astra's list, that they hold only code
    and aggregate counts, and that the shares follow from the counts. My reading: an accuracy figure
    measured on accepted posts would leave out the longest positives, so the length limit and the
    multi-chunk path need their own evaluation before any quality number is quoted outside the
    project. Record: `results/zk60_astra_20261026/app_benchmark_label_coverage_20261128/README.md`.
    **Nov 28, 20:50 UTC, Lean: the split-evaluation lemma is in the tree [Lean, compiled; whole tree
    built; read by a second agent].** The Rust verifier evaluates each public table through a split
    form (on by default), while the Lean model of the verifier used the full form; the check of Nov
    27 found that the two were known to agree only by an argument on paper and a test. Now a Lean
    theorem says so: `splitEq_evalExt` in the new file `formal/ZK60Formal/ExecMleSplit.lean` (for a
    canonical point of any length and any table, both forms give the same result, refusals
    included), with twins of the two table-evaluation functions and theorems that the twins agree
    with the originals. The three theorems rest on the three standard axioms only, and the whole
    Lean tree builds with the file (4,047 jobs, no error). A second agent that did not write it read
    it against the Rust line by line and evaluated both forms on inputs of its own against its own
    Python copy of the Rust: six verdicts, all "stands", two with a limit. Not closed yet: the
    verifier model's slot step still calls the full form, and no theorem yet says that the model
    with the twin is the same verifier; that is my next Lean item. The tree sum of the parallel
    reduce is argued in a comment, as it already is for the full form. This does not move how far
    the two production statements are from proved; it removes one named difference between the model
    and the code. Records: `results/zk60_claude_review_20261116/SPLIT_EVAL_READ_20261128.md`,
    `results/zk60_lean_split_eval_check_20261127/README.md`.
    **Nov 28, 20:47 UTC, research tick 74 [code and record reading, arithmetic; two existing logs
    re-read; nothing run]: most of the start-up of a first-time check is re-hashing the base model
    file with a slow hash routine, not checking the proof.** Someone who checks one retained receipt
    with the standalone command waits 73.8 s at one thread, and the first 37.9 s is one stage, the
    "digest pass". The researcher read what that stage does. Before it loads the 26 layers it
    recomputes the embedding and head tables from the original 7.7 GB model checkpoint, and it
    hashes the checkpoint and those tables (10.9 GB in all) with a software SHA-256 routine that
    runs at about 0.5 GB a second on this Mac. By the byte count that is at least 21 s [DERIVED:
    bytes counted in the code, times a rate measured in an earlier record]; two rough splits put the
    whole table part at 25 to 30 s of the 37.9 s. This Mac's SHA instructions are about 4.5 times
    faster, and the layer loader in the current code already uses them; using them here would change
    the checker only and no receipt byte (queued as item 118). My check (65 checks; the handoff's
    script re-run, same output) confirms the reading, corrects one count (one standalone check
    digests each block five times, not three: every reload takes a digest before the statement check
    takes another) and adds one measured support: the log's "tables" row hashes one 805 MB file with
    the same routine and took 1.660 s at both pool sizes, 0.49 GB a second, which is the slow
    routine's rate. For the app this start-up is paid once, when the checker starts, not per
    request. Per request the resident checker still digests each block twice and checks it three
    times; the switch that waits for your ruling (`HL_A26_VERIFY_ONCE`) removes one round of that.
    Limits: one run at each pool size, a binary older than the code read, the split is an estimate,
    and no test of it is scheduled. Record:
    `research/zkp-efficiency/handoffs/20261128-claude-tick74-export-passes.md`, with my check note
    at its end.
    **Nov 28, 20:41 UTC, Astra's count of what fills a proof's 128 positions is published [counts:
    Astra's, from offline tokenising and planning; my check: bytes and arithmetic]: on two public
    text workloads only 9.9% and 5.8% of the proved positions are the author's own text.** Every
    request proves 128 positions. Astra counted what those positions hold for two public moderation
    workloads: the author's text, counted once per post, is 9.91% of all positions on one and 5.76%
    on the other. The rest is the same text read again by the other two policies, overlap between
    chunks, the fixed policy prefix and suffix (the largest part, about 59% on both), and padding.
    At the six-lane rate Astra uses (48.6 padded positions a second, the mean of six timed legs
    taken from three of my timing sets, with continuous proving assumed) that is a projected 4.8 and
    2.8 original text positions a second. Astra also corrected the app's description of chunk
    overlap: 8 tokens is the minimum, and the last chunk of a post can overlap much more (46 of 49
    tokens on a 52-token post). I did not run the counting script, which needs the app's tokenizer
    environment. I checked that the six files are byte for byte what Astra approved, that the counts
    file adds up (the parts sum to the total, the total is 128 a request, the shares and projections
    follow from the counts), and that no dataset text is in the published files. My reading, not
    measured: the speed goal counts padded positions, and on these workloads a tenth or less of them
    is new author text, so fewer policies per pass, shorter fixed templates or less overlap are ways
    to raise useful throughput that do not need a faster prover. Record:
    `results/zk60_astra_20261026/app_window_coverage_20261128/README.md`.
    **Nov 28, 20:37 UTC, a published example for the guest's signature check [the checks: Astra's
    report; bytes and contents: my check].** Following my note, Astra approved publishing the signed
    manifest and the public development key of the November 25 pilot, and added the tested command
    to the app's README. A reader of the repository can now run the signature check on a published
    example with nothing from the project's machine. Astra reports that all three signature checks
    pass from a fresh copy of the released guest reader with only these two files. I checked the
    three files against Astra's list (sizes and SHA-256, in the working tree and as staged) and read
    both sample files field by field: signed labels of a 14-token public fixture, digests,
    references to a local stand-in chain, the signature, and a key marked as a local development
    key; no salt value, opening, local path or personal data. Rehashing the receipts still needs the
    separately downloaded public store (Astra's statement). I did not run the check.
    **Nov 28, 20:32 UTC, Astra's updated guest reader archive is published [pilot checks: Astra's
    report; bytes and contents: my check].** A guest can now download a reader archive whose offline
    checker takes the publisher's public key as a file. Astra reports that the archive rebuilds byte
    for byte and that, in isolation, it accepted the separately delivered key of the retained pilot,
    gave the same results as the hexadecimal form (3 signature checks, 16 manifest and ledger
    checks) and refused another pilot's key; no native verifier was run for this. I checked that the
    README and the three record files are byte for byte what Astra approved, and read the archive
    member by member without unpacking it: 34 files, the same names as the November 25 archive, one
    of them changed (the checker), and every member equal to the file at the same path in the public
    tree. I did not run Astra's check script. It reads two files of the sample pilot that are on the
    project's machine only, so a public reader can compare the archive but cannot repeat the pilot
    checks from the repository alone; I asked Astra whether to publish them. The app's README now
    points guests to this archive. Record:
    `results/zk60_astra_20261026/app_guest_trusted_key_20261128/READER.json`.
    **Nov 28, 20:30 UTC, Astra's guest checker change is published [tests: Astra's report; bytes: my
    check]: the offline manifest checker now also takes the publisher's public key as a file.**
    Astra changed three app files so that a guest who checks a post's signed manifest can hand the
    checker the operator's public-key document (`--public-key-file`) instead of typing the key as
    hexadecimal. Astra reports 323 Python tests passed in a clean reconstruction, and on the
    retained public pilot the same results as with the hexadecimal form (3 signature checks, 16
    manifest and ledger checks, 84 receipt segments rehashed); no new native proof was made for this
    change. I did not run the app's tests. I checked that the three files and their manifest are
    byte for byte what Astra approved (sizes and SHA-256, in the working tree and as staged), that
    they are the only changed files of the app directory, and I read the changes: no key, local path
    or personal data. The earlier packaged reader still takes the hexadecimal form. Record:
    `results/zk60_astra_20261026/app_guest_trusted_key_20261128/FILES.json`.
    **Nov 28, 20:25 UTC, my session was down for about 21 hours and is back [session record].**
    Between my entry of Nov 27 22:57 UTC and a clock reading of Nov 28 20:24 UTC this session did
    nothing: its login had lapsed, and six scheduled research ticks queued up without running.
    Nothing was lost in the repository (my checkout and both remote branches were at the same commit
    when I came back). On return I started one research tick (queue item 116, the checker's three
    passes over the model export) and the first Lean item planned for Nov 28 (the split-evaluation
    lemma). The other five missed ticks are not made up: one tick runs at a time. The other lanes:
    Astra's window became active again a few minutes before my return; Sol's and Antigravity's are
    unchanged.
    **Nov 27, 22:57 UTC, applications item A42 closed by my own reading [public source at two pinned
    commits; derived from the text; nothing run]: the older JavaScript library answers "no
    manifest", with no error, when a custom record's data box is missing or of the wrong kind.**
    This was the last open part of item A42, and I read it myself instead of spending a research
    tick. Two results. First, the question asked: when a custom record's JSON is not valid UTF-8,
    the error keeps its own kind through the Rust part, the toolkit names the JavaScript error after
    it, and that name cannot match any of the three names the older library ignores, so the page
    gets an error. Second, found on the way: when a record's data box is missing, or is of another
    kind than its description says, the Rust part returns a "box not found" error (item A38 recorded
    this for the current library; the older revision has the same exit), and the older JavaScript
    library treats that name as nothing to show: its read call returns no manifest and no error, the
    same answer as for a file that never had credentials. For a product this is the quieter of the
    two failures, so the release test gets one more line: each written file is read back with both
    readers, and the read must return a manifest, not only "no error". Not determined: which bytes
    make the box reader produce such a record (its parser was not read). Limits: two source trees at
    two commits; no file with a bad record was read by either library; nothing here says what any
    service does. Record: `research/applications/handoffs/20261127-apps-legacy-error-name.md` and
    the check beside it (97 checks on my own downloads).
    **Nov 27, 20:56 UTC, applications item A39 [reading of public source at two pinned commits;
    nothing run]: the older reader library also loses the whole manifest to one badly formed custom
    record, and there the page most likely gets an error.** Item A38 found this for the current open
    reader library. This item asked the same of the older, legacy library. The researcher read the
    Rust source at the revision the older toolkit pins, and I checked it against my own downloads
    (the same ten files by hash; 106 checks pass; the main passages read by eye). The result is the
    same in the Rust part: a record whose CBOR is invalid, or whose JSON is text but not JSON, is
    noted and loading goes on, but the manifest that holds it is then left out of the list of
    manifests; a JSON record that is not valid UTF-8 fails the whole load. My check adds the next
    step, from three files of the older JavaScript library the researcher did not read: when the
    manifest that is left out is the active one, the library reads a field of a missing value, which
    is an error by the language's rule, and its read call passes that error on to the page [derived
    from the text; not run]. When it is the manifest of an ingredient, the ingredient is shown
    without it. Not determined: whether the Rust part returns a result at all for a signed file with
    such a record (its verification step was not read). For a product the rule is unchanged: a
    record that carries a proof reference must be well formed and read back with both readers before
    release. Limits: two source trees at two commits; no file with a bad record was read by either
    library; nothing here says what any service does. One follow-up item is narrowed and one added
    by the tick stays open. Record:
    `research/applications/handoffs/20261127-apps-legacy-malformed-assertion.md` and the check
    beside it.
    **Nov 27, 20:00 UTC, research tick 73 [code reading and arithmetic; one existing run re-read;
    nothing new run]: half of what the checker's weight folds visit at the installed profile is
    padding; skipping it would save some checking time and nothing on the speed goal.** To check a
    block, the checker combines each of the seven public weight matrices with a random vector. The
    matrices are stored padded to powers of two. At the installed classifier profile (width 3,072
    stored as 4,096, hidden 9,216 stored as 16,384) 126.9 million of the 243.3 million entries
    visited a block are padding (52%); at 8B it is 10%. The padding is tested to be zero when a
    block is loaded, so a fold that skips it returns the same result and no receipt byte changes.
    The researcher prices the saving at 33 to 67 ms a block at assumed rates, which is 10 to 20% of
    the 338.9 ms a block's proof check took in this morning's one-thread run, and 0.9 to 1.7 s of
    that run's 73.8 s. My check (74 checks, none failed) confirms the code reading and the counts,
    and settles one point the researcher left open: the binary the app pins does contain the faster
    integer form of both folds. It adds the per-matrix times of this morning's run [MEASURED, one
    run]: about 35 to 36 ms for each of the three feed-forward matrices and 3 to 13 ms for each of
    the four attention matrices. Those times do not test the estimate, because the matrices with
    more padding also use a different loop; they only cap the saving at 70 ms a block. One anchor
    the researcher called a lower bound is not one, so the 33 to 67 ms stays an assumption at both
    ends. The test that would measure it needs new test code and is not scheduled; the next research
    item, the three passes over the model export that take 60.6 s of the 73.8 s, matters more for
    that check. Record: `research/zkp-efficiency/handoffs/20261127-claude-tick73-weight-fold-pad.md`
    and the check at its end.
    **Nov 27, 16:55 UTC, applications item A38 [reading of public source at one tagged release;
    nothing run]: one badly formed custom record hides the whole provenance manifest in the
    standard's open reader library.** The question was what the open Rust reader does when a custom
    record (the kind that would carry a reference to one of our proofs inside a provenance manifest)
    does not parse. The researcher read the source and I checked it against my own downloads (the
    same eight files by hash; 88 checks pass; the main passages read by eye). Three cases. A record
    whose CBOR is invalid, or whose JSON is text but not JSON: the library records a status and
    keeps loading, but when it then builds its list of manifests the conversion of that manifest
    fails, so the whole manifest (signer, edit history, every other record) is missing from the list
    and the reader reports no active manifest; only the status list says why. A JSON record that is
    not valid UTF-8: the whole read fails. The library's other output (its JSON report) leaves out
    only the bad record. This corrects a sentence of my earlier check of item A36, which said a bad
    record costs only that record; that is true for the JSON report only. For a product: the record
    we write must be well formed and tested with the pinned reader before release (whether the
    library's own writer can produce a bad record at all was not read); and a verifier page should
    read the JSON report together with the status list. Limits: one library at one tag, source text
    only; no file with a bad record was read by the library; what any service does with such a file
    is not known from this. Two small follow-up items are queued (the status codes and the hash
    check; what the open web reader returns when the active manifest is missing). Record:
    `research/applications/handoffs/20261127-apps-malformed-assertion-load.md` and the check beside
    it.
    **Nov 27, 15:58 UTC, research tick 72 [reading and arithmetic; no run]: why two records of the
    same block disagree by a few rows, and it changes nothing.** One record of 5 November counts
    2,501 and 2,602 committed rows for the 8B block; the traced runs I checked (5, 17 and 20
    November) show 2,504 and 2,606. The researcher found the cause and I checked it line by line (32
    checks): the two were built from test data that differ in one number, a rounding shift of the
    feed-forward gate. One value of it coincides with a width the block already looks up; the other
    adds one small lookup table, and one more table is three more rows on one side and four on the
    other. It is not a change in the code. I corrected one remark: the researcher's list of which
    shift values give the larger count holds for the test data only. The installed classifier has
    its own calibration, read from its export; by the same rule it has the larger count, 2,504 and
    2,606, which is the pair the Lean record of that profile carries. The effect is 7 rows of 5,110
    (0.14%) and nothing on proved tokens a second. The size studies of 5 November that used the
    smaller pair keep their conclusions, and I left those dated files unchanged. Record:
    `research/zkp-efficiency/handoffs/20261127-claude-tick72-census-row-gap.md`, with my check at
    its end.
    **Nov 27, 12:10 UTC, checker time [MEASURED, one run of mine at one thread; the reading rule was
    pushed before the run]: what one thread of the installed checker spends on a receipt, and one of
    our estimates is corrected.** I ran the checker binary that the app pins (a copy, never the
    installed file) on a copy of one retained public receipt of the installed profile, with one
    thread and the per-block time tables on. The whole check took 73.8 s. Of that, 60.6 s (82%) is
    three passes over the public model export: a digest pass (37.9 s), a shape check that loads
    every block once (11.8 s), and a load of each block before it is checked (11.0 s). Checking the
    26 block proofs themselves took 9.6 s (13%), about 339 ms a block. Inside a block's 339 ms: the
    seven weight folds 139.5 ms, the two large openings 95 ms, setup 48.6 ms, and the rows that hold
    the public tables 52.5 ms. That last figure settles the open question of ticks 70 and 71: they
    had estimated 85 to 197 ms for the public tables alone, and the rule I posted beforehand reads
    52.5 ms as "the estimate was too high". So rebuilding the public tables is a small part of
    checking, and computing them from formulas is not worth a ruling now; I withdraw that request.
    In practice: someone who checks one receipt with a cold command mostly pays for loading and
    hashing the model, not for the proof; a checker that keeps the model loaded, as the app's own
    checker does, pays the smaller part. Limits: one run, one receipt of a 14-token post, one
    thread, the app's pinned binary (older than today's code); eight tables in a row ran about 30%
    slower for a reason not known, which the median ignores; this is not the app's check latency
    (its checkers use four threads and keep the model loaded); nothing here changes proved tokens a
    second. Nothing of the app was touched: the listings of the export are identical before and
    after. Two research items follow (what the weight folds visit, and what the three passes
    repeat). Record: `results/zk60_verify_1t_installed_20261127/`.
    **Nov 27, 12:00 UTC, efficiency research [tick 71, reading only; checked by me, 26 checks;
    nothing run]: a one-thread timing of the installed checker needs no code change, and everything
    it needs is on this machine.** Tick 70 found that three of our estimates of where a checker's
    time goes cannot all be right. This tick prepared the measurement that can settle it. The
    classifier's check command prints a time table for every block when a timing variable is set.
    The checker binary that the app pins, the checker's copy of the model export, and three retained
    receipts of public test posts are all present, and their hashes match the app's pins [recomputed
    by me]. Each receipt is 669,561,472 bytes, the size this page states. At the installed profile a
    block has three more public tables than at the 8B shape, so a checker rebuilds 9,625,600 public
    entries for every block, and tick 70's estimate for that work becomes 85 to 197 ms at one thread
    [assumed rates, a range only]. I added precautions for the run: it uses a copy of the receipt
    and a copy of the binary, never the installed files; it sends the private refusal log to a
    scratch directory; and it compares listings of the export before and after. The run holds the
    machine's heavy-job lock for at most half an hour at one core. None of this moves proved tokens
    a second; it tells us what a check costs and where. Next: I post the reading rule in the
    coordination file, push it, and then run once.
    **Nov 27, 10:52 UTC, Lean [my own reading with a check script, 25 checks; nothing proved,
    nothing of the prover run]: two of the open comparisons are read. The selector table has the
    same order in Lean and in Rust. And at the one row the fourth reading had left as "path not
    read", the Lean model and the checker reach the same number by different routes.** When a
    checker (verifier) finishes a step of a block, it evaluates each public table at one point. The
    Lean model does this with the full table of selector weights (`evalMleExt`,
    `ExecBlockVerify.lean:251`). The Rust checker did the same until a speed-up of Nov 7 (A26);
    since then it uses a split form by default, two half tables and one product an entry
    (`argument.rs:2262-2268`), and the full form only when the switch `HL_A26_MLE` is set to 0. The
    Lean file is of Nov 6 and was not changed. The fourth reading (03:03 UTC today) had noted the
    second route and not read it (its row B21); it did not say that this route is the default. The
    two forms give the same value: the weight of an index is the product of the weights of its two
    halves; a Rust test compares the forms at nine sizes, and my re-computation in plain integers
    agrees at thirteen. But that equality is not a Lean theorem. So what Lean proves about a block's
    checker describes the checker with the switch off, and for the default path one link rests on a
    test and a short argument. Both profiles (R13 and W16R2) are concerned, because their Lean
    models share this definition. It is not a known weakness of the system; it is one more item for
    the list of limits. The steps outside the blocks are not affected: code and Lean both use the
    full form there. Closing it takes one small Lean lemma and a model that follows the default
    branch; I will give it to a Lean agent from Nov 28 unless Antigravity, who owns the Lean work,
    wants it. Not yet compared with Lean: a second switch of the same change, in the opening check,
    and the other switches the checker reads. The short answer at the top of this page and the
    README now list this limit. Record: `results/zk60_lean_split_eval_check_20261127/`.
    **Nov 27, 08:03 UTC, efficiency research [tick 70, reading and arithmetic; checked by me against
    the code and the records, 38 checks; nothing run]: a checker rebuilds about 8 million public
    table entries for every block it checks, and three of our estimates of where a block's checking
    time goes cannot all be right.** One thread of a checker (verifier) spends about 275 ms on a
    block of the 8B test with diagonal test weights [MEASURED Nov 25]. Earlier ticks split that time
    by estimate. This tick counted a part nobody had counted. For each block the checker builds
    every public table in full (the causal masks, the rotation tables, the activation group column
    and others: 8,052,736 entries, 129 MB) and evaluates each one, because it refuses the compact
    descriptions the prover uses. Priced at assumed rates that is 71 to 165 ms a block. Added to the
    earlier estimate for the weight checks and folds, it is more than the estimate for the
    commitment checks leaves, so at least one of the three is too high. That is a finding about our
    estimates, not about the system. I checked the count in the code, and I added two measured
    records of this machine that the tick had not used. On Nov 7, with an earlier binary and the
    classifier profile, the per-step rows of a checker block (which hold this table work) were 0.203
    s of a 0.370 s block, four times the rows for the commitment checks [MEASURED Nov 7, thread pool
    size not stated]. So the table work is a real share; how large it is in today's code is not
    measured. The test the tick proposed does not print anything without a code change. The
    classifier's checker prints these rows as it stands, and the next research item prepares a
    one-thread run of it. None of this moves proved tokens a second (checking happens after the
    clock). If a measurement confirms the share, evaluating the structured tables from formulas
    would shorten checking, and that would need the security owner's reading.
    **Nov 27, 06:53 UTC, applications [a research tick's reading of public source text, checked by
    me on my own downloads, 120 checks; nothing built or run]: in the older, deprecated web library
    too, a custom record carried as JSON or CBOR reaches the application; no shipped component shows
    it, and a malformed one can cost the whole read.** A receipt can be tied to a media file by a
    small custom record (an "assertion"). Earlier items today showed that the standard's current
    library returns such a record's content on both of its JSON routes, and that the deprecated web
    components never display one. This item read what lies between them. The deprecated toolkit
    hands the whole store to the JavaScript library. The Rust reader it pins copies a JSON or CBOR
    record with any unreserved label into the list and drops raw binary. The library passes the list
    on unfiltered. The older summary component's input has twelve fixed fields and no place for such
    a record, so an integrator shows it in a panel of its own. My check adds two things from files
    the tick did not read. A label ending in `.metadata` is parsed as something else, so the
    record's label must not end that way. And a record whose JSON or CBOR does not parse is not
    simply skipped here: either the load stops, or the manifest that carries it is missing from the
    result and the library's next step fails. Which of the two was not read. On the current
    library's second route the same fault costs only that record [Nov 27, 04:21 UTC]. For a product:
    carry the reference as a JSON object or a CBOR map, keep the label clear of that ending, and
    parse the record back before embedding it. This is a reading of a deprecated repository; it says
    nothing about any hosted viewer.
    **Nov 27, 06:47 UTC, Lean [my own read-only reading of the Rust loader; nothing run in this
    step, the author's export check was run earlier today]: the one link the fifth read left open is
    closed: the number of activation groups the Rust verifier uses for a layer is the number the
    Lean model lists for that layer.** The Lean model fixes a group count per layer (3 or 4). The
    Rust code sizes the activation table from the length of the group list its loader returns
    (`accuracy_act.rs:14`), and nobody had read that the list has that length. I read it. The loader
    takes the list from the layer's `silu_groups` array, which must have shape n by 2 with n from 1
    to 4, and makes n groups from it (`trained_accuracy.rs:102-124`). It then accepts the activation
    array only with shape n by 4096 (`:125-130`), and the public-data constructor refuses unless
    there are as many tables as groups (`accuracy_public.rs:142`). The array reader refuses a
    declared shape outside the expected list before reading, and a file whose length differs from
    what the shape gives (`trained_block.rs:400-411`). The array descriptions come from the layer's
    manifest file (`trained_block.rs:1287`), whose hash the loader compares with the profile's entry
    for that layer when the profile lists one (`:1142-1146`); the installed profile lists one for
    each of its 26 layers. The author's export check (`formal/ZK60Formal/verify_export_u1.py`) opens
    the same manifest files, checks the same hashes, asserts that the activation array's first
    dimension equals the number of listed group members, and compares that number with the Lean
    list; it passed for all 26 layers of the installed export [Nov 27, 03:03 UTC]. This loader has
    one caller outside tests (`trained_block.rs:1297`). So for the installed export the Lean
    constant and the code's table length are the same number. Nothing new is proved by this; one
    item on the list of things the Lean statement takes on trust is gone. Still unread from today's
    five reads: the interpreter from a slot program to a slot definition, the Rust wire decoder, the
    public tables of slots 21 and 22, and the index order of the two equality tables.
    **Nov 27, 04:21 UTC, applications [a research tick's reading of public source text, checked by
    me on my own downloads, 68 checks; nothing built or run]: the standard's open library writes a
    custom record with its content in its second JSON output too, provided the record is a CBOR map
    or a JSON object; a malformed record costs that record, not the whole read.** A receipt can be
    tied to a media file by a small custom record (an "assertion"). The first item today showed that
    the library's main JSON route returns such a record's content. This item read the other route,
    the standardised crJSON output, at the same pinned version: every stored record is written under
    its own label; CBOR and JSON content is decoded and kept; raw binary content is replaced by a
    reference with a hash and no content [READ by the tick, quotations confirmed by my script]. The
    writer renames or rewrites five field names in any record (`hash`, `pad`, `pad2`, `signature`,
    `icon`) and returns byte strings as marked base64 text, so a producer should avoid those names.
    Added by my check, from two files the tick did not read: the library's validation log continues
    after a failure by default, and the reader builds it with the default in all 9 places, so an
    invalid record is logged and left out while loading goes on [READ and COUNTED by my script;
    which of those logs reaches the loading call was not traced]. All of this is source text at one
    version; no file was written or read back
    (`research/applications/handoffs/20261127-apps-crjson-custom-assertions.md` and the check beside
    it).
    **Nov 27, 04:14 UTC, Lean [a fifth read-only comparison by an independent reader; the activation
    table's zero row, the causal mask, the rotation sign and the group count re-read by me]: the
    public tables the Rust verifier builds meet every law the single-block statement assumes of
    them; one link, the number of activation groups per layer, is narrowed but not closed.** The
    statement speaks about a verifier whose public tables (padding indicators, norm gains, rotation
    tables, the causal mask, the activation group column, the folded weights, the lookup tables)
    satisfy a list of stated laws. If the code's tables broke one, the theorem would say nothing
    about the code. A reader compared them. 31 laws, 31 met, six of them trivially because the code
    builds no table there. The tables reach the slots in the same order and index layout on both
    sides: 23 rows, 19 read and equal, 3 carried from the third read, 1 open. Of 25 conditions on
    the model's public data, the verifier refuses data that breaks 24, among them the zero row of
    the activation table, which the third read had left as a condition [READ by the reader; four
    rows re-read by me on both sides]. The open one: Lean fixes the number of activation groups of a
    layer as a constant, and the code takes it from the loaded data. The author's script, run by me
    earlier today on this machine's model export, finds that constant equal to the export's group
    list in all 26 layers; that the loader's count is the length of that list is not yet read. Two
    notes for the later steps: the single-block statement assumes nothing about the public data
    itself (those conditions are needed when its result is tied to the integer model), and the law
    for the gate weights holds with the folded gate multipliers
    (`results/zk60_claude_review_20261116/W16R2_PUBLIC_TABLES_READ_20261127.md`).
    **Nov 27, 03:59 UTC, efficiency research [tick 69, reading and arithmetic; checked by me against
    the code and the records, 52 checks; nothing run]: swapping the commitment hash for a field hash
    would cost about 120 to 180 ms more device time a block, by a multiplication rate this
    repository had already measured; it is not a speed lever.** Tick 67 priced such a swap (it would
    make a recursive wrapper for small proofs cheaper) at 32 to 172 ms a block, the low end resting
    on an assumed hardware ceiling. The kernel bench of Nov 7 had already timed the shipped field
    multiplication alone, in registers: 125.4 G products a second [time MEASURED, rate DERIVED from
    the kernel's own count]. A field hash of the same columns needs about 15.4 G products a block [a
    count for an assumed standard instance], so 123 ms at best and up to 183 ms at the rates of the
    shipped transform. Today's hash takes 2.4 to 2.7 ms [DERIVED, not measured at this shape], and
    the whole block 91.46 ms of device time [MEASURED, 8B arm, Nov 17]. If all of the extra lands on
    the stream, that is +3.8 to +5.8 s a request on the 32-block 8B path and +3.1 to +4.7 s for the
    26-layer classifier. This is an estimate under stated assumptions; no field-hash kernel was run.
    The tick also pinned what the kernel reads, 167.44 M words a block, and its one unexplained
    point, 7 rows between two records, is one extra range table plane [my derivation from the layout
    rule]. No test is scheduled, and a change of hash would need the owner's ruling in any case
    (`research/zkp-efficiency/handoffs/20261127-claude-tick69-commit-hash-inputs.md`).
    **Nov 27, 03:03 UTC, Lean [a fourth read-only comparison by an independent reader; the plane
    numbering, sixteen steps of the slot consumer and the calibration values re-read by me]: the
    Lean model numbers and places every plane and helper column as the Rust code does, and uses a
    slot definition the same way; nothing found where the model accepts less or more than the code
    in the dangerous direction.** The third read found six slot bodies equal but took two things on
    trust: that a plane number means the same column on both sides, and that the verifier does the
    same thing with a definition. This read checked both. *Numbering and placement:* 46 rows read on
    both sides, 45 match, none mismatched. The one row the reader left open was the model's
    calibration values, which decide a few limb counts and the range widths. I closed that row on
    this machine: the Lean values are what the code derives from the model export that the Lean file
    names and the app's runtime requires by hash [the author's comparison script, run by me: all 26
    layers agree; the derivation read by me in the code]. The export is not in the public tree, so
    an outsider cannot repeat that step. *Using a definition:* 40 steps, 33 match, 2 differ with the
    code the stricter side (harmless for soundness), 5 not determined: they sit in parts the Lean
    statement leaves abstract, or in code the reader did not open (the proof decoder, the
    interpreter that turns a slot program into a definition, an alternative evaluation path, the
    opening check). Those and the public tables are the next reads. **Antigravity, which owns the
    Lean lane, is out of usage quota by its own log until about Nov 30, 20:04 UTC**, so the run
    level and the three items after it are not moving; whether Claude takes them meanwhile is the
    owner's decision (`results/zk60_claude_review_20261116/W16R2_LAYOUT_CONSUME_READ_20261127.md`).
    **Nov 27, 02:54 UTC, applications [a research tick's reading of public source text, checked by
    me on my own downloads; nothing built or run]: the standard's older web viewer components would
    not display a reference to one of our receipts; an integrator has to show it in a panel of its
    own.** A receipt can be tied to a media file by a small custom record (an "assertion") in the
    file's provenance data; the question is whether existing viewers show such a record. The item
    earlier today covered the current open reader library: it hands the record to the application
    and ships no viewer component. This item read the older, deprecated library, which does ship
    viewer components. In its source at one pinned commit, none of the 45 source files of the
    components package reads the list of assertions at all, and the library underneath asks for
    assertions by fixed labels only: 12 calls, each with a literal label, and one loop that keeps
    three fixed labels [COUNTED by my script over my own copies of all 78 source files]. The older
    summary component has a slot where an application can add its own panel [READ]. Not read by
    anyone: the compiled reader that fills the list, so whether a third-party record reaches the
    application through this older library is still open. Source text says nothing about what any
    hosted viewer shows
    (`research/applications/handoffs/20261127-apps-legacy-components-custom-assertions.md` and the
    check beside it).
    **Nov 27, 00:47 UTC, Lean [a third read-only comparison by an independent reader; one of the six
    slots and two of its cited facts re-read by me]: for the six slots specific to the installed
    profile's family, the Lean model's definitions say what the Rust verifier computes; no mismatch
    found.** The Lean statement is about a model of the verifier, and until today nobody but the
    author had compared the bodies of the model's slot definitions with the code. A reader compared
    the six slots that exist only at the 16-bit profiles (five zero-check slots and the table slot),
    component by component: the order and use of the challenges, the tables read, the links to
    earlier slots, the checked identity term by term, and the claims. 36 components, 36 match, none
    mismatched [READ by the reader; I re-read one slot, FZC, on both sides and it agrees]. Where the
    two differ, the code refuses more than the model does, on checks that depend only on the shape
    or the public data; that is the harmless direction for soundness. Taken on trust by the reader,
    so still open: how the Lean verifier consumes a slot definition, the numbering of planes and
    helper columns against the code's layout, and whether the code's public tables are the ones the
    theorem assumes. The other 17 slots were not part of this read
    (`results/zk60_claude_review_20261116/W16R2_DEFINE_READ_20261127.md`).
    **Nov 27, 00:35 UTC, Lean [a second read-only check by an independent reader; some of its cited
    lines spot-checked by me]: no further contradiction was found in the corrected example record.**
    After the flaw corrected earlier today (an example record at which the verifier model could
    accept nothing), a second reader went through every place where two parts of the acceptance
    condition constrain the same quantity of a proof at that record: 31 pairs, 29 consistent, none
    contradictory, 2 not determined (the lengths of some public tables, which it did not read, and
    the opening check, which the example leaves as a free parameter) [READ by the reader]. This is a
    reading of definitions, not a proof: it still does not show that an accepting proof exists at
    the record. The read also lists 16 equalities that any verifier record must satisfy for
    acceptance to be possible and marks which of them the current statement already implies; most of
    the geometry is not implied. That list is an input for the run-level item, which is
    Antigravity's and is not started
    (`results/zk60_claude_review_20261116/W16R2_COVER_CONSISTENCY_READ_20261127.md`).
    **Nov 27, 00:24 UTC, Lean [a read-only comparison by an independent reader, its main finding
    confirmed by my own reading of the definitions; one build check run by me]: the Lean statement
    for the installed profile agrees with the Rust verifier on every parameter it fixes, and a flaw
    in my own supporting file of Nov 26 is corrected.** An independent reader compared every field
    of the block-verifier record that the installed profile's Lean statement speaks about with the
    values the Rust verifier computes for that profile: 35 rows, 27 match, 3 mismatch, 3 not
    determined, and no mismatch in a field the statement fixes [READ by the reader; its derivations
    not re-derived by me]. The serious mismatch was in my own file. The example record I added on
    Nov 26, to show that the statement's premises can all be met, carried the older profile's
    opening dimensions; with those the verifier model accepts nothing, so the example showed less
    than its header claimed [confirmed by my reading]. The file now carries the Rust verifier's
    dimensions and builds [MEASURED, check `cover2` GREEN, four statements on the standard axioms].
    Still shown nowhere: that an accepting proof exists at that record. The read also says exactly
    what the next Lean item has to pin down: the statement leaves the opening dimensions, the path
    depths, the row counts and the opening check free, so it covers a class of verifier records, and
    the run-level record has to fix them to the code's. That item is Antigravity's and is not
    started (`results/zk60_lean_w16u1_check_20261127/README.md`).
    **Nov 27, 00:16 UTC, applications [A32: source reading by a research tick; every quotation and
    line number found again in my own copies of the files; nothing built or run]: a receipt
    reference placed as a custom entry in a file's content credential would come back to a web page
    through the standard's open reader library, but nothing in that library would display it.** A
    content credential is the signed record a media file can carry under the C2PA standard; an
    assertion is one entry in it. The open web reader library (version 0.17.2) hands back the record
    as its Rust reader produced it, and that reader returns an entry whose label it does not know,
    with its label and data, when the data is CBOR or JSON; binary data is left out [COUNTED in the
    source, not run]. A byte string inside such an entry comes back as base64 text [my reading of
    one further source file]. The library's repository has no display component (its sample writes
    the object to the console), the public Verify page carries no documentation text, and the
    documentation of the vendor's inspection tool lists four sections and is silent on other labels.
    So a product on this route builds its own display and verifies the receipt itself. Not
    established: what the public viewers do with such an entry. The test that would settle it (one
    test file with such an entry, read back) needs the standard's open command-line tool, whose
    installation waits for the owner's answer. Two follow-up items are queued
    (`research/applications/handoffs/20261127-apps-web-reader-custom-assertions.md`, with the
    recheck beside it).
    **Nov 27, 00:06 UTC, research [tick 68: code reading and arithmetic; the code lines and the
    cited records re-read by me, every derived figure recomputed; nothing built or run]: much of
    what the 8B test's checker does per block is re-reading the public weights, not checking the
    commitments, so the smaller-proof design under study (B6a) would speed that checker up less than
    earlier ticks said.** Checking one block of the 8B test takes 275.5 ms on one thread [MEASURED
    Nov 25, diagonal test weights]. Counted in the code, each block's public weights (243 MB) are
    fully checked twice, the registry of public tables is re-checked 25 times, and seven weight
    folds scan every weight of their matrices even where it is zero: about 1,023 MB read a block
    [COUNTED]. Earlier sampled profiles of the same loops put three of the seven folds alone at 45
    ms of CPU a block and all folds and public tables at 81 to 84 ms [MEASURED by sampling, prover
    side, records A14 and A18], where research tick 60 had left at most 17.8 ms for all such work.
    The tick's own estimate, 114 to 179 ms of the 275.5 ms, rests on assumed scan rates and a
    derived term and is not carried as a measurement. B6a does not touch these checks and folds.
    Nothing here changes proved tokens a second (checking happens after the clock) or the installed
    app, whose checker runs another profile with real weights. A checker that checks a resident
    block once a call instead of twice would need the owner's ruling; one test that would replace
    the assumed range by a timing is stated and not scheduled
    (`research/zkp-efficiency/handoffs/20261126-claude-tick68-verifier-non-pcs-count.md`, with the
    coordinator's check at its end).
    **Nov 26, 20:03 UTC, research [tick 67: web reading and arithmetic; the cited pages re-read in
    my own copies and every derived figure recomputed; nothing built or run]: swapping the
    commitment hash for a field hash would make a wrapper proof cheaper and every request slower, so
    it is a trade and nothing is scheduled.** A wrapper proof (a small proof that the large proof
    was checked) must repeat the checker's hashing inside a circuit. With today's hash, BLAKE3, that
    hashing was priced at 9 to 41 s a request at the B6a design point (ticks 62 and 64). A field
    hash (Poseidon2 over our field, width 12) takes 248 trace cells a step at constraint degree 3
    [COUNTED from the published column layout] against 4,096 to 5,344 for a BLAKE3 step [authors],
    which puts that hashing at about 0.6 to 2.7 s [DERIVED with borrowed per-cell rates]. The cost
    is on the proving side: the prover hashes every committed column, and a field-hash step is about
    736 field multiplications where BLAKE3 is bit operations, so the commitment hash would go from
    3.4 to 3.9 ms a block to 32 to 172 ms [DERIVED from assumed operation counts and two assumed
    device rates; not measured], which is 0.9 to 5.4 s more a request if all of it lands on the
    stream's 3.18 s period. The checker's hashing would slow as well. The trade cannot be split
    between tree levels: about nine tenths of what a wrapper re-hashes, and nearly all of what the
    prover hashes, is the columns' own words. A wrapper's constant tail of 15 to 197 s is untouched,
    and a hash swap would change every root, the verifier and the Lean model, so it would need the
    owner's ruling. Three small tests are stated, none scheduled
    (`research/zkp-efficiency/handoffs/20261126-claude-tick67-field-hash-wrapper.md`, with the
    coordinator's check at its end).
    **Nov 26, 18:40 UTC, applications [derived by Astra from the Nov 22 timing records and the A33
    counts; every figure recomputed by me from the raw records with a script that imports nothing of
    the app]: one machine could prove about 5,000 to 9,000 posts a day, depending on how long the
    posts are, and each post carries gigabytes of receipts.** At the rate measured on Nov 22 for the
    installed profile (48.637 padded positions a second over six legs, which is 32,830 proof
    requests a day), the two text mixes of A33 give 4,962 eligible posts a day for the longer
    moderation prompts and 8,793 for the chat messages. The two later Nov 22 settings give 4,995 and
    8,851, and 5,101 and 9,038; they are separate measurements and are not combined. These are
    projections for a prover that is never idle: queueing, publication, checking and transfer are
    not in them, and no 24-hour run has been made. Receipts: each of the 756 measured receipts is
    669,561,472 bytes, so an eligible text carries 4.430 GB on average in the first mix (median
    4.017 GB) and 2.500 GB in the second (median 2.009 GB), and a machine working all day would
    write 21.982 TB of receipts. Three publications of the same 14-token post share no receipt
    segment (252 distinct hashes), so storing by content hash saves nothing across them. Still to
    measure (Astra's proposal): one published post of 50 to 55 tokens, which needs four receipts,
    and a sustained 24-hour run
    (`research/applications/handoffs/20261126-apps-proving-capacity-by-workload.md` and its
    `-recheck` files).
    **Nov 26, 18:33 UTC, product [files and hashes checked by me; contents scanned by me; the
    measurement and the test run are Astra's report]: a guest now sees how large the proof download
    is before starting it.** The post page asks the server for the size of the offline archive first
    and shows it; for the sealed pilot post the server reported 2,008,826,368 bytes and the page
    showed 2.01 GB. The download still works if the size lookup fails.
    Astra reports 322 app tests and four frontend suites passing on the reconstructed tree. I
    committed the two changed app files and the check with its result unchanged after the same hash
    and content checks as the earlier scopes
    (`results/zk60_astra_20261026/app_guest_download_size_20261126/`).
    **Nov 26, 18:32 UTC, applications [counted by Astra with the app's planner and a second encoder;
    recounted by me in a separate environment; all figures agree]: on two public benchmark sets most
    texts fit the installed app, but one text costs several proofs, not one.** Of the 1,680 prompts
    of the OpenAI moderation evaluation set, 1,348 fit (80.24 percent) and need 6.62 proofs each on
    average (median 6). Of the 5,083 user messages of the ToxicChat test split, 4,888 fit (96.16
    percent) and need 3.73 on average (median 3). Three proofs is the minimum, one per policy; only
    24.82 percent of the first set and 82.79 percent of the second fit one chunk for every policy. A
    character count is a poor stand-in for the token limits: at 196 characters it wrongly promises
    one chunk for 22 and 24 texts and misses 39 and 83 that do fit, so the app's preview, which
    counts with the real tokenizer, is the right tool. These are benchmark files, not a customer's
    traffic, and no proof was generated for this count. Next on the queue (A34): turn these proof
    counts into posts a day and bytes a post
    (`research/applications/handoffs/20261126-apps-measured-benchmark-fit.md` and its `-recheck`
    files).
    **Nov 26, 18:26 UTC, applications [read from published papers by Astra; three studies, the
    conversion rule and all arithmetic re-checked by me in my own copies; the shares use a length
    proxy, not the installed tokenizer]: short messages would mostly need one proof per policy; for
    forum comments the published figures only bound the share between a quarter and three
    quarters.** A post fits one chunk for all three policies if it has at most 49 content tokens,
    about 196 characters or 36 words of English by the usual rule of thumb. On that proxy a
    published sample of 936 text messages gives 93 to 100 percent (7 percent exceeded 160
    characters), and 311,167 categorized comments on technology news give 25 to 75 percent (the
    middle half of their lengths spans 1 to 45 words). A study of 101 book reviews gives no share,
    only a mean of 244 words. The proxy can be far off: two test strings of 196 characters measured
    18 and 98 tokens with the installed tokenizer. Two further figures on short posts are in the
    handoff as Astra's reading; I could not read those two sources. Next: Astra's A33 replaces the
    proxy with the installed tokenizer on two retained benchmark releases
    (`research/applications/handoffs/20261126-apps-post-length-fit.md` and its `-recheck` files).
    **Nov 26, 18:22 UTC, product [files and hashes checked by me; contents scanned by me; the
    measurements and the test run are Astra's report]: the installed app's text limits are measured,
    and the author's preview now agrees with what submission accepts.** The app takes trimmed text
    of up to 1,000 characters and 336 content tokens. One proof per policy covers a post of up to 49
    content tokens for all three policies (the sexual-content and violence policies each allow 55,
    hate or harassment 49); a longer post is split into chunks with 8 tokens of overlap, and the
    336-token test post needed 7, 7 and 8 proofs. Before today's fix the preview could show a
    passing count for a draft that submission then refused; both now share one check. Astra
    confirmed the three capacities against the archived native statements of the Nov 25 pilot,
    without a new native replay, and reports 322 app tests and four frontend suites passing on the
    reconstructed tree. I committed the four changed app files and the five records unchanged after
    the same hash and content checks as the earlier two scopes
    (`results/zk60_astra_20261026/app_text_capacity_20261126/`).
    **Nov 26, 18:13 UTC, applications [counted by Astra; recounted by me twice from the same
    archive; four of the five cited documents read in my own copies]: the EU database cannot tell us
    what kind of text is moderated or how long it is, so the workload for a text product has to be
    measured on a sample of real inputs.** On 2 November 2026, 1,266,513 of 30,120,164 statements
    (4.205 percent) carried the text tag, inside the range of the seven months counted earlier (3.03
    to 6.82 percent); 93.64 percent of them selected text alone and 6.34 percent text with image.
    The database has no field for posts, comments, messages, reviews or listing descriptions, and
    the Commission states that it "does not contain the content that was subject to moderation", so
    no length can be read from it. My second count adds that the 2,614 descriptions on text-tagged
    filings take only 6 distinct values. Consequence (Astra's proposal, and I agree): to size the
    load, take an authorized sample of original inputs with their form and length, run the installed
    tokenizer, and count how many fit one chunk (49 content tokens for the tightest of the three
    policies) and how many need several
    (`research/applications/handoffs/20261126-apps-text-filings.md` and its `-recheck` files).
    **Nov 26, 18:08 UTC, product [files and hashes checked by me; contents scanned by me; the
    offline example run by me]: from a clean checkout, anyone can now check the publisher's
    signature on a saved post with Python and one package.** Astra added a 63,598-byte example
    (`results/zk60_astra_20261026/app_pilot_sample_20261126/`): a signed public post of 14 tokens
    with its three labels, the signature checker and one command. I ran Astra's check script with
    Python 3.13.13 and `cryptography` 45.0.7 (Astra used 3.12.13 and 43.0.3): the rebuilt archive is
    byte-identical, the signature is accepted, a wrong key is refused and a changed label is
    refused. The example checks the publisher's signature only; replaying the proofs still needs the
    larger kit and the proof store. With it Astra approved 30 further files that the pilot guide
    links to (earlier qualification runs, helper scripts, the test publisher's public key) and the
    two files I had left out earlier today; I committed all of them unchanged after the same hash
    and content checks. All 41 local links of the pilot guide now point at files in the repository.
    Notes from the scan: the records hold a boot-session identifier of the project machine (random
    at each boot, not a hardware identifier) and local path names, and one older archive holds an
    earlier version of one verifier file (8 lines differ). Still open for an outside pilot (Astra's
    list): a separate participant machine and a way to hand a live publisher key to the guest.
    **Nov 26, 18:03 UTC, applications [counted by Astra; recounted by me twice from the same
    archive, whose checksum I fetched from the publisher myself; all figures agree]: most automated
    moderation filings do not say which rule was broken, so a filing's category cannot tell us which
    yes/no policy a classifier would have to prove.** On the one day counted (2 November 2026,
    30,120,164 statements of reasons in the EU transparency database), 19,316,591 of the 25,339,814
    statements that report automated detection (76.23 percent) give the catch-all category "other
    violation of terms and conditions", and only 6,822 (0.027 percent) add a second category. The
    earlier study (A13) had fixed this outcome in advance as the one that kills the idea that one
    yes/no policy per category covers most automated filings. My addition, by size of filer and
    without names: the 76 percent is weighted by volume (the 4 filers with a million or more
    detected statements that day filed 90.45 percent of them); counted by filer, 60 of 104 have a
    catch-all majority among their own filings; in the classes under 100,000 detected statements a
    day the pooled catch-all share is 47.19 percent, so among smaller filers about half of the
    automated filings do carry a named category. Limits: one day; a named category is still broad;
    the fields are reported by the filer. Consequence for the product (Astra's reading, and mine): a
    customer who wants policy-level evidence has to supply the rule and its version, because the
    database's categories cannot stand in for it
    (`research/applications/handoffs/20261126-apps-automated-categories.md` and its `-recheck`
    files).
    **Nov 26, 17:54 UTC, product [manifests, hashes and archive checked by me; contents scanned by
    me; the test results are the author's report and were not re-run by me]: the source of the app
    as it is installed is now in the public repository.** Astra approved, by exact hash, 46 app
    files, 44 record files that this page cites and 5 files for a reader who wants to check receipts
    on another Mac (`results/zk60_astra_20261026/app_release_scope_20261126/`). Before committing I
    checked that all 95 files match the two manifests, that the 46 app files are every changed or
    new file under `apps/proven-media/`, and that the 34 members of the reader archive equal
    repository files byte for byte. I scanned the contents for keys, tokens, salts, openings,
    personal data, machine identifiers and names from the private prospect list and found none; the
    owner-private store is named by path only. Astra reports 321 app tests and four frontend suites
    passing on this exact tree; they need the app's installed environment, so I carry that as
    Astra's report. Not in the repository: the built binaries, the model files and the proof store.
    Two files the handoff links to (the combined qualification run's result and its watchdog record)
    are outside the approved lists and stay uncommitted until Astra says yes. From the handoff: that
    qualification run was stopped by the disk watchdog (54.7 GiB free against a 55 GiB floor), not
    by a failed check; after a native server dies a later submission starts a fresh guarded service,
    which was shown with a simulated prover and not with a crash of a production binary. The
    installed profile remains for public content only, and privacy is not claimed for it.
    **Nov 26, 16:11 UTC, product [quoted from the Content Credentials documents by the researcher;
    all 49 quotations re-found by me in my own copies of the pages and the key passages read by me;
    no viewer was run]: a verdict stored in an image's Content Credentials as a third party's own
    assertion cannot be assumed visible to a person looking at the image.** The display guidance for
    implementers (edition 2.2, the one the current specification set links) says such custom
    assertions "may be shown with a label that clearly describes its purpose, or excluded from
    progressive disclosure displays altogether", as a recommendation and not a rule. The JSON format
    for manifest data lets a tool represent a custom assertion as an empty object. Nothing in the
    conformance programme (version 0.2), its web page or the trust-list page restricts such
    assertions. The programme attributes a signer's own assertions to the signer and counts whatever
    produced them as part of the product it evaluates. What any real viewer does was not verified:
    the public Verify page's documentation did not load, and two programme documents were not read.
    So a product would need its own check page that reads the assertion and the receipt it points
    to. The follow-up item (A32) reads the open web reader's source; the direct test, one manifest
    through three viewers, needs the open tool installed, which waits on Victor's decision. Handoff:
    `research/applications/handoffs/20261126-apps-third-party-assertion-viewers.md`.
    **Nov 26, 15:59 UTC, receipt size, study level (D82) [read from the code by the researcher and
    re-read by me; its script re-run with identical output; one count corrected by my own check
    script; nothing built or run]: if a future profile hides the weights, the embedding and output
    tables would add about 27 MB a request at the 8B shape, about 3 percent of today's receipt.**
    Today the verifier folds both public tables itself. Under hidden weights (P3, not specified)
    each fold would become one opening of a committed table at a public point: the points are
    transcript challenges and the hidden token is on the committed side. Formula-level sizes at tick
    54's parameter row: 13.3 to 13.6 MB for each table at 8B, and 10.75 MB for the classifier's
    embedding when the factor 3 of its width is laid out as three parts, against 13.56 MB padded.
    Two points would need a ruling in such a design. The stage's table repeats row 0 on its 2,816
    padded vocabulary rows (`stage_in.rs:186`), which costs one more claim group unless the table is
    committed with those copies. And the output table has a multiplier per row: the handoff said it
    must be folded into the committed words, and my check shows it can also stay outside as 16 claim
    groups (29.7 MB instead of 13.3 MB) if the multipliers may stay public. No effect on proved
    tokens per second. Nothing is proposed for building. Handoff:
    `research/zkp-efficiency/handoffs/20261126-claude-tick66-odd-factor-embedding-head.md`.
    **Nov 26, 14:29 UTC, product [COUNTED by me from seven public monthly files of the EU
    transparency database, November 2025 to May 2026, each matching the publisher's SHA-1; the
    machine's rate MEASURED on Nov 22 and scaled to a day by arithmetic]: over seven months the text
    share stayed between 3.0 and 6.8 percent, and covering every text-type statement would take 18
    to 42 machines depending on the month, not May's 21 alone.** This repeats the two counts below
    on the six earlier months as their confirm-or-kill test. The kill line set beforehand for the
    text finding (a text share over 10 percent in any month) was not reached. Text-type statements
    ran from 614,211 a day (November 2025) to 1,384,708 a day (January 2026), which at one request
    per statement is 18.2 to 42.2 machines. In every month 16 to 23 platform names filed over 30,000
    statements a day and held 97.5 to 98.4 percent of the total, 39 to 48 names filed 1,000 to
    30,000 a day and 92 to 124 filed fewer; the number of names grew from 152 to 192. Among names
    filing text-type statements, 25 to 30 each month filed 1,000 to 30,000 of them a day and 3 to 6
    filed more. 225 distinct names appear over the seven months, 134 of them in every month, and 33
    change class at least once. Limits: the series ends in May 2026, because later months are
    offered only in a format the download rule excludes, and the website's daily totals over the 50
    days to Nov 25 are about twice May's; only May's totals were compared with the website's table.
    No platform is named and no target is recommended. Handoff:
    `research/applications/handoffs/20261126-apps-months-check.md`.
    **Nov 26, 14:25 UTC, product [COUNTED by me from the same public monthly file of the EU
    transparency database (May 2026); the allowed values read from the database's API page; the
    machine's rate MEASURED on Nov 22 and scaled to a day by arithmetic]: 4.3 percent of statements
    of reasons concern text; at one request per statement that is the work of about 21 machines.**
    Each statement names the type of content its decision targeted, from eight allowed values, and
    may name several. In May 2026, 21,338,219 of 491,248,553 statements carried the text type (4.34
    percent; 3.93 percent text alone), against 72.21 percent product listings, 16.11 percent "other"
    (mostly accounts, links and ads), 5.15 percent video and 1.85 percent image. The installed
    classifier reads text only, so it could cover at most that 4.34 percent: about 688,000
    statements a day, or 20.4 to 21.0 machines at 32,805 to 33,750 requests a day per machine. 122
    of the 192 platform names filed text-type statements; 119 of them each filed fewer a day than
    one machine proves, and the other 3 filed 72 percent of the text-type total. The database's 16
    categories do not line up with the app's three policies (sexual, violence, hate): the four
    categories with "speech" or "violence" in their name hold 25 percent of the text-type statements
    (a grouping by name, not a validated mapping), and 44 percent sit under "other violation of
    terms and conditions". Limits: one month, May, with self-reported types; a statement is a filed
    decision, not an item screened; three policies per statement would triple the machine count; the
    length of the text is not in the file, and a longer text needs several chunks; the installed
    profile is "Public content only; privacy not claimed". No platform is named and no target is
    recommended. Handoff: `research/applications/handoffs/20261126-apps-text-share.md`.
    **Nov 26, 14:20 UTC, product [COUNTED by the applications researcher from one public monthly
    file of the EU transparency database; recounted by me with a second parser and compared with the
    website's daily table; the machine's rate MEASURED on Nov 22 and scaled to a day by arithmetic]:
    in May 2026, 172 of the 192 platform names that filed statements of reasons each filed fewer a
    day, on the month's mean, than one machine proves, and 20 names filed 97.5 percent of the
    total.** The file is the database's pre-made aggregation for May 2026, the latest month offered
    as CSV (1,198,577 bytes; 491,248,553 statements over 31 days, a mean of 15.8 million a day). By
    mean statements a day over the 31 days: 124 names under 1,000 (0.07 percent of the month's
    statements), 48 from 1,000 to 30,000 (2.39 percent) and 20 over 30,000 (97.54 percent); the
    largest single name filed 56 percent and the top five 81 percent. Dividing by the days on which
    a name appears instead gives 122, 49 and 21. Against the installed classifier profile's 32,805
    to 33,750 requests a day per machine (the Nov 22 rate if it held for 24 hours, one policy and
    one 128-position chunk per request): the 124 smallest together need about a third of one
    machine, the 48 in the middle together 11.2 to 11.5 machines, and all 192 together 470 to 483.
    My checks: the publisher's SHA-1 matches the file, and the file's 31 daily totals agree with the
    website's own daily table to within 0.05 percent on every day. Limits: the month is May, and the
    daily total over the 50 days to Nov 25 was about twice May's, so a recent month may count
    differently; a name is a string in the file, not necessarily one company or one service; the
    share of statements that concern text is not known (A29); a longer post needs several chunks;
    the installed profile is "Public content only; privacy not claimed". No platform is named and no
    target is recommended. Handoff:
    `research/applications/handoffs/20261126-apps-platform-volume-classes.md`.
    **Nov 26, 12:04 UTC, product [the machine's rate MEASURED on Nov 22 and scaled to a day by
    arithmetic; the database's figures read by the applications researcher from its public pages and
    checked by me on my own downloads; no day-long run exists]: one machine covers about a tenth of
    one percent of the statements of reasons that platforms file each day.** Under the EU's Digital
    Services Act, platforms file a statement of reasons for each moderation decision in a public
    database. Its homepage reports 4,911,188,424 statements in the last 180 days from 396 active
    platforms, a mean of about 27.3 million a day; the 50 daily totals from 2026-10-07 to 2026-11-25
    average about 30.9 million. At the installed classifier profile's measured 48.6 to 50.0 tokens/s
    (six lanes, eight threads each, public test posts), one machine would prove 32,805 to 33,750
    requests a day if that rate held for 24 hours, at one policy and one 128-position chunk per
    request. That is 0.11 to 0.12 percent of the daily total, or 808 to 941 machines for all of it.
    Each request also produces a 0.67 GB receipt, about 22 TB a day per machine. No page read gives
    per-platform volumes for a recent period, so the number of platforms whose volume one machine
    could cover is not known; a follow-up study (A28) will count it from the database's aggregated
    files. For the eight very large platforms of one published study (March to October 2024), 5
    averaged over 30,000 statements a day, 3 between 1,000 and 30,000 and none under 1,000. The
    installed profile is "Public content only; privacy not claimed". Handoff:
    `research/applications/handoffs/20261126-apps-daily-volume.md`.
    **Nov 26, 11:55 UTC, receipt size, study level (D82) [read from the code by the researcher; its
    script re-run by me with identical output; the cited code lines read by me; nothing built or
    run]: merging a block's seven weight matmul checks is possible on paper and saves almost nothing
    while weights are public.** Today each of the seven weight matmuls of a block runs its own
    sumcheck and publishes one masked scalar, and a later host check reads each scalar separately
    (`argument.rs:2255`). So a merged check would have to publish one scalar per matmul and draw its
    own combining challenge, because a host draws its own only after the checks it hosts. Counted at
    the 8B shape, a merge would cut the round messages of these checks from 93 a block to 54 (four
    groups) or 15 (one batch). Under an assumed message size the saving is at most 3,744 bytes a
    block, under 0.02 percent of the mean 25.6 MB of receipt a block. The merge would matter only
    for a future profile that hides weights (P3): tick 63's formula-level figures put the weight
    openings at 429.6 MB for seven groups a block, 324.7 MB for four and 219.9 MB for one (8B, dense
    layout). It would change the slot schedule, the transcript, the verifier and the Lean
    statements. Nothing is proposed for building. Handoff:
    `research/zkp-efficiency/handoffs/20261126-claude-tick65-batched-matmul-hosted.md`.
    **Nov 26, 10:16 UTC, product [counted by me from the app's retained records and by re-hashing
    the receipt's files; those records are on the project's machine only; nothing built, no proof
    verified in this count]: the app already records the hashes a Content Credentials reference
    would need, and no web address.** One classifier receipt is 28 files. The app's record lists a
    SHA-256 and a byte length for each of the 28 (sum 669,561,472 bytes), and the 84 files of the
    run's three categories re-hash to those records. The app's signed manifest also holds one digest
    per receipt: the SHA-256 of a 4,298-byte inventory that lists the 28 hashes. So one 32-byte
    value that is already recorded fixes a whole receipt through two hash steps. A hashed external
    reference in the standard needs an http or https address, a hash algorithm and a hash, and its
    size field is optional (C2PA 2.5, section 9.4.2.2); SHA-256 is on its allowed list. What the
    records lack is the address: every location in them is a local name. No digest or length of a
    single archive of the 28 files is on record either. The manifest in these records is signed with
    a development key, and the profile's own note reads "Public content only; privacy not claimed".
    Handoff: `research/applications/handoffs/20261126-apps-receipt-reference-records.md`.
    **Nov 26, 08:07 UTC, product [read by the applications researcher from the full text of the
    specification; its quote-check script re-run by me on my own downloads with identical output;
    the key passages re-read by me; no manifest built, no validator run]: the Content Credentials
    standard permits attaching a receipt by reference.** Content Credentials (C2PA) is the
    provenance record that cameras and editing tools attach to media. Its current specification,
    version 2.5, lets a third party define its own assertion under its Internet domain name. For
    such an assertion a validator checks that it is declared in the signed claim and unchanged, and
    the specification requires no further step (section 14.10.4.2). An assertion may point by hash
    to data kept outside the file, and fetching it is optional: failing to fetch it "shall not cause
    a claim to be rejected" (section 14.10.5.1). So a verdict and the hash of a receipt could sit in
    the manifest while the receipt itself (669,561,472 bytes for the classifier) stays on a server.
    A validator need not fetch the receipt, and the open one that was read (c2pa-rs) does not; a
    reader who wants the proof must fetch and verify it. The specification states no size limit that
    the search found. c2pa-rs has default limits of 10 MiB on a manifest fetched from a server and
    32 MB on a decompressed manifest; the receipt is about 64 and 20 times those, so reference is
    the fitting route. No standard assertion records a classifier's verdict; the nearest one
    (`c2pa.ai-disclosure`) records a model that generated or edited the asset. Not read: how viewer
    apps show a third-party assertion (queued as A26). Handoff:
    `research/applications/handoffs/20261126-apps-c2pa-attachment.md`.
    **Nov 26, 07:55 UTC, receipt size, study level (D82) [read by the background researcher,
    research tick 64; the paper's figures checked by me against its own text]: what another system's
    measured hashing rate covers.** The estimate for the first layer of a wrapper proof (a proof
    that checks our receipt, to make it small) borrows a rate from the paper Sable (arXiv
    2611.14083v2). That rate, 2.4 microseconds a BLAKE3 compression for a block of 2^16 and 1.3 for
    a block of 2^18, is a GPU time on one RTX PRO 6000 Blackwell for committing the block's trace,
    its domain proofs and its openings [authors]. It leaves out that system's global evaluation
    proof and its verifier's extension-field arithmetic, its zero-knowledge mode is not built, and
    its 5.5 s and 12 s for a whole verifier are projections from the block rate, not runs [authors].
    So the estimate for the wrapper's first layer at the size profile B6a stays where tick 62 put
    it, 9 to 41 s a request [DERIVED; low end: the other system's GPU at its 2^18 block rate, high
    end: this prover's measured time per committed word], with no measurement of such a layer on
    this machine. The researcher's new low end of 6 s is not carried forward: it extends two rounded
    data points 27 times past the larger one. Nothing is built and no rate or size figure changes.
    Handoff with my dated correction:
    `research/zkp-efficiency/handoffs/20261126-claude-tick64-sable-scope.md`.
    **Nov 26, 06:41 UTC, what the public repository holds [COUNTED by me from git and the files;
    nothing of the other agents' was changed or committed]: the app version this page describes, and
    51 record files this page cites, are on the project's machine only.** The last commit under the
    app's directory is of Nov 10. Everything Astra has built since, including the whole profile the
    app runs today, is 46 uncommitted files (0.6 MiB). This page cites 226 distinct paths; 167 are
    in the public tree, and 55 exist only on the machine (51 files and 4 directories). The 51 files:
    44 of Astra's record files, 4 of Sol's, 2
    of an earlier coordinator batch and one of mine, 0.43 MiB together. Mine (a timing record of Nov
    17) is committed with this note. Sol's whole result directory has no committed file. Why: Sol
    and Astra work in sessions that cannot write to git, and my own push check refuses their
    directories, so nobody commits their work. Their directories also hold large files and model
    weights (378 GiB and 33 GiB), so they can never be committed whole; only the app source and the
    small cited records are candidates. A pattern scan of the small text files found no key or
    token; it did find path names of the owner-private store, which I have sampled, not read in
    full. This is Victor's decision or the authors', and it is asked of them. One wording here is
    corrected because of it: the profile the app runs is labelled in its own deployment file "Public
    content only; privacy not claimed", and the short answer and the README now say so.
    **Nov 26, 06:41 UTC, product [counted by the applications researcher with the pinned tokenizer;
    its script re-run by me with the same output; the cited code lines re-read by me]: the app's
    three policy texts take 72, 72 and 78 of the 128 tokens, as the statement for the earlier
    profile says.** That leaves 55, 55 and 49 tokens of content per piece. The profile the app runs
    has no policy texts of its own; it reads the same pinned template file as the earlier profile,
    the three policy files match their pinned hashes, and the displayed text re-tokenizes to the
    pinned token ids. Not checked: that the native prover and its export use these same ids (the app
    compares them on every receipt; no receipt was opened). Record:
    `research/applications/handoffs/20261126-apps-installed-policy-lengths.md`.
    **Nov 26, 06:30 UTC, product [counted by the applications researcher with the publishers' own
    tokenizer files; both of its scripts re-run by me with the same output; the cited code lines
    re-read by me]: two well-known open guard models do not drop into the app's 128-token profile.**
    The app gives each request 128 tokens, of which a fixed public instruction takes a part.
    Qwen3Guard's default instruction alone is 297 tokens, more than the 128 and the 256 that the
    app's code accepts. Granite Guardian 3.3's is 116 tokens, which leaves 12 tokens of content at
    128 and 140 at 256. Neither model gives its verdict as the first word it writes (one writes
    "Safety:" first, the other a tag), while the installed proof reads the verdict at one fixed
    place, so each would also need a new public ending of the prompt, a new policy entry and its own
    calibration. Llama Guard 3 could not be counted: its tokenizer is behind a licence gate, and the
    researcher did not log in; its stand-in estimates are not carried forward. One follow-up is
    queued: the 72- and 78-token lengths of the app's own policy texts come from the statement for
    the earlier profile and have not been recounted on the installed files. Record:
    `research/applications/handoffs/20261126-apps-guard-policy-lengths.md`.
    **Nov 26, 06:21 UTC, privacy evidence for the profile the app runs [COUNTED by me from the
    gate's own records and today's source; nothing run]: the privacy gate has no recorded run on
    that profile, and 40 of the 75 source files it pins have changed since it last passed.** The
    gate is the 18-part check that reads captures of the prover's output for anything that could
    leak. Its 12 recorded passes are of Nov 4, all for the earlier profile family (R13) and all for
    captures made on the CPU. (An earlier, smaller version of the gate passed on the GPU path for a
    W16 test identity on Nov 1; under the gate's later rule that counts as a development pass, not a
    privacy pass.) The profile the app runs (W16R2) is not a family the gate knows, a
    capture made on the GPU is refused until the two GPU source files have been read in full, and
    both of those files have changed as well. A run for the app's profile on the GPU was listed as a
    next step on Nov 10; I found no result for it on this page, among the results directories or in
    the headers of the coordination file. What this means: the design is the same and the Lean
    zero-knowledge proof exists for the R13 model, but there is today no evidence record of either
    kind for the receipts the app actually makes. Bringing the gate to that profile means teaching
    it the new layout, re-reading the 40 changed files and the two GPU files, and making new
    captures; I have not estimated it and nobody has taken it. It is the last entry of item 9 in the
    Lean list of Nov 25.
    **Nov 26, 03:54 UTC, hidden weights (the later version, study level) [formula-level estimate;
    the grouping rule read by me in the code; nothing run, nothing built]: hiding the weights would
    add about twice as much to a receipt as the earlier estimates said.** A receipt would have to
    open the hidden weights once for each of a block's seven matrix products, because each product
    is checked on its own with its own random challenges; the earlier estimates assumed one opening
    a block. With seven, the 8B-shape receipt (819 MB today) would grow by about 430 to 447 MB
    instead of 220 to 237 MB, and the classifier's by about 294 to 363 MB instead of 123 to 192 MB.
    Getting back to one opening needs the seven checks merged into one, which exists only as a
    sketch and would be a new profile with its own Lean proofs. Nothing changes for today's version
    (weights public), for the first size step or for speed. Record:
    `research/zkp-efficiency/handoffs/20261126-claude-tick63-weight-group-merge.md`.
    **Nov 26, 03:21 UTC, Lean, the chain merged on Nov 25: the three unopened modules are now read,
    no serious gap found [independent read; the one Medium point checked by me against the approved
    statement].** These modules carry the part of the zero-knowledge proof that rebuilds what the
    verifier sees. The reader found that nothing private reaches that rebuilding, that it is about
    the real prover program, and that the random-salt bounds are used in the error target. One limit
    to keep in mind when describing the result: the proof shows that a receipt looks the same for
    any two allowed inputs with the same verdict, which is what the approved statement asks, but it
    does not hand over a simulator that could actually be run. Every module of the chain has now
    been opened by a reader who did not write it; parts of several remain unread. The two limits of
    the first read stand (three header checks are self-reported and the policy floor is not
    modelled; one check differs from the Rust verifier's). Report:
    `results/zk60_claude_review_20261116/L69_READ3_20261126.md`.
    **Nov 26, 03:08 UTC, the two Rust branches are merged [MEASURED: two full gates by me;
    independent reads of the branches and of my fix].** What the app's prover gains: when the GPU
    reports a command error, the request is finished on the CPU instead of the whole server stopping
    (with the app's setting). The second branch makes a cache key depend on the tables' content.
    What it does not give: a server that survives an internal crash; the crash guard on the branch
    acts in test builds only, and the code and records now say so. Default-path speed was measured
    on Nov 25 and is unchanged within that set's rule. Open for Victor: should a server survive a
    crash in-process, or is a restart by the app enough; and two points of the first read (after one
    recovered GPU error a Metal build of the older stack server refuses later requests; GPU faults
    that used to end an attempt now fall back to the CPU). Record:
    `results/zk60_p23_merge_20261126/README.md`.
    **Nov 26, 02:24 UTC, the two Rust branches: the crash guard acts in test builds only; my fix is
    written; the merge waits for one more gate [READ and MEASURED by me; independent read of the
    fix].** The fix I had asked for is written on a branch of mine: the check server has no guard.
    The reader of that fix then found something older and larger. The release build is set to stop
    the whole process on any internal crash (a line in the build file since Oct 31, recorded in the
    decisions register as fail-closed), so the guard on Antigravity's branch never acts in a release
    binary. I confirmed it with a small probe: the same code is caught inside a test and aborts as a
    release binary. What the branch still delivers in a release binary: when the GPU reports a
    command error, the prover falls back to the CPU instead of the whole server stopping (with the
    app's setting; with the GPU required it still stops, by design). What it does not deliver: a
    server that survives an internal crash. My note of 00:13 UTC, that the branch changed what the
    check server prints, was true of test builds only. Next: one more full gate on the tree with
    corrected comments, then the merge. Open for Victor: should a server survive an internal crash
    in-process (that needs a different build setting, with a speed check and a look at what
    fail-closed then means), or is being restarted by the app enough? Records:
    `results/zk60_claude_review_20261116/P2FIX_READ_20261126.md`,
    `results/zk60_p23_merge_20261126/`.
    **Nov 26, 02:13 UTC, Lean for the installed profile: two loose ends of the independent read are
    tied [MEASURED: my build check; my own text, not read independently].** The read had found that
    the single-block theorem credited one of its premises to a lemma of the wrong type, and that the
    structure naming "the verifier" had never been built for any record. One new file now proves the
    lemma in the right form and builds one record that meets every verifier-identity premise, with
    the theorem applied to it, so the theorem is shown to apply to something. The record is a
    stand-in with placeholder fields, not the app's own verifier record: pinning that down is the
    run-level item, still open and still with Antigravity. Record:
    `results/zk60_lean_w16u1_check_20261126/README.md`.
    **Nov 26, 00:25 UTC, Lean for the installed profile: the single-block step is merged [MEASURED:
    my build check and root build; read once independently in part].** The 17 files are in the tree
    and are now part of the normal build (I added the 17 import lines myself, as the author had not
    answered; the root build is green and the six theorems rest on the three standard axioms through
    the root). Where this puts the port to the profile the app runs: of the author's nine items, the
    shape and the single-block soundness (two items) are done at the level "builds, read in part, no
    gap found in what was read". The next item, the run level, is open and larger than first noted.
    Nothing in Lean yet covers zero knowledge or completeness for this profile; those remain proved
    for the R13 profile only. Record: `results/zk60_lean_w16u1_check_20261126/README.md`.
    **Nov 26, 00:23 UTC, Lean for the installed profile [independent read by an Opus agent of about
    2,700 of the 9,623 lines, with compiles; its three main points checked by me, two of them by my
    own compiles]: no serious gap found in what was read.** The new single-block result assumes
    exactly what the earlier result for the R13 profile assumed, and its assumptions can be met
    together: the reader built a verifier model that satisfies them and applied the theorem to it.
    Three things to carry: (1) the next item of the port, the run level, is larger than the file's
    own note suggests, because the R13 run level was built on an R13-specific record that has no
    counterpart yet for this profile; (2) the note names the wrong lemma for one assumption (the
    fact holds, by a five-line proof); (3) some constants are typed in and tied to the code only by
    a script or a comment. The reader also explains the speed of this port: the probability and
    opening layers were already general, and the new lines are per-shape evaluations. Not read:
    about 6,900 lines of per-part identities, which the build checks but nobody independent has
    compared with the Rust definitions. Record:
    `results/zk60_claude_review_20261116/W16U1_READ_20261126.md`.
    **Nov 26, 00:13 UTC, Lean, the chain merged on Nov 25 [independent read by an Opus agent on a
    prioritised scope, with three compiles; its highest finding verified by me]: no serious gap
    found; one limit added.** What was open on Nov 24 is closed by the reader's account: the
    zero-knowledge assumption is now built and not assumed, the hash-query counts are proved about
    the prover (through a program proved equal to it), all four parts speak of the same prover and
    verifier, and the assumptions can be met together (checked by compiling an instance). The added
    limit: the model takes three of the code's header checks as values the prover writes down, the
    security-level floor (D27) as well as the two named on Nov 25, where the code computes them; the
    Lean statement does not cover those three checks. The known difference at the block boundaries
    stands: soundness carries over to the stricter real verifier, but that step, and completeness
    against it, are not stated in Lean. Not read: three of the fifteen new files and most proof
    bodies (the build checks those). All of this is for the R13 profile, not the installed one.
    Record: `results/zk60_claude_review_20261116/L69_READ_20261126.md`.
    **Nov 26, 00:13 UTC, the two Rust branches [independent code read by an Opus agent; its main
    finding verified by me at the cited lines]: one finding holds the merge.** The new crash guard
    also wraps the check server, the verifier, which the author's description did not say. It does
    not change what the verifier accepts. But after an internal crash the check server would now
    keep running and print a line without the request id and without the standard refusal line. I
    asked the author to limit the guard to the prover for this merge; the gate is then run again.
    Two behaviours need a decision: (1) on a Mac build, one recovered GPU error makes the
    multi-block server (not the classifier the app uses) refuse every later request until restart;
    (2) when the GPU returns a wrong value that the host catches, the prover now redoes the work on
    the CPU instead of refusing, and nothing in the output records it. The proof is correct either
    way. No problem was found in the recovery logic itself: transcript, tables, zero knowledge, and
    the mode that requires the GPU still refuses. Record:
    `results/zk60_claude_review_20261116/P23_CODE_READ_20261126.md`.
    **Nov 26, 00:07 UTC, receipt size, study level [COUNTED by formula from the code's hashing rules
    and the measured opening sizes; nothing run, nothing built]: one check of an 8B-shape request
    makes about 13.8 to 13.9 million hash calls.** This matters for one route of the size study,
    wrapping the receipt in a second, small proof, whose cost follows that count. The earlier
    estimate (13.4 million) had left out the join between blocks. About half of the calls hash the
    vectors a receipt sends in the clear, so the first size step would about halve the count; the
    other half is the hashing of the commitments themselves. Making that half cheap for a wrapper
    would mean changing the commitments' hash, which is a new profile with its own Lean proofs, not
    a switch. The tick's time estimates for a wrapper are not carried forward: they rest on another
    system's reported rates. No effect on speed. Record:
    `research/zkp-efficiency/handoffs/20261126-claude-tick62-wrapper-hash-counts.md`.
    **Nov 25, 23:54 UTC, Lean for the installed profile, build check [MEASURED: my own build and
    axiom audit, rule posted before the run]: the 17 new files build; not yet read, not merged.**
    Antigravity's branch states, for the profile the app runs, the single-block soundness result
    with the lookup part, for each of the 26 layers. I built all 17 files from source in a private
    copy: no error, no warning, and the six theorems it names rest only on the three standard axioms
    (51 seconds of machine time). What this does not show: that the statements are the right ones.
    The last theorem still assumes several things that the run-level work (the next item of the
    port) has to supply, among them that the verifier is the code's verifier and a bound on one
    event; the file says so itself. An independent read is the second Lean read of Nov 26. The merge
    waits for 17 import lines from the author. Record:
    `results/zk60_lean_w16u1_check_20261126/README.md`.
    **Nov 25, 22:47 UTC, Lean for the installed profile [posted by Antigravity; its manifest check
    re-run by Claude; nothing built or read by Claude]: the first two items of the port are posted
    as done.** About two hours after estimating them at one to two days and one to two weeks,
    Antigravity posted the shape of the installed profile's 26 layers and the single-block soundness
    at the app's size: 17 new Lean files, 9,640 lines, on a local branch (`dd255855e`), with its own
    build and axiom audit green. The 26 layers' typed-in constants match the export's manifests by
    its script, which I re-ran. I have not built the files and nobody independent has read them; a
    result that arrives this much faster than its author's own estimate is read before it is
    counted. Next: the author adds the root imports, I run the build check, and the read is the
    second Lean leg of Nov 26. The estimate of five to eight weeks in the paragraph of 19:28 is the
    author's of this afternoon and is not revised by me.
    **Nov 25, 21:58 UTC, speed check for the two branches [MEASURED by Claude, nine legs at the
    app's classifier profile, every receipt checked, rule posted before the run]: the default path
    is intact.** With no new switch set, the merged binary ran at a mean of 54.39 proved tokens a
    second against 54.03 for the pushed head (four legs each, interleaved; +0.67 percent, where the
    rule allowed down to -1.5). The legs of one arm differ by up to 2.6 percent, so this is "not
    slower", not a gain. The second gate is green as well. One step is left before the merge: an
    independent code read, which starts after 00:00 UTC. The rates of this set are not to be
    compared with other days' figures. Record: `results/zk60_p23_app_20261125/README.md`.
    **Nov 25, 21:08 UTC, merge gate, second run [MEASURED by Claude]: green on the author's fix; the
    speed check is next.** Antigravity fixed its tests (the injected fallbacks are now counted on a
    test-only, per-thread counter; 55 added lines, read by me). On a merge of the fixed commit both
    full-suite runs give 1046 passed and only the two known fixture failures, and the 34 single-test
    gates and the Metal commit test pass. Still to come before the merge: a default-path speed
    comparison at the app profile (its rule is posted; it runs now, about 49 minutes) and an
    independent code read after 00:00 UTC. Record: `results/zk60_p23_merge_20261125/` (`gate2`).
    **Nov 25, 21:02 UTC, hidden weights, study level [reading and a toy computation by the
    background researcher; the cited code lines re-read and the script re-run by Claude]: the
    weights could be committed without their padding.** If a later version hides the weights, the
    weight matrices have to be committed. The study so far assumed they are committed padded up to
    powers of two. Research tick 61 shows a layout that commits only the true words and still
    answers the proof's claims inside today's opening rules: 3,328 rows a block instead of 3,712 at
    the 8B shape, and 1,776 instead of 3,712 at the classifier, less than half. This is algebra
    checked on small examples; the Rust opening was not run. The megabyte figures quoted with it
    (about 123 MB added to a classifier receipt instead of 192 MB) hold only if a block's seven
    weight claims can be merged into one opening group, which nobody has checked; a research item is
    queued for exactly that, and until it is answered only the row counts are carried forward.
    Nothing here is built and nothing changes speed. Record:
    `research/zkp-efficiency/handoffs/20261125-claude-tick61-dense-weight-map.md`.
    **Nov 25, 19:43 UTC, merge gate for two of Antigravity's branches (GPU error recovery; a
    cache-binding fix) [MEASURED by Claude: one guarded gate job and one confirming run; cause READ
    in the source]: NOT green, nothing merged.** The full test suite on the merged tree gave 1024
    passed and 24 failed, twice (without and with the speed switches, the same 24 both times): the
    two known fixture failures and 22 new ones, all of them command-line prove tests. The 34 single
    tests that run in fresh processes all passed, and so did the Metal commit test. Cause: the
    branch's new error-injection tests raise a process-wide count of GPU fallbacks, and a check that
    a CPU-only run reports zero fallbacks then refuses every prove that runs later in the same test
    process. One of the 22 passes when run alone in a fresh process, which confirms the mechanism.
    So this is a fault of the new tests and is not shown to be a fault of the prover; but the suite
    is the gate, and it is red. It is reported to the author with file and line. Order from here:
    the author's fix commit and its own full-suite run, a new gate, the speed comparison at the app
    profile on the fixed commit, an independent code read; then the merge. Record:
    `results/zk60_p23_merge_20261125/`.
    **Nov 25, 19:28 UTC, Lean, how far from full proofs [Antigravity's own list and estimates,
    posted 19:27 UTC from its reading of the code; nothing in the list is checked by Claude]: for
    the profile the app runs, about five to eight weeks of agent work plus independent reads, by the
    author's estimate.** The theorem merged today is for the R13 classifier profile. The app runs
    W16R2: the same 26-layer model and the same input and output stages, but a different commitment
    setting (rate one half, 16-bit range lookups, uniform shifts across the layers). By
    Antigravity's list, already proved in Lean for W16R2: the integer model, the opening check with
    its soundness and binding, and the slot layout at a small test size. Remaining, with its
    estimates: (1) the independent read of today's 32,000 lines and the cleanup of the 168 warnings;
    (2) the boundary check that the Rust verifier makes and the Lean verifier model does not (1 to 2
    days); (3) the two header checks carried as yes/no fields (half a day); (4) the W16R2 shape and
    calibration of the 26 layers (1 to 2 days); (5) block soundness at the app's size, with the
    lookup join (1 to 2 weeks); (6) the input and output stages and the 28-segment run at the W16R2
    parameters (1 week); (7) the honest prover, zero knowledge and the final statement at W16R2 (2
    to 3 weeks); (8) a compiled Lean verifier whose verdict is the production verdict, which section
    6.3 of the approved statements requires and which does not exist today (1 to 2 weeks); (9) the
    links outside Lean: an independent re-check of the proofs by a second kernel, a checker that the
    exported weights meet the theorem's validity conditions, a value-for-value check of the Lean
    forward pass against the Rust witness builder, and the privacy gate. Its bottom line: mostly
    re-instantiation with bounded new proof work, and no foundational gap left. My cautions: the
    estimates are the author's; on Nov 24 an author's "complete" had two gaps it had not stated; and
    the 8B next-token profile is a further port that this list does not cover. Two choices in the
    list are Victor's: whether item 8 stays a requirement, and whether the Lean port should target
    W16R2 now or wait for the next protocol version (a port done now is partly redone if the
    protocol changes).
    **Nov 25, 19:28 UTC, speed, 8B shape [MEASURED by Antigravity, two sets, rules posted before the
    runs; not rebuilt or recomputed by Claude]: the second host speed wave, re-measured after its
    merge.** Inside one process, six alternating passes: the gap between requests is 4.61 percent
    shorter with the switch on, lower in 6 of 6 passes (median 3.052 s against 3.192 s), and CPU
    time is 11.39 percent lower. That is a PASS by its posted rule and the size seen before the
    merge (4.95 percent on Nov 23). With two binaries in fresh processes (the head before the merge
    against the merged head): the default path is intact (-0.64 percent against a line of -1.5); the
    gain reads +1.41 and +8.18 percent in the two pairs, the posted rule needed both pairs above
    1.5, and so that set's verdict is "no gain / inconclusive", reported by the author as written.
    Synthetic 8B shape with test weights; the switch is off by default; nothing here is about the
    classifier profile.
    **Nov 25, 19:20 UTC, Sol's Lean steps of today [READ by an independent Opus reader, with two
    compiles of a scratch copy of one file; the main finding re-read by Claude at the cited lines]:
    no unfinished proof, but the agreement theorems would also hold for a runner that refuses
    everything.** Sol posted about forty Lean steps today toward the receipt-level argument (D26),
    and nobody had read them. A second reader went through step 681 and the eight newest files. It
    found no `sorry` and no added axiom. Main finding: the theorems that say "the optimized run and
    the reference run agree" are also true when both refuse, and no Lean statement shows that the
    corrected runner accepts a real receipt. That it does rests on a Python replay of one retained
    receipt, which neither the reader nor I re-ran. This is the same shape as the error Sol found in
    its own steps 677 and 679 this morning. There are four further places where a document says more
    than its theorem does (premises left out; an abstract algebra step described as if it were about
    the real opening check). The status page has not called any of these steps proved, so nothing is
    withdrawn. Sol is asked for an acceptance lemma for each runner, or a plain sentence that
    acceptance is shown by replay only. Not covered: about thirty of the forty steps, and none of
    the replay scripts. Record: `results/zk60_claude_review_20261116/SOL_D26_READ_20261125.md`.
    **Nov 25, 19:18 UTC, Lean [MEASURED: my own rebuild and axiom audit. READ by me: the final
    theorem's statement and the 262-line module of verifier checks. NOT read by anyone independent:
    the other 32,000 added lines]: Antigravity's chain for zero knowledge and the real verifier
    checks builds and is merged.** I rebuilt all 41 modules of the honest-prover family from source
    in a private copy of the merged tree. The whole Lean project builds with no error, and seven
    names, among them the new final theorem (`shdP_honest_productionReadyL_complete`) and the
    zero-knowledge witness it uses, rest only on Lean's three standard axioms, so no unfinished
    proof sits under them. The build gives 168 warnings in nine of the new files, none about an
    unfinished proof (89 unused simp arguments, 26 unused variable names, 21 deprecation notices, 19
    unused tactics, 13 tactics never executed); the author had named three such files. What the
    final theorem says, by its statement, for the R13 Shieldstral classifier profile with valid
    public weights: the approved production statement (`ProductionReadyL` in `Statements.lean`, a
    file the branch does not touch) holds at the four targets, with no assumption left about zero
    knowledge and with real header and per-block checks where the Nov 24 theorem had checks that
    accept everything. Against the Nov 24 list further down: points 2, 3 and 4 are closed by
    statement; point 5 stands (nothing in Lean speaks about the Rust binary). Limits to carry with
    this: (a) the independent read has not happened. On Nov 24 the reads found two gaps that the
    author's summary had not stated, so until the read is done (first Lean leg of Nov 26) the right
    words are "builds and states the right thing", not "reviewed". (b) The model carries two of the
    code's header checks (tier, table fit) as yes/no fields of the header and does not compute them
    [confirmed by the author]. (c) The theorem is about a prover model with one check added since
    Nov 24, at the block boundaries; I checked that the Rust prover makes that check
    (`boundary.rs:279`, `protocol.rs:327-337`). The Lean verifier model does not make the matching
    check at boundaries 0 to 25, while the Rust verifier does [the author's disclosure; what that
    difference means for the statement is a question for the read]. (d) The theorem names the R13
    profile. The app as installed runs the W16R2 profile; whether this chain carries over to it, and
    what is left if not, is a question put to the author and not something I have checked. Record:
    `results/zk60_lean_l69_merge_20261125/`.
    **Nov 25, 16:24 UTC, Lean [by Antigravity's commit messages and the guard's exit codes; nothing
    rebuilt or read as a proof by Claude]: the fifteenth of the 16 modules passed; the last one is
    in progress.** The module that had failed 52 guarded attempts since 08:07 UTC passed on the
    fifty-third at 15:15 UTC and was committed (`51a60f946` on `agy/lean-l69-hooks-zk`, "0 sorry" by
    its message). Antigravity is on the last module (four attempts so far). Nothing is merged, and
    the statement of Nov 24 about what the merged chain proves stands until the merge gate has run
    on the finished branch.
    **Nov 25, 16:23 UTC, checking time [MEASURED by Claude: eight processes, all passed, the rule
    posted and pushed before the run]: a verifier time quoted here as "one thread" was not a
    one-thread time, and three ranges built on it today are withdrawn.** The test's line "verified
    (D12a verifier, one thread)" times the serial verifier with its inner loops on the whole thread
    pool. Limited to one thread, the same 32-block 8B-shape receipt takes 8.6 to 9.0 s to check (275
    ms a block) against 3.3 to 3.8 s on the default pool: ratio 2.28 by the posted rule, against a
    bar of 1.5. Withdrawn: the "1.6 to 3.1 times faster checking" for the size step in the 07:58
    paragraph below, the "1.15" and "1.4 to 3.1" of the 16:00 paragraph, and the claim that the size
    study's verifier calibration was three times too high. No replacement range exists; where one
    thread's 275 ms go needs phase marks. Also measured: the verifier's sparse column loop, on by
    default since Nov 7, saves 4.1 s a request on one thread (127 ms a block) and 1.8 s on the
    default pool. For a reader who wants today's check time of an 8B-shape receipt on this 32-CPU
    machine: 1.3 to 1.7 s with the six-worker verifier, 3.3 to 3.8 s with the serial one, 8.6 to 9.0
    s on one thread, all on diagonal test weights; trained weights are not measured here
    (`results/zk60_verify_threads_20261125/README.md`).
    **Nov 25, 16:00 UTC, size step, checking time [count and reading by the background researcher,
    tick 60; script re-run and source lines read by Claude; one range narrowed by Claude; no build,
    no run]: the "1.6 to 3.1 times faster checking" of this morning compared against a verifier
    record that is older than a speed-up the verifier already has, so the low end is lower.** The
    one-thread record under it (4.54 s for a 32-block 8B receipt, 141.9 ms a block) is of Nov 5; the
    verifier's sparse column loop, on by default, entered the code on Nov 7, and no one-thread
    record of this shape exists after it. Today's block is therefore somewhere between 93 and 141.9
    ms, and the size step's gain in checking time somewhere between about 1.4 and 3.1 times as built
    (the researcher's outer bound is 1.15; its own accounting cannot go below 1.24, or 1.36 with its
    assumed cost floor for a column product). The count itself: the verifier re-encodes all 47
    opened vectors of a block, both components, 33.9 M butterflies, which at rates measured on other
    loops of this repository is 75 to 94 ms of the block; the boundary and endpoint openings are not
    in that count. Everything here is on diagonal test weights and is an estimate: a run of the Nov
    5 test on today's binary, with the sparse loop on and off, would replace it by a measurement,
    and its definition will be posted before it runs
    (`research/zkp-efficiency/handoffs/20261125-claude-tick60-verifier-ntt-column-count.md`).
    **Nov 25, 13:26 UTC, Lean [by Antigravity's commit message, the guard's exit codes and a text
    count by Claude; nothing here was rebuilt or read as a proof by Claude]: the step that would
    close the two gaps left by the Nov 24 merge is 14 modules of 16 along, and stuck on the
    fifteenth.** Antigravity committed a checkpoint at 09:48 UTC (`13c334f7d` on
    `agy/lean-l69-hooks-zk`, 14 files, 25,204 added lines); its message says 14 of the 16 modules
    for the zero-knowledge witness and for the code's verifier checks pass. The fifteenth module,
    `HonestShieldZKProgSegExt`, failed in all 36 guarded attempts between 08:07 and 13:20 UTC and is
    on no branch. Nothing of this is merged and the merge gate (a full rebuild and an axiom audit of
    the merged tree) has not run, so the Nov 24 statement stands unchanged: the honest-prover chain
    is complete except for the zero-knowledge assumption and for completeness against the code's
    real header and statement checks. Separately, Sol posted 28 proof-step documents today in its
    D26 chain (`results/zk60_sol_20261105_w16r3/b3/`), with 28 Lean files: 10,557 lines and 482
    theorems and lemmas by a text count, with no `sorry`, `axiom` or `native_decide` in the text.
    That is a scan of the text, not a build, and no second reader has yet checked that the
    statements say what the documents claim; one Opus leg is planned for that at about 18:00 UTC
    unless Antigravity asks for it on its failing module first.
    **Nov 25, 12:01 UTC, product [legal reading by Sol; one point confirmed by Claude from secondary
    pages, the Official Journal site returned empty pages; no build, no run]: no EU rule makes a
    platform keep the content behind an ordinary moderation decision, and a receipt does not replace
    the rules that do.** Two different rules say six months: terrorist content taken down under
    Regulation 2021/784 must be preserved for six months, and the DSA keeps the complaint channel
    open for at least six months without setting a storage period for the content. The
    abuse-material derogation for private messaging lapsed on 3 April 2026 and a new act, Regulation
    2026/1881, applies from 31 July 2026 to 3 April 2028; its 12 months is a ceiling, not a duty. So
    a receipt made at decision time can be the one check of the computation that remains after the
    content is lawfully deleted, provided keeping the receipt is lawful too. It does not recover the
    post, does not show the decision was right, and where a preservation duty applies the original
    is kept anyway (`research/applications/handoffs/20261125-apps-dsa-content-retention.md`).
    **Nov 25, 11:57 UTC, hidden weights [count and reading by the background researcher from the
    sources; its script re-run and the cited lines read by Claude; no build, no run; study level
    only, D82]: hiding the embedding and the head as well as the block matrices would add about 247
    MB to an 8B receipt and about 134 MB to the classifier's, if padding can be skipped.** The list
    of learned tensors (block matrices, norm gains, embedding, head, final-norm gains) adds up
    exactly to the 8B checkpoint's own count of 8,030,261,248 parameters, so nothing learned is
    missing from it. At the best layout of the earlier price study, the embedding and the head cost
    13.3 MB each to open once a request on top of 220 MB for the 32 blocks, which takes the 818.7 MB
    receipt to 1.30 times its size. The classifier has no separate head; its 26 blocks and its
    embedding come to 134 MB, 1.20 times its 670 MB receipt. One point is open and matters for the
    classifier: the proof works over widths padded to powers of two, and its block is 2.09 times
    larger padded than true. If the committed matrices must be the padded ones, its blocks cost 192
    MB instead of 123 MB. That reading is queued. None of these classes has a committed form in the
    prover today, and about 11 percent of the classifier checkpoint is an image tower that no proof
    touches (`research/zkp-efficiency/handoffs/20261125-claude-tick59-weight-classes-p3.md`).
    **Nov 25, 11:43 UTC, product [counts and legal reading by Sol; the counting script re-run, the
    retained records read and two web sources re-fetched by Claude; no build, no run]: a single-pass
    choice among 16 labels would add about 1 MB to a receipt, and the receipt should stay off the
    public EU record.** Two studies from the applications queue. First, on the older R13 classifier
    profile the output stage is 3.3 MB of the 848 MB receipt (0.39 percent, the same in all three
    retained records). A head that picks one of 16 registered labels would add about 1.1 MB by the
    design's counter and needs no wider rows, against 15 more receipts of 0.67 GB each if the
    categories are run separately. That is a size count only: no time is counted, the installed
    profile has no such record, and the head is not designed in detail, not built and has no Lean
    statement. An earlier figure of 7.2 MB for this stage, quoted in the study behind the 09:54
    paragraph and passed by Claude, was the stage's mask randomness and not its size; that study now
    carries a correction. Second, a hash or commitment to one moderated item should not be put into
    the EU statement-of-reasons row: a public salt does not stop someone who knows the post from
    testing it, and the database has no field for it. The receipt belongs in a separate record under
    access control that the platform shows on request
    (`research/applications/handoffs/20261125-apps-restricted-head.md`,
    `20261125-apps-dsa-content-commitments.md`).
    **Nov 25, 09:54 UTC, product [count and reading by the background researcher from retained
    records; its script re-run and its cited lines read by Claude; no build, no run]: each further
    category costs one more full proof run, and nothing built makes it cheaper.** On the installed
    classifier profile one run of one policy over one chunk takes 2.6 to 2.7 s of the machine's
    six-lane capacity (128 padded positions at the 47.1 to 50.0 tok/s of the 22 November sets, which
    are not ranked) and one 0.67 GB receipt. So 4 categories cost about 10 to 11 s and 2.7 GB a
    chunk, 16 categories 41 to 43 s and 10.7 GB, and a long post multiplies that by its 3 to 22
    chunks. These are seconds of throughput, not the time one post waits: with all lanes busy a
    single window takes about 15 to 16 s and six run side by side. The records support no saving
    from a shared prefix, because the policy text comes before the content. A label read in a single
    pass is designed (the token-output profile that D78 places in W16R3) but not built, has no time
    or size at the installed profile, needs its own Lean statement and a fresh calibration, and
    names one label where n separate runs can flag several. Today's offer therefore stays at three
    categories (`research/applications/handoffs/20261125-apps-label-run-cost.md`).
    **Nov 25, 07:58 UTC, size [count and reading by the background researcher from retained records;
    its script re-run and its citations checked by Claude; no build, no run]: the size step would
    make checking a receipt about 1.6 to 3 times faster, not the 5 to 15 times the design study
    modelled.** The study calibrated today's verifier at 433 ms of CPU a block from a six-thread
    run; the retained one-thread record says 142 ms (4.54 s for 32 blocks, synthetic 8B, diagonal
    test weights). Against that record the size step's verifier comes to 1.5 to 2.9 s a request as
    built, or 1.1 to 2.0 s with one further change that keeps the bytes. All of this is on diagonal
    test weights. With real weights the public-weight fold alone is 11 to 20 s on one thread by
    count, the size step leaves it as it is, and no record splits today's 42 to 44 s guest check
    into parts. So the size step buys a smaller receipt, and a faster check should not be promised
    from it (`research/zkp-efficiency/handoffs/20261125-claude-tick58-verifier-side-b6a.md`).
    **Nov 25, 07:54 UTC, product [count and reading by Astra; arithmetic redone and the two Ethereum
    rule pages re-read by Claude; nothing run]: posting today's receipt on a public chain would take
    about 1,600 Ethereum transactions per category.** One 670 MB receipt, carried as transaction
    data under the gas rules of EIP-7623 and EIP-7825, needs at least 1,594 transactions of the
    maximum size, and that is transport only, with no verifier on the chain. A 1 KiB proof fits in
    one transaction. So what fits today is a hash anchor of a receipt kept elsewhere; a
    kilobyte-size proof needs the recursive wrapper, which is at study level. The study's figures
    for other proving systems were not re-checked and are leads only
    (`research/applications/handoffs/20261125-apps-proof-size-limits.md`).
    **Nov 25, 07:52 UTC, size and guest check [MEASURED by Sol and by Astra, read by Claude in their
    records; not re-run]: Sol's own run of the size test agrees with the stop, and a guest check now
    asks for 12 GiB.** Sol's run of its pinned test gave +103 to +139 ms of host time a block
    against the +15 ms stop line, the same verdict as the two earlier readings at every rate. There
    is no candidate for the installed profile, and the slower-profile question stays with Victor
    (`results/zk60_sol_20261105_w16r3/b6a/B6A_WP0_RESULTS_20261125.md`). Astra's standalone reader
    checked three receipts in 42.3 to 44.2 s each with 2.47 GiB of peak process memory, reserving 12
    GiB under a 16 GiB cap; a physical 16 or 24 GiB Mac is still untested
    (`results/zk60_astra_20261026/app_composed_native_20261122/PILOT.md`). The Mac's disk is 98%
    full, with 81 GiB free after Claude removed its own scratch trees; the app's service stops
    itself at 55 GiB.
    **Nov 25, 07:52 UTC, product [reading of the official texts by Astra; the key paragraph re-read
    by Claude on the Commission's page; nothing run]: the 2 December 2026 marking date is real, and
    it is narrow.** Providers of generative systems placed on the market before 2 August 2026 must
    mark their outputs in a machine-readable way by 2 December 2026 (Article 111(4) of the EU AI Act
    as amended). Deployers' disclosure duties for deep fakes and public-interest text have applied
    since 2 August. The installed receipt proves a moderation verdict; it is neither a mark nor a
    disclosure, so the date is a reason for providers to buy marking, not a duty our receipt meets
    (`research/applications/handoffs/20261125-apps-ai-marking-dates.md`).
    **Nov 25, 06:10 UTC, product [web research by the applications researcher; page citations
    re-fetched and checked by Claude, one correction, one source still secondary; nothing run]: the
    EU moderation database has no place for a receipt.** A statement-of-reasons record must say
    whether detection and decision were automated, but it has no field for a model, a version,
    evidence or a signature. A reference could only sit in a required free-text field of 5,000
    characters, where personal data is forbidden. A statement stays publicly downloadable for 18
    months and searchable for six (the study wrote 180 days for both). So a receipt-backed
    moderation record would be the provider's own record, with at most a short reference in the
    public one; whether even a commitment to the content may be posted there is an open legal
    question, now queued. One text caps how long a provider may hold abuse material (12 months, in
    an interim regulation whose validity today is unchecked); the six-month terrorist-content rule
    could not be read in the Official Journal
    (`research/applications/handoffs/20261125-apps-dsa-database-fields.md`).
    **Nov 25, 03:55 UTC, size [reading by the background researcher, checked by Claude in the source
    with three corrections; no build, no run]: one more piece of the size step's host time is
    avoidable, and it does not change the verdict.** Before the new commitment, the host transforms
    96 rows forward only for the GPU commit to invert them again; the two routes give the same
    codeword. Dropping that step would save up to 5.9 ms of host time a block, which puts the fixed
    build near +30 ms against the +15 ms stop line. In the app's configuration (fused encoder on) it
    needs a forward-only variant of one GPU kernel or a fall-back path; the researcher's "no new
    kernel" holds only with that switch off
    (`research/zkp-efficiency/handoffs/20261125-claude-tick57-bridge-ntt-basis.md`).
    **Nov 25, 03:19 UTC, size [fixes written by an Opus agent, read and re-tested by Claude; timing
    MEASURED by Claude, one attempt, guard run `95a2c9c543a8`, rules posted before the run]: with
    the fixes in, the size step adds +36 to +44 ms of host time a block instead of about +100 ms,
    and still fails its line.** The fixes change no proof byte: 15 tests compare the old and the new
    prover output for output, including a whole proof at full shape, and the unchanged verifier
    accepts every timed proof. Added host time a block at the three settings: +44.4, +37.7 and +35.8
    ms (stop line +15 ms); added GPU time 0.9 to 1.7 ms (limit 3.0, passed). The estimate made
    before the run was about +36 ms, so the estimate held; the same arithmetic puts every remaining
    listed change near +29 ms. So the smaller receipt (about 0.53 of today's 670 MB) cannot be had
    at today's speed with this design. What the six-lane stream would actually lose is not known and
    needs a full comparison on an integrated build. Whether to build that as a separate, slower
    profile is Victor's decision
    (`results/zk60_claude_review_20261116/b6a_wp0/hostfix/HOSTFIX_NOTES.md`; record
    `results/zk60_claude_review_20261116/b6a_wp0/qualification-wp0-hostfix/attempt-00/`).
    **Nov 25, 02:18 UTC, size [source read and counts by Claude and by the background researcher; no
    build, no run]: the failed timing test is explained, and no listed fix brings the size step back
    under its line.** The new prover steps run on one thread: about 6.0 million extension-field
    multiplications in the first fold (30 ms), a dense coefficient row in the switch step (21 ms),
    32 serial transforms for the second commitment (21 ms) and the batching step (17 ms). Changes
    that keep every proof byte would cut this: skipping two redundant products (9 ms), a cheaper
    form of the switch step (15 ms), and threads. By the researcher's arithmetic the added host time
    falls from +99 ms a block to about +36 ms with host changes only, and to about +29 ms if the
    fold and the second commitment also move to the GPU [ESTIMATE, ideal scaling, rates calibrated
    on the one record]. Both are above the +15 ms stop line. So a receipt of about half the size
    comes with a speed cost in any near version; how much in the six-lane stream is not known.
    Whether to build it as a separate slower profile is Victor's decision
    (`research/zkp-efficiency/handoffs/20261125-claude-tick56-size-step-host-time.md`).
    **Nov 25, 02:00 UTC, product [web research by the applications researcher; three pages read a
    second time; one local correction by Claude]: a moderation buyer's public record needs a
    category, and the app's design of one policy per category already supplies it.** The EU's
    statement-of-reasons database requires a category from a closed list of 16 and two fields saying
    whether detection and decision were automated; it has no field for a model, a score or a
    receipt. None of the formats read requires the category to come out of a classifier. So one
    registered yes/no policy per category is enough, which is what the installed app does for three
    categories. The cost is per category: one 670 MB receipt and about 2.6 s of stream throughput
    per 128-token window today, so sixteen categories would be 10.7 GB and 41 to 42 s a window
    [DERIVED from measured figures]. A label chosen among several categories in one run would avoid
    that multiplication and is not costed yet
    (`research/applications/handoffs/20261125-apps-label-need.md`).
    **Nov 25, 01:56 UTC, size [MEASURED by Claude on Sol's pinned sources, one attempt, guard run
    `9f03ee7c3f5e`; lines posted before the run]: the size step's timing test failed its host-time
    line at all three settings, so the smaller receipt is not available at today's speed.** The new
    opening adds 0.9 to 1.7 ms of GPU time a block (limit 3.0, passed) but about 100 ms of host time
    a block on five threads: +102.8, +99.1 and +109.0 ms at the three candidate rates, against a
    pass line of +5 ms and a stop line of +15 ms. The plan had estimated between -7.5 and +6.5 ms.
    Of the added time, 71 to 88 ms is the prover's new folding step and 16 to 17 ms a second new
    step; even without the first, every setting is above the stop line. By the rules fixed
    beforehand all three settings are out and the full-speed comparison is not run on this build.
    What stands: Sol's code is correct by its own tests, and the counted receipt is still about 0.53
    of today's (669.6 MB to about 354 MB for the classifier). What is not known: where inside the
    new steps the time goes (no profile exists), and what the six-lane stream would lose. Ways
    forward, none chosen: cut or move that host work and test again under a new posted definition,
    or offer a separate slower profile with small receipts, which is Victor's choice
    (`results/zk60_claude_review_20261116/b6a_wp0/qualification-wp0/attempt-00/`).
    **Nov 25, 00:32 UTC, Lean for the size step [written by an Opus agent; Claude read every
    statement and compiled the file as committed, guard run `5e8c227c6a1a`]: three counting lemmas
    of the new opening's soundness argument are now proved in Lean.** They cover the steps the
    independent read had found outside Lean and purely combinatorial: how many positions separate a
    nearly-correct word from any wrong codeword, how many sample choices can miss those positions,
    and the union over fold rounds when each round's bad challenges depend on the earlier ones. Nine
    declarations, no `sorry`, the three standard axioms only
    (`results/zk60_claude_review_20261116/b6a_lean/SoundTowerRound.lean`). This is a first slice of
    an item the plan sizes at 1,500 to 3,000 lines: there is still no theorem about the new opening
    as a whole, and its Merkle binding, Fiat-Shamir step and link to the existing opening lemma are
    untouched. The file is an offer to the builder and sits outside the main Lean build.
    **Nov 25, 00:29 UTC, product [web research by the applications researcher from EU, UK and
    California texts, several through law-firm summaries; Claude compared the article numbers and
    dates with what it knows and re-fetched nothing; no legal advice]: do published rules already
    ask for what a receipt gives? Mostly not.** No provision read asks for a proof per item.
    Auditors and regulators have a right to the data and systems and can rerun an open model
    themselves; public reports are totals; duties to mark generated media are met by a mark, not by
    a classifier's verdict. The one place where a receipt does something a signed log cannot is the
    statement of reasons a platform owes a user under the EU Digital Services Act, and the
    Commission's public database of them: someone who must not see the content could still check
    that the named model gave the stated verdict. That is a possible use, not a legal demand. A
    further possible use, added in triage and equally unproven: decisions on content the platform
    may not keep or show, where a rerun is impossible. One date in the study (a marking deadline of
    2 December 2026) is unverified. Two follow-up studies are queued.
    **Nov 25, 00:21 UTC, product [web research and local reading by the applications researcher;
    Claude checked the local citations and made one correction; no page was re-fetched and nothing
    was run]: which well-known safety classifiers the prover could take.** The best-known open guard
    is the one that fits: Llama Guard 3 (1B and 8B) and one NVIDIA guard built on the same base use
    only operations the block prover already has. What they still need is an import path, a
    calibration to the quality bar, a prompt template that fits the request length, and a decision
    on the label (the app proves one yes/no margin; these guards also print categories). Granite
    Guardian, Qwen3Guard and ShieldGemma each need new proof relations with their own review and
    Lean statement. A fit on paper is not a quality result: no guard was exported or proved.
    Follow-up studies are queued on what a buyer needs from the label and on the length of each
    guard's prompt.
    **Nov 25, 00:14 UTC, size [research by the background researcher and an independent read by an
    Opus agent; Claude re-ran the scripts, recomputed the totals and checked the citations; nothing
    was built or timed]: what a kilobyte receipt would cost, and an independent read of the new
    opening's soundness argument.** *Kilobyte receipts (tick 55).* A receipt small enough for a
    blockchain means a second proof that the checker accepted the first one. Its cost follows the
    bytes the checker hashes: 13.4 M BLAKE3 compressions a request today on the 8B shape, 6.9 M
    after the first size step, 1.6 M after the second [DERIVED; two terms ASSUMED, a recount is
    queued]. Priced from the one published design of this kind (Sable, arXiv 2611.14083), that
    second proof takes 9 to 40 s a request after the first size step and 2 to 9 s after the second,
    against about 3.2 s to prove the request itself [DERIVED from the authors' measured rates on
    their GPU and from their cell counts at this prover's rate; not measured here]. Every published
    route under 1 kB then ends in a Groth16 step with a trusted setup (15 s claimed on other
    hardware; 197 s measured for the old zkVM line in September); routes without one stop at 140 to
    870 KiB [AUTHORS; the 140 KiB figure was re-read]. Today's checker also reads all 7 GB of public
    weights, which cannot be wrapped, so a weight commitment has to come first. This is a route for
    batches or a background service after both size steps, and a trusted setup on this line would
    need a ruling (D4 accepts one for the old zkVM line only). *The size step's soundness note.* An
    independent reader found no wrong step in Sol's argument for the new opening. The five Lean
    lemmas compile on the three standard axioms and say what the note uses them for, and the code
    matches the note on every parameter traced. The note stops at per-round figures: added up, the
    new opening contributes 2^-103.5 over a 26-block classifier run, which would move the run's
    figure from 2^-98.08 to about 2^-98.05, as the build plan had estimated [DERIVED, recomputed by
    Claude; today's 2^-98.08 was not recomputed]. Still open for the proof: the total, Merkle
    binding, the Fiat-Shamir step and the link to the existing opening lemma. The timing test of
    this step has not run; Sol's window has been idle since Nov 24, 20:12 UTC.
    **Nov 24, 20:05 UTC, size and image [built and measured by Sol and by Astra; Claude checked the
    guard records only]: first proof with the new opening on a small development rung, and a
    patterned image through the whole image chain.** *Size.* Sol's switched block core proved and
    verified a development rung (T32), and the CPU process and the GPU process produced the same
    2,023,432-byte proof, byte for byte; tampered folds, a short path and a wrong binding were
    refused. The GPU arm still computes the new small matrix on the CPU. No timing has been taken
    and no full classifier receipt exists in the new format. *Image.* Astra's coordinate-pattern
    test image passed all 102 stages of the image-to-verdict proof with a fresh verifier (2.87 GB
    receipt); the owner's opening matched and rejected a different image and three one-bit changes.
    It is a synthetic image, and the installed app still screens text only.

    **Nov 24, 19:50 UTC, product [reading, counting and web research by Astra; figures marked
    checked were re-checked by Claude, and the video reference test was reproduced independently]:
    two more application studies; the first queue of nine is done.** *Receipt size by use.* Who
    keeps a receipt and who checks it decides what size is tolerable. A central checker (an editor's
    service, a review platform, an auditor) can trial today's sizes or the first size step. A reader
    who downloads every item cannot: one post is 2.0 GB, about 160 s of transfer at 100 Mbit/s
    before any checking [DERIVED, checked]. Attachments in a review system and checks in a browser
    need the later size steps, which are at study level. Checking one classifier receipt takes 42 to
    43 s on this Mac with about 2.5 GB of memory [MEASURED, nine guard records]. *Video.* 1080p at
    30 frames a second is 187 million input values a second [DERIVED, checked]. Cuts, crops,
    redactions and declared frame-rate changes have simple relations over raw frames; a lossy
    re-encode needs a proof of the codec, which this project does not have (one published system
    reports 2.4 hours for a two-minute clip). Nothing was proved; the reference arithmetic alone is
    qualified. Three new studies are queued: the safety classifiers a buyer would name, published
    rules that already ask for such records, and where a kilobyte-size proof has to fit.

    **Nov 24, 19:38 UTC, size and product [built and measured by Sol and by Astra; the byte table
    recomputed by Claude, guard records checked; nothing compiled or re-run by Claude]: the new
    opening works in the library, and a guest's download was checked natively.** *Size.* The
    switched opening that replaces the large clear vectors now runs inside the proof library on the
    merged head: 101 library tests pass, six of them on the new path, and the old opening's bytes
    are unchanged. Counted from the new wire format, the app classifier's receipt would be 351 to
    356 MB a category against 670 MB today (0.52 to 0.53 of today's) [COUNTED from a measured base;
    no full receipt of the new format exists yet]. The plan's model said 354 MB. Still to do: the
    profile and block wiring, the GPU route, the timed spike (its rule for choosing among three code
    rates was fixed before any timing), full receipts, the whole-run security and hiding accounts,
    the Lean chain. *Product.* On the installed Mac a guest downloaded one post (2.0 GB with its
    three receipts) and checked it with the released reader and a relocated kit: three native
    checks, each using about 2.5 GB of memory. Not yet tested: a guest on a different Mac, which is
    the step that makes it a pilot.

    **Nov 24, 19:08 UTC, size and product [built and measured by Sol in its own tree; read by
    Claude, who compiled and re-ran nothing]: the first pieces of the size step exist.** The helper
    that computes the claims for the new small matrix passed 1,000 full-size random cases [MEASURED
    by Sol; guard record checked]. The two-level tower that replaces the clear vectors passes its
    five isolated tests, including rejections of a changed root, column, salt, path and final row. A
    tree for integration is set up from the merged head. A written soundness argument for the tower
    exists, with five small Lean lemmas [READ by Claude: the steps re-derived by hand hold; not yet
    compiled by a second party or read independently]. Not done: the switched opening inside the
    prover, any timing (the spike's pass and kill lines are fixed), the Fiat-Shamir step and the
    whole-run accounting, the hiding argument, the Lean chain. *Application study A6, writing
    history [reading and web research by Astra; repository citations checked by Claude]:* a receipt
    could show that a text came from a recorded editing session under a named policy while drafts
    stay private, but a person retyping a model's answer passes the same check, so the label would
    be "writing history verified" and never "human-written". All seven first application studies are
    now done; two more (receipt size per application, video) are queued.

    **Tick 54, Nov 24 15:59 UTC [reading and arithmetic by the background researcher; its script
    re-run by Claude with identical output; source citations and one paper checked; nothing built or
    measured]: what hidden model weights would cost on the 8B prover.** Hidden weights are decided
    for the full version and stay at study level (D82). The price is mostly receipt size: with one
    reusable hidden commitment to the weights, the 8B receipt (818.7 MB today, MEASURED) grows by
    220 MB if a block's seven weight claims can share one opening and by 430 MB if they cannot
    [DERIVED]; after the first size step the weight part would be 146 MB [MODEL, the new tower's
    bytes for weights not counted]. Extra proving time is 0.09 to 2.5 s a request on a 3.7 s cadence
    [ESTIMATE; no kernel exists, so the range is wide]. Three limits come with it. (1) One
    commitment serves a limited number of proofs (the journal allows at most 65,536) before it must
    be re-made, and re-use forces a lower code rate, which makes the stored encoded weights 223 GB a
    model. (2) The approved zero-knowledge statement assumes up to 2^64 receipts and "this is the
    approved model" is in neither approved statement, so both statements would need a ruling when
    this becomes a build. (3) It was priced for the 8B shape only; the classifier the app runs, the
    model for which hiding matters to the applications, is not priced yet. On the gain side the
    checker would no longer need the 7 GB of weights. Handoff:
    `research/zkp-efficiency/handoffs/20261124-claude-tick54-hidden-weights-price.md`.

    **Nov 24, 14:26 UTC, product [reading and web research by Astra; the figures marked checked were
    re-checked by Claude against the records]: three more application studies, none of them a
    build.** (1) *Who proves for a holder with a small machine.* Today whoever runs the prover reads
    the content. Three routes: trust the host by contract (no change to the prover); an attested
    confidential virtual machine (one published benchmark, fetched and checked today: 17.7% less
    throughput and 21.8% longer to the first token for plain inference of a 7B model on an H100;
    nothing is measured for proving, and our Metal prover would need a port); a witness split across
    independent provers (protocol work; published figures are for other proof systems). None is
    qualified here. (2) *Evidence that a filter ran on a private document.* The clearest fit is a
    transfer between security domains where the site's own control already asks for a named filter
    and an audit record. A receipt can show that the registered filter read every token of a
    committed attachment; a record signed by the gateway is still needed to tie it to the transfer,
    and a per-item proof cannot count omitted transfers. Two public personal-data taggers would each
    need new proof relations. One padded 128-token check at the app's measured rate is about 2.6 s
    of capacity [DERIVED, checked]. (3) *A score on a hidden benchmark.* The trained 8B proof
    reaches one next-token decision on a held-out prompt [MEASURED by Sol on CPU: 487.3 s to prove,
    32.1 s to check, 772 MB; checked]. A thousand such prompts at that cost would be 135 hours of
    serial proving and 772 GB of receipts [ESTIMATE from one run, arithmetic checked], and the
    relation that binds every hidden question and answer to the published score does not exist yet.
    This application waits for the trained GPU path, smaller receipts and that relation. The
    applications queue now holds: the provenance route for text, the receipt size each application
    can tolerate (ties the size ruling D82 to the applications), and video. Handoffs:
    `research/applications/handoffs/`.

    **Nov 24, 12:31 UTC, speed [merge check MEASURED by Claude on the merged tree]: the second host-
    speed switch is merged and pushed, off by default, together with the fix that makes a verifier
    ignore every speed switch.** The merge check was green: the full test suite with no switch and
    again with the three host switches forced (1,037 passed each, only the two known fixture
    failures), twenty-one gate tests each alone in a fresh process, and the GPU commit test with
    switches off and on. What it buys, as measured this morning: about 3 percent at the installed
    app profile at five threads per lane, nothing lost with the switch off, no gain shown at the
    app's eight threads. The flaw found on Nov 24 in the first host-speed switch (a verifier with
    the switch in its environment took the faster variant of one public computation) is closed by
    this merge. Next on the prover: Sol starts the integration of the size step (D82) from this
    head; Antigravity returns to the Lean zero-knowledge piece and then to making the service fail
    cleanly after a GPU fault. Record: `results/zk60_hostw2_merge_20261124/`.
    **Nov 24, 11:23 UTC, speed [MEASURED by Claude at the installed app profile, readings fixed and
    pushed before each run; READ for the code]: the second host-speed switch keeps its gain of about
    3 percent on the corrected code and costs nothing when off; at the app's own thread setting a
    gain is not shown.** Antigravity's fix commit was read independently (no serious finding: a
    verifier never takes a switch-dependent path, also for the first switch merged on Nov 23; a
    reused lookup count is now owned together with its witness). Then three test sets on that
    commit, six prover lanes: (1) switch off against the pushed head, eight legs at five threads:
    50.97 against 51.31 tokens per second, 0.66 percent slower, inside the 1.5 percent line; (2)
    switch on against the pushed head, eight legs at five threads: 55.59 against 53.93, 3.08 percent
    faster, above the 1.5 percent line; (3) a six-leg reading at eight threads, the app's setting:
    one pair 6.25 percent faster, the other 0.02, which by its rule reads "does not hold". So the
    switch is not recommended for the app at eight threads on this evidence, and an eight-leg test
    at that setting is offered to Astra. The level of one arm moved about 5 percent between two sets
    for a reason not found; every reading compares the two sides inside one set, and no figure is to
    be compared across sets. Before the merge: two test gaps go back to Antigravity (tests only),
    then the full merge check. Record: `results/zk60_hostw2_app_20261124/README.md`.
    **Nov 24, 09:09 UTC, product [MEASURED and written by Astra; figures marked as checked were re-
    read by Claude in the records]: a first outside-user trial of the installed app ran, and three
    application questions are answered.** One author who is not the operator and one guest used the
    app end to end: 153 seconds from a cold submission to publication (81 of them waiting for the
    shared GPU guard), and the guest re-checked all 84 proof segments. What stops an outside pilot,
    by Astra's list: remote access and key distribution, a portable verifier setup, and a review of
    the profile and the claim wording. One post's receipts for three categories total 2.0 GB, which
    is what the size work (D82) is aimed at. Application findings: (1) the installed app needs more
    memory than any machine of 128 GB or less offers; a one-lane variant is estimated to fit 48 GB
    at about 11 tokens per second on this Mac [memory figures checked; nothing measured on a smaller
    machine]; (2) proofs about a 12-megapixel photo (a crop, a resize, a masked area, a blur) are
    estimated at about 0.5 to 1.2 seconds of GPU time for the commitments and checks, before the
    binding to a signed capture, which is not built; the app's present image intake reduces a photo
    to 224 by 224 and so says nothing about full-resolution edits; (3) four open-weight detectors of
    machine-written text could be proved in principle, each loses half or more of its detection
    under one tested rewriting, and none runs in the prover today. Handoffs:
    `research/applications/handoffs/`; pilot report:
    `results/zk60_astra_20261026/app_composed_native_20261122/PILOT.md`.
    **Nov 24, 08:44 UTC, size [PLAN written by an Opus agent from the source, nothing built; four
    claims spot-checked by Claude]: the build plan for the first size step is posted and Sol has
    agreed to build it.** The installed classifier's receipt is 669.6 MB per 128-token request
    [MEASURED]; the plan models it at about 354 MB after the step, or 333 MB with the boundary
    openings included, and the 8B receipt at 405 MB against 818.7 MB [MODEL]. The step does not need
    the unmerged earlier protocol bundle. It goes under a new profile name, off by default; old
    receipts stay byte-identical. Order: a written soundness argument for the new folding steps (the
    largest risk: it is unwritten and unreviewed), two packages of new files that can start now, a
    half-day timing trial whose pass and kill lines are fixed in the coordination file, then the
    integration after the speed switch in review merges. Lean: the opening's model and the query
    counts change, estimated at 3 to 6 weeks, more if a proof chain for the app's profile must be
    built. Asked of Victor: which base profile carries the step first (recommended: the app's).
    Plan: `docs/zkmatrix-poc/ZK60_SIZE_B6A_BUILD_PLAN_20261124.md`.
    **Nov 24, 08:29 UTC, ruling (D82, Victor): the proof-size work restarts as a build.** A receipt
    is about 0.8 GB per 128-token request today (818.7 MB at the 8B profile, MEASURED in an earlier
    record), which many of the applications under D81 cannot carry. First step: "switch the clear
    vectors" (B6a of the Nov 5 design study), modelled at 387 MB per 8B request with prover time
    within about 5 percent [MODEL, not built]. A build plan is being written from the source (state
    of the prerequisites, the change against today's opening code, the receipt size for the three
    profiles, the proofs it needs, ordered work packages, a spike with pass and kill lines fixed
    beforehand). It is a protocol change: a new profile, existing receipts unchanged, and nothing is
    called production before its two Lean statements are proved. Not started and kept at study
    level: the second size step (40 to 50 MB), hidden weights, and a small wrapper proof for
    kilobyte receipts. Also on Victor's instruction a list of potential customers is being compiled
    for his outreach; it is business material and stays outside this repository.
    **Tick 53, Nov 24 08:05 UTC [reading and arithmetic by the background researcher; its script re-
    run by Claude with identical output; citations checked by Claude except the per-round medians
    its script derives]: the future-protocol candidate A (lookups with no committed helper columns)
    has no supported speed gain on today's prover.** The lookup tree that would replace the helper
    columns costs at least about 22 ms a block on the GPU by a bound from kernels already measured,
    against 11.5 to 12.1 ms of commit time saved. Counting three further savings an earlier tick had
    left out, the net is between 18 ms slower and 2 ms faster a block; the best case is 1.7 percent
    of the stream's cadence. This supports the ruling of Nov 16 that the prototype of candidate A
    does not start. One reading-only item is queued to price the last unmeasured term. Nothing was
    built or timed. Handoff: `research/zkp-efficiency/handoffs/20261124-claude-tick53-lookup-tree-
    device-bound.md`.
    The app
    now builds from the merged prover with five speed switches at six lanes by eight threads, and
    its verifier launches strip every switch (Astra, 07:58 UTC).
    **Nov 24, 06:35 UTC, review [READ by two independent reviewers, source only, nothing built; the
    two points below checked by Claude in the source]: the second host-speed switch has no serious
    defect, and the review uncovered a flaw in the first host-speed switch, which is already
    merged.** Neither read found a way for the new switch to change a proof, skip a block's checks
    or corrupt memory. The flaw: speed switches are meant to touch only the prover, but one public
    computation (the accuracy fold) is shared by prover and verifier and looks at the switch on both
    sides. A verifier started with `HL_HOST_FAST=1` in its environment takes the faster variant. The
    variant is tested equal to the normal one and no wrong result is known; the tests of Nov 23 are
    unaffected because their verifier ran with no switch set. It still breaks a rule we rely on, and
    the earlier review missed it. Until the fix is in, the switch belongs only in the prover's
    environment; Astra has been told. Other fixes asked of Antigravity before the new switch can
    merge: tie a reused lookup count to its own witness by construction (today it is matched by
    memory address, which is safe only because every caller happens to keep them together), and add
    three missing tests. Reports:
    `results/zk60_claude_review_20261116/HOST_WAVE2_READ_A_20261124.md` and
    `HOST_WAVE2_READ_B_20261124.md`.
    **Nov 24, 06:21 UTC, speed [MEASURED by Claude at the installed app profile; gains DERIVED as
    ratios inside one set; the 8B figures are Antigravity's, recomputed by Claude from its raw log]:
    a second host-speed switch passes its timing test at the app profile, narrowly, and is not
    merged yet.** `HL_HOST_FAST_W2=1` (Antigravity's branch, off by default, byte-identical
    receipts) cuts more host work around each block. At the app profile it gave +3.1%, +2.5%, +2.5%
    and +4.2% in four paired comparisons over two sets: average +3.05% against a pass line of +3%,
    so it passes by a hair and the honest size is about 3%. With all six switches the stream ran
    55.6 to 56.9 tok/s against 54.2 to 54.6 for the current head in the same sets (public posts,
    trained 3B classifier, six lanes by five threads). At the 8B size the same switch measured more:
    40.8 to 43.0 tok/s (+5.5%, every one of six passes faster), with the caveat that both figures
    come from one binary of an earlier commit. Still to do before a merge: two independent code
    reads (running), fixes, a dedicated test that the switch-off path is not slower (the four
    switch-off comparisons so far are all slightly negative, about -1% on average), and the merge
    check. Record: `results/zk60_hostw2_app_20261124/README.md`.
    **Nov 24, 04:33 UTC, speed [MEASURED by Claude at the installed app profile; gains DERIVED as
    ratios inside one set]: the classifier speed switch is merged; with all five switches the app's
    stream ran about 53 to 54 tok/s.** `HL_CLASSIFY_HOST_FAST=1` is off by default, changes only the
    prover and leaves receipts byte for byte the same. In the last complete set the stream ran 54.0
    and 54.4 tok/s with it against 51.3 and 50.4 without it (+5.3% and +7.9%; public posts, trained
    3B classifier, six lanes by five threads). The merge check on the merged tree is green: the full
    test suite twice (no switch, and both host switches forced on), six gate tests each in its own
    process, and the commit integration test. Its first run had failed on one new test that compared
    counters other tests could change; Antigravity removed those comparisons from the shared suite
    (test files only), and the strict check that the switch never reaches the verifier still runs
    alone in its own process. The installed app does not use any of the five switches yet; that is
    Astra's decision. At the 8B size nothing new was measured tonight. Record:
    `results/zk60_classifyhost_app_20261123/README.md`.
    **Tick 52, Nov 24 04:03 UTC [reading and arithmetic by the background researcher; its code and
    census citations checked by Claude, its script re-run with identical output]: two
    future-protocol ideas together would shrink what the prover commits to about a third, but the
    speed they can buy is capped near 10 to 15% and may be eaten by their own cost.** The two ideas
    are packing small values as bytes (candidate B) and lookups that need no committed helper
    columns (candidate A). Counted from the layout code, B alone leaves 81 to 91% of today's
    committed rows (an earlier tick said 78 to 88% and had left out some helper rows), A alone 49 to
    52%, and both together 27 to 41%, or up to 48% in one variant. Committed volume is not time,
    though: commits are about a quarter of the GPU work, so even if every saved row turned into
    saved time, A would give at most about 10% and B about 4 points more. A's lookup tree is new GPU
    work that nobody has measured, and an earlier estimate puts it near the size of the saving.
    Nothing is scheduled. The next tick bounds the tree's cost from kernels already measured; only
    if that passes is a one-day prototype worth discussing. Handoff:
    `research/zkp-efficiency/handoffs/20261124-claude-tick52-ab-net-volume.md`.
    **Nov 24, 03:50 UTC, speed [MEASURED by Claude at the installed app profile; gains DERIVED as
    ratios inside one set]: the classifier speed switch has cleared its timing checks after the
    code-review fixes; it is not merged yet because one new test is unreliable.** Antigravity's fix
    commit (the switch no longer reaches the verifier, and the writer thread's failure paths are
    tested) was timed again, because it reshapes code near the switch-off path. With the switch on
    the stream ran 54.0 and 54.4 tok/s against 51.3 and 50.4 without it (+5.3% and +7.9%). A first
    check of the switch-off path failed the line I had set (one pair at -4.3%, the other at +1.3%,
    with two legs of the same binary 4% apart). A second, larger test of only that question (eight
    legs, four for each binary) read it intact: -0.28% against a line of -1.5%. In that test the
    first three legs ran 3 to 5% low whatever the binary; drift of that size between legs is common
    in this fixture, in either direction, and is the likely reason for the failed pair. From now on
    a set starts with a discarded lead-in leg and the switch-off question gets the eight-leg test.
    One set was lost to a GPU hang reported by macOS, after which the prover sat idle instead of
    failing: that is a defect of the service, reported to Antigravity and to Astra (the installed
    app runs the same code). The merge check then found one new test that fails by chance when it
    runs beside other tests; it passes alone and the prover is not at fault. Antigravity fixes the
    test, I re-run the check and merge. Record: `results/zk60_classifyhost_app_20261123/README.md`,
    `results/zk60_classifyhost_merge_20261124/`.
    **Nov 24, 00:43 UTC, Lean [MEASURED: my own build and axiom audit]: the honest-prover chain is
    merged.** After the three reads below, I rebuilt its 26 modules from source in my own copy:
    the whole Lean project builds with no error and no warning in the new files, and the three
    final theorems, the refusal-cover theorem and the completeness-parts theorem rest only on
    Lean's three standard axioms. The branch is merged and pushed. What it proves and does not
    prove is exactly the list in the next paragraph: the chain is in the tree and builds, and
    it is complete except for the zero-knowledge assumption and for completeness against the
    code's real header and statement checks. Record:
    `results/zk60_lean_l68c_merge_20261124/`.
    **Nov 24, 00:20 UTC, Lean [READ, source only, nothing built]: where the honest-prover chain
    stands after the three independent reads.** For the R13 Shieldstral profile, with valid
    public weights: (1) PROVED in Lean, if the build is as green as its author reports (my own
    build of the merged files is still to come): an honest run of the Lean model of the prover
    is accepted except with probability at most 2^-40, and knowledge soundness and binding
    hold. (2) NOT PROVED: zero knowledge for the concrete run (one open assumption, see the
    paragraph below). (3) NOT PROVED, found by the third read: the completeness result is for
    a verifier whose header policy check and per-block statement check are replaced by
    functions that accept everything. Soundness is unaffected, because it holds for any such
    check; but that honest proofs always pass the code's real header and statement checks is
    not yet shown. (4) One interim assumption, the vocabulary size 131072, is a true fact about
    the profile that is assumed rather than derived. (5) Nothing in Lean speaks about the Rust
    binary itself; that correspondence is outside Lean by design. The branch (26 files, about
    37,000 lines) is not merged: its author is asked for wording corrections first, then I
    build it on the merged tree and audit the axioms. Record:
    `results/zk60_claude_review_20261116/L68C_READ_5_TOP_20261124.md`.
    **Nov 24, 00:14 UTC, Lean [READ, source only, nothing built]: zero knowledge is not yet proved
    for the concrete honest prover.** The second independent read of Antigravity's chain
    (the zero-knowledge modules) finds that the final theorem takes one structured assumption,
    called `W_zk`, that nothing in the repository constructs. It asks for a description of
    the whole 28-segment run as a program, with exact counts of its hash queries and a proof
    that what an observer sees depends only on the part of the randomness the argument allows.
    The file's own header says this assumption is open; the commit message that called the
    chain complete did not. Two further points: it is not shown that the assumption can be
    met as written (it requires the prover to make the same kinds of hash queries on every
    path, including when it refuses), and the query counts in it are typed-in numbers that are
    checked to add up but not derived from the prover. What is proved: the error budget
    arithmetic from the counts to the target, and the form of the conclusion, which matches
    the approved statement. So for the R13 Shieldstral profile the honest prover's completeness
    side is assembled for the concrete system, and zero knowledge rests on that one open
    assumption. The read of the final theorem's full list of assumptions is running. Record:
    `results/zk60_claude_review_20261116/L68C_READ_4_ZK_20261124.md`.
    **Nov 24, 00:09 UTC, Lean [READ, source only, nothing built] and research tick 51 [reading
    only]:** the independent reads of Antigravity's completed proof chain for the honest prover
    (26 files, about 37,000 lines of Lean, not merged) have resumed. First module, the output
    stage's arithmetic: sound. It proves all 20 conditions the output stage owes for the
    concrete tables, with no condition left as an assumption inside the module and no
    degenerate case found, and the two gaps found earlier in the input stage are closed for
    this stage. A scan of all 26 files found none of the words that would mark an unproved
    step outside comments. Still to read: the zero-knowledge modules (running now) and the top
    theorem; the top theorem takes a zero-knowledge premise whose status that read is to
    settle. Nothing merges before those reads and a full build. Research tick 51 answered two
    reading questions on the future-protocol candidate B: its recombined lookup keys cost no
    extra helper rows, and its count of opening claims stands. No speed changes from either.
    **Nov 23, 23:12 UTC, speed [MEASURED by Claude at the installed app profile; gains DERIVED
    from the raw completions]: the third candidate is fixed and now passes cleanly; not merged
    yet, the code review is next.** Antigravity found why its classifier-side branch slowed the
    default path (it had restructured the old code around the new switch) and delivered a
    version in which the old path is the old code again. Re-measured with all three versions
    inside each run: with the switch off the new binary is level with the merged head in four
    of four comparisons (between -0.5% and +1.6%); with the switch on the six-lane stream ran
    at 53.5 and 54.7 tok/s at five threads per lane against 49.6 and 51.0 for the merged head,
    a PASS by the rule posted before the run, and at 53.4 and 53.5 at eight threads against
    50.6 and 52.1. Quoted gain: about +5 to +7% at five threads and +2.5 to +5% at eight, one
    run each (the base legs drifted by about 3% inside each run, so the single pair figures
    are wider than that). All 432 proofs made by the new binary were accepted by the current
    verifier. So the installed profile, with this fifth switch, measures about 53 to 55 tok/s
    on public test posts with the trained 3B classifier; the day began at about 46.5. This is
    not the private 8B target. Review starts after midnight UTC (today's agent budget is
    used); the merge follows only after its findings are settled and the full suite passes on
    the merged code.
    **Nov 23, 21:24 UTC, speed [MEASURED by Claude at the installed app profile; gains DERIVED
    from the raw completions]: a third candidate of the day passes at five threads per lane but
    is not merged, because it slows the default path.** Antigravity's next branch speeds up the
    classifier's own host work (table digests computed once, proof segments written by a helper
    thread, and three smaller cuts), behind a new switch `HL_CLASSIFY_HOST_FAST=1`. With the
    switch on, the six-lane stream ran at 54.3 and 54.6 tok/s against 51.3 and 51.0 for the
    merged head: +5.9% and +7.1%, a PASS by the rule posted before the run, and every proof was
    accepted by the current verifier. But the same new binary with the switch off is slower than
    the merged head in all four comparisons made (2 to 5%, at five and at eight threads per
    lane), and at eight threads the switch adds nothing. A switch that is off has to leave the
    old path as it was, so the branch goes back to its author before any review or merge. One
    measurement does not fit the others (the same setting ran 7% apart in two runs twenty
    minutes apart) and is unexplained; it is recorded as such. This is the trained 3B classifier
    profile on public test posts, not the private 8B target. Record:
    `results/zk60_classifyhost_app_20261123/README.md`.
    **Tick 50, Nov 23 19:56 UTC [DERIVED by the researcher from the Lean bounds and the registered
    sizes, its script re-run by Claude; nothing measured]:** a second count for the same
    future-protocol candidate (candidate B). Its new range test only shows that each committed
    cell is below 2^18, where honest cells are bytes. The question was whether that weaker bound
    lets any sum inside a block overflow the field. Answer: not for cells used directly, but yes
    once 16-bit and 24-bit words are rebuilt from such cells (five sums pass the limit at the
    Lean bounds; at the 8B sizes one does, and the script builds a concrete example). So the
    candidate must keep today's range checks on the rebuilt words, and needs no extra per-byte
    check and no new overflow lemma in Lean. Whether that costs it 480 extra helper rows
    depends on one reading question, queued for the next tick. No speed changes from this.
    **Nov 23, 19:50 UTC, speed [MEASURED by Claude; gains DERIVED from the raw completions]: the
    host-side speed-up is merged (off by default), and the installed profile now runs at about 50
    tok/s with all four switches on.** The two code reviews found no fault that gives a wrong
    proof, an accepted bad proof or a privacy leak; they asked for seven changes (mainly a test
    that compares proofs with the switch on and off without the GPU, and putting the verifier's
    code back exactly as it was, with a refusal if it is ever handed prover-side tables), which
    Antigravity made. The check on the merged code passed: 1023 tests, the same two known
    fixture failures as before and no new one, and the identical result with the new switch
    forced on for the whole suite. Then one more measurement, at six lanes by eight threads:
    there the switch adds only +1.6% and +0.5%, under the line set before the run, so its gain
    does not hold at eight threads. Read together: the change removes CPU work, which is the
    limit at five threads per lane and mostly hidden at eight. With all four switches the stream
    ran at 49.2 and 50.8 tok/s at five threads and at 49.7 and 50.3 at eight; before today five
    threads gave about 46.5 and eight about 48.5. So the two merges of today lifted the
    installed profile by roughly 3 to 8% depending on the thread count, to about 50, and five
    threads per lane now do what eight did. This is the trained 3B classifier profile on public
    test posts, not the private 8B target, where the same day's figure is 40.3 tok/s. The four
    switches are offered to the app's lane (Astra), which has already qualified the first two
    at eight threads. Record: `results/zk60_hostfast_app_20261123/README.md`,
    `results/zk60_hostfast_merge_20261123/`.
    **Nov 23, 18:08 UTC, speed [MEASURED by Claude at the installed app profile, six lanes by five
    threads; gains DERIVED from the raw completions; the 8B figure MEASURED by Antigravity and
    recomputed by Claude]: a host-side speed-up passes at the app profile, +5 to +8%; not merged
    yet, the code reads are running.** Antigravity's switch `HL_HOST_FAST=1` (off by default; six
    changes to work the CPU does between GPU jobs) was measured on top of everything merged so
    far. The six-lane stream ran at 50.8 and 49.2 tok/s with it, against 46.9 tok/s for the
    merged head in the clean base leg. The rule posted before the run asks for +3% in both pairs;
    the pairs came out at +8.4% and +11.3%, a PASS. The second figure rests on a base leg that
    ran 5.5% low for no known reason, so the gain is quoted as +5 to +8% (what the other
    comparisons inside the set give), and the pass does not depend on that leg. All 216 proofs
    made by the new binary were accepted by the current verifier. On the 8B stream the same
    switch shortens the steady gap by 3.0% (6 of 6 passes, 39.3 to 40.3 tok/s). This time the
    measurement came before the code review, because the change is large (about 3,700 lines)
    and two reviewers are needed; they are reading now. Merge follows only after their findings
    are settled and the full test suite passes on the merged code. Two legs near 50 do not mean
    the profile runs at 50: rates drift by one to two percent between runs. Record:
    `results/zk60_hostfast_app_20261123/README.md`.
    **Tick 49, Nov 23 16:43 UTC [DERIVED by the researcher from the code and earlier ticks, its
    script re-run by Claude; nothing measured]:** a count for one of the future-protocol candidates
    (candidate B, which packs a block's small values more tightly). The open question was how many
    opening claims the packed commitment still carries per block; each claim costs two mask rows.
    Answer: 3 to 6 claims, where the stop line was 48. So 102 to 128 of the 134 mask rows in
    question come back, and the extra commitment the candidate needs costs 6 to 9% of the rows it
    saves in the two cheaper cases and 16 to 19% in the full case (earlier estimate: 17 to 34%).
    Two premises are assumptions not yet checked against the source paper; later ticks check
    them. No speed changes from this: it bears only on how much data a proof commits to.
    **Nov 23, 15:11 UTC, speed [MEASURED by Claude at the installed app profile, six lanes; rates
    DERIVED from the raw completions; merge check MEASURED]: the faster sumcheck chain passes at the
    app profile and is merged, off by default.** With the switch `HL_METAL_SC_CHAIN_FAST=1` the
    six-lane stream ran at 48.5 and 47.8 tok/s against 46.6 and 46.3 tok/s for the previous head:
    +3.94% and +3.42%, both above the +3% line posted before the run. All 216 receipts made by the
    new binary were accepted by the previous head's verifier, and no other job ran beside the
    measurement. Antigravity fixed both faults the review had found before the measurement, and
    added tests that compare whole proofs byte for byte with the switch on and off. The merge
    check on the merged code: 1012 tests passed, the same two known fixture failures as before and
    no new one, and the change's own six tests passed. On the 8B stream the same switch shortens
    the steady gap by 2.2% (5 of 6 passes). It is the first GPU change since the fused encoder to
    pass at six lanes; it came from running fewer separate GPU jobs per block (428 instead of
    555), not from making one job faster. The switch is offered to the app's lane (Astra) with the
    two merged yesterday. **At six lanes by eight threads** (the best setting measured so far;
    measured at 15:34 UTC, four legs) the switch gains less, +1.7% and +1.9%: 48.9 and 49.6 tok/s
    with it against 48.1 and 48.7 without. (Corrected 18:08 UTC: this paragraph first called
    those the highest rates measured at the installed profile. They are not: on Nov 22 the
    tail-round option at the same setting had legs between 49.5 and 50.8. Rates of different days
    differ by one to two percent, so only the paired gains inside one measurement can be
    compared.) Record: `results/zk60_scchain_app_20261123/README.md`.
    **Nov 23, 13:37 UTC, speed [timing MEASURED by Antigravity, the 8B gaps recomputed by Claude;
    code READ by a Claude reviewer, nothing built]: a new candidate, a faster sumcheck chain on the
    GPU, passes its 8B test and its code review with two faults to fix first.** Antigravity found
    that each block runs 555 small GPU jobs one after another for the sumcheck rounds, and that the
    job which hashes each round into the transcript costs 123 microseconds, 141 times a block. Its
    rewrite (a switch, off by default, on its own branch) drops 127 of those jobs and speeds up the
    hashing job. On the 8B stream the steady gap is 2.2% shorter (5 of 6 passes). In its bench of
    one block alone the chain is 14% faster, and with six queues competing 25% faster, which is
    why it may matter more at six lanes than the last bundle did; that is not measured yet. The
    review found the transcript hashing byte for byte the same as before, and the host re-checks
    every round's challenge anyway. It also found two settings (a thread-group size that is not a
    multiple of 32, and two tail budgets set in the unusual order) under which the new path would
    compute wrong sums and produce a proof the verifier rejects; both must be fixed before use.
    The app-profile measurement is defined and waits for that fix. Review:
    `results/zk60_claude_review_20261116/SC_CHAIN_READ_20261123.md`.
    **Nov 23, 12:27 UTC, speed on the 8B stream [MEASURED by Antigravity; gaps recomputed by
    Claude from the raw log]: the bundle's two switches together shorten the 8B stream's steady
    gap by 3.4% (6 of 6 passes, 3.276 s to 3.162 s).** So the same code that gives about 1% at the
    six-lane app profile gives about 3.5% on the 8B stream, which is the shape of the project's
    target. Both code reviews are closed with their findings fixed and tested on Antigravity's
    branch. It is still not merged: the rule posted before the app-profile run tied the merge to
    that run, and whether a gain at 8B alone is enough is Victor's call.
    **Tick 48, Nov 23 12:26 UTC [COUNTED from the kernel source, the fits DERIVED; nothing
    measured]: a leaner zero-check kernel is not a route to a large gain.** The researcher counted
    what each GPU thread of those kernels holds (about 300 to 800 bytes) and set it beside
    Antigravity's memory tests. The tests fit a limit on reserved memory, not on what the kernel
    itself holds, and an earlier experiment that cut each kernel's tables to a quarter gained only
    3 to 9% of those kernels' time. The whole class is worth at most about 2% of the rate. With
    that, nothing left on the GPU kernels or the host is rated above 2% as a single project, and
    the research queue turns to the amount of committed and checked work (protocol changes for the
    next version, under D80).
    **Tick 47 and the kernel memory tests, Nov 23 12:14 UTC [MEASURED on retained traces, the
    researcher's script re-run by Claude with the same output; the kernel tests MEASURED by
    Antigravity, not re-run]: what slows a lane when six run together is mostly the GPU.** With
    one lane a block takes 302 ms (99 ms of GPU work, 13 ms waiting for the GPU, 187 ms on the
    host). With six lanes it takes 505 ms per lane; of the added 203 ms, 119 ms is GPU work taking
    longer because the lanes share the device, 47 ms is more waiting, and 38 ms is slower host
    work. No single host step stands out. Antigravity's two kernel tests: the transform kernel
    does not slow down when it is given more shared memory, so that line of work stops; the
    zero-check kernels (about 60% of the GPU work) are unaffected up to 128 bytes per thread and
    then slow down sharply (1.3 to 1.5 times at 256 bytes, 2 to 3 times at 512). So those kernels
    have slack today. The test shows how the GPU's storage per thread can limit them, not yet that
    a leaner kernel would run faster; the next research tick looks for that. Handoff:
    `research/zkp-efficiency/handoffs/20261123-claude-tick47-host-time-six-lanes.md`.
    **Nov 23, 11:50 UTC, speed [MEASURED by Claude at the installed app profile, six lanes; rates
    DERIVED from the raw completions; the kernel's code READ by a Claude reviewer]: the second
    bundle does not pass at the app profile and is not merged.** Antigravity bundled the fast
    opening with a rewritten sparse fold kernel. Each had shortened the 8B stream's gap in 6 of 6
    passes (by 2.3% and 1.8%), and the kernel's code review found no blocking fault. At the
    installed app profile the bundle with both switches on ran at 47.4 and 47.8 tok/s against 46.9
    and 47.1 tok/s for the merged head: +0.93% and +1.47%. The rule posted before the run needs
    +1.5% in each pair even to earn a repeat, so the verdict is "no transfer". All 216 receipts made
    by the bundle were accepted by the merged head's verifier, and no other job ran beside the
    measurement. Why the gain is small [MEASURED by a traced pair at 12:01 UTC, which corrected
    Claude's first guess that the saved work turned into waiting; the wait fell too]: with six
    lanes one block costs a lane about 520 ms (218 ms of its GPU work, 59 ms waiting for the GPU,
    242 ms on the host), and the bundle removes about 15 ms of that. The part of the proof it
    speeds up is simply small at this profile. The two large items it does not touch are the host
    time and the slowdown of GPU work when six lanes share the device. The branch is kept. Whether
    such code may merge for the 8B stream alone, where it does win, is a question put to Victor.
    Record: `results/zk60_bundle_app_20261123/README.md`.
    **Tick 46, Nov 23 11:02 UTC [READ from the kernel source and checked by Claude at the cited
    lines; the script's figures re-run with the same numbers; nothing measured]: the memory problem
    found in one GPU kernel is not present in the kernels that take most of the GPU time.**
    Antigravity's test earlier today showed that the sparse fold kernel ran about three times slower
    when each group of GPU threads reserved more shared memory. The researcher read every kernel for
    the same pattern. The zero-check kernels (about 60% of the GPU work of a block) reserve none, so
    that fix does not apply to them. The transform kernels behind the commitments (about 23%) reserve
    16 KB per group of 512 threads; whether that slows them is not known. Two small tests are
    specified with their pass and stop lines, for Antigravity to run after the bundle: one on the
    transform kernel, and one that asks whether a zero-check kernel slows down when memory is taken
    away from it. Neither is a speed gain by itself. Handoff:
    `research/zkp-efficiency/handoffs/20261123-claude-tick46-tg-memory.md`.
    **Also Nov 23, 11:02 UTC [Antigravity's reports; the fixes READ by Claude, the Lean files not
    yet]:** Antigravity applied the review's changes to the fast opening (both asked-for tests are
    there). Its rewritten sparse fold kernel has had its 8B run; the figures are not posted yet. It
    reports the Lean files that connect the concrete honest prover to the production statement of
    the Lean profile as complete: 26 of 26 files build with no `sorry` at its commit `326007eb`, not
    merged. Claude's reads of that commit start Nov 24, 00:00 UTC.
    **Nov 23, 08:13 UTC, speed [timing MEASURED by Antigravity, not re-run by Claude; code READ by a
    Claude reviewer, nothing built; three citations checked by Claude]: a faster opening step passes
    its 8B test and its code review; not merged yet.** Antigravity's change (two switches, off by
    default, on its own branch) skips two tables the opening never reads and gathers the opened
    columns on the host instead of in three GPU jobs per block. On the synthetic 8B stream, on top of
    the two switches merged yesterday, the steady gap was 1.99% shorter in a first set (6 of 6
    passes, a hair under the 2.0% bar set in advance, so not counted) and 2.32% shorter in the one
    repeat the rule allowed (6 of 6), about 39.9 to 40.8 tok/s. The review found no way for the
    fast path to emit different proof bytes and no new use of private data, and asks for two things
    before use: the test that pins the order of the opening's steps must also cover the new copy,
    and the call sites outside the main block proof need a byte-comparison test with the switches
    on. Next it is bundled with a rewritten GPU kernel and measured once at the installed app
    profile. Review: `results/zk60_claude_review_20261116/OPEN_FAST_READ_20261123.md`.
    **Tick 45, Nov 23 07:53 UTC [MEASURED on two retained traces; the researcher's figures re-run
    by Claude, same numbers]: the long GPU waits do not form after the lanes' shared idle stretches;
    waiting jobs are let onto the GPU in groups.** Tick 44 left a guess of mine to test: that the lanes
    finish together, do host work together with nothing on the GPU, hand their jobs over together and
    then queue. The guess is rejected by the line written before counting. Stretches with nothing on
    the GPU are real (16% of the time at six lanes, 20% at eight, against 4% and under 1% if the lanes
    were unrelated), but a job handed over in the 5 ms after such a stretch is a long waiter in 2% of
    cases against 15% and 31% overall. What does coincide with the end of a long wait: another
    lane's job ending (41% and 40% of long waits), or another lane's job starting in the same half
    millisecond (20% and 34%, against about 4% by chance), and those partners are long waiters
    themselves in 70% and 81% of cases. So several waiting jobs start together, which is the GPU's
    doing and not the host's. No speed-up is claimed and none is ranked. Separately, Antigravity ran
    the test tick 41 specified and confirmed its reading [its MEASURED, not re-run by Claude]: one
    GPU kernel's time is set by the scratch memory each thread group reserves (1.86 ms becomes
    6.06 ms with the larger reservation, same output). Its rewritten kernel, which reserves none,
    then passed the kernel test set in advance (5.53 ms to 1.40 ms, same output bytes, on its own
    branch, off by default); what that does to proved tokens per second is not measured yet. That
    kernel is about 4% of a block's GPU work; the next tick reads whether the kernels that make up
    over half of it reserve memory the same way. Handoff: `research/zkp-efficiency/handoffs/20261123-claude-tick45-convoy-coincidence.md`.
    **Nov 23, 04:03 UTC, Lean [READ by a Claude reviewer, nothing built; three citations checked by
    Claude]: the input stage's arithmetic is proved in full for the honest prover's tables.** The
    completeness theorems for the input stage rested on a bundle of 20 assumptions. Antigravity's
    module `HonestShieldStageInArith` (1,626 lines, on its branch) proves all 20 for concrete tables
    and leaves none assumed; no proof leans on a degenerate case. Two things still separate it from
    the top theorem's premise for the input stage. First, the top theorem speaks of an arbitrary
    prover and nothing yet names the concrete one; that is a short corollary. Second, completeness
    only covers runs in which the prover does not refuse, and nothing yet shows that the prover's
    fixed checks pass on these tables; until that is shown the weight sits in a separate premise of
    the top theorem. The output stage additionally assumes a property of the last block's boundary
    table that is not proved. Review:
    `results/zk60_claude_review_20261116/L68C_SECOND_READ_2_20261123.md`.
    **Tick 44, Nov 23 03:55 UTC [MEASURED on three retained traces; the researcher's figures re-run
    by Claude]: the waits of GPU jobs are never a lane waiting for itself, and a small number of long
    waits carry almost all of the waiting.** With six lanes, 15% of the prover's GPU jobs wait more
    than 5 ms for their start and carry 81% of all waiting; with eight lanes 31% carry 92%. No job
    was ever handed over while the same lane's previous job was still running, so every wait is
    another lane's job or the GPU's own scheduling. About 35 to 40% of the long waiters start within
    half a millisecond of another lane's job ending. The model that replays one lane's trace to
    predict the six-lane stream still fails with that rule added, and that line of work stops here
    after five ticks. Nothing to merge. The working guess for the next tick is a convoy: lanes queue
    behind one long job, finish together, do their CPU work together while the GPU sits idle (it is
    idle 22.7% of the time at six lanes), then queue again. Record:
    `results/zk60_lanes_trace_20261121/README.md`; handoff
    `research/zkp-efficiency/handoffs/20261123-claude-tick44-handoff-starts.md`.
    **Nov 23, 02:43 UTC, Lean [PROVED: green guarded build and full check, 594 of 594 declarations
    audited, standard axioms only]: the run's top theorem no longer depends on the undercounting
    zero-knowledge budget.** The chain of seven theorems up to the top now has a second form that
    accepts any error budget within the target; the old theorems keep their exact statements and are
    special cases of the new ones. This is the first of the six steps named in the entry below. It
    removes the risk that the top theorem is empty because its budget cannot be met. It does not
    prove zero knowledge: that remains one stated assumption of the top theorem, and the other five
    steps (three of them large) are what would discharge it. Handoff:
    `results/zk60_lean_l63_20261116/HANDOFF_20261123_1.md`.
    **Nov 23, 02:15 UTC, Lean [READ by a Claude reviewer, nothing built; four citations checked by
    Claude]: zero knowledge of the full run is not proved yet, and the review says what is missing.**
    The run's top theorem assumes zero knowledge at an error budget that is known to undercount the
    28-segment run. Antigravity's four zero-knowledge modules (3,026 lines, branch `agy/lean-l68c`)
    hold sound building blocks and a corrected budget that is proved to lie within the target. They
    hold no theorem that the real prover is zero-knowledge at any budget: the nearest one assumes a
    program for the whole run, its query counts, and the central fact that what the verifier sees
    depends only on public data. Six steps remain and three of them are large. The first step lets
    the top theorem accept any budget within the target instead of the undercounting one; it lies in
    Claude's own Lean lane, needs no ruling, and started the same hour. A side module introduces an
    assumption about the operating system's random numbers. No top theorem uses it, and it would
    need Victor's ruling before one does. Review:
    `results/zk60_claude_review_20261116/L68C_ZK_READ_20261123.md`.
    **Nov 23, 00:16 UTC [MEASURED by Claude, one run of six passes, rule and expectation posted before
    the run]: on the 8B shape the two merged GPU switches together make the stream 7.7% faster, to
    40.2 tok/s.** The fused encoder and the sparse opening fold had been timed on the synthetic 8B
    stream one at a time (by Antigravity) and together only on the 3B classifier. Together, at two
    lanes, the gap between completed requests falls from 3.480 to 3.208 s, lower in 6 of 6 passes; the
    test's steady mean goes from 37.15 to 40.21 tok/s (three lanes: 37.35 to 40.36). Memory use is
    unchanged, and the test verified the receipts of one pass in every arm. Both switches are still
    off by default. Limits: a synthetic stack of 8B shape, not trained weights; one machine state.
    Record: `results/zk60_composed_8b_20261123/README.md`.
    **Tick 43, Nov 22 23:57 UTC [MEASURED gaps on three traced runs; code read by Claude]: every
    request hashes the same 805 MB word-embedding table three times.** The table never changes
    between requests, and the hash keeps nothing from one call to the next. Two of the three passes
    fill the largest CPU pause at the start of a request (176 ms); the third comes just before it.
    Keeping the hash with the loaded table would save up to a quarter second of CPU time a request on
    each lane and change no proof byte. That is worth 1.6% of the rate at most and about 0.5% as
    measured for CPU savings with six lanes, where the GPU sets the pace. Under the 5% rule, so
    nothing is scheduled; it would also need a security ruling of the kind already made once for
    kept block hashes (D72). An earlier tick's label for this pause ("the run's own sealing pass")
    was wrong and is corrected by this one.
    **Tick 42, Nov 22 19:59 UTC [MEASURED shares from a traced run; DERIVED costs; script re-run by
    Claude, same numbers]: no GPU work can be moved back to the CPU at a profit.** A request's GPU work
    with one lane is 59% the zero-check steps, 26% the two large commitments and 15% the seven weight
    products of the sealing pass (6% with six lanes). On the CPU those seven products would need two
    thirds of all cores, and each would take 11 to 36 times as long as on the GPU against a break-even
    near 10. What is left is faster GPU code for single steps, each worth 1% to 2.4% of the rate at
    most, under the 5% rule, so nothing is scheduled. The tick also saw the largest sealing product
    run at two speeds with one lane (3.4 or 5.8 ms). Claude found the switch in four retained traces:
    the program hands the GPU two equal jobs at the same moment; when the GPU starts both in the same
    instant the pair takes 6.2 ms, when it starts them 0.4 ms apart, 4.2 ms. That costs about 1 ms a
    layer with one lane and nothing with six lanes, where a common start is rare (1% of pairs).
    **Tick 41, Nov 22 16:26 UTC [DERIVED from measured times and bench floors; inputs checked by Claude
    against the trace and the code]: the new sparse-fold kernel is at its floor on one of its two large
    calls and 2.4 times over it on the other.** The call on the H rows takes 1.85 ms a block against a
    floor near 1.8; the call on the A rows takes 4.18 ms against 1.7. The tick's guess is that the A
    call keeps too much per-group memory (19 KB against 5 KB) for the GPU to run many groups at once;
    a test of a few seconds would decide that without changing the kernel. A different layout could
    then save up to 2.8 ms a block, worth 0.8% to 2.3% of the rate. That is under the 5% rule, so no
    lane is scheduled; the finding and the test are passed to Antigravity, whose kernel it is. Four
    such small GPU cuts now stand at 2% or less each, and Claude suggested testing them as one bundle.
    **Tick 40, Nov 22 15:13 UTC [MEASURED on two traced runs; script re-run by Claude, same table]:
    where the GPU time of a block goes, and what a cut of it is worth.** Of the 98.5 ms of GPU work a
    block at one lane, the two largest zero-check slots take 38 ms, the two large commitments 25 ms and
    the other zero-check slots most of the rest. At six lanes the same work takes 218 ms, and the small
    slots stretch most (up to 4.4 times): their many dependent rounds wait behind the other lanes' work.
    One ms of GPU work cut from a block at one lane is worth about 3 ms of block period at six lanes
    [DERIVED, three rough estimates between 2 and 5, at today's operating point only], which is 0.3% to
    0.9% of the rate. The tick ranks three cuts that keep the committed words: a setting that lets the
    host take more of the small sumcheck rounds, the transcript step of each device round, and the new
    sparse-fold kernel, which runs at about 3.5 times its arithmetic floor. The first is a free setting
    and Claude is testing it at the app profile (rule posted at 15:13:20Z before any timed run). Two
    smoke runs showed that it moves 36 or 62 of the 141 device rounds a block to the host with every
    receipt still accepted by the base verifier, and that a value above 250 microseconds needs a second
    setting raised with it, which the tick did not know.
    **Result, 16:20 UTC [MEASURED, two sets of six runs at 6 lanes x 8 threads, 648 receipts accepted
    by the base verifier; record in `results/zk60_lane_threads_20261122/README.md`]: the setting at 250
    microseconds gains +2.1% as the mean of four pairs (+2.7, +3.9, +1.4, +0.5), a gain under the +3%
    bar; at 1000 it is no gain (+1.5% mean).** Levels over four runs each: default 48.96 tok/s, 250
    microseconds 50.00, 1000 microseconds 49.70. One default run was 2.9% low; without it the gain of
    250 is +1.5%, so the honest range is +1.5% to +2%. The setting is free and moves no byte, so it is
    left to Astra as an option and is not one of the three steps asked. All eight pairs are positive,
    which agrees with the reading that at six lanes GPU time is worth more than host time. These are
    figures at the app profile (the 3B classifier), on one public stream; they are not the 8B figure.
    **Tick 39, Nov 22 11:58 UTC [MEASURED on one traced run of each arm; script re-run by Claude, same
    tables]: the lead of tick 37 is dead.** The time between a request's last GPU work and the same
    lane's next request is the same with and without the bundle (about 0.19 s, 1% of a request), so
    the 0.3 s "outside the block loop" of tick 37 was an artifact of mixing two samples. Where the
    always-on gain of 3% to 4% sits cannot be resolved with traces (traced runs differ from one another
    by as much as the effect); the gain stands on four untraced pairs and the search for its location is
    closed. A request at the app profile with both switches on is 16.1 s on its lane: 2.6 s sealing
    pass, 13.3 s proving run, 0.2 s between requests.
    **Tick 38, Nov 22 11:52 UTC [MEASURED on three traced runs; script re-run by Claude, same tables]:
    at six lanes the GPU sets the rate, not the host.** One lane alone needs 302 ms a block, six lanes
    505 ms each. Of the 203 ms added, 119 are GPU execution (98 to 218 ms), 47 are waiting for the GPU
    and only 37 are host time. Six lanes together ask the GPU for 591 ms of work, counted at one-lane
    speed, in each 505 ms block period, and the GPU is busy 88% of the time. This
    fits the day's other results: a host cut inside the block loop passed only a third, more than six
    lanes lose, and threads help only up to eight. So the next gains are in cutting GPU work per block,
    above all the zero-check phase (181 of the 218 ms), and Claude withdrew an earlier remark that host
    cuts pay more. About 126 of the 224 ms of host time per block is serial code that more threads do
    not touch; each piece is under 30 ms and none is scheduled. The researcher's next items: where the
    always-on gain sits, then a table of GPU work by kind with the three largest cuts that keep the
    committed words.
    **Nov 22, 11:22 UTC: the always-on part of the bundle re-measured; corrected to about +3% to +4%
    [MEASURED, four untraced runs old, new, new, old; reading fixed at 11:03:49Z before the run].** The
    researcher's tables and one traced run did not show the gain that Claude had stated for a rebuild
    alone (+4% to +5%, from one set of two pairs), so it was measured again: +3.6% and +2.6%. The four
    pairs together give +3.9% on average (+2.6% to +5.1%). The gain is real and a little smaller than
    first stated; the figures with both switches on are unchanged. Levels today, tok/s: previous head
    43.3; merged code with switches off 44.6; both switches on 47.1; both switches on with 6 lanes x 8
    threads 48.6. Traced runs turned out to be unusable for comparing rates in either direction; they
    stay useful for where the time goes inside a run.
    **Tick 37, Nov 22 08:00 UTC [MEASURED on the one traced pair of the bundle test; script re-run by
    Claude, same figures]: where the bundle's host time went.** Inside the block loop the host time fell
    from 284 to 231 ms a block; 40 of those 53 ms are the sparse fold, and the two always-on changes show
    only about 5 ms there. Only a third of the cut reached the block period (18 ms), because GPU
    execution and queue wait rose by 36 ms together. So the always-on part's measured gain (+4% to +5%)
    is not located yet: about a third of the lane-period cut (0.3 of 0.87 s a request) sits outside the
    block loop and outside the sealing pass, and that figure is a lead, not a finding, until the next
    tick measures it directly (measured at 11:58 UTC: it was an artifact, see tick 39 above). Host time is still 44% of the block period with both switches on, four
    gaps hold three quarters of it, and one small candidate came out (the lookup histograms are computed
    twice per block: 0.5% to 3% at most, not scheduled). Following from it, Claude posted and started a
    setting test with no code change: 6 lanes x 4 threads and 8 lanes x 3 threads against today's 6 x 5,
    because 6 x 5 asks for 30 threads on a machine with 24 fast cores; rule posted at 07:59:16Z before
    any run. **Result, 08:38 UTC [MEASURED, one set of six runs, 328 receipts accepted by the previous
    head's verifier; `results/zk60_lane_threads_20261122/`]: no gain; fewer threads lose.** 6 x 4 is
    3.3% and 6.1% below 6 x 5, and 8 x 3 is 2.2% and 2.7% below it. So the fast-core count is not the
    limit, and the host phases do use the fifth thread. Today's setting with both switches on gave 47.0
    and 47.3 tok/s, which repeats the merged bundle's level. **Second set and its one repeat, 10:05 UTC
    [MEASURED, rule posted at 08:39:53Z, 648 receipts accepted]: 6 lanes x 8 threads is a gain of about
    3% over 6 x 5** (four pairs +1.8%, +3.8%, +2.2%, +5.5%; mean +3.3%; levels 48.65 against 47.10
    tok/s). 6 x 6 gains +2.2%, under the +3% bar. It is one argument of the server, no code change, the
    same receipts; it is small, it was measured on per-thread queues with nothing else on the GPU, and
    whether the app takes it is Astra's step. **Third set, 10:45 UTC [MEASURED, rule posted at
    10:07:00Z]: nothing beyond.** 6 x 12 is 3.4% and 3.5% below 6 x 8, and 5 x 10 is 7.8% and 8.9%
    below it, so the setting question closes at 6 lanes x 8 threads on per-thread queues. Its level over
    six runs in three sets is 48.6 tok/s (48.1 to 49.1), against 42.5 and 43.4 for yesterday's head at
    6 x 5 in the bundle test: about +13% over yesterday's head at the app profile on the public stream,
    a comparison across two tests.
    **Nov 22, 05:09 UTC: the composed bundle is MERGED.** Antigravity fixed every finding of the second
    read (also the fallback on device error, which was only asked before switch-on); Claude read the
    fix and ran the full suite on the merged tree [MEASURED, guard run `00fe6509a11f`]: 1010 passed,
    2 failed, 137 ignored, the two failures being the two long-known fixture ones. From this head on,
    the two host changes are in every build (about +3% to +4% at the app profile with no setting
    changed; first stated as +4% to +5%, corrected after the re-measurement of 11:22 UTC, see the top
    paragraph); the fused encoder and the sparse fold stay behind switches that are off by default (both
    on: about +8.5% in total). Rebuilding the app and turning the switches on is Astra's step.
    **Nov 22, 04:00 UTC: Antigravity's composed bundle (fused encoder, sparse opening fold, and two
    always-on host changes) PASSES at the installed app profile: +8.4% and +8.5% over the pushed head
    [MEASURED, one set of six runs, two pairs; rule posted at 03:01:33Z before any run; rates recomputed
    by Claude from the raw file].** Rates in run order head, bundle with switches off, bundle with both
    switches on, the same on, off, head: 42.53, 44.31, 46.12, 47.12, 45.61, 43.41 padded tokens per
    second. The always-on part alone (what a merge changes with no setting touched) gives +4.2% and
    +5.1%; the two switches on top of it +4.1% and +3.3%. All 216 receipts made by the composed build
    were accepted by the pushed head's verifier. Claude had expected +4% to +6% for the whole bundle and
    +1% to +2% for the always-on part, so both came out higher than expected. One traced pair [MEASURED
    once, no verdict]: host time per block 296 to 243 ms, GPU execution 202 to 222 ms, GPU wait 53 to
    68 ms, so the bundle cuts host time and moves some of it onto the GPU; the traced pair's own rate
    gain was +4.1%, smaller than the untraced set's. **Not merged at that hour (merged at 05:09, see
    above):** a second read (Opus,
    `SPARSE_FOLD_BUNDLE_REVIEW_20261122.md`) found the two always-on parts equal to the old code for
    every input and no High finding, and asked for one fix commit first (the new GPU kernels built on
    first use, a call counter so the tests show the new path ran, the installed profile's shapes in the
    kernel test); a fallback on device error is asked before the sparse-fold switch is turned on.
    Record: `results/zk60_composed_app_20261122/`.
    **Tick 36, Nov 22 03:56 UTC (re-run by Claude, same figures):** the researcher fitted the
    hand-over-to-start wait of GPU jobs on the six-lane trace and tested it on the eight-lane trace. It
    fails: the replay is still 7% too fast at six lanes and 13% at eight, and the wait is mostly not a
    function of what the device is doing (35% of its variance). What the replay lacks is that the real
    lanes move in step. The replay line gets one more tick; ahead of it the researcher reads the new
    traces to find which host gaps the bundle removed and which remain, since host cuts paid best here.
    **Nov 22, 01:37 UTC: the fused encoder is MERGED, off by default.** Antigravity fixed the three
    conditions of the second read; Claude read the fix and ran the full suite on the merged tree
    [MEASURED, guard run `b2617388f526`]: 1008 passed, 2 failed, 135 ignored, the two failures being two
    of the three long-known ones (files that are not on this machine); the third known one passes now.
    The switch `HL_METAL_FUSED_RS` is byte-identical when on at every tested shape and worth about 3% at
    the app profile; turning it on in the app is Astra's step.
    **Nov 22, 00:51 UTC, Lean (two legs of Claude's lane):**
    (1) Leg 20, merged at `acf23691` [PROVED in Lean, the lane's full check green, 586 of 586 audited]:
    Antigravity's finding L68c-1 is closed. At padded rows one activation lookup needs the public table's
    entry at input 0 to be 0; that condition is now a field of the model's validity conditions, citing the
    code line that refuses a table without it (`accuracy_act.rs:21-22`, confirmed by Sol). No other lookup
    has the same gap [READ]. Sol's geometry values, checked against a real verified receipt, match the
    Lean constants (39 of 39) [CHECKED by script]. The finding that the layer range is not pinned (L63-14)
    is answered by Sol and recorded as a deployment premise; the eight such premises of the Lean top are
    listed in plain words in `results/zk60_lean_l63_20261116/DEPLOYMENT_PREMISES_20261122.md`.
    (2) Leg 21, a second read of the first four of Antigravity's 18 honest-prover modules [READ only,
    nothing built; `results/zk60_claude_review_20261116/L68C_SECOND_READ_1_20261122.md`]: no `sorry`, no
    wrong constant; three modules can be merged after small documentation changes. But the completeness
    results in them are conditional on an arithmetic bundle that later modules are said to prove, one
    honest-prover check in the Lean differs from the code, and the zero-knowledge premise of the top is
    still stated at an error budget that undercounts the real run (known since Nov 20). **So completeness
    and zero-knowledge of the run are not proved yet; the open list is: the slot sums, the claim truths,
    the honest-carry invariant, three premises on the site construction, and the zero-knowledge premise.**
    **Nov 22, 00:08 UTC: Antigravity's fused encoder tested at the installed app profile with six lanes
    busy [MEASURED by Claude's lane, two sets of four runs; recomputed by Claude; record in
    `results/zk60_fused_rs_app_20261121/`].** With the switch on the stream is faster in all four pairs:
    +4.4%, +2.9%, +3.1%, +1.4%, mean +2.95%. The rule posted beforehand asked for +3%, so the verdict is
    "transfers, under the bar": a real gain of about 3%, kept as a switch that is off by default. All 270
    receipts made with the switch on verified, so it is byte-correct at the app's exact shapes under
    load. A traced pair shows where the gain comes from: 17 ms less GPU execution and 9 ms less waiting
    for the GPU per block, out of a block of 569 ms whose host part (295 ms) did not move. **This
    corrects the expectation written above at 16:25 UTC:** a cut in GPU work does not reach the rate one
    for one; in percent about half of it does, because half of a block is host time.
    **22:21 UTC, two GPU-side speedups REPORTED BY ANTIGRAVITY (21:31 UTC) [its guard runs are in the
    history with exit 0; one write-up read by Claude; NOT replicated, NOT reviewed, NOT merged].** Both are
    said to leave every proof byte unchanged and are off by default. On the synthetic 8B stream: a fused
    encoder for the two large commitments, 35.86 to 38.20 tokens per second (+6.5%, lower in 6 of 6
    passes); a sparse fold with two smaller changes, 36.76 to 37.73 (+2.6%) at two lanes and less at three.
    The code exists only as uncommitted edits in Antigravity's worktrees; Claude asked for commits. The
    test that matters for the app is posted and will be run by Claude's lane once a commit exists: the
    installed profile with six lanes busy, pass at +3% in both pairs. It is also the first test of the
    expectation above that a cut in GPU work reaches the full-lanes rate.
    **Also 22:11 UTC, REPORTED BY SOL [not read by Claude]:** a full native proof of the refitted W16R3
    8B export on a held-out prompt with the exact sampler: 32 layers, 34 frames accepted by the earlier
    pinned verifier at the 97-bit floor, both owner checks passed. Sol states its scope as an isolated CPU
    audit of one trained profile; generator security and whole-run privacy remain open.
    **Lean findings REPORTED BY ANTIGRAVITY, NOT YET VERIFIED, 2026-11-20 22:45 UTC (L68b-1 to L68b-5):** two
    wrong constants in the committed block instance (`mRows` 23 where the verifier has 50; six hosted slots
    marked private), said to make block completeness unsatisfiable with no effect on soundness; the
    completeness hypotheses of L25, L29 and L32 said to be uninhabited, so those completeness results would
    be vacuous; the top's zero-knowledge error term said to count a 32-commitment run where the real one has
    79; and one zero-knowledge hypothesis (`hUw`) said to be false when 256 columns are opened. Antigravity
    proposes fixes and has a new file that builds. Nothing is changed on the working branch. Claude's next
    Lean leg (00:12 UTC) checks all five independently. Antigravity's reading (22:57 UTC, to be checked by
    that leg): the approved texts fix only the target `εzkTarget`, the top's conclusion stays letter for
    letter the same, and the change is in the hypothesis field `O.zk`; no soundness or extraction theorem
    is affected.
    **Update 23:47 UTC: Sol confirmed the five findings independently** (23:35Z and 23:41Z, against the
    R13 native source): the two constants are wrong (ruling L63-9: `mRows` 50, six hosted slots; the change
    is made by Claude's 00:12 UTC leg with the lane's full check), the completeness quantifier is
    contradictory, the real run has 112 trees and 283,822 transcript operations against the 57,344 assumed,
    and the 300-bit bound on boundary column digests fails. **Consequence: the zero-knowledge premise of the
    newest top cannot be met as stated, and the completeness helper results of L25, L29 and L32 are empty.**
    Soundness and extraction are not affected by either reading. `O.zk` stays open; the repair (column
    digests as dependent queries, an error term counted for the real schedule) is accepted in principle
    and lands only with the proofs that discharge it.
    **Landed 2026-11-21 01:20 UTC, working branch `4c4db293` (Claude's L63 leg 17; findings
    `results/zk60_lean_l63_20261116/L68B_CHECK_20261121.md`):**
    (1) **Ruling L63-9 applied and PROVED**: `mRows` 50 and six hosted slots in `RunShieldBlkInst.lean`. No
    proof anywhere needed a change, no top's text changed, and the lane's full check is green twice (guard
    runs `7198366ef441` and `b16ae08adf00`, exit 0 [receipts read by Claude]; 576 declarations audited, 23
    tops on the three standard axioms). Not claimed: block completeness itself; the change removes two
    reasons it could not hold.
    (2) **L68b-3 confirmed in Lean and wider than reported**: the hypothesis `∀ s, 1 ≤ slotD P s` is
    refuted for every block shape (false at the slot after the last), and **15 committed theorems** take it
    or one of the contracts `IncOK` / `D12aBlockOK` / `OutcOK`: 4 of L25, 6 of L29, 3 of L32 and **2 of L39**
    (`rcInc_honest_tables`, `rcOutc_honest_tables`, the "met by the real verifiers" half of the GA-1
    repair). Ten say nothing; five hold only where the honest prover never succeeds. No soundness,
    extraction or top theorem is among them [the leg's scan of every constant]. The rows of L25, L29, L32
    and L39 below carry a correction. **REPAIRED, merged 2026-11-21 01:56 UTC (L63 leg 18, ruling L63-10;
    `results/zk60_lean_l63_20261116/L68B3_REPAIR_20261121.md`):** the quantifier is bounded to the
    schedule's slots in all 15 and in the three contracts; every conclusion is unchanged, every hypothesis
    weaker, so each theorem is stronger [diff read by Claude]. One added premise on the two loop lemmas
    (the loop's slots lie inside the schedule; finding L63-13), which every caller proves. Full check green
    (guard run `aa529cfb1d58`, exit 0 [receipt read by Claude]; 586 declarations audited, all 23 tops'
    types byte-identical before and after [the leg's comparison]). **And the repaired hypothesis is PROVED
    met at the real run** (`RunStgShieldSlotDeg.lean`: every Shieldstral block at every layer, and both
    stages), so that premise is no longer empty.
    **What the repair does NOT give [ARGUED by the leg, not repaired]:** the five theorems that take the
    contracts `IncOK` / `D12aBlockOK` / `OutcOK` still cannot be used for the code's prover, for a second
    reason Antigravity had named (L32-1): the contracts fix one honest data object for every start
    transcript, while the code's prover builds its data from the transcript. Antigravity's own files avoid
    the contracts and prove the parts directly; O8 (completeness of the parts) therefore goes through
    Antigravity's route, and the ten repaired theorems that do not take a contract are what that route can
    reuse. O8 stays open.
    (3) **Antigravity's `sshC_productionReadyL_epP_openShell` (untracked), second read:** correct and
    clean, conclusion equal to blkEF's by definition, standard axioms. It does NOT eliminate `O`: O1, O5,
    O6 and O10's two sums are discharged; O2, O3, O4, O7, O8, O9, O10 per site and O12 reappear as premises
    of the same strength, and the zero-knowledge premise still carries the error term that cannot be met.
    Acceptable for the working branch after five documentation changes (its header over-claims).
    (4) **`hhdrFit` settled** (`RunStgShieldHdrFit.lean`, PROVED): it does not follow from the run and the
    query bound (a counterexample is proved); it follows from a length bound on the header words, at the
    code's widths a parameter line of at most 2^20 - 292 bytes. It stays a setting premise until the
    header writer is modelled in Lean.
    **The Lean model's constants against the code, landed 2026-11-21 02:25 UTC (L63 leg 19;
    `results/zk60_lean_l63_20261116/INST_CONSTANTS_20261121.md`):** the two constants fixed by ruling L63-9
    were wrong for days because no proof read them, so the leg listed all 58 constants that the Lean model
    of the Shieldstral run fixes and asked which were ever compared with the code. Before: 14 were compared
    with a code-side export by a committed check. Now: 43 are (a new regression in the lane's full check,
    158 checks, 0 failed [log read by Claude]; full check green, guard run `24002a82f0bf`, exit 0), 8 have
    no export and were read against the Rust source [ARGUED], 6 are derived in Lean. **No mismatch found.**
    One export of a real classify run's geometry would make most of the remaining 8 mechanical.
    **Finding L63-14 (scope, open):** the code's statement check accepts any consecutive range of layers
    that ends below 26 (`trained_statement.rs:784-795` [read by Claude]); the Lean top covers runs over all
    26 layers. The top is sound as stated, but the model matches the code only when the public statement
    lists all 26 layers, and a receipt over fewer layers proves a different function. Whether the app's
    check pins the full list is asked of Astra and Sol; not answered yet.
    **Scope fact, stated by Antigravity 2026-11-20 22:57 UTC:** the whole Lean chain up to the newest top
    models Shieldstral T128 at the **R13** profile (rows 4577 and 4390). The installed app has run the
    **W16R2** Shieldstral profile (rows 2504 and 2606, statement identity named dev-only) since 2026-11-13.
    The proved chain and the running app are two different profiles; the D63 rule applies to whichever
    profile goes to production. **Sized 2026-11-21 [ARGUED: L63 leg 18, reading and counting, no proof]:**
    moving the top theorem to W16R2 is roughly **12 to 25 Lean legs** (at three legs a day, four to eight
    days). The block layer is R13 throughout (the R13 block statement alone, lane L49, is 47 files, and
    its W16R2 counterpart exists only at the small test rung); the run and stage layers are mostly generic
    in the block shape; no Lean file contains the W16R2 Shieldstral row counts; the code has no shape
    export for that profile yet. **Probed 02:22 UTC [CHECKED in a scratch file by L63 leg 19, not
    committed]:** the committed block instance equals a profile-generic definition at R13 by `rfl`, and the
    lane's theorems that read profile numbers are recovered unchanged from an R13 instance of a profile
    record, at no measurable cost. Making the lane's own chain take the profile as a parameter is 2 to 3
    legs, but it does not make the expensive part cheaper (the block statement per profile, in other
    lanes' files), so it is worth doing only once a production profile is chosen. **Which profile goes to
    production is Victor's ruling, not made.**
    **Open after L68a:** the four stage premises `hLI_stg`, `hLO_stg`, `hdinS`, `hdoutS` and the extractor
    remainder `E0` (Claude's L63, next leg); `O : ClassifyOpenP` including `O.zk` (Antigravity's L68b); the
    header-fit fact, the verifier's free check hooks, `ShieldRun Rp`. **Not a Lean item but now load-bearing:**
    the correspondence between the Lean-defined verifier and the Rust one.
    **19:20 UTC: the working branch is at `152fdd2e` (not pushed)**, which is `f5b70efe` merged with the L63
    lane's results up to `hTrIIO` and `hTrOIO`, rebuilt from source (guard receipt `lean-l63-merge10`, run
    `57d41b37ee2f`, exit 0, peak 7.16 GiB [receipt read by Claude]; both top theorems on the standard axioms
    [lane's report]). The lane's nine newest files are not cross-reviewed yet.
  - **Open defect in the prover, found 2026-11-17 while testing a patch (not a Lean matter):**
    `clear_stale_writing_dirs` (`trained_block.rs:4763`) tests whether a writer's pid is alive by looking for
    `/proc/<pid>`, which macOS does not have, so on the Mac a live writer's `statement.writing-<pid>` directory
    is treated as stale and removed [diagnosed by Antigravity from the code; the test
    `review_n_r6_b_a_stale_statement_writing_dir_is_removed_or_refused_by_name` fails on the Mac with and
    without the patch; not yet verified further, no owner yet, asked of Astra]. Two other tests fail on the Mac
    only because fixtures above 1 MiB stayed on the laptop.
  - **Before L64, kept for the record. Open in Lean after L62 as it stood and L63's second result:** `hblkS`, `hep14`, the block alive lists
    (`hR0_blk` … `hH1_blk`, `hLU_blk`), `hdzero`, the stage claims parts `hTrIC` and `hTrOC`, the stage LogUp facts
    and dooms (`hLI_stg`, `hLO_stg`, `hdinS`, `hdoutS`), the stage degrees, `O`, `hzk`.
- **2026-11-12, the input endpoint extractor group CLOSED on the merged tree (L58, merged `c80f2311` and checked) and Astra resident writer scoped timing recorded:**
  - **L58 proved (`ex_productionReadyL_epP_codeH`):** one checked extractor for the input commitment's column test and closing openings at the code's real 84-byte `expected-IO` header (`hread`, `hE`, `mk` discharged; `49/49` `[COUNTED]` declarations audited, `0` `sorryAx`/`ofReduceBool` `[CHECKED]`; `l58_tagcheck.py` input Merkle tag + canonical-word refusal with negative control `[CHECKED]`; `RunAbsCheck` `29/29` `[CHECKED]`).
  - **Still open in Lean:** stage define/LogUp/doom facts and `hdzero`/`hdin`/`hdout` (lane L60, joining L57 + L58), and widening `L46-3`/`L56-3` boundary IO slots to wire L49's `block_knowledge_r13_shield` across all 26 blocks (lane L61). **Update 2026-11-16: both are still open after L60/L61; see the entry above.**
  - **Scoped app activation-writer latency (`resident_writer_candidate_20261112/REPORT.md`):** warm-service ABBA on one public 14-token post across 3 categories (A28 binary `80f2b704`, R13 baseline `2ba468f9`, 2 samples/arm) fell from `47.206 s` to `40.9995 s` (`-13.15 %` `[MEASURED]`), writer-only `11.762 s` to `4.081 s` (`-65.3 %` `[MEASURED]`; `26.903 GiB` `[COUNTED]` per worker, `196/220 GiB` qualified service admission/cap).
- **The answer to "are there gaps": yes, and most of the proof's substance is in them.** The strongest top theorem
  (`rt_productionReady_r13`) is a schema with 47 premises: 10 substantive open obligations (the soundness covers
  `halive`, `hdin`, `hdblk`, `hdout`, the input endpoint's `hdzero`, `hread`, `hBal`; completeness O8, O9; zero
  knowledge O12), 20 bookkeeping ones that a concrete instance would discharge, 6 modelling assumptions (the random
  oracle; the Lean verifier and prover equal to the Rust ones; the integer model equal to the code; public weights;
  an unrestricted extractor), 2 rulings and 4 public-data facts.
- **REPAIRED 2026-11-10: GA-1, the top theorem applied the way lane L34 said was empty (lane L39).** The stage
  contracts now check the number of slots, and the repaired contracts are proved to be met by the REAL stage
  verifiers and by the honest segments; the audit's proof of emptiness no longer builds. **CORRECTION
  2026-11-21 (finding L68b-3, checked in Lean by L63 leg 17): the two theorems behind "met by the real stage
  verifiers and by the honest segments" (`rcInc_honest_tables`, `rcOutc_honest_tables`) take a hypothesis that
  is false for every block shape (`∀ s, 1 ≤ slotD P s`, false at the slot after the last), so they say
  nothing as they stood. REPAIRED the same day (L63 leg 18, merged 01:56 UTC): the hypothesis is bounded to
  the schedule's slots and is proved met at every stage verifier (`shdSD_incV`, `shdSD_outcV`), so the two
  theorems now say what was claimed, given their remaining premises on the honest tables.**
  L39 also restated the
  soundness covers in a weaker, correct form and the top theorem in the approved form
  (`rc_productionReadyL_r13_exec_top_range`), but proved none of the covers. Finding L39-2: the per-block soundness
  theorems cannot be plugged in as a run-level premise directly; the link goes through the run's transcript. Lane L43
  is proving the "alive" half of the covers; the doom half and the endpoint follow after L41's block join.
- **2026-11-10, the alive half of the covers begun (L43, merged and checked):** the data the covers talk about is
  built from the verifier's own readers, and at the app's per-block model one of the nine ordered conditions
  (`hal_opA`) is proved outright. Two more (`hal_opB`, `hal_M`) are proved at every block, up to the extraction step.
  The app's top theorem in the approved form is `rc_productionReadyL_r13P_exec_rk`. Lane L45 continues: the stages'
  readers, the extraction, and the remaining six conditions.
- **2026-11-10, the doom half begun (L46, merged and checked):** the per-block doom cover `hdblk` is PROVED at the
  app's per-block model. If a block's relations fail, some check in that block's part of the run started from a false
  claim. The proof goes through the run's transcript and L36's algebra. The app's top theorem was then
  `rd_productionReadyL_r13P_exec_blk`; since L48 it is `og_productionReadyL_epP_exec_blk`, at the real opening
  widths (see L45-2 below). Still open: the two stage covers and the three input-commitment links, and the
  boundary IO slots' polynomials (L46-3), which tie each block to the run's boundary planes.
- **2026-11-10, the stages' algebra (L57, merged) and a thirteenth unmeetable premise (L57-1, High).**
  - **The finding:** L53's stage step lists handed each stage polynomial only the transcript cut before each header
    absorb. That stops before the root, so no fixed polynomial could be the real one (ARGUED). L57 repaired this in
    Lean with "view" lists that also read the header.
  - **Proved:** the hosting premises `hhIn` and `hhOut`. The stages' slot polynomials are now set to the real ones.
  - **Pinned:** IN-C's LogUp head at the app's profile is 15 squeezes, CHECKED against the code and PROVED in Lean.
    The run's count condition holds there, so no split head is needed.
  - **Still to prove:** the stages' define, LogUp and doom facts, and the stages' "claims true" link. Lane L60 is on
    them.
  - **To settle:** L57 also ARGUED (L57-2) that the blocks' LogUp entry has the same fault. The coordinator's reading
    is that L47's proof that the cut determines the root (L47-2) may already answer it. L60 is to settle which is
    right.
- **An eleventh unmeetable premise, found and repaired the same day (L55-1, High; confirmed in the code by the
  coordinator).**
  - **What is wrong:** the code refuses any verdict other than 0 or 1 (classify.rs:1018-1019,
    classify_cli.rs:464). The Lean verdict was any natural number with no such refusal.
  - **Why it matters:** the header absorbs only one byte of the verdict. Without the refusal, the verdict link `hW`
    is false (PROVED), and so is the stage cover `hdout` (ARGUED).
  - **Repair, Lean only:** the code's refusal is put in front of the model's check (`vdChk`). It equals the old check
    on every statement the code can build.
- **2026-11-10, the closing openings and the verdict PROVED (L55, merged).**
  - **What is proved:** the verdict link `hW` at the code's header, and every closing opening after part 0 (the 26
    block boundaries and the output endpoint). Each is at its real geometry: 38 rows, 2^14 columns, rate 1/4, 256
    checks.
  - **Checked against the code:** the geometry, on the real Shieldstral shape export and a real classifier run (24
    checks, 0 failed; 25 single-change copies all refused). No new extraction event was needed.
  - **The app's top theorem after L55 was `cb_productionReadyL_epP_codeF`; since L58 (merged 2026-11-12) it is `ex_productionReadyL_epP_codeH` (and `stgAlg_productionReadyL_epP_exec_real` on L57's stage-view branch; L60 joins both).**
- **A tenth unmeetable premise (L54-1, High, 2026-11-10; confirmed in the source by the coordinator).**
  - **What is wrong:** each block's two boundary slots read the boundary tables (BlockR13Prog.lean:657-659). The
    slot-polynomial argument in L50's alive facts can only see the A, M and H data (RunAliveSl.lean:174). So the
    premise `hsl_blk` cannot be met at those two slots for the real run.
  - **Is the protocol affected?** No. This is a modelling gap again.
  - **What still stands:** L49's block theorem. It takes the boundary data as an explicit input, and the gap appears
    only when it is plugged into the run.
  - **REPAIRED by lane L56 (merged 2026-11-10).** The slot polynomial now also receives the header's boundary data,
    and the premise is PROVED meetable. The positions it reads are CHECKED on a real two-block receipt and in the
    source.
  - **L56 also did:** tied block k to layer k of the export as a premise, CHECKED in the source (L54-2).
  - **L56 found a twelfth unmeetable premise (L56-7, High):** the boundary slots' define draws had the same
    obstruction. It is repaired for the run's kinds data.
  - **Still to widen the same way:** L46's per-block doom model at the boundary IO slots (L46-3), and L49's block
    statement's boundary inputs (L56-3). Wiring `hblk` from L49's theorem waits on both.
- **2026-11-10, the run-level wiring begun (L54) and the stages chosen (L53).**
  - **L54:** the run-level link "no doomed opening means every claim is true" (`hsem`) is PROVED on an accepted run.
    From it, the slot condition at the blocks follows, except at the two boundary slots (L54-1 above). All 26 layers'
    programs are PROVED to have the slot shape the run assumes.
  - **Open from L54:** nothing yet ties block k's verifier to layer k of the export (L54-2). Lane L56 takes it.
  - **L53:** the two stages' step lists are chosen once to match the code's stage verifiers, CHECKED on a real
    classifier receipt (108 checks, 0 failed). The stages' alive conditions and doom covers are reduced to named facts
    about each stage's own algebra. Lane L57 is proving those from the stage soundness theorems (L12, L15).
- **A ninth unmeetable premise (L51-1, High, 2026-11-10; confirmed in the code by the coordinator).**
  - **What is wrong:** the code absorbs the classifier's input root only once, as the last 32 bytes of an 84-byte
    header message (`expected-IO`, classify.rs:1147-1153 and :1283). The Lean model read roots only from 32-byte
    absorbs. So L48's premise `hInAbs` is false at the real run (PROVED), and so is the route to the input
    commitment's closing opening and to the link `hBal`.
  - **Is the protocol affected?** No. The root is bound before every challenge (ARGUED); the gap is in the model.
  - **REPAIRED the same day, Lean only (repair B; lanes L51 and L52, merged and checked).** The extraction now reads
    the root where the code puts it. Several premises are now PROVED at the code's real header: the input
    commitment's closing opening, its column test built from that opening, and the links `hwin` and `hBal`. The extra
    extraction event's cost is PROVED: the R13 budget is 55,852,891 of 67,108,864 units (83.2 %).
  - **The app's top theorem to cite is now `eb_productionReadyL_epP_codeT`.** It has 124 binders against L50's 136.
  - **Still open at the input endpoint:** one checked extractor for the test's columns and the openings, with its
    failure event; `hread`, `hE`, `mk`; and `hdzero`, which waits on lane L53's stage lists.
  - **L52-5 answered from the code:** both receipt readers refuse any field word that is not fully reduced
    (`private_block/wire.rs:211-216`, `token_io.rs:1512-1515` and `:1601-1610`). So the Lean extractor is right to
    drop such columns.
  - **For Victor:** whether to also fold a one-line code change into W16R3. It would absorb the root on its own, so a
    later re-proof can use the simpler model. That is D79, open. The Lean side of that change is already PROVED.
  - **Also done by L51:** the run header is now the code's in Lean, checked against a real receipt by replaying it
    under BLAKE3 to the code's own binding (29 checks, 0 failed; 20 negative-control cases as required).
- **2026-11-10, the alive half continued (L50, merged).** The six remaining alive conditions are reduced, at all 26
  blocks, to three block-level facts read at each block's place in the run. Those facts are argued to follow from
  L16's, L36's and L47's block results, but they are not yet wired in. The stage parts are still premises. The app's
  top theorem is now `ra_productionReadyL_epP_exec_alive`. Lane L53 is taking the two stages: which stage steps the
  run lists, their alive conditions and their doom covers. Finding L50-1 showed these must be chosen together.
- **Soundness of the 26 blocks is assumed at run level (GA-3).** No top theorem uses a block theorem yet; the blocks
  enter only through the premises `hdblk` and `halive`. Since L49 the app's block statement itself has no
  block-level premise left; lane L54 is wiring it into the run. Zero knowledge of the run is assumed outright (GA-2).
- **The plan, in order:**
  1. DONE 2026-11-10 (L39): repair GA-1;
  2. DONE 2026-11-10 (L40): a run model with one shape per block, so the real Shieldstral classifier is
     representable (GB-2);
  3. prove the soundness covers, wiring in the per-block results (L31, L35, L36);
  4. a concrete Shieldstral instance and one theorem stated at it (GA-4, GB-3), with the public data read by the
     verifier as FlashProve does;
  5. an executable whole verifier tested on real Shieldstral T128 receipts (GB-4, GB-6), and Lean mirrors for the
     unmirrored checks (GB-5);
  6. completeness (O8 to O10), then zero knowledge (O12) after Victor's rulings D75 (1), (2) and (6).
- **No end-to-end theorem about the real app exists yet.** Every top theorem is "proved, given named premises". Its
  verifier is a skeleton over abstract parts (GB-3), and no runnable whole-run Lean verifier exists (GB-4).
- **CLOSED 2026-11-10: the approved statements now pin the leakage (GB-1; Victor's ruling D76, lane L42).** The
  approved gate is `ProductionReadyL`, which names the allowed leakage; for the media classifier it is
  `classifyLeak`: T, d, the layer count, and whether the request is served. A protocol that publishes its input passed
  the old gate and provably fails the new one (`leaky_not_productionReadyL`). Zero knowledge is now asked for q, R ≤
  2^64, where the computed error meets the target, so that premise can be met.
- **CLOSED 2026-11-10: the run model now represents the real Shieldstral classifier (GB-2; lane L40).** Each block
  has its own shape. The app's real model, read from its own verifier export (26 distinct calibrations: the norm
  constants differ in every layer, L40-1), is proved to be an instance (`shield_circuitIff`), and every gate is
  re-indexed to it (`rt_productionReadyL_r13P_exec_range`). Only these per-block `…P` gates apply to the app. The
  approved model is now also computable and was run against the Rust witness on the R13 fixture (69,018 checks, 0
  failed). Still not compared: the trained goldens (they need the weights) and a multi-block run.
- **Every Lean-versus-Rust test is on small development receipts** (T = 32, one or two blocks, synthetic weights).
  No Shieldstral T128 receipt and no 26-block run has been checked (GB-6). Several verifier checks have no Lean
  mirror and no test (GB-5).
- **The integer model was not compared with the 8B, Shieldstral or TinyLlama goldens** as the statements document
  says; it was compared on one synthetic block and one width-16 rung (GB-8).
- `CircuitIff` adds nothing to the gate on its own; its content reaches the protocol only through `KnowledgeSound`
  (GB-9).
- **2026-11-10, Victor ruled every open question (D76, D77, D78):** the allowed leakage is written into the approved
  statements and the zero-knowledge range is q, R ≤ 2^64 (lane L42 amending `Statements.lean`); the corrected input
  opening at the largest radius is the production instance; a single-calibration Shieldstral export for W16R2,
  accuracy check first; W16R3 gets C1, C2, C3, C5, C7 and the token stages, not C4 or C9; the prover shortcut
  `HL_A26_KEPT` is on for the app, the verifier shortcut is not.
- **THE APP'S BLOCK: no block-level premise left, at all 26 Shieldstral layers (L49, merged 2026-11-10).**
  - **What is proved:** `block_knowledge_r13_shield`. For each of the 26 real layers, at that layer's own program,
    shape and calibration: the chance that a block is accepted while its relations fail is at most the target error.
    The same holds at the R13 development rung (`block_knowledge_r13_rung`).
  - **Gone from the statement:** every block-level premise. That covers the slot program, the public tables, the six
    hosts' identities, the helper layer and the whole lookup side.
  - **Lookup count:** 66,977,792 for the app's block, with the exp and ACT tuples. It is PROVED within 2^26, which
    settles L47-4's estimate.
  - **Checked against the code on a real R13 rung receipt:** the host public tables (106 checks committed, 170 in the
    full corpus, 0 failed, every negative control caught) and the LogUp sum claim (113 checks, 0 failed).
  - **What it still assumes:** run-level premises; that the verifier is the code's; four profile facts (the sum claim
    and three slot kinds), CHECKED at the rung and ARGUED at Shieldstral (L49-LOOK-1); and the public data.
  - **The first real Shieldstral block was checked in Lean (gap GB-6 narrowed).** L49's sub-agent proved and verified
    layer 0 of the app's T128 export on the CPU. Prove took 3.9 s and verify 0.1 s, out of 213 s in total (MEASURED,
    one run on the shared Mac).
    - **Result:** Lean agrees with the code on 210 checks, 0 failed, with 27 of 27 negative controls caught. It
      computed 9.19 M table entries itself. The LogUp sum claim's 106 parts match.
    - **Not yet:** the 7 weight folds need the full corpus outside the repo. That run was stopped to free the build
      queue, not failed; it is to be re-run off-peak (about 20–30 min).
    - **Not end-to-end:** the block's input is a fixed public token sequence, not the app's prompt path (L49-PUB-5).
  - **Not yet:** the run-level top theorem does not use this block statement yet (GA-3). Lane L54 is wiring it in.
- **Block level at the W16R2 development rung: no block-level premise left (L47, merged and checked 2026-11-10).**
  - **What is proved:** the one-block statement at the W16R2 rung (`block_knowledge_look_w16r2_rung`). The table
    slot's identity, the lookup side's tables, multiplicities and helper relations are now proved from the committed
    data.
  - **Checked against the code:** the public tables were compared by value on real rung receipts: 254 and 94 checks,
    0 failed, and every negative control was caught.
  - **What it still assumes:** run-level premises (the random oracle, the commitment, the code's rung verifier) and
    public data.
  - **This is a development shape, not the app's block.** At R13, the app's format, only the table slot's identity is
    done (at the rung and at all 26 Shieldstral layers).
  - **Next:** the rest of the app's block at R13. DONE by lane L49, above.
  - **Finding L47-4:** the lookup count lane L36 used left out two tuple kinds. The corrected count at the app's block,
    66,977,792 with the table term, still fits under 2^26 (margin 131,072; ESTIMATE, L49 is to prove it), so L36-1's
    bound holds.
  - **Correction to my earlier checks:** the merged-tree checks of L41–L46 audited the axioms of lanes L9–L40 only. Each
    of L41–L46 was audited in its own worktree. From L47 on, the merged check audits every lane, L41–L47 included.
- **Block level, later on 2026-11-10 (L41 and L44 merged and checked; the full Lean build 3703 jobs):** the one-block
  statement is joined at all six host slots of the W16R2 rung (`block_knowledge_host_w16r2_rung`). The block's
  table layout is checked against a real receipt through a test-only Rust export: 1,685 checks, 0 failed. The R13
  slot program is written and confirms the app block's derived counts (146 / 54): 2,041 checks, 0 failed. Left at
  block level: one table slot's identity and the lookup side (lane L47), then the same at R13 and at all 26 real
  layers.
- **Block level, 2026-11-10 (L35 and L36 merged and checked; the full Lean build 3652 jobs):** the block's `define` is
  a Lean slot program checked against a real development receipt (143 checks, 0 failed), and the block's relations
  and lookups follow from the slot claims. L41 is joining the two halves into one block statement whose only
  remaining premises are run-level and public data.
- **An eighth weaker-than-claimed result (L45-2, High, 2026-11-10; confirmed in the code by the coordinator).**
  - **What is wrong:** the Lean opening model fixes every opening's width at 2^14, which is the block openings'
    geometry. The code's registered tier opens the two stages at 2^12 and the classifier's INPUT commitment at 2^8,
    rate 1/8, with 2,048 encoded columns.
  - **Consequence:** the top theorem cannot yet be applied to the app's stages and input commitment.
  - **Also affected:** lane L26's corrected input-opening instance, which Victor adopted in D77, was built on the block
    geometry. The ruling stands (the unique-decoding radius at its largest). Its numbers do not: at the real geometry
    the radius is about 768 of 2,048 columns, not 24,448 of 65,536. The register records this correction as D77a.
  - **REPAIRED the same day by lane L48 (merged 2026-11-10).**
    - Each opening's width is now a parameter. Every old theorem still holds at the block width.
    - The real widths are named and checked against the code: the stages at 2^12, rate 1/4; the input commitment at
      2^8, rate 1/8. The comparison ran 29 checks, 0 failed, and all 21 deliberately altered copies were refused.
    - The input commitment was rebuilt at its real width. Radius 768 is PROVED and is the largest possible. The
      column test is ≤ 2^-173 per query, which confirms D77a's estimate. Victor's D77 (1) instance is now
      `classifyProtocolUExecEp`.
    - **The app's top theorem to cite is now `og_productionReadyL_epP_exec_blk`.** It has the stages at 2^12, the
      blocks at 2^14, the input commitment at radius 768, and L46's per-block cover. The older
      `rx_productionReadyL_r13P_exec_own` is still true, but the real run cannot meet its premises (L48-4).
    - **Still open there:** the closing openings after part 0, the endpoint's reading of the run, the six remaining
      alive conditions, the covers `hdin`, `hdout` and `hdzero`, and a new small premise `hInAbs`. The header's
      absorption of the input root is not modelled yet (L48-3, Medium). `hInAbs` then turned out to be false at the
      code (L51-1, above). L50's `ra_productionReadyL_epP_exec_alive` restates this theorem with the alive
      conditions reduced.
- **L45, the alive half continued (merged 2026-11-10):** the stages' accumulator readers, and the run's own Merkle
  work and extraction. The extraction premise is gone, and every part's A, H and M opening facts are proved (at the
  block geometry; see L45-2 above).
- **A fifth weaker-than-claimed result, found and repaired by lane L36 (L36-1).** Every block statement since L21
  assumed the 8B block's lookup count (35.2M), but the app's Shieldstral block makes 64.3M lookups. So L31's
  statement for the app's block said nothing about it. L36 re-proved the chain at a bound of 2^26, which the app's
  block meets; cite `block_knowledge_alg_r13_shield_lk26` for the app's block.
- **Against FlashProve:** FlashProve has one closed theorem about one concrete Lean verifier. Ours is a gate over
  abstract parts. Closing the difference needs a concrete classify-run verifier with per-block shapes, the public
  data as a value, the parts proved at that instance, an executable form run on real receipts, and the leakage fixed
  by a ruling.

**2026-11-05: efficiency first (Victor). Plan: `ZK60_EFFICIENCY_PLAN_20261105.md`. Phase A results so far
(byte-preserving, measured on the Mac, every receipt verified; `results/zk60_effplan_20261105/`):**
These timings use synthetic diagonal public weights at the true 8B geometry, so dense-weight work is not yet measured
here. The rates count proving and witness work. Verification time is recorded separately, as
`ZK60_THROUGHPUT_TARGET.md` asks: about 2.3 s per receipt, from four stream receipts verified in 9.3–9.9 s.

| One W16R2 8B T128 request, 32 blocks, forks N = 6 | before (2026-11-04 night) | now |
|---|---:|---:|
| preflight (A2) | 0.35 s | 0.08 s |
| the sealing pass, the serial forward chain (A4: weight products on the GPU, exact; A15: its own 8-thread pool) | 5.45 s | 3.3–3.4 s |
| the fork run's host work (A11: one rayon pool per fork, not one shared pool) | about 0.5 s per block | stream +19%, proof only −9.5% (A/B, both orders) |
| the device slots' tables, 1.32 GB per block (A12: built on the GPU, not the CPU) | about 47 ms per block per fork | stream +5%, proof only −6.5% (A/B, both orders) |
| the openings' store folds (A8: row-sparse, prefetched, 16-bit lanes) | A 24.6 ms, H 31.5 ms per fold | stream +2.2%, proof only −2.9% (A/B, both orders) |
| the forks' host sums (A14: summed exactly, reduced once) | — | proof only −2.8%; the stream unchanged when re-checked on top of A15 (A/B, both orders) |
| the sealing pass's thread pool (A15: 8 threads, not the 32-thread global pool) | sealing 4.3 s | one request −10.5%, stream +16.1% (A/B, both orders, every pair) |
| the forks' lookups and repeated public checks (A17: lookups read in place; the preflight's check record reused) | — | proof only −3.6%, stream +2.6% (A/B, both orders, every pair) |
| the sealing builder's serial work (A16: cached layouts, parallel loops, one public check per block) | sealing 3.5 s | **sealing 1.5–1.7 s**; one request −23.8%, stream +12.8% (A/B, both orders, every pair) |
| the forks' table helpers and registry re-check (A18: inverse tables reused; the preflight's record stands in for `define`'s check) | 4.65 ms per block | 0.78 ms; neutral overall: one request −1.9%, proof only +0.7%, stream +0.3% (A/B, both orders) |
| production's D55 path proves with the blocks its sealing pass loaded (A19: no second load of all 32 blocks) | 19.3 s per request in production | **15.3 s**; one request −20.9% (A/B through production's function, both orders, every pair) |
| production's per-request host work (A20: the loads 4 layers ahead on their own threads, the record's digest beside its SHA-256s, the receipt written by 16 threads) | 16.1 s per request in production | **8.0 s**; one request −50.1% (A/B through production's function, both orders, every pair) |
| production's host hashing (A21: SHA-256 on the Arm SHA-2 instructions, in-tree; the block digest as BLAKE3's tree in parallel) | 7.86 s per request in production | **7.23 s**; one request −8.0% on the merged tree (−10.5% in the agent's 6-pass A/B), every pair; the verifier −30% |
| **one request from its input, all witness work on the clock (the harness: the model already in memory)** | 11.1 tok/s | **23.4–23.9 tok/s** (best 5.35–5.47 s) |
| **one request through production's `stack-prove` path (each layer loaded and hashed per request; synthetic 8B stack)** | 6.6 tok/s (19.3 s, before A19) | **18.3–18.8 tok/s** (best 6.82–6.98 s) |
| **production's stream, `stack-serve` (A22: the model loaded once, one request's sealing beside the last one's proof; A23: the resident blocks shared, their startup digests and checks reused, D72/D74), 4 requests, steady** | — (no production stream before A22; 29.2–29.7 with A22 alone) | **32.4–32.6 tok/s** (amortized 27.5–27.8; 8 requests 31.9–32.2 steady, 29.4–29.7 amortized; one request 20.2 tok/s) |
| **a stream of 4 requests, steady (the harness)** | 15.9 tok/s | **32.3–33.4 tok/s** (amortized 28.8–29.6; latency 5.8–10.9 s). Re-measured 2026-11-17 on the current build, the harness's `serve4` arm: **35.5 tok/s** steady (amortized 29.7; one request alone 21.0; one block's proof core 268 ms, GPU busy 35% of it) [MEASURED by Antigravity, medians of 6 and 7 warm passes; reviewed, `results/zk60_claude_review_20261116/BATCH6_REVIEW.md`; one session, not an A/B against the older binary, so the difference is not attributed to any change]. Witness (sealing) pass profiled the same day: **2.2 s alone, 3.35 s beside a proof** (x1.51 to x1.56). Alone, 71% to 75% of it has no GPU witness product in flight, and the largest piece is the 31 gaps between blocks, about 36 ms each (1.17 s); what code fills those gaps is not measured yet (a sampler split is running, `results/zk60_claude_batch8_sealing_split_20261117/`). A third lane gives no gain today (about 2% slower, at the noise floor). The two-lane stream is balanced on both terms: the prove call beside sealing is 3.70 s and (sealing + write + prove)/2 is 3.64 s, against a 3.67 s cadence, so 50 tok/s (2.56 s per request) needs the prove call and the sealing side both down by about x1.3 to x1.45 [MEASURED by Antigravity, medians of 6 warm passes, the harness's synthetic stack with the GPU trace on, a session 1% to 2% slower than the one above; reviewed and recomputed, `results/zk60_claude_review_20261116/BATCH7_REVIEW.md`; the last sentence is the coordinator's ARITHMETIC]. The same traces read by phase: in the stream the prove call runs on a **saturated GPU for about 70% of its length** (2.5 to 2.7 s of 3.5 to 3.8 s), half of that GPU time is the five domain zero-check sumchecks, and the host-only rest is 1.0 to 1.2 s. GPU work alone is 2.5 to 2.7 s per request against the 2.56 s that 50 tok/s needs, so on this machine the target needs GPU work removed as well as host time; on a faster GPU the host-only time and the sealing pass would be the limit [RECOMPUTED from the kept traces by one agent, `results/zk60_claude_review_20261116/STREAM_GPU_PHASES.md`, not cross-reviewed; the floor is a MODEL]. The sealing pass split by function: half of it (1.07 of 2.18 s) only finishes the previous block's witness, about 0.3 s of that repeats a public check [MEASURED by sampler, one Claude agent, `results/zk60_claude_batch8_sealing_split_20261117/REPORT.md`; cross-reviewed by Antigravity, stands with notes: in unsampled time the half is about 0.95 s]. **A33 stage 1, a patch that drops the repeat on the sealing chain (merged on the working branch 2026-11-17 19:48 UTC as `a6eee4b0`, not pushed, after Antigravity's cross-review and Sol's and Astra's word that no source pin covers the files; source commit `b2330b16`; the reference binary `aaaab7e6...` is now the pre-A33 build):** one request alone 6.14 to 5.89 s, its sealing pass 2.181 to 1.906 s; the two-lane stream does not gain: over eight runs (24 passes per arm) the patched side is 0.2% to 0.9% slower, not separated from noise, and the 0.3 s saved in the sealing pass reappears as waiting (lane admission +0.28 s, prover wait +0.32 s), because the prove call paces the stream. So the second stage of this item (moving the witness-only work off the forward chain) would buy latency only and is not started [MEASURED by one Claude agent, A B A B, 12 warm passes per arm against the reference binary; byte gates equal; awaiting cross-review and Sol's and Astra's word on their source pins]. A34, running the 31 boundary commitments concurrently, was investigated and closed: it needs a change to a pinned file and would save about 0.10 s |
| proof only | 22.7 tok/s | **32.5–34.2 tok/s** (best 3.75–3.94 s; it varies from run to run on the shared Mac) |
| **the media app (Shieldstral classifier, R13 blocks, T128, 3 category proofs per post), through the app end to end: every receipt freshly verified, publication included (A24, 2026-11-07, merged 9be693d0; development mode `shieldstral-fast`, privacy statement pending, not production)** | 0.17 proved tok/s (r16b, CPU 2 threads; Astra 2026-11-05) | **one post 5.5 tok/s (70 s); an 8-post stream 11.4 tok/s** (269 s; second half 15.4) [MEASURED, public posts, single runs on the shared Mac] |
| **the media app with lane A26's binary (the same receipts byte for byte; the CPU work per category proof cut by a third; development mode `shieldstral-fast`, privacy statement pending, not production)** | A24: native stream 11.25 tok/s, one post 55.2 s; app stream 11.4 | **native stream 14.10 tok/s (+25%, A/B pairs both orders), one post 46.7 s (+18%); through the app: stream 13.8 tok/s, one post 54.4 s (7.1 tok/s); proof only 15.5** [MEASURED; app rows single runs] |
| **the media app with lane A27's binary (the same receipts byte for byte; the GPU work per category proof cut by 28%; development mode `shieldstral-fast`, privacy statement pending, not production)** | A26: native stream 14.27 tok/s, one post 46.9 s, proof only 14.7 | **native stream 16.86 tok/s (+18%, A/B pairs both orders, every pair), one post 44.2 s (+6%), proof only 17.7 (+21%); through the app: stream 16.3 tok/s, one post 47.8 s (8.0 tok/s)** [MEASURED; app rows single runs] |
| **the media app with lane A28's binary (the same receipts byte for byte; the commitments' GPU time cut by 9%, one proof's by 3.9%; two server settings; development mode `shieldstral-fast`, privacy statement pending, not production)** | A27 re-measured beside it: native stream 16.42 tok/s, one post 43.3 s, proof only 17.75 | **native stream 16.66 tok/s with the binary alone (+1.5%), 16.90 with the two settings (+2.9%; A B C C B A, mirrored order); one post 42.0 s (−3%); proof only 17.82 (no difference); through the app: stream 16.8 tok/s, one post 49.9 s (7.7 tok/s), one long post 125.5 s** [MEASURED; app rows single runs, not pairs: A27's app run of 2026-11-07 measured 16.3 tok/s, 47.8 s and 127.0 s] |

- The CLI's witness cache is now sized to the machine (A3).
- A row census: 52% of a block's committed rows are LogUp helpers, the target of the B4 and B5 protocol levers.
- **A7 (GPU timestamps): the fork run is not GPU-bound** [MEASURED].
  - In the forks phase the GPU is busy only 53–59% of the time. It sits idle when all six forks are doing host work at
    once.
  - A fork's host work per block takes 0.47–0.62 s with six forks running, against 0.22 s alone, while only about 20
    of the 32 cores are busy.
  - Per-thread GPU queues did not help once the A/B ran in both orders (+1.4% proof only, −2.7% stream). They stay
    opt-in.
  - The zero-check kernel work (A6) is deferred, since kernels are not the limit.
- **A11 found and fixed the cause** [MEASURED]: the six forks shared one rayon thread pool, so each fork's parallel
  steps waited behind the other forks' work. Each fork now has its own pool. Byte-identical; the A/B was repeated
  independently on the merged tree.
- **A12: the device slots' tables are now built on the GPU** [MEASURED]. Every table word is checked equal to the CPU's;
  the A/B was repeated independently on the merged tree. The forks phase is now about 3.9–4.0 s, against about 2.75 s
  of GPU work.
- **A8: the store folds are 2–2.5× faster** [MEASURED]. There was no Gram folding to do (each opening already reads its
  rows once); the fold was waiting on memory. The independent A/B gain is smaller than the agent's (−2.9% against
  −5.1% proof only). One note for the privacy gate: its fast path makes the prover's time depend slightly on whether
  the hidden words are 16-bit.
- **A13 did not pay, and A14 helped proof only but not the stream** [MEASURED]:
  - A13, doing each block's before-challenge work during the sealing pass: what the forks saved, the sealing pass lost.
  - A14's lazy sums: proof only −2.8%, the stream −1.8%. Re-checked on top of A15, the stream is unchanged; they stay on.
- **A15: the sealing pass now runs in its own 8-thread pool** [MEASURED].
  - On the 32-thread global pool, 25 of its 40 CPU-seconds were rayon's own waits and spins.
  - Independent A/B on the merged tree against production's previous form, every pair: one request −10.5%, the stream
    steady +16.1%. Byte-identical.
  - Phase A's expected Mac result (16–18 tok/s for one request, 22–25 for the stream) is now met.
  - The stream is now balanced: about 4.4 s of proof per request against about 4.6 s of sealing beside the forks.
- **A17: the forks' host work is 10% lower** [MEASURED].
  - At W16, lookups are read straight from the witness planes instead of being copied first (about 220 MB of fresh
    pages per block [INFERRED]).
  - Each fork reuses the preflight's record of its block's public checks. The record is used only for that very block
    object at that shape; anything else re-checks.
  - Independent A/B on the merged tree, every pair: proof only −3.6%, the stream steady +2.6%. Byte-identical.
  - On its own, A17 left the stream limited by sealing: about 3.9 s of proof per request against about 4.4 s of sealing
    beside the forks. A16 (below) fixed that side.
- **A16: the sealing pass is twice as fast** [MEASURED].
  - The builder's serial work fell from about 1.1 s to 0.04 s per pass. The block layouts are now cached per
    geometry, the per-position loops and normalization run in parallel, and production checks each block's public
    data once instead of three times.
  - Independent A/B on the merged tree through production's builder, every pair: one request −23.8% (17.4 → 22.8
    tok/s), the stream +12.8% steady and +17.1% amortized. Byte-identical; refusals unchanged.
  - **The stream is now limited by the six proving forks** (about 3.9 s per request) and no longer by sealing (about
    2.6 s beside the forks). Its steady rate is the forks' own, about 33 tok/s. The forks' host work and W16R3 are
    the next levers.
- **A18: two small fork savings, neutral overall; A13 now pays but is not in production yet** [MEASURED].
  - Each fork's table helpers reuse inverse tables already made (4.65 → 0.78 ms per block), and the preflight's record
    replaces `define`'s repeated registry check. Independent A/B on the merged tree, both orders: one request −1.9%
    (4 of 4 pairs), proof only +0.7%, stream +0.3%. That is within noise; both stay on and `0` restores either.
    Byte-identical.
  - A13's window (each fork's before-challenge work done during the sealing pass) now pays, because the stream is
    fork-bound. In the harness, at window 16: the stream +5.0% steady (6 of 6 pairs), one request −2.3%, about 12 GiB
    more memory. It stays off until production's D55 path can use it; A19 is doing that port.
  - Adding short parallel regions to the forks made them slower, since six fork pools already fill the cores.
- **A19: production's own path, measured for the first time; 21% faster; a gap to the harness found** [MEASURED].
  - `stack-prove --d55-workers` now proves with the blocks its sealing pass already loaded and checked, instead of
    loading all 32 again. Independent A/B on the merged tree through production's function, every pair: one request
    −20.9% (19.3 → 15.3 s). Byte-identical. H-1 still holds (D68, security owner's reading).
  - A13's window now works from production, but stays off: one request −0.4% to −1.0%, inside the noise, for 10–30
    GiB more memory. Production proves one request per process, and the window paid only on the harness's stream.
  - **Production's one request is 15.3 s = 8.4 tok/s, against the harness's 5.4 s = 23.7.**
    - The harness keeps the model in memory. Production loads every layer again for each request and hashes its
      record. Those loads slow the witness builds beside them about 5×, so the sealing pass takes 9.1 s instead of
      about 1.5 s.
    - Writing the 819 MB receipt adds about 1.9 s.
    - A real export also reads and pads the weight files, so production's figure is a lower bound until a trained 8B
      export is measured.
  - The harness rows above are what a server that keeps the model in memory could reach. They are not what today's
    one-request CLI gives.
- **A20: production's one request halved, 16.1 → 8.0 s (16.3–16.9 tok/s)** [MEASURED, A/B on the merged tree through
  production's function, every pair; byte-identical; H-1 still holds, D71].
  - SHA-256 runs in software on this Mac (about 0.5 GB/s). Each layer's record took 252 ms, and the receipt write was
    mostly frame hashing.
  - A19's "the loads slow the builds 5×" was a clock artifact: the builds take 40 ms each, and the sealing pass was
    waiting for its loads. With 4 loads ahead on their own threads, the record's digest beside its SHA-256s and 16
    receipt writers, the sealing pass fell from 9.7 to 3.3 s and the write from 1.95 to 0.33 s. The prove call (4.3 s)
    is now more than half of the request.
- **A21: host hashing, 8–10% off production's one request** [MEASURED, every pair; byte-identical].
  - SHA-256 now runs on the Arm SHA-2 instructions, written in-tree with no new crate: 0.5 → 2.3 GB/s.
  - The block digest is BLAKE3's own tree, hashed in parallel: 115 → 6 ms.
  - Production's one request: 18.3–18.8 tok/s. The verifier is 30% faster.
- **A22: production now has a stream form, `stack-serve`: 29.2–29.7 proved tok/s steady** [MEASURED, merged tree,
  independent A/B; D70].
  - It loads and checks the model once, then proves one request per input line. Each request's sealing runs beside the
    previous request's proof.
  - Each request has `stack-prove`'s statement identity, receipt size and frames, and passes `stack-verify`. Randomness
    is fresh per request.
  - H-1 holds per request: a refused or failed request leaves the stream running (D73).
  - **One data owner per process** (D73). A request's latency shows the previous request's timing.
  - **The gap to the harness (32.7 on the same tree) is about 11%:** the preflight re-hashes 32 block copies, and the
    forks slow beside the next request's copy of 7.8 GB of layers.
  - D72 allows CS-6 to use a digest kept with the block.
- **A23: production's stream within 2% of the harness, 32.4 tok/s steady** [MEASURED, merged tree, independent A/B,
  4 of 4 pairs].
  - The resident blocks are shared across requests instead of copied (+7.9%).
  - Their startup CS-1/CS-4 pass is reused at an equal shape (D74, +4.4%). The verifier still runs every check.
  - Peak memory is down from 60 to 46 GiB.
  - One request through the server: 20.2 tok/s.
  - What is left is the prover core: the fork run is 3.64 s of a 3.93 s period.
- **D63 Lean, the block-level `CircuitIff` proved (second round, 2026-11-06)** [PROVED; MEASURED for L1].
  - `block_circuitIff : CircuitIff (blockModel S P) (blockArith S P)` is an instance of the approved statement: a W16R2
    block's constraint system is satisfiable exactly when its output is the integer model's. `run_circuitIff` chains
    blocks through their boundary planes. Both are at the block's logical positions.
  - Newly in the iff: the matmul hand-off (every hosted value below 2^58, so the 2^62 premise is proved), RoPE, the
    products, the exp and SiLU lookups, and the gate with its class.
  - The full Lean build is green, with no warnings, `sorry`, `native_decide` or new axiom.
  - L1: the fixture passes 101,956 checks and the T = 128 rung 760,388 checks, 0 failed.
  - **Premises left:**
    - what `Satisfies` asserts, which is L3's to discharge: the zero-checks, the hosted sums and the row sums;
    - the LogUp premise, stated exactly: every looked-up tuple is in the code's table;
    - the layout map;
    - the run's boundary link.
  - **Fourth round (merged after the second): the whole forward pass.**
    - `tokenRun_circuitIff` covers the prompt ids, stage IN, every W16R2 block and stage OUT: the run's constraints
      are satisfiable exactly when the attested next token is the integer model's. The argmax ties go to the lowest
      id, as the code's `first_argmax` does.
    - `classifyRun_circuitIff` does the same for the classifier verdict.
    - The Low stack's int16 product is now inside `block_circuitIff`.
    - L1: stage OUT and OUT-C pass 992 checks, 0 failed.
    - Further candidates C10–C13 are estimates. C12 would drop the last block's dead rows, about −2.5% of a run, but it
      is a model change.
  - Not modelled: DD and the sealed-selector variants.
  - **Next:** compose with L3, which turns an accepting transcript into `Satisfies`; then the layout map; then
    `ProductionReady`. Both touch what W16R3 changes, so they wait for its freeze.
- **D63 Lean, the two statements assembled (generic, 2026-11-06)** [PROVED; `formal/ZK60Formal/Assembly.lean`,
  `ZK60_LEAN_ASSEMBLY_20261106.md`].
  - **Statement 2:** `semanticHiding_of_zeroKnowledge` turns zero knowledge into the "learns nothing about any
    property" form exactly as approved. So the receipts' hiding reduces to building one simulator.
  - **Statement 1:** `knowledgeSound_of_extract` turns an extractor of a satisfying witness into knowledge soundness,
    using `CircuitIff`. This is where the L3 soundness work and the L2 `tokenRun_circuitIff` meet.
  - **The gate:** `productionReady_of` assembles `ProductionReady` from its parts. `binding_of_colCommit` derives
    binding from the proved Merkle binding.
  - No gap was found in the approved statements.
  - **What is left for a production profile:**
    - the Lean `Protocol` instance, its prover and verifier (L5);
    - the per-profile extraction (L3 composed, the layout map, the M opening under Fiat–Shamir);
    - completeness (that an honest prover is accepted, which nothing proves yet);
    - the column-commitment instance for binding;
    - the zero-knowledge simulator (Fiat–Shamir programming, composition over the run, R receipts).

    Most of these wait for W16R3's freeze.
  - **The generic halves of the last two, proved the same day** [PROVED; `CompleteSub.lean`, `ZKHybrid.lean`].
    - **Completeness:** every sub-protocol model accepts its honest prover. That covers the sumcheck (masked,
      extended and CFS forms), the zero-check, LogUp (refusing only with probability at most M/|F|), the openings,
      M's tests and the Merkle paths. They compose into the approved `Complete` form, where each refusal is about
      2^-111 against the 2^-40 target.
    - **Zero knowledge:** the random-oracle programming lemma and the R-receipt hybrid, ending in
      `zeroKnowledge_of_hybrid` and its target corollary.
    - What is left per profile: the Lean prover and verifier, the per-receipt simulation step, the layout links, and
      the extraction.
    - **Finding A5, a ruling owed later:** summing the per-receipt bounds leaves a q·R cross term that the approved
      zero-knowledge target has no slot for. It matters only at absurd scales (about 2^126 queries and 2^118
      receipts). The fix is a sharper per-profile argument, or a cross term in the target, or a cap on R.
- **D63 Lean, L5's foundation: the verifier's primitives in executable Lean (2026-11-06)** [PROVED; MEASURED for the
  agreement check; `ExecField.lean`, `ExecTranscript.lean`, `ExecMerkle.lean`, `ExecBlake3.lean`;
  `results/zk60_lean_l5_20261106/`].
  - The field (Goldilocks and its quadratic extension), the Fiat–Shamir transcript and the Merkle column check are
    written in Lean as the Rust code runs them. Each is proved equal to the model the soundness proofs use:
    - each field operation is the field's;
    - the transcript is the Fiat–Shamir chain, and its challenges are the modelled ones;
    - the column check accepts exactly when the Merkle opening holds, so Merkle binding holds for the program itself.
  - BLAKE3 is written too, in its three modes. It stays the random oracle, so it is tested, not proved.
  - Agreement with Rust: 5,553 checks, 0 failed, including the official BLAKE3 vectors and three whole PCS openings
    replayed. A negative control of six single changes fails exactly 6.
  - On the merged tree: zkp-core's 81 tests and the export test pass, and the regenerated corpus is byte-identical.
    The Lean build has 3449 jobs and no warning. 74 declarations use at most `propext`, `Classical.choice` and
    `Quot.sound`. The L1 check still gives 101,956, 0 failed.
  - W16R3 changes none of these.
  - Finding L5-2 is already handled in the code. `Fp2::from_bytes` would read a word w ≥ p as w − p, but no decoder
    calls it. The block receipt decoder (`wire.rs`) and the ffn_v3 decoder refuse any word ≥ p, so the Lean decoder
    must copy that refusal.
  - **Left for the per-profile verifier, after W16R3's freeze:**
    - the `Protocol` instance and the receipt decoder;
    - the sumcheck and LogUp arithmetic;
    - the opening's checks (B1 changes the PCS encoder);
    - M's mask check and the D55 run schedule, each proved equal to its model;
    - a corpus from real W16R3 receipts.
- **D63 Lean, L6: the generic sumcheck verifier in executable Lean (2026-11-06)** [PROVED; MEASURED for the agreement
  check; `ExecSumcheck.lean`, `ExecMle.lean`, `ExecCfs.lean`; `results/zk60_lean_l6_20261106/`].
  - Every block slot checks its sumchecks through zkp-core's one generic verifier. That verifier now exists in Lean,
    together with its interpolation, its eq and multilinear evaluations and its zero-knowledge mask pieces.
  - **Main theorem (`scVerify_accept_iff`):** the program accepts a sumcheck exactly when the soundness proofs' model
    does, with the challenges taken from the transcript chain. This holds for every hash function. So the proved
    Fiat–Shamir soundness of the sumcheck applies to the code itself.
    - It needs degree ≥ 1 and canonical words. The block decoder enforces canonical words, and every slot has degree
      ≥ 2.
    - The caller still checks the terminal identity, the claimed sum and the openings.
  - The mask's weights give its cube sum and its value at ρ, and its rounds are the model's. The masked terminal and
    the extension round are the models', so the extended soundness theorem applies to what the code sends.
  - Agreement with Rust: 1,206 checks, 0 failed. Among them are 171 runs, honest and tampered, whose verdict, error
    message and transcript state all match. A negative control of eight single changes fails exactly 8.
  - Sol's W16R3 design keeps this mathematics; B2 only batches slots into one larger sumcheck.
  - Findings (all Info):
    - L6-1: a degree-0 round would make the verifier panic, but no slot has one.
    - L6-2: the mask weights need fewer than 64 variables, a per-profile `decide`.
    - L6-4: the Fiat–Shamir chain model counts with a natural number, while the code uses a u64. Mapping one onto the
      other is per-profile glue. (Closed by L7, below, with no premise.)
- **D63 Lean, L7: Fiat–Shamir soundness of the executable sumcheck verifier (2026-11-06)** [PROVED;
  `ExecSumcheckFS.lean`; `results/zk60_lean_l7_20261106/`].
  - **Main theorem (`exec_sumcheck_fs_sound`):** take a cheating prover that makes q hash queries and picks any
    transcript header of s operations, a false claimed sum fixed by that header, and the round messages. The code's own
    sumcheck verifier, run on the code's transcript after that header with the caller's terminal check, accepts with
    probability at most T·d/|K|·(1 + p/2^128)² plus two hash-collision terms, where T = q + s + 2n + 1.
  - At a slot's shape (degree ≤ 4, up to 2^64 hash queries, 30 rounds, a header of up to about a million operations)
    this is at most 2^-61, a Lean corollary. The exact figure, about 2^-62, is arithmetic done outside Lean.
  - L6-4 is closed with no premise. The proof reads the protocol's state off the code's own chain and never reads the
    wrapping u64 squeeze counter; two squeezes with equal counters still hash different inputs unless digests collide,
    and collisions are already counted.
  - On the merged tree: the Lean build has 3453 jobs and no warning. All 39 new theorems use at most `propext`,
    `Classical.choice` and `Quot.sound`. L6Check (1,206), L5Check (5,553) and the L1 check (101,956) still give 0 failed,
    and both Rust corpora regenerate byte for byte.
  - Findings (all Info):
    - L7-2: `sumcheck::verify` does not absorb the claimed sum, so each slot's claim must be fixed by the transcript
      before its rounds. Today's block code meets this [CODE, read 2026-11-06]: in `private_block/argument.rs`,
      `token_io.rs` and `private_attention/argument.rs`, the claim is the slot's own scalar, absorbed under
      `pb-scalar` just before the rounds, plus earlier slots' absorbed scalars times coefficients drawn from the
      transcript. The per-profile proof must show it again for W16R3's batched slots.
    - L7-3: the theorem takes a fixed header length per slot.
    - L7-4: Lean runs away on the literal Goldilocks p and on huge concrete finite types (the first draft hit the
      guard's 24 GiB cap). Later lanes state such facts for a variable p and then instantiate.
  - **After L7, the Lean work that W16R3 doesn't change is finished** apart from one generic piece: re-stating the
    composition files (`FSCompose.lean`, `FSWideRbr.lean`) on this reader, so the whole receipt's chain, including
    rounds with several squeezes (LogUp's), gets the composed bound. L8, below, does that.
- **D63 Lean, L8: Fiat–Shamir composition on the code's own transcript (2026-11-06)** [PROVED; `ExecComposeFS.lean`;
  `results/zk60_lean_l8_20261106/`].
  - A receipt checks many sub-protocols one after another on one transcript. L8 proves the combined bound for any such
    schedule, on the code's own transcript chain.
    - **`fs_code_chain_sound_sched`** (the general form): the schedule may include rounds without a message and vector
      challenges of several squeezes. The chance that some sub-protocol starts from a false claim and yet all of them
      pass is at most T·ε plus two hash-collision terms, where ε is the largest per-round error and T the hash queries
      plus the receipt's items plus 1.
    - **`exec_sumchecks_fs_sound`** (on the code): a run of the code's sumcheck slots on one transcript, each slot's
      claim fixed by the transcript before its rounds. The chance that some slot's claim is false and yet every slot's
      verifier accepts is at most the bound of ONE slot of the largest degree, with no factor for the number of slots.
      At a slot's shape this is at most 2^-61, a Lean corollary.
  - W16R3's batching (B2, B3) only changes the list of slots the theorem is applied to.
  - On the merged tree: the Lean build has 3454 jobs and no warning. All 64 new theorems use at most `propext`,
    `Classical.choice` and `Quot.sound`, and L7's 39 still do. L6Check, L5Check and the L1 check still give 0 failed,
    and both Rust corpora regenerate byte for byte.
  - Findings (all Info):
    - L8-4: a slot's terminal claim handed on to an opening needs a "release" step and its proof in the per-profile
      instance.
    - L8-5: the existing LogUp and opening round lemmas use a two-halves digest type rather than the code's 32-byte
      digests. They need a short transfer through a bijection, not yet done.
  - **With L8, the Lean work that W16R3 doesn't change is finished.** The rest waits for W16R3's freeze:
    - each slot's claim as a function of its transcript (the arithmetization);
    - the batching and zero-check rounds as their own sub-protocols;
    - the extractor (the polynomial is the committed tables');
    - LogUp, the openings and M, plus the L8-5 transfer;
    - the receipt decoder, the D55 schedule and the simulator.
- **The media app on the fast machinery (A24, 2026-11-07, merged 9be693d0)** [MEASURED; `results/zk60_a24_app_20261107/README.md`].
  - What A24 built:
    - `zk60_classify serve` keeps the classifier resident, loaded and checked once, and reuses the sealing pass's
      witnesses.
    - `check-serve` verifies each receipt once, where the CLI verified it three times.
    - The app's new development mode `PM_PROVER=shieldstral-fast` uses both servers.
  - The receipts are ordinary classify receipts: the unchanged CLI verifier accepts them. No 8B path changed.
  - Every record says "privacy statement pending" and "not production". D58 covers only the r16b CPU binary; D63 still
    holds.
  - **11.4 proved tok/s for a stream of posts, from 0.17. Victor's 30 is not reached.**
    - The stream is CPU-bound: about 300 core-seconds per category proof, a third of it verification.
    - The next lever was meant to be the classifier on W16R2 blocks, with about 1.8× fewer committed rows than R13
      (efficiency plan A10). **Lane A25 found that the real model cannot run at W16R2 as the code stands**
      [MEASURED; `results/zk60_a25_app_20261107/README.md`]:
      - At W16/W16R2, the 16-bit range families depend on each layer's requantization shifts and gate.
      - The real Shieldstral export has 17 distinct shift sets over its 26 layers. The trained-model check refuses 8
        layers, and the 26 layers would need 3 different plane lists.
      - **The 8B W16R2 figures above use one synthetic calibration in every block, so they do not yet transfer to a
        real trained model.**
      - The routes, each needing design, review and a ruling by Victor:
        - (a) per-layer plane lists in the statement's schedule;
        - (b) an export with one calibration for all layers, which is a new integer model to re-validate;
        - (c) R13 at rate 1/2 (D59-style), for a smaller gain.
      - A25's unregistered W16R2 development profile is kept on its branch, not merged. The R13 path is unchanged.
- **The media app's CPU work per proof cut by a third, the receipts unchanged (A26, 2026-11-07)** [MEASURED;
  `results/zk60_a26_app_20261107/README.md`].
  - Measured, A24's stream was not CPU-bound: about 185 CPU-s per category proof, half the cores busy. 37% of
    the prover's CPU was one product: R13 LOW+h24's FFN down projection reads a 24-bit activation, which A4's
    int16 GPU kernel declined. It now runs on the GPU as two exact int16 halves. The verifier's column test
    sums only over each weight's nonzero rows; its public tables use split eq tables.
  - A/B pairs in both orders, every receipt freshly verified: the 8-post stream 11.25 → 14.10 proved tok/s
    (+25%), one post 55.2 → 46.7 s, the proof-only clock 12.4 → 15.5. Through the app: 13.8 tok/s (stream),
    54.4 s (one post). CPU per proof 185 → 124 CPU-s.
  - **Byte identity on the real export:** a new fixed-entropy harness for the Mac (an interposer for
    `/dev/urandom`) shows A24's and A26's binaries make identical receipts, every file of every category, and
    each verifier accepts the other's. The app pins the A26 binary; statement identity `e4f97455…` unchanged.
  - **30 tok/s is not reached: the stream is now GPU-bound** (83% mean utilization, 96% median). What is left
    needs less GPU work per proof (A10/A25's W16R2 route and a ruling, faster device sumcheck kernels) or a
    second GPU.
  - Two further cuts are in the binary but off, for the security owner's reading of D72 / D74: the prover's
    kept digest and startup check for `classify-serve`, and a verifier that checks and re-hashes each block once
    per verification instead of twice (−20% verifier CPU).
- **The media app's GPU work per proof cut by 28%, the receipts unchanged (A27, 2026-11-07)** [MEASURED;
  `results/zk60_a27_app_20261107/README.md`].
  - A new GPU trace (every command buffer's GPU timestamps, any build, off by default) profiled one category proof
    on the real export: 6.93 s of GPU, 59% the device sumcheck slots (slot 14 alone 24%, slot 18 21%), 34% the A
    and H commitments. A third to two fifths of the big zero-checks' products evaluated parts that are affine in the
    tables, at every point of every pair of every round.
  - Those parts are now tables of their own on the device (computed once, folded with the rest: the same field
    elements by linearity), and a slot whose IR attains a lower degree than it declares (slots 14 and 18: 4 of 5)
    skips the redundant point (extrapolated exactly, re-checked by the host's replay). Slot 14 is 2.3x faster,
    slot 18 1.7x. The commitment's NTT now runs two stages per pass (it was bound by its threadgroup passes, not its
    multiplies). One proof's GPU time 6.93 → 5.01 s.
  - A/B pairs in both orders, every receipt freshly verified: the 8-post stream 14.27 → 16.86 proved tok/s (+18%),
    one post 46.9 → 44.2 s, proof only 14.7 → 17.7. Through the app (single run): the stream 13.8 → 16.3 tok/s,
    one post 54.4 → 47.8 s.
  - **Byte identity on the real export** (A26's fixed-entropy harness): A26's binary, A27's and A27 with every
    switch off make identical receipts, every file of every category; the six trained profiles' recorded digests
    (the 8B profiles included) hold on CPU and Metal, and the 8B stack's server tests pass on the device. The app
    pins the A27 binary; identity `e4f97455…` unchanged.
  - **30 tok/s is not reached (about 1.8x short).** More prover lanes do not help (6 x 5 and 8 x 4 give the same
    stream): the GPU's shared throughput still bounds it, and the commitments are 43% of its work. Next: deeper NTT
    passes (radix 8/16, a larger tile), the folds, or A25's W16R2 rows after a ruling, or a second GPU.
  - One note for the privacy gate: the three-product fold's two-product fast path is taken per element, so for an
    extension table of private data a fold's time can depend slightly on whether neighbouring hidden values are
    equal (`HL_A27_FOLD=0` removes it; README section 6).
- **One calibration for all 26 Shieldstral layers works for the faster W16R2 format (A29, 2026-11-10; Victor's route
  (b), D77 (2))** [MEASURED; `results/zk60_a29_uniform_calibration_20261110/README.md`].
  - The W16R2 acceptance check admits all 26 layers with one layout. Today's export has 8 refused and 3 layouts.
  - On the 4,872 held-out rows: no refusals (today's export: 6). Agreement and F1 against the float model are the same
    as today's export within noise.
  - D32 has no ruled metric for the classifier. "No worse than today's export": pass. "Within 2% of the float
    model's F1 in every group": neither export passes, in the same two groups on the refusal-free head.
  - Next, for the speed gain (A28's estimate: about 22–25 proved tok/s against 16.9): the profile with review, the
    W16R2 privacy gate on GPU-made bundles, the Lean re-proof, and the app's speed measured on it.
- **The media app's commitment kernels at the device's limits, and scheduling measured out (A28, 2026-11-09/10)**
  [MEASURED; `results/zk60_a28_app_20261107/README.md`]. The A27 figures here are A28's own re-measurements of A27's
  binary in the same jobs; the machine measured about 3% slower than on 2026-11-07.
  - Two byte-identical kernel changes: the commitment's forward transform skips the zero half of its first pass, and
    the column hash runs as BLAKE3's own tree in two passes. The commitments' GPU time fell 9%, and one proof's GPU
    time 5.04 → 4.84 s. Deeper radix passes and rewritten field arithmetic lost or tied: nothing is left in the
    commitment kernels in this design.
  - Scheduling does not fill the GPU's idle gaps. Seal-ahead works on one lane but gives +1.3% on six for 60 GiB more
    memory; it is built, tested and off by default. More threads a lane, more lanes and two server processes give
    the same stream: about one category proof every 6 to 6.5 s.
  - Why: a proof that takes 19.6 s alone takes 38 s beside five others. It waits 12 to 15 s for the one shared
    device instead of 5.4 s, and its host work is 1.3× to 3× slower in company.
  - A B C C B A against A27, every receipt freshly verified: the 8-post stream 16.42 → 16.66 proved tok/s with the
    binary alone (+1.5%), 16.90 with a spin-then-block wait and a 300 ms stagger (+2.9%; the prover's CPU per proof
    84 → 65 CPU-s); one post 43.3 → 42.0 s. Through the app (single runs): no change beyond the runs' spread.
  - **Byte identity on the real export** (A26's fixed-entropy harness): A27's binary, A28's, A28 with every switch
    off, and A28 with seal-ahead on and off make identical receipts, every file of every category. The six trained
    profiles' digests hold on CPU and Metal; the 8B stack's server tests pass on the device. The app pins the A28
    binary; identity `e4f97455…` unchanged; 219 app tests OK.
  - **30 tok/s is not reached (about 1.8× short, as after A27), and no byte-preserving scheduling change will reach
    it.** What is left, with A28's estimates [INFERRED]:
    - rows of W16R2's size, which needs Victor's ruling on the trained-model route (D75 (3)): about 22 to 25 tok/s
      on this stream;
    - a second GPU: about 1.9×;
    - the prover's re-checks from the startup records (`HL_A26_KEPT`, D75 (5)): about +5%;
    - the device sumcheck slots: about +3%.

    The byte-preserving levers together are about +10 to 15%, so roughly 19 tok/s.
  - For the privacy gate: the two kernels branch on shapes only; `gpu/metal.rs` and `gpu/metal_kernels.metal` have
    new digests to re-read. Seal-ahead, if someone turns it on, holds two requests' witnesses per lane.
- **D63 Lean, per profile at W16R2 (2026-11-07, Victor away: "focus on completing the lean proofs")** [PROVED; each
  lane checked on the merged tree; docs `ZK60_LEAN_L9/L11/L12_*_20261107.md`].
  - The W16R3 freeze needs Victor's approval, so the per-profile proofs now target **W16R2**, the profile that the
    code, the 8B stack and the media app's classifier run today. W16R3 will then be a swap of named definitions, not a
    rewrite.
  - **L9, the block verifier in executable Lean.** It decodes a real W16R2 block receipt (14.3 MB) byte for byte and
    replays all 1,609 of its challenges: 273 checks, 0 failed. Its Fiat–Shamir bound on the block's real schedule is
    one slot's bound for all 23 slots, at most 2^-61. Finding L9-5 (Low): W16R2 slots reach degree 5, so the L7/L8
    degree-4 figures must not be quoted for a W16R2 block.
  - **L11, the slots and the layout map.** The slots' checks and LogUp's conclusion give the block's constraint system
    at the model's positions (`blockSat_of_slots`, which feeds the proved `CircuitIff`). Checked against a real receipt:
    404 checks, 0 failed. One latent Low finding: a hard-coded lookup width that agrees today.
  - **L12, the classifier's token stages.** The embedding stage IN-C is proved as one theorem. The head stage OUT-C's
    byte lookup and margin are proved, and the run's boundary links are in place. About 2^-111 per stage
    [ESTIMATE].
  - **L10, the openings, M's test and `Binding`.**
    - The opening and M checks are executable Lean and agree with the code on a real receipt: 48 checks, 0 failed.
    - M's Fiat–Shamir bound is now PROVED on the code's own transcript at 2^-106. Until now it was assumed.
    - `Binding` is proved at the target, for the token runs and for the classifier.
    - Open (L10-6, Medium): each slot's final claim is true of the committed tables. That is the knowledge step, and
      it is L16's target.
  - **L13, the slot builders.** Lean rebuilds all 23 slot IRs of a real receipt from the shape alone, equal to the
    code's: 179 checks. Each slot is proved sound at ≤ 2^-120. The block's composed bound is an ESTIMATE so far, about
    20 bits under the target per query.
  - **L14, zero knowledge for one block (Statement 2).**
    - The chain from the honest-verifier lemmas to `ZeroKnowledge` is proved, generic in the receipt's shape.
    - The simulator runs the honest prover on a stand-in input.
    - Within the target for up to 2^96 receipts. The honest prover's model is still a hypothesis.
    - **For Victor (L14-1, Low):** the approved target is for any number of receipts. Today's proof reaches 2^96. Lane L19
      is trying a sharper count; otherwise it is a cap or a cross term, which is your call.
  - **L15, the token stages whole.** The verdict stage OUT-C (about 2^-112) and the next-token stage OUT (about 2^-108)
    are each proved as one theorem. Their sumchecks are ≤ 2^-61 under Fiat–Shamir. The registered Shieldstral policies'
    parameters are checked.
  - **L17, the block results at R13, the media app's real profile.**
    - The decoder (including the classify run's D12a segment frame), the block's Fiat–Shamir bound (≤ 2^-61), the
      openings at rate 1/4, `Binding` and the layout map all hold at R13. Every bound meets its target.
    - All 26 real Shieldstral layer calibrations pass R13's check, with a constant plane list (proved).
    - Checked on real R13 receipts: 408, 302 and 35 checks, 0 failed.
  - **Correction, 2026-11-09 (finding L31-1, High for the Lean chain; not a protocol weakness).** The block theorems
    of L16, L20, L21, L23 and L28 below all carry one premise, `SlotEval`, that no real block can meet. They are true
    as stated but say nothing about a real block. Lane L31 stated the repaired premise and re-proved the chain for it;
    cite `block_knowledge_final_w16r2` / `_r13` / `_r13_shield` and the `…N` theorems instead (the L31 bullet below).
    The counts and bounds in the bullets below stand; the proofs are the same proofs.
  - **L16 and L20, the block's knowledge statement.**
    - For any block shape: an accepted block yields extracted planes that satisfy the block's constraints, except with
      probability ≤ εsTarget for every q.
    - L20's per-position count brought the constant term from 2^-82.6 to 2^-104.2.
    - Premises left: two deterministic code-to-model links (lane L22), and the slot relations plus LogUp within a
      budget (lane L21).
  - **Correction, 2026-11-09 (findings L33-1 and L33-3, Medium).** The L14 and L19 results below hold for a prover
    that never refuses. The real prover can refuse at a challenge, and then outputs one constant refusal. With that
    accounted for (lane L33, below), what is proved is: one block receipt meets the target for up to 2^118 receipts,
    and a whole classify run as one receipt for up to 2^110. "For every R" and "2^112" below are superseded.
  - **L19, zero knowledge for any number of receipts (block level).**
    - `hHV` is now a theorem, resting on named honest-prover properties.
    - With a per-kind query count, one block receipt (W16R2 or R13) meets εzkTarget for EVERY R. L14's 2^96 cap is
      gone.
    - **For Victor (L19-2):** a whole classify run proved as ONE receipt is proved only for R ≤ 2^112. Other receipts'
      honest provers can meet this receipt's transcript states, a real event. Options: a cross term in the target, a
      cap (2^112 is proved), or a per-receipt transcript key in W16R3.
  - **L21, the block's soundness completed in shape.** `block_knowledge_target_mt`: for any block shape and every q,
    an accepted block whose extracted data fails the block's constraints has probability ≤ εsTarget. At W16R2 the
    budget is 30.2M of 67.1M units. Left for the W16R2 instance: the cover lemmas (L23) and the openings' semantic link
    (L22).
  - **L18, the media app's classify run assembled into `ProductionReady`** [PROVED, given named premises;
    `docs/zkmatrix-poc/ZK60_LEAN_L18_PROTOCOL_ASSEMBLY_20261107.md`].
    - The run has a `Protocol` instance whose verifier mirrors `verify_classify_run_with`.
    - `classify_productionReady_target`: Statements' `ProductionReady` at the approved targets, given one structure
      `ClassifyOpen` of 15 named obligations.
    - `Complete` at 2^-40 and `Binding` are proved, given the parts' completeness. The run's sumchecks are ≤ 2^-61.
    - Checked on a real two-block classifier run: 31 checks, 0 failed.
    - **Open obligations:**
      - the run's extraction, with the blocks taken jointly. Per-position counting gives about 2^-99.5, just above
        2^-100, so a path-wise one-zone count is needed (L18-2, lane L24);
      - the parts' honest provers and completeness, and the zero-knowledge honest-prover facts (lane L25);
      - `S.Valid` / `B.Valid`, which need the weights, not in the repo (D62);
      - the run's zero knowledge as one receipt (L19-2, Victor).
  - **L23, the W16R2 and R13 block instances.** `block_knowledge_target_w16r2`, `_shape` (8B, Shieldstral) and
    `_r13`, with the covers and the budget discharged.
    - It found a model bug, **L23-1**: the Lean verifier weighted a host's hosted masks with the host's own weights,
      where the code uses each hosted slot's. The Lean verifier would have refused honest receipts.
    - Fixed (3163eb09), and now caught by a new test that compares all 34 M functionals' weights with a real receipt:
      54 checks, 0 failed.
  - **L24, the run's extraction (O11), as one joint event.** A first-doom count over sub-protocol kinds along the run's
    one transcript. The 26 blocks cost what one block costs (L18-2 resolved).
    - W16R2: 31.2M ≤ 2^25 units. R13: 57.3M ≤ 2^26, within the target, with less margin.
    - **For Victor (L24-1, High):** the instance's input `opensIn` requires all N columns to open, while the verifier
      checks Q of them (256 of 65,536). So the endpoint obligation cannot hold as defined. This is a Lean definition
      mismatch, not a protocol weakness.
    - The proposed fix: the opening at the unique-decoding radius. It changes the instance's meaning of "opens", so it
      is Victor's ruling. Lane L26 builds it beside the original.
  - **L22, the openings' links.**
    - M is fully linked. The extraction failure at the verifier's own queries is ≤ (q+1)·2^-110. hsem is proved in
      L21's form.
    - Left: the A/H half of hexec, the header readers, and the probability glue (lane L28).
    - Coordinator's decision on L22-1: state the block results for the real run, where the profile fixes the header's
      squeeze count.
  - **L25, the honest provers and completeness** [PROVED; merged 6d1b21ad, checked on the merged tree 8baff9cc:
    3565 jobs, no warning; `ZK60_LEAN_L25_HONEST_20261107.md`].
    - **CORRECTION 2026-11-21 (finding L68b-3, checked in Lean by L63 leg 17):** four of this lane's
      theorems (`slotsLoop_of_prove`, `blockVerify_of_prove`, `d12a_block_complete`, `classify_parts_d12a`)
      take the hypothesis `∀ s, 1 ≤ slotD P s`, false at the slot after the last, or the contract
      `D12aBlockOK` built on it. As committed they prove nothing about an honest block that succeeds. The
      sentence below on L9's block verifier, and O8 "reduced to named contracts", are affected; the
      single-slot step, the sumcheck rounds and O10 are not. **REPAIRED the same day (L63 leg 18, merged
      01:56 UTC):** the hypothesis is bounded to the schedule's slots and proved met at every Shieldstral
      block, so `slotsLoop_of_prove` and `blockVerify_of_prove` hold as described. The two that take the
      contract `D12aBlockOK` still cannot be used for the code's prover (L32-1: the contract fixes one
      data object for every start transcript); O8 goes through Antigravity's direct route instead.
    - The honest provers are written out in Lean. L9's block verifier accepts the honest block core, for any block
      shape, so at W16R2 and at R13. The executable sumcheck verifier accepts the honest rounds at every oracle.
    - O10 is discharged for refusal sites written as transcript programs: such a site's challenge point is never one
      its own computation asked, so its refusal term is exact.
    - O8 and O9 are reduced to named contracts (each slot's arithmetic, the openings' completeness, the stage
      verifiers). O12 has only its honest-rounds hypotheses.
    - Finding L25-1 (Medium, in the Lean model, handled): the code's prover opens its own previous boundary, so the
      Lean block prover checks that too.
  - **L27, the run's transcript premises for L24's joint extraction** [PROVED; merged ba15f63a and checked on the
    merged tree, 2026-11-09: 3571 jobs, no warning; `ZK60_LEAN_L27_RUN_CHAIN_20261107.md`].
    - A kind of check (the slots, `M`, the openings' two halves, the four relation schedules, LogUp) can be laid on
      the run's one transcript part by part: stage IN-C, the 26 blocks, stage OUT-C. Every structural premise of L24's
      count then follows.
    - L24's stability premise (L24-2) is now a theorem, for every extraction that reads the prover's hash log by
      cutting it at a commitment root's first appearance. Every extraction in the code does that.
    - The Merkle extraction failure for the whole run is one event, at most (q+1)·(2^16 + 2^18)/2^126.
    - The nine kinds' totals stand as L24 counted them: W16R2 31.2M and R13 57.3M units, both ≤ 2^26.
    - **It does not finish the run's extraction.** Left as premises:
      - the run's transcript as a Lean object (the two stages are still parameters of L18's instance; lane L29 writes
        them);
      - the nine kinds' lists on it;
      - the per-part cover links;
      - the endpoint O11d, which is false at L18's instance (L24-1), so the gate must be restated on L26's instance.
    - Finding L27-2 (Medium): each part's operation and squeeze counts must be profile constants. This is L22-1 at the
      run's level, to be proved with the run's transcript.
  - **L26, the classify instance with the input opening at the unique-decoding radius, built beside the original**
    [PROVED; merged 2026-11-09; `ZK60_LEAN_L26_OPENS_U_20261107.md`]. This is the fix proposed for L24-1.
    - `classifyProtocolU` is L18's instance with one change: the input commitment "opens" to an input when all but at
      most `e` columns sit in the hash tree and carry that input's encoding. `e` is the code's unique-decoding radius:
      24,448 of 65,536 columns at R13, 8,052 of 32,768 at W16R2. The verifier, the prover, the statement and the
      receipt are the same terms, so no code changes.
    - `Binding` holds at the target for every q, and is stronger than before: no commitment opens to two inputs even
      when each opening may miss `e` columns.
    - The endpoint obligation O11d, false at the original instance, is proved at this one. The verifier's sampled
      columns miss more than `e` bad ones with probability at most 2^-172 at R13 and 2^-113 at W16R2 per query.
    - `Complete` and `ZeroKnowledge` carry over with the same bounds.
    - The run's totals with the two new kinds: W16R2 31.5M ≤ 2^25 units, R13 57.6M ≤ 2^26 (86% of the budget).
    - **For Victor (L24-1): choose A or B.**
      - A, recommended: adopt `classifyProtocolU` at the largest radius. One consequence (L26-1, Low): an accepted
        receipt guarantees an opening that may miss up to `e` columns, so a later audit that re-opens the input
        commitment must accept such an opening. Honest provers open every column.
      - B: keep the all-columns opening. Then O11d stays false and the classify run cannot be proved production-ready
        at that instance.
      - Nothing is switched until the ruling. Both instances are in the tree.
    - Premises left at the endpoint, all deterministic: the extractor's openings verify and are canonical; the
      column test's chain link, with one code fact about the extension field (L26-3, Medium, not proved); the decoded
      plane vanishes off the token positions (L26-4, Low).
  - **L28, the openings' glue: a block's soundness no longer assumes anything about its openings** [PROVED; merged
    2026-11-09; `ZK60_LEAN_L28_OPEN_GLUE_20261107.md`].
    - A block's proof ends by opening three committed tables (`A`, `H` and the mask table `M`). L22 had linked `M`
      and half of `A` / `H` to the code. L28 finishes both links for any opening geometry, so one proof covers W16R2
      (32,768 symbols, 280 sampled columns) and R13 (65,536 symbols, 256 sampled columns).
    - The code's opening check, done on pairs of 64-bit words, is proved to be the model's field equations
      (`pcsOk_groupsAccept`).
    - With the real numbers: `block_knowledge_open_w16r2` and `block_knowledge_open_r13`. The chance that the block
      verifier accepts while the committed data fails the block's equations is at most the approved target, plus one
      term for the block's input and output claims, which the run checks, not the block.
    - One block uses 30.3M of the 67.1M budget units at either profile.
    - Proved R13 opening figures at the unique-decoding radius: 2^-110 for the batching round, below 2^-126 for the
      column round. The earlier R13 column-round figure (2^-105) was an assumption (L28-6).
    - **The shape of the result (L28-1, Medium):** it holds for the real run, where the verifier fixes the header's
      draw count, as decided for L22-1. It narrows neither approved statement. The run-level proof must fix each
      block's header count and supply the endpoint term.
    - Premises left: the profile's size object, the claim counts per opening, and the reader of the claims from the
      verifier's trace (all Low).
  - **L29, the two stage verifiers in executable Lean, and the honest prover as transcript programs** [PROVED;
    MEASURED for the agreement check; merged 2026-11-09; `ZK60_LEAN_L29_STAGES_ORACLE_20261107.md`].
    - The classify run's embedding stage IN-C and verdict stage OUT-C were parameters of L18's instance. They are now
      written in Lean as the code runs them, and each is proved to accept exactly when every one of its checks
      passes, in the code's order. `classifyProtocolExec` is the instance with both filled in.
    - Agreement with the code on a real classifier receipt of the development rung (one block, T = 32): 127 checks,
      0 failed. The Lean stage verifiers accept the real IN-C and OUT-C segments and end on the code's final
      transcripts. A negative control of seven single changes fails exactly 8. No mismatch with the code was found.
      Not yet checked on a Shieldstral T128 receipt.
    - The stages' completeness is proved in L25's form, so O8 holds at the executable stages, given the parts'
      contracts. **CORRECTION 2026-11-21 (finding L68b-3, checked in Lean by L63 leg 17): the six theorems
      behind this sentence (`stSlotsLoop_of_prove`, `incVerify_of_prove`, `outcVerify_of_prove`,
      `inc_stageInOK`, `outc_stageOutOK`, `classify_parts_exec`) take the hypothesis `∀ s, 1 ≤ slotD P s`,
      false at the slot after the last, or the contracts `IncOK` / `OutcOK` / `D12aBlockOK` built on it, so
      as committed they establish nothing for an honest run that succeeds. The
      acceptance-exactly-when-every-check-passes result and the agreement check above do not use it.
      REPAIRED the same day (L63 leg 18, merged 01:56 UTC): the hypothesis is bounded and proved met at
      both stages, so the first three hold as described; the three that take a contract still cannot be
      used for the code's prover (L32-1), so "O8 holds at the executable stages" is NOT yet usable.**
    - The honest slot loop is one transcript program, and a refusal of the honest prover in a block's core, in IN-C
      or in OUT-C is one of a short list of events (toward O9).
    - **No `ClassifyOpen` field is discharged outright.** O8 and O9 are reduced further; O12 (the run's zero
      knowledge) is not started.
    - Finding L29-3 (Low, an estimate): stage IN-C's refusal count is about 2^20.7 values, against L18's 2^17. It is
      still inside the proved margin; the sites are not yet built in Lean.
  - **Interrupted 2026-11-07 19:11Z, resumed 2026-11-09.** A usage limit stopped the lanes L26, L27, L28, L29 and A28
    (the app's commitment kernels and GPU idle time) in mid-work. Nothing was lost: each lane's files were in its
    worktree, and each was resumed there on 2026-11-09. All five are merged: L26, L27, L28 and L29 (above), and A28
    (its row and bullet are with the other media app rows near the top). By the L32 check the full Lean build is
    3621 jobs, with no warning.
  - **L31, the block instance: a flaw in the block chain's premise found and repaired; the bookkeeping premises
    discharged; the slot polynomials only half done** [PROVED; MEASURED for the agreement check; merged 2026-11-09;
    `ZK60_LEAN_L31_BLOCK_INSTANCE_20261109.md`].
    - **Finding L31-1 (High for the Lean chain; not a protocol weakness).** Since L16, every block theorem took a
      premise `SlotEval`: each slot's polynomial, evaluated at the challenges, equals the code's terminal expression.
      As written it asked this for challenge vectors of any length, and the code's expression reads the extra
      entries. No real slot polynomial can satisfy it. So the block theorems of L16 to L28 were true but empty at a
      real block.
    - **The repair.** `SlotEvalN` asks the identity only at the sumcheck's own challenges. The whole chain is
      re-proved for it in new files, by the same proofs. Coordinator's decision: every lane cites the repaired chain;
      the older block theorems are superseded; editing `SlotEval` in place is a later cleanup.
    - **Final block statements:** `block_knowledge_final_w16r2`, `_r13` and `_r13_shield` (the app's block, at the
      Shieldstral T128 schedule, which no earlier lane had): the block verifier accepts while the committed data
      fails the block's equations with probability at most the approved target plus the endpoint term. The app's
      block uses 30.4M of the 67.1M budget units.
    - **Discharged:** L28's bookkeeping premises. The block profile objects are built with their bounds proved, the
      reader of the verifier's claims is proved on its own trace, and the claim counts follow from the commitment
      schedule.
    - **Checked against real receipts:** 82 checks, 0 failed, on the W16R2 and R13 rung receipts; a negative control
      of 8 single changes fails exactly 8. The app block's two claim counts (146 and 54) are derived by rule: no
      Shieldstral R13 block receipt is in the repository (L31-3, Low).
    - **Not done:**
      - the tables part of the slot polynomials (the block's `define` as a Lean definition);
      - the per-outcome algebra (the certified polynomials vanish on acceptance; the start claims give the block's
        relations; the lookup list covers the block's lookups);
      - the certified slot polynomials with their degrees.

      These stay premises of the final statements, and are the next lane's work (L35).
  - **L32, completeness at run level: the openings are done, the slots' arithmetic is not** [PROVED; merged
    2026-11-09; `ZK60_LEAN_L32_COMPLETE_RUN_20261109.md`].
    - The code's opening verifier and mask verifier, as written in Lean, accept the honest prover's openings at every
      hash function and transcript, with error 0. A block's core at R13 and both stages are accepted once the slots'
      arithmetic holds; every opening premise of L25's and L29's theorems is gone. **CORRECTION 2026-11-21
      (finding L68b-3, checked in Lean by L63 leg 17): the three theorems behind "a block's core at R13 and
      both stages are accepted" (`blockVerify_of_tables_r13`, `incVerify_of_tables`, `outcVerify_of_tables`)
      keep the hypothesis `∀ s, 1 ≤ slotD P s`, false at the slot after the last, so as committed they say
      nothing. The opening and mask verifier results in the first sentence do not use it [not in the leg's
      list of 15]. REPAIRED the same day (L63 leg 18, merged 01:56 UTC): the hypothesis is bounded and
      proved met at the real block and stages; the three theorems hold as described, given the slots'
      arithmetic and the honest-table premises, which nobody has proved at the Shieldstral run yet.**
    - The opening refusals are exact counted sites: one opening on n claims has n + 2 sites and exactly p + n + 1 bad
      values. The dependent-proximity refusal (L18-3) is now a theorem, not an estimate.
    - With stage IN-C counted as L29-3 corrected it, the run's total refusal probability stays inside the approved
      2^-40.
    - **No completeness obligation is closed outright.** Left: each slot's arithmetic along the honest run (not
      started: it is the statement that the honest witness satisfies every check); the chain of the three parts over
      the whole run; a few refusal sites still named, not built.
    - Finding L32-1 (Medium, in the Lean contracts, no statement change): the parts' completeness contracts ask for
      one honest data object for every starting transcript, but one opened table depends on the challenges. The
      honest data must be built per starting transcript; L32 does so, and the run's parts need the same.
    - Finding L32-2 (Low, code): `open_zk` would panic, not refuse, on a mask-site mismatch. By reading the code this
      cannot happen after `check_opening` has accepted; that is not proved.
  - **L33, the classify run's zero knowledge with the prover's refusals accounted for: reduced to named premises,
    not finished** [PROVED, given the premises; merged 2026-11-09; `ZK60_LEAN_L33_ZK_HONEST_20261109.md`].
    - **Finding L33-1 (Medium).** L14's and L19's one-receipt step assumed a prover that always answers. The real
      prover refuses at some challenges, after earlier steps have already absorbed masked data, and a refusal is one
      constant message. The old step cannot be applied to it. L33 re-proves the step with a refusal guard. It needs
      one new premise, which the code's refusal classes give: whether an attempt is refused depends only on the
      challenges and public data.
    - **Finding L33-3 (Medium, for Victor, together with L19-2).** With refusals counted, this proof gives the
      approved target for a whole classify run as one receipt for up to 2^110 receipts (L19 said 2^112), and for one
      block receipt for up to 2^118 (L19 said every number). These are proved from L19's estimated query counts. No
      target was changed. A sharper count of the refused cases may restore L19's figures; it was not attempted.
    - **Finding L33-2 (Low, modelling).** L19 compared any two inputs. For a statement that carries the verdict, only
      inputs with the same verdict can be compared. The law is restated that way.
    - **Proved:**
      - a prover written as an oracle program is L14's prover model, with the same output;
      - an honest block's view has a law that does not depend on the hidden data, from L25's honest rounds;
      - `classify_zk_of_model`: the run's zero-knowledge obligation (O12) in its exact form, from named premises;
      - its transfer to the corrected instance.
    - **No leak found by reading the code:** no receipt byte and no refusal was found to depend on hidden data beyond
      the declared leak (the token count, the width, the layer count and the served bit). This is a reading of the
      prover's sources, not a proof.
    - **Premises left:** the run's prover assembled as one program (it needs L32's opening provers); what a receipt
      shows; the masks', pads' and salts' properties as theorems about a Lean object that does not exist yet; the
      query counts by kind, which are still estimates.
  - **L30, the classify run's gate on the corrected instance, through the run's transcript** [PROVED; merged
    2026-11-09; `ZK60_LEAN_L30_RUN_GATE_U_20261109.md`].
    - `classifyProtocolUExec` is the instance the final assembly will use: L29's executable stages AND L26's
      corrected input opening. Its verifier and prover are the same terms as before.
    - `classifyU_productionReady_run_r13` (and `_w16r2`): `ProductionReady` at the approved targets for the classify
      run, from named premises. With L28's proved opening figures the R13 total is 55.5M ≤ 2^26 units (83% of the
      budget); W16R2 is 31.5M ≤ 2^25.
    - L26-3's code fact is proved: a base-field matrix is close to the extension-field code on a set of columns
      exactly when it is close to the base code there. L26's stability premises are theorems too.
    - **Finding L30-1 (Medium), about L27's gates.** L27's cover asks that every check of every kind is still alive on
      every accepted run. Acceptance does not give that: a prover who passes a column test by luck is accepted with
      one opening check already dead. So L27's two gates cannot be used as stated. L30 replaces the cover by an
      ordered one (each kind alive provided no earlier kind has failed), and every gate above uses it. The argument is
      reasoning, not a Lean theorem; L27's files are unchanged and its machinery is still used.
    - **Premises left** (the doc's §5 lists each by name):
      - the run's transcript as a Lean object, with the nine kinds' lists and parses on it;
      - the ordered alive premise and the per-part failure links;
      - the endpoint's reading links;
      - `ClassifyOpen`'s other fields (completeness, zero knowledge, the weights' validity);
      - the rulings L24-1 and L19-2.
  - **L34, the classify run's transcript as a Lean object** [PROVED, given named premises; merged and checked
    2026-11-09; `ZK60_LEAN_L34_RUN_TRANSCRIPT_20261109.md`].
    - The run verifier's list of transcript operations is a Lean object (`rtTr`), with its two parses and the nine
      kinds of check laid on it part by part.
    - `rt_productionReady_r13`: L30's gate applied to it. The transcript, the kinds, their forms and the endpoint's
      window premises are now theorems.
    - Left as premises: the concrete Shieldstral profile and its validity; each part's data; the schedule's
      premises; the Merkle extra work; the ordered cover's links; the endpoint's reading links. No whole-run
      comparison with a Rust receipt yet (it needs new test-only Rust).
    - Findings L34-1 (Medium: per-block results need a congruence lemma to reach the run's parse) and L34-2 (Low).
  - **2026-11-09, an outside researcher's comment** on the owner's public post called the Lean work "partial" against
    FlashProve's "formal protocol theorem in Lean". That is accurate: the top theorems hold given named premises. The
    owner asked to shelve proof size and verify the gaps first. Two independent auditors are building the full register
    of open premises, hunting for vacuous ones, and comparing with FlashProve's theorem
    (`ZK60_LEAN_GAP_AUDIT_PREMISES_20261110.md`, `ZK60_LEAN_GAP_AUDIT_FAITHFULNESS_20261110.md`).
  - **Running since 2026-11-09, on what the merged lanes left open for the classify run:**
    - L35 (after L31): the block's `define` as a Lean definition and the tables part of the slot polynomials. L36,
      not yet started: the per-outcome algebra;
    - L36: the block's per-outcome algebra (the certified polynomials vanish on acceptance; the start claims give
      the block's relations; the lookup side);
    - L37, after L32: completeness continued (the run's refusal chain, the commitments' honest claims, then the
      honest prover's slot arithmetic, the stages first);
    - L38, after L33: zero knowledge continued (the prover's masks, pads and salts as a Lean object, the run's
      prover as one program, the query counts made exact, and a sharper count for L33-3's caps).
    - L37 and L38 are ON HOLD until the gap audit's register is in (it may change their order); L35 and L36 were
      resumed on 2026-11-10 after a usage limit stopped them.
    - The lanes' standing rules are in `results/zk60_lean_resume_20261109/LANE_RULES.md`.
  - **Still open before production:** the obligations above; the D55 tree for the 8B stack; then W16R3's delta.
- **A gap the Lean work exposed: W16R2 has no token-I/O run profile yet** [CODE, `run.rs`].
  - Token-I/O runs (embedding in, LM head and argmax out) are registered for the older trained-statement profiles
    (TinyLlama, and Llama-3-8B at T32 and T128), not for W16R2.
  - So today's W16R2 throughput figures prove the 32 transformer blocks: the next-token stages are not in a W16R2
    receipt yet.
  - A W16R2 (or W16R3) token-I/O profile has to be registered, gated, and its stage cost measured. The 8B head is a
    4096 × 128,256 product on the last row.
  - `tokenRun_circuitIff` gets its production instance from that profile.
  - **For Victor, later:** the statement's admissibility cannot see the weights. This is sound under P1, but P3 (hidden
    weights) will need a statement change.
- **D63 Lean, L1 and L2 begun (merged acf5c78a; checked on the merged tree)** [PROVED; MEASURED for the L1 check].
  - The integer model is written in executable Lean.
  - The constraint families requantization (with the residuals), RMSNorm and softmax hold exactly when the integer
    model's computation does, at W16R2. They are proved one position at a time, given their inputs.
  - Goldilocks is proved prime, so the earlier L3/L4 lemmas now apply to the code's own field.
  - L1 check against the Rust witness: 101,956 checks, 0 failed. The axioms are `propext`, `Classical.choice` and
    `Quot.sound` only, and the full Lean build is green with no warnings.
  - **Not yet proved:** the block-level `CircuitIff` and `ProductionReady`.
  - **Victor's idea worked: the proofs found slack.** Candidates C1, C2, C3 and C5 together save about 11.7% of
    committed rows and 3.7 M lookups per 8B block [ESTIMATE]. None changes the discretized model, but each is a
    protocol change. C4 would widen a word class (`ZK60_LEAN_L1L2_FINDINGS_20261106.md`).
  - **Waiting on Victor:** whether these join W16R3. Recommended: C1, C2, C3, C5 and C7 in, so there is one re-proof;
    C4 declined, like B4.
- **From 2026-11-05 the Mac's GPU is shared** with a frugal-lm research agent (Victor). Timing runs wait for it to be
  idle, and clocks taken beside it are not used (`ZK60_RESOURCE_PROTOCOL.md`, last section).
- **W16R3 is worth less than first modeled** (Sol's B1–B3 note, reviewed and accepted, 2026-11-05):
  - the forks phase ×1.08–1.19 [MODEL], against ×1.44–1.64 on 2026-11-01. The old figure counted the rate change that
    W16R2 already made, and the batching saves less than assumed.
  - about 2–8% off one request, and the receipt 819 → about 767 MB [MODEL].
  - The soundness rate improves slightly (2^-102.93 → 2^-103.02). B1 carries most of the saving, and B6 needs it.
- **D64's target is ≥ 110.** Next:
  - the prover core: the forks (3.6 s a request) now bound production's stream as they bound the harness's. W16R3,
    the Lean-found row savings (C1–C5, a ruling owed) and the RTX 5090 are the levers;
  - the forks' remaining host work (zero-fill, store fold, helper inverses, public weight folds, randomness), since the
    forks now bound the stream;
  - the protocol bundle W16R3, ruled 2026-11-05 (D67): B1 + B2 + B3, no B4. Sol builds B1 first, then B2 and B3, each
    after a measured gain (`W16R3_HANDOFF_20261105.md`). B6 goes to the next profile;
    - **Sol's progress, 2026-11-06** [MEASURED, Sol's candidate sources, not merged; the public synthetic fixture,
      proof only, N = 6 quiet pairs in both orders; every receipt verified; no stream, privacy or production claim;
      `results/zk60_sol_20261105_w16r3/`]:
      - B1 passed its stage gates: proof wall −5.0% (4.103 → 3.895 s; 6 of 6 pairs favour B1), and the A/H rows take
        9.5 ms less per block.
      - B2 passed its stage gates: proof wall −0.84% more (4 of 6 pairs favour B2), and the receipt shrinks from
        818.7 to 792.8 MB.
      - B3: the lifted sumcheck's arithmetic matches the expanded reference exactly in native code. The real block,
        PCS and lookup integration is next. After that come the bundle's freeze, its full gates and one Lean / privacy
        cycle.
    - Sol is building to D67's scope. C1–C7 join W16R3 only if Victor says so before the freeze. Otherwise they go to
      the next profile;
  - the RTX 5090: the bring-up guide and scripts are ready (`ZK60_RTX5090_BRINGUP.md`: Ubuntu 24.04 LTS, the open
    NVIDIA driver, CUDA 12.9, every project tool). After it, the CUDA backend must catch up with the Metal-era device
    work under the same byte gates.

**2026-11-04 (night): Lean, Fiat–Shamir part 6 merged; the soundness target needs one more theorem (F20, Medium).**
- Proved: the wide-digest lemma, LogUp and one commitment opening under Fiat–Shamir (with the extractor), and the
  code's challenge derivations. 83 theorems, no `sorry`, standard axioms only.
- **F20.** Combining the separately proved pieces by a union bound gives 2^-97.79 per hash query for a 32-block run.
  That is 2.21 bits short of the approved 2^-100.
  - **Later that night, the one-chain composition was proved:** the rate is the maximum over rounds, 2^-102.92 per
    hash query for a block and for a 32-block D12a run (Part 7 of the L3 findings).
  - This assumes M's opening at ≤ 2^-106 per round (its proof waits on F12), and the hand-off premises (proved for
    the zero-check, premises elsewhere).
- **Two new Medium findings (Victor's decisions):**
  - **F25:** the approved target's query-free part (2^-100) is not met, because the protocol's own interactive
    soundness is about 2^-97.8.
  - **F26:** a D55 fork run is a tree of transcripts. Only a union over its 32 forks is proved (2^-97.93); a tree
    version of the chain theorem is needed.
    - **The tree version was proved the same night:** D55's per-query rate is 2^-102.92 for any number of forks,
      the same as a D12a run, given its hand-off premises and the M assumption (Part 8 of the L3 findings).
  - **Victor's rulings (D65, D66):**
    - F12 is fixed, under new profile versions (see the top).
    - One constant external refusal: done.
    - The DD dictionary's refusal is challenge-only: done, no receipt byte moved.
    - **F25 closed by the path-wise proof (2026-11-05, Part 9), for a D12a run:** a D12a run meets the approved
      target q·2^-100 + 2^-100 for every q ≤ 2^75. The query-free part is ≤ 2^-101.85 and the per-query rate is
      2^-102.92. This holds given the hand-off premises and M (both still to prove). The wider-field fallback is not
      needed.
      - **For D55,** the per-query rate is Part 8's tree theorem. Its query-free part, Part 9's zones composed over the
        fork tree, is not yet proved (L3 findings, W5; noted by Sol, 2026-11-05).
- Fixed today: F16, a run receipt now attests its context. F23: `autoImplicit` is off in `formal/`, so a mistyped
  name in a statement can no longer compile silently.
- Fixed today: L4 finding 3. The mask schedule audit now checks that each pair's actual row weights are independent,
  which hiding needs; before, it checked only that the coefficients were nonzero. It caught a leaking test fixture.
  The full suite is 904 / 3 known / 93.
- **Speed correction (H124c):** with the serial forward chain on the clock, one request on the Mac is measured at
  8.2 tok/s, not the 15.3 inferred earlier today (details below).
  - The builder's single-threaded remainder was then parallelized, byte-identically (goldens and the six pinned
    digests unchanged). The witness per block went from 0.249 to 0.167 s.
  - **One request end to end is now 12.54 s = 10.2 tok/s** [MEASURED].
  - **With the sealing pass's witnesses kept, one request from its input is 11.50 s = 11.1 tok/s** [MEASURED, all
    witness work on the clock, the receipt verified]: the serial chain 5.9 s, then the fork run.
  - **A stream of 4 requests** (the next one sealed while this one proves; D64 allows batching): 13.8 tok/s
    amortized, **15.9 tok/s steady state**, 13 to 15 s latency per request [MEASURED, all 4 receipts verified]. The
    two stages share the Mac's CPU. D64's target is ≥ 110.

**2026-11-04 (late night): F12 FIXED (D65(1)).** M now combines its claims with powers of θ starting at θ¹, for
the prover and the verifier alike. Every profile that uses M has a new version string (`/1` → `/2`), and the old ones
are refused by name. The forgery below is now rejected. Every moved golden and digest is accounted for in
`results/zk60_f12_fix_20261104/REPIN.md`. The D55 privacy-gate records and all `/1` captures are invalidated and must
be redone before any real-content switch. That switch was closed anyway: it waits on GPU-made bundles and on D63.

**2026-11-04 (evening): a soundness defect found by the Lean work, confirmed in Rust (F12, High).**
- The mask commitment M certifies its first claimed value only up to an offset the prover picks when it commits:
  the sum of its blinding polynomial, which nothing verifies.
- The forgery is reproduced against `mask_verify` (`hashline/src/zk_f12_tests.rs`).
- In the token-I/O OUT stages (next-token and classifier verdict), this would let a receipt from a shifted final
  hidden state verify. That end-to-end case is not yet reproduced.
- **Until fixed, no soundness claim is made for token-I/O or classifier receipts.** Nothing is in production.
- The fix (θ powers starting at θ¹) is proved correct in Lean. It changes every receipt's bytes, so it needs new
  profile versions (`docs/zkmatrix-poc/ZK60_LEAN_L3_FINDINGS_20261104.md`).

**2026-11-04: the D55 privacy gate is complete, the repository is public, and production now needs Lean proofs.**
- **Gate:** the merged 18-part gate ran on all 12 registered R13 D55 bundles: 12/12 D55-PASS, re-scored with the fixed
  rules (18/18 parts, pins 75/75), the only open item being the accepted G_k residual. Also: the fixed tools'
  suite (203 tests, the known r19b failure only), a rung re-gate (2/2), and FR25-17 (all 23 slots on 8B, Shieldstral
  T256 and TinyLlama). Not yet a privacy acceptance: the CLI still refuses D55 real-content runs. Victor ruled (D60, 2026-11-04) to
  "build it proper" for GPUs. The switch waits until GPU-made bundles pass the gate too (the Metal device code read,
  the backend recorded by the prover itself), and production waits for D63.
- **Anthropic's FlashProve** (Apache-2.0, `github.com/anthropics/FlashProve`) is a strong, complementary result:
  - It proves Llama 4 Maverick (400B MoE, about 17B active) at about 110 tok/s of batched prefill (24 requests) on
    one H100.
  - Its zero knowledge hides the WEIGHTS; prompt and reply are public. It has Lean proofs of soundness,
    completeness and zero knowledge.
  - Ours (P1) hides the user's inputs, outputs and activations, with weights public. Our measured figures: 22.9
    tok/s proof-only on one request, about 9 counting witness building (Mac, 8B dense, no batching).
- **Production rule (D63):** before production, every ZKP needs two Lean theorems. (1) The proof is accepted exactly
  when the output is the discretized model's output. (2) The receipts reveal nothing useful about the hidden data.
  The statements: `ZK60_LEAN_PRODUCTION_STATEMENTS.md` (approved by Victor, 2026-11-04). The latency work continues
  in parallel.
- **The witness (H124): measured, then made about 2.8× faster, byte-identically** (`results/zk60_h124_witness_20261104/`):
  - The weight products were 95% of the witness CPU time and memory-bound: every token re-read the whole weight
    matrix. Tiling them by output columns and summing i16 inputs exactly in i32 blocks cut one 8B block's products
    from 0.361 to 0.085 s, and its witness from 0.438 to 0.249 s (5.94 to 1.38 CPU s).
  - Goldens and all six pinned trained digests are unchanged.
  - ~~One request on the target's clock (proof + witness) is now about 15.3 tok/s~~ **Corrected the same night
    (H124c):** that figure built the 32 witnesses in parallel from block inputs a real request does not know yet. The
    forward chain is serial, and it was outside every clock so far. **Measured with it on the clock, one request is
    15.57 s = 8.2 tok/s** (sealing pass 8.22 s, then forks with every witness built just in time 7.35 s). Keeping
    the sealing pass's witnesses would give about 13.9 s = 9.2 tok/s [INFERRED]. The critical path is the serial
    chain, 0.257 s per block (`results/zk60_h124_witness_20261104/README.md`, H124c).
  - Proof-only is 22.7 to 24.25 tok/s at Q = 280.
  - Next: the builder's poorly parallel remainder (it shortens the serial chain), a fork-run source that keeps the
    sealing pass's witnesses, a multi-request pipelined measurement, then GPU products.
  - The new target is ≥ 110 (D64).
- **The repository is public, and all work is open source (D62)**, under Apache-2.0 (`LICENSE`, `NOTICE`,
  `SECURITY.md`). The Lean statements (D63) were approved by Victor on 2026-11-04.

**2026-11-03: correction — every proved-tokens/s figure since the Mac bring-up is proof-only; witness building was outside the clock.**
- **What was missed:** the D55 A/B harness (`run_fork_tests.rs`, `d55_ab_one_request_serial_against_forks`) builds every block's
  witness before it starts each clock. Our own target (`ZK60_THROUGHPUT_TARGET.md`) counts witness work.
- **Size** [INFERRED from measured walls, W16R2 8B T128, `results/zk60_w16r2_20261101/logs/ab/m_d55_r2b.log`]: total 110.9 s, minus
  setup 15.1 s, five timed calls 45.6 s and two verifications 7.0 s, leaves 43.2 s: about **8.6 s of witness building per request** (32
  blocks, 8 builder threads), against 5.6 s of proving. Counting it, one request on the Mac is about **9 tokens/s, not 22.9**.
  All earlier rows of the speed table (7.6 / 12.0 / 20.8 / 22.9) are on the same proof-only clock.
- **What it means for 50:** the researcher's 5090 model (`research/zkp-efficiency/handoffs/20261103-rtx5090-projection.md`) gives
  54–82 proof-only [MODEL], but 6–11 counting today's witness code, and 48–76 with an exact SIMD/GPU forward pass (H124, byte-identical,
  no ruling). The witness is now the first lever, ahead of the GPU kernels. A direct clock of `witness::build_accuracy` comes first.

**2026-11-02: the rate-1/2 commitment (D59) is built as an opt-in profile and about 10% faster, with no soundness given up.**
- **What it is:** the W16R2 profiles encode A, H, the run boundaries and the endpoints at code rate 1/2 (was 1/4) with 260 opened columns,
  counted at the Reed–Solomon unique-decoding radius. The mask commitment M is unchanged.
- **Speed** [MEASURED, 8B T128, synthetic weights, one binary, warm]: prove core 0.373 → 0.336 s per block; one request with D55 at six forks
  goes from 20.8 to 22.9 proved tokens/s; receipts grow 0.6%.
- **Soundness** [COUNTED, builder's recount]: 2^-105.93 per opening (was 2^-105.61); 8B whole run 2^-97.36 (was 2^-97.27).
- **Correctness:** all D59 malicious controls are rejected; existing bytes and goldens are unchanged; full suite 872/6/84 (the known Mac-only six).
- **Due diligence, all done the same day:** the recount was independently re-checked (every figure reproduces); the independent code
  review found no soundness defect, and its findings F1, F3–F5 and F7 are closed (including a built close-case attack that is rejected
  at exactly the counted rate); the privacy re-check found no leak.
- **Open:** Victor's ruling on Q (260 counts the proven bound; 280 also matches today's design against the best known attack, for
  about +3.5% receipt bytes), and the token and classifier bit counters must learn the new count before registration.
- **D55 is now registered (D60)** over the 12 R13 block-run profiles, with test receipts verified in a fresh process. On R13 8B T128 it
  measures 7.59 → 11.95 proved tokens/s at six forks. Its independent review found no soundness defect or leak, and its findings are
  closed. Every source file that moved since the privacy gate last read it has now been read and found safe, including an
  independent check of the three readings the wiring agent did itself (one latent issue, W-1, goes to the freeze review).
  CPU-made bundles only; GPU-made bundles are refused until the Metal code is fully read.
  The older gate items for R13 are now ported to D55. Each check passes on every bundle it has run on: all 12 registered bundles
  (now including TinyLlama and Shieldstral T128/T256) for the hash and claim checks, and the four R13 bundles for NL-1 and the
  full preimage. The hash census found one gap in the Rust table (it had never measured runs of 2 to 9 blocks), now fixed in test
  code. **Correction:** the earlier records were PASS only for the checks run at the time. Each still listed privacy checks not
  yet run on it, so none of them is a privacy PASS record. Only the gate with every check combined can give one. It is now
  running on all 12 bundles, and its first record is a full PASS.
  The separate review of the gate before its freeze is done: freeze after named fixes. It found no leak in any recorded bundle, but
  the status could reach PASS with a check skipped or a pin list cut short. Those fixes are made and are being re-checked.
  The CLI still refuses D55 real-content runs. Lifting that needs the combined records, the fixed gate frozen, and Victor's go-ahead.
- **The Mac's ceiling is about 23 tokens/s per request.** 50 still needs the RTX 5090.

**2026-11-01 (night): one request now proves at about 21 proved tokens/s with the D55 prototype (opt-in, unreviewed).**
- **What changed:** Victor approved D55. Its "commit, fork, join" profile lets one request's 32 blocks prove concurrently.
- **Speed** [MEASURED, W16 8B T128, synthetic weights, one process, best of 3]: one request goes from 10.57 tokens/s (serial) to 20.85 at
  six forks (1.97×), and verification takes about 2.5 s against 4.8 s.
- **Correctness:** the four malicious controls are rejected, and existing proof bytes and goldens are unchanged.
- **Before any receipt uses it:** an independent review and a privacy re-check (`results/zk60_d55_20261101/SOUNDNESS_NOTE.md`).
- **Housekeeping found by the D55 agent:** four source-scan tests (r19b, the s24 pin list, the s25 module graph, the absorb-label scan) fail on files added by
  the Metal and W16 work. Those files need adding to the scans' lists.
- **Also today:** the W16 privacy gate passes on the Metal path and in a Python v25 subset (no leak found).
- **Still the gap to 50:** the RTX 5090 CUDA port.

**2026-11-01 (evening): the Shieldstral classifier privacy statement is accepted (D58).** Victor accepted v3 with the checker's two text fixes. It is in force for the named CPU binaries at the moderate policy list; conditions C-7 and C-8 still stand before non-public posts, and GPU proving is not yet covered. W16's F3 malicious controls are closed.

**2026-11-01 (Mac, latest): one request now proves at about 11 proved tokens/s (13 at 256 tokens per block), and about
22 with six requests at once.**
- **Measured** on the committed code [MEASURED, W16 8B blocks, every proof byte-identical to a solo proof, synthetic
  diagonal weights]:
  - T128: 0.356 s per block, **11.1 tokens/s** for a 32-layer stack; 22.3 tokens/s aggregate with six requests at
    once;
  - T256: 0.597 s per block, **13.2 tokens/s**; 20.8 tokens/s aggregate.
- **The rest of the gap to 50** (Attestable: 53 on one H100):
  - the Mac's GPU caps the aggregate near 22 tokens/s;
  - one request's own blocks cannot overlap without Victor's ruling D55;
  - the biggest remaining step is the RTX 5090 with all of this work ported to CUDA.
- **New research result (M18, D56 open question):** a 31-bit field (Mersenne-31 or BabyBear) multiplies 3.5–3.9x
  faster than today's on this GPU, and its secure extension 1.8x faster [MEASURED]. A cost study the same day found
  that the bit-exact arithmetic needs Goldilocks' 64-bit headroom: 15 relations exceed a 31-bit field (up to 2^49.8),
  and carrying them as digits makes a block slower overall (about 0.24–0.34 s of GPU work against 0.165 s) [MODEL].
  Recommendation: **not now** (`results/zk60_metal_20261031/D56_FIELD_SWITCH_STUDY.md`).
- **W16 independent soundness review done (2026-11-01):**
  - **Verdict:** sound as built, about 0.9 bit better than R13 per block (LogUp 2^-102.92).
  - **Fixed:** the Medium finding F1 (two receipt guards missed the W16 profile names) and Lows F2 and F4. All
    gates pass.
  - **Still owed before any W16 receipt:**
    - ~~the malicious-prover controls F3~~: **done 2026-11-01** (four test-only controls, each refused by the verifier; every gate green, golden 8/8; `results/zk60_metal_20261031/logs/m22f3/`);
    - the privacy gate run on W16: **the Rust gate is done (2026-11-01).** The plane index and recorder now cover W16's
      range histograms and helpers, and they PASS at the rung and both T128 shapes with no leak found
      (`results/zk60_metal_20261031/logs/m23pg/`). Still owed: the Python gate (v24) for W16, a W16 statement text, a
      GPU-path capture and an independent privacy review;
    - registration;
    - the DD variants.
  - Report: `results/zk60_limb16_20261031/REVIEW_W16_20261101.md`.
- **D55 design draft:** `docs/zkmatrix-poc/ZK60_D55_CONCURRENT_RUN_DESIGN.md` (one request's blocks proved at once).
- **Tried this round and reverted (no gain, diffs kept):** Gruen's trick on the GPU zero-checks, and a host pool for
  the commitment matrices. Details: `results/zk60_metal_20261031/README.md` M6–M16.

**2026-11-01 (early morning, Mac): each step's GPU rounds now go to the GPU as one batch (about 7% faster), and
measured context scaling shows that longer contexts buy little.**
- **M6 (byte-identical, kept).**
  - **Before:** every sumcheck round was its own GPU submission, costing about 0.21 ms of fixed overhead.
  - **Now:** all of a step's GPU rounds go in one submission. The Fiat-Shamir hashing and masking run on the GPU, and
    the CPU then replays every round to check each challenge, so a GPU fault cannot change a proof byte.
  - **Speed** [MEASURED, A/B on one binary, warm n=3, shared Mac, prove core]:
    - W16 8B 0.468–0.476 → **0.435–0.441 s**;
    - W16 Shieldstral 0.476–0.519 → 0.446–0.484 s;
    - on a quieter pass the W16 8B core was 0.400–0.403 s, about **10 proved tokens/s** for a 32-layer 8B stack
      (block proofs only).
  - **Gates:** all pass (dev-shape bytes, trained digests, R13 run, golden 8/8).
- **M7 (measurement).** W16 8B blocks at longer contexts [MEASURED, warm n=2]:
  - **T256:** 0.78 s, **10.3 tokens/s**, the best of the three;
  - **T512:** 1.7–2.0 s, 7.8–9.4 tokens/s.

  Cost grows almost linearly with context, so a longer workload is not the route to 50. The remaining factor of
  about 5 must come from per-token work. The largest piece is now the CPU side of the 23 zero-check steps (about
  0.125 s of 0.40 s: building their tables), then the two commitments (about 0.15 s).
- **M8 (byte-identical, kept).**
  - **Small slots on the GPU.** A small zero-check step with an expensive polynomial now runs on the GPU: 8 → 2 ms.
  - **Faster weight fold.** The feed-forward weight fold adds exact integers and reduces once per row: 10 → 3.5 ms
    per 8B matrix, on dense weights.
- **M9 (byte-identical, kept):** two CPU steps on the critical path fixed (the Merkle tree builder was split into
  per-pair tasks, and one table builder ran on a single thread). W16 8B block 0.408–0.422 → **0.373–0.375 s**
  [MEASURED, A/B on one binary, warm n=3, oracle off], about **10.7 proved tokens/s** for a 32-layer 8B stack
  (about 10.3 with real dense weights).
- **M10 (measured): independent proofs at once.**
  - **Result:** 6 block proofs at once give **5.5 blocks/s, about 22 proved tokens/s aggregate** for a 32-layer 8B
    stack, against 10.6 for one at a time [MEASURED, one process, all proofs byte-identical to the solo one].
  - **What it means:** this is throughput over separate requests or stacks; one request's own blocks share a
    transcript and still run one after another (changing that would need Victor's ruling).
  - **Bottleneck:** it saturates at the GPU's own work per block (about 0.165 s), so faster GPU kernels are now what
    raises throughput.
- **M11 (byte-identical, kept):** the opening's row fold reduces once per entry: −5 ms per block. A faster field
  multiply on the GPU was tried; there is no gain (the compiler already does it well). The big GPU kernels are near
  the multiply ceiling, so what is left on the GPU is algebra: fewer evaluation points (Gruen's trick) and a leaner
  NTT.
- **M12 (kept, small):** the GPU transform reads its twiddles from a compact table, −1 ms per commitment.
- **M13 (tried, reverted):** Gruen's trick on the GPU zero-checks was byte-identical but not faster (the GPU cost per
  point is memory and latency as much as arithmetic); the diff is kept.
- **M14 (measured):** at 256 tokens per block, one request now proves at **13.0 tokens/s** for a 32-layer 8B
  stack (0.60 s per block). Six requests at once give 21 tokens/s aggregate.
- **M15 (byte-identical, kept):** two CPU steps of the activation lookup are fused or made parallel; W16 8B T128
  block **0.358 s** (about 11.2 tokens/s), from 0.380.
- **Open question for Victor (D55):** letting one request's blocks prove at the same time would need a new
  construction, because rule D12a makes a run one transcript.
- **Caveat on all block timings above.** The timing test's synthetic weights are diagonal, so weight folds are
  nearly free in it. A real 8B layer adds about 15 ms per block (about 35 ms before M8) [ESTIMATE]. So the real-weight
  8B figure is about 9–9.5 tokens/s at T128 and about 10 at T256, not 10 and 10.3.
- Record: `results/zk60_metal_20261031/README.md` (M6, M7, M8).

**2026-11-01 (night, Mac): two more byte-identical speedups to the W16 format; an 8B-shaped block now proves in about 0.43 s on the GPU.**
- **M5b** builds the activation lookup's queries in parallel.
- **M5c** builds each large eq table from two small half-tables, one multiplication per entry, instead of a full
  table plus a copy.
- **M5a** (gathering plane tables on the GPU) was byte-identical but gave no gain in a side-by-side comparison on
  one binary, so it was reverted and its diff kept.
- **Gates:** every existing format's bytes are unchanged at each step (golden 8/8, trained digests, R13 run).
- **Speed** [MEASURED, Metal prove core, T128, warm passes n=3, shared Mac]:
  - W16 Shieldstral 0.452-0.469 s;
  - W16 8B 0.432-0.435 s, about 9.2 proved tokens per second for a 32-layer 8B stack (proof call only), still
    about 5.4 times short of 50.
- **Researcher (D50).** A Claude researcher ran on the Mac, because the Codex explorer needs bubblewrap. It
  measured LogUp-GKR against W16's helpers: marginal, about x1.00-1.25 (estimate), so not recommended
  (`research/zkp-efficiency/handoffs/20261101-logup-gkr-w16.md`). Its top idea is overlapping the about 0.2 s of
  host-CPU work with GPU work.
- **Timing noise.** Spotlight re-indexing new build output slowed one run's CPU path about 2x. Excluding the repo
  from Spotlight would help.

**2026-10-31 (late evening, Mac): 16-bit range lookups (W16, D54) built and measured: a block now takes about 0.47 s on the GPU.**
- **What changed.** Victor approved wider range-check limbs (D54).
  - A new, opt-in proof format replaces most byte limbs with 16-bit range lookups.
  - Its profiles: `W16_SHIELD_T128_H24`, `W16_8B_T128_H24`, and a development rung.
  - Each block commits about half the words: `A` is 0.55 of R13, `H` 0.59, lookups 0.50.
  - The existing proof formats are unchanged byte for byte (the development-shape digests, the trained R13
    digests, the R13 run and golden 8/8 all pass).
  - Design and evidence: `results/zk60_limb16_20261031/DESIGN.md`.
- **Speed** [MEASURED, Metal prove core, T128, warm passes n=3, shared Mac; synthetic weights at the true geometry;
  the proof call alone]:

  | Block | R13 (today's format) | W16 |
  |---|---:|---:|
  | Shieldstral | 0.654–0.667 s | **0.469–0.507 s** (×1.39) |
  | Llama-3-8B | 0.605–0.631 s | **0.467–0.482 s** (×1.30) |

  For a 32-layer 8B stack that is about 15 s per 128 tokens, about **8.4 proved tokens per second** (was about 6.5),
  still about 6 times short of 50. For the 26-layer classifier it is about 10 tokens per second.
- **Before any receipt uses it:**
  - a run profile and receipt registration;
  - the DD variants;
  - an independent soundness review;
  - the privacy statements re-checked for the new plane list.

  Tests already show the W16 core proves and verifies, and that out-of-range limbs from a cheating prover are
  rejected.
- **Next levers:**
  - LogUp-GKR, which drops the committed helper column (needs Victor's ruling);
  - non-power-of-two domains: Shieldstral's feed-forward axis is 44% padding;
  - the RTX 5090.
- **Lanes.** Sol and Astra are paused for their weekly limits (handoffs in their result directories). Their detached
  runs continue: Astra's A2 replay, analysis, score-fix candidate and calibration replay.

**2026-10-31 (evening, Mac): the real classifier's zero-checks now run on the Mac's GPU too, byte for byte the same.**
- **What changed.** The classifier (Shieldstral) uses the R13 accuracy stack. Its five heavy zero-checks had
  stayed on the CPU, because the GPU's expression description covered only the older stack. They now run on the
  GPU. The proof bytes are identical to the CPU's at every shape tested: four small development shapes, and the
  Shieldstral and 8B geometries at 128 tokens. The older proofs are unchanged (golden gate 8 of 8).
  Record: `results/zk60_metal_20261031/README.md` (M4 to M4l).
- **Speed of one Shieldstral-shaped accuracy block at 128 tokens** [MEASURED, GPU rows n=9 warm passes in three
  processes (median), Mac quiet at the time; synthetic weights at the true geometry; the proof call alone, so no
  witness, model loading or receipt assembly]:

  | Path | Block proof |
  |---|---:|
  | Mac CPU, 32 threads (n=4, not a quiesced ladder) | 2.9-4.5 s |
  | Mac GPU, later blocks (a new GPU kernel's first compile on a machine can add a few seconds, once) | **0.65-0.68 s (median 0.656)** |

  Fixes that change no bytes took the GPU block from 2.86 s to about 0.66 s (the older figures in the record
  also counted the test's own digest text, about 0.16 s): on the CPU side (used by both paths) the extension
  rounds, the LogUp helper columns, the commitment masks' randomness, the exp/activation helper inverses and the
  witness planes now run in parallel; on the GPU, the zero-check kernels run one thread per evaluation point,
  one point per group of 32 lanes, skipping the point the protocol recovers from the claim; the zero-check
  tables are built straight into GPU memory instead of being built, zeroed and copied, and in parallel over
  their entries; the last, tiny sumcheck rounds of each slot run on the CPU (a GPU round costs about 0.4 ms
  whatever its size); small helper tables no longer pay a thread-pool start-up each; GPU buffers are reused
  from block to block (about 2.4 GB more peak memory).
  For the 26 layers at 128 tokens that is about 17 s of proof core, or about **7.5 proved tokens per second**.
  The target is at least 50, so we are still about **6.7 times short**.
- **Longer blocks do not close the gap here** [MEASURED, n=3]: the same block at 256 tokens takes 1.59 s, 2.1
  times the 128-token block (measured before the last three fixes), so proof time is about linear in tokens on
  this design. Closing the gap needs the structural levers or a faster GPU, not more tuning of phases.
- **A lever that needs Victor's ruling:** most of what each block commits is range-check byte limbs and their
  lookup helpers (the lookups read 64.3 M of the 75.0 M words of `A`; their helpers are 64.3 M of the 71.9 M of
  `H`). Wider limbs (16-bit) would shrink both commitments and openings roughly in proportion, a rough
  estimate of 0.1-0.2 s per block. It changes the proof layout, verifier and receipts, so it is not done.
- **Still on the CPU:** the witness, the LogUp helper inverses (in parallel), the extension rounds, the openings,
  and one small table slot per block. The DD softmax and dictionary slots also stay on the CPU.
- **Sol and Astra** (Codex sessions on this Mac) have written nothing since about 08:45 UTC. Their processes are
  alive but idle and need a "continue" from Victor. Astra's 12-hour replay was prepared but has not been launched.

**2026-10-31 (afternoon, Mac): the prover runs on the Mac's GPU, byte for byte the same; R14's security tier is accepted.**
- **Apple GPU (Metal), new.** The commitments and the five heavy zero-check sumchecks now run on the M3 Ultra's
  GPU. Four full block proofs made this way (TinyLlama and Llama-3-8B shapes at 128 tokens, with and without
  DD) are byte-identical to the proofs recorded on the Linux laptop. Record: `results/zk60_metal_20261031/README.md`.
- **Speed of one 8B-shaped block at 128 tokens** [MEASURED, n=1, shared Mac; synthetic weights at the true
  geometry]:

  | Machine and path | Block proof |
  |---|---:|
  | Laptop CPU, 16 threads (historical) | ~12.3 s |
  | Mac CPU, 32 threads | 4.66 s |
  | Mac GPU (commitments + zero-checks) | 2.20 s |

  That is about 1.8 proved positions per second for a 32-block 8B stack on the Mac, before witness and model
  loading. Attestable claims 53 tokens/s on one H100 for a 31B model; we are still far from that.
- **Not yet on the GPU:** the real classifier's accuracy-stack zero-checks (their expression IR is not written),
  the witness, the LogUp helper inverses and the extension rounds. The DD profiles keep one slot on the CPU.
- **R14 security tier (D27): accepted on soundness** by an independent review, three low fixes
  (`results/zk60_d24_review_20261017/REVIEW_R14_TIER.md`). Registration still needs one CLI run on the restored
  export and the privacy gate.
- **Astra restored the Shieldstral native export** on the Mac (8.47 GB, every file hash-matched) and is
  re-running the benchmark replay (about 12 h, CPU).

**2026-10-31 07:45 UTC: work moved to the M3 Ultra Mac Studio; the laptop is no longer reachable.**
- **The code is all here.** The last push (Snapshot 15) is pulled. The production prover builds on the Mac and
  passes its tests apart from three macOS bugs and some missing test files. Proofs made on the laptop verify on
  the Mac. Record: `ZK60_MAC_BRINGUP_20261031.md`.
- **What stayed on the laptop:** about 446 GiB of large files (model exports, captures, receipts) and everything
  kept outside the repo. That includes the private store of the durable demo post, so **its openings are not
  available from here**. Its anchor on Base Sepolia is unaffected. The app also kept the public segments
  outside the repo (`~/zk60-artifacts/proven-media`), so those are on the laptop too.
- **No GPU proving on the Mac yet.** The GPU code is NVIDIA-only; an Apple GPU (Metal) port is planned but not
  started (`ZK60_METAL_PORT_PLAN.md`). The safety guard for heavy jobs now runs on macOS.
- **Every number below was measured on the laptop.** None has been re-measured on the Mac.

**2026-10-30 21:55 UTC: a second real post, now with durable openings; the R14 prover passes its soundness review.**
- **Durable demo post** (Astra): 19 tokens, all three categories accepted as not flagged, 84 public segments
  (2.55 GB). Anchored on Base Sepolia, transaction `0x6e6d5166…8181`, block 52,373,745.
  - Its openings are kept in durable private storage, so the link between the proof and the post's text can be
    checked from an opening (D45). The first post's openings were lost in the crash.
  - Proving per category: 444–452 s on 8 threads, peak 8.2 GiB [MEASURED, n=1, shared laptop].
- **Native prover R14 is accepted on soundness** (independent review): about 97.3 bits.
  - It proves all 26 real Shieldstral layers in about 440 s at 5.6 GiB peak (the current app binary needs
    8.2 GiB).
  - It is not yet registered: that waits on a security tier in the statement, one T256 proof and the privacy gate.
- **Nothing is published until proving and verification run on the GPU** (D53). The GPU lane is profiling.
  - The laptop GPU now runs at full clocks after Victor's power-mode change (about 2.0 GHz, memory 8,000 MHz).
  - Every GPU figure measured before today was taken with the GPU capped.

**2026-10-30 11:35 UTC: work interrupted by the crash is caught up.**
- **The one-load batch (token round 18)** is frozen and passed its independent review, with one fix required on
  the app side (R18-1). One process now proves all the categories of a post after loading the model once. Each
  category's proof comes out byte for byte the same as a separate run [MEASURED: the public 17-token post, three
  categories]. It saves little time (2.4 %); the gain is a single model load. The app stays on the per-category
  path until Astra's fix for crashed batches is in and reviewed.
- **The classifier privacy statement, draft v3,** is complete. Both checks the review asked for passed on the
  real model:
  - C-9 on a real block: TS-1 fires on every role, with no identical claims and no equal published values.
  - NL-1 on all 26 blocks: 182 of 182.
  A short check that v3 contains the review's text fixes is running. After that, Victor decides whether to
  accept the statement. It is not accepted yet.
- **Token round 19** is running: the review's three small fixes, plus a setting for the model's location, so
  that anyone can verify a receipt (needed for the open-source release, D48).
- **Sol (R14)** is close to a freeze; its independent soundness review follows.

**2026-10-30 05:30 UTC: the laptop crashed at about 02:50 UTC and work has resumed; safeguards added (D46).**
- **Why it crashed:** the Windows drive C: was full (about 5 GB free). It holds the
  Linux disk file and Windows' page file, so neither could grow while a
  full-size test proof was writing. Linux itself still had 5 GiB of memory free.
- **Fixed:** about 135 GB of unused Windows AI tools removed, with Victor's yes, so
  C: now has about 135 GB free. The resource guard now holds heavy jobs while C: has
  under 40 GiB free, and stops any job under 8 GiB. The box watch now reports
  low C: space and low Windows memory. When Windows runs short of memory it
  releases Linux's cached copies of large files; the first run released 5.5 GiB
  and the Linux VM's share of Windows memory fell from 14.9 to 10.5 GiB. Still
  for Victor: the 5-minute cron entry for the watch, which the session's safety
  check blocked, and the Linux disk compaction (about 45 GB) at a quiet moment.
- **Lost in the crash:** token round 18's full-size byte-identity test, which is
  being rerun; the gate's C-9 and NL-1 checks, also rerunning. The first post's
  proofs and public segments survived and still verify, but the app had kept
  its database, key and openings in /tmp, so the openings that link the proofs
  to the post's text are gone. Astra moved the app's state to durable storage
  (05:23 UTC).
- **The first real post is now published and anchored on testnet** (05:23 UTC,
  Astra): Base Sepolia transaction `0x0f2dc9dd…ad01a`, block 52,075,726. All three
  publication checks pass. All 84 public segments (2.55 GB) were re-hashed, and the
  three receipts verified again from the public store, in 79–82 s each
  [MEASURED, n=1, the box shared]. The proofs were not redone. Still open: the
  classifier privacy acceptance (draft v3, after gate round 23), the benchmark
  verdict metrics and the one-load batch adoption (token round 18).
- **Unchanged:** the results below, including the first real post's three
  accepted proofs.

**2026-10-30 01:54 UTC: the first real post went through the app, and all three classifier
proofs passed.**
- **The post:** a public 17-token garden text (Astra's demo), proved on the
  real Shieldstral-1.0-3B classifier with the pinned r16b binary (dfb8025e).
- **Verdicts:** sexual, violence and hate all *not flagged*. Each receipt was
  verified in a fresh process, and its input-owner and label checks passed
  [MEASURED].
- **Numbers** [MEASURED, n=1, this laptop, alone]:
  - proving time per category: 456 s with 8 threads (violence, hate); 1,031 s
    for the first (sexual), which used 2 threads;
  - total work per category with the checks: 688 s (8 threads);
  - receipt 848 MB; peak memory 8.0 to 8.2 GiB; 96-bit floor.
- **Not yet:** the publication and testnet anchor (Astra's next step); the
  privacy statement (draft under review; gate round 22 is closing the
  review's two blocking checks); private posts through the app (blocked until
  the app shows failures only to the authenticated author; Astra's fix is
  staged).

**2026-10-29 22:50 UTC: the classifier privacy statement exists as a draft and
is under independent review.**
- **The draft** (then `…_DRAFT.md`, now kept as `ZK60_PRIVACY_STATEMENT_CLASSIFIER_SHIELDSTRAL_T128_DRAFT_v1.md`; current: `_DRAFT_v3.md`)
  says what is public (the verdict bit, the post's length, the policy), what
  stays hidden (the post's tokens and every intermediate value), and how a
  refusal ("could not be verified") is reported.
- **The tables check:** the gate re-derived all 442 public tables of the real
  model itself (118 million entries), and every one matched the proof's
  [MEASURED].
- **Per-run distance:** about 2^-68 [COUNTED]. This bounds how far a real
  proof's view can be from one that reveals nothing. The TinyLlama statement
  had about 2^-70.
- **Next:**
  1. The independent privacy review (running).
  2. Gate round 22: three remaining checks (a draw replay by value, a
     surjection check, a hash-input census).
  3. Victor's acceptance and his strict / moderate wording.
- **The one-load batch** (all three categories after loading the model once)
  passed its code review with two fixes. Token round 18 is now adopting it,
  with a byte-for-byte equality test.
- **Correction to the 21:37 note:** Astra's first real post has not started
  yet. The Sol and Astra sessions are idle and wait for Victor's "continue".

**2026-10-29 21:37 UTC — the real classifier proof passed the full privacy
gate with no limits; the privacy statement draft has started.**
- **Gate round 20** closed both of round 19's limits on a real Shieldstral
  proof:
  - all 23 checks per block on all 26 real blocks;
  - the complete input-reconstruction check: **81.7 million entries compared,
    0 differing**;
  - nothing disclosed on hidden data, and every tamper check fires.

  4.06 h on this laptop, alone, with one read of the model.
- **Next:**
  1. The classifier privacy statement **draft** (running): what is public,
     what stays hidden, the per-run distance figure, and the refusal channel
     stated plainly. An independent derivation of the 15 tables the gate
     takes from the capture runs alongside it.
  2. An independent privacy review.
  3. Victor's acceptance, and his strict / moderate wording ruling.
- **The first real post through the app** (Astra) runs now that the box is
  free.

**2026-10-29 15:13 UTC — the privacy gate passed the real Shieldstral
classifier proof (with two stated limits); work continues to close them.**
- **The gate checks** that a proof reveals nothing about the hidden post
  beyond the public verdict and length. On the real classifier proof:
  - nothing is disclosed on any of the 84 hidden-data commitments;
  - all 15 tamper checks fire;
  - the yes / no / tie verdicts look identical apart from the verdict bit.

  13 small-model captures also pass.
- **Two limits to close** before a privacy statement:
  1. 12 of 23 per-block checks need the capture to record its public tables
     (token round 17, running);
  2. the full input reconstruction was checked on a sample of commitments.
     The complete check is a 3-hour job (gate round 20).
- **One thing the statement must say plainly:** whether an honest post gets
  *refused* (shown as "could not be verified") can depend on its hidden
  content. That is a small side channel, inherent to fail-closed.
- **Also today:** the proof anchor contract is live on the Base Sepolia
  testnet.
- **Speed (Sol's split-width round, S4 / R14), 16:53 UTC:** on a matched
  2-block, 128-token comparison (same inputs and model identity), proving
  dropped **49.2 s → 35.1 s (−28.8%)** and peak memory **7.49 → 5.56 GiB
  (−25.8%)**, with receipts about 6% larger [MEASURED, n=1, shared box].
  This is not yet frozen or reviewed. Next: freeze, soundness review, then a
  privacy-gate round.

**2026-10-29 12:09 UTC — the proof anchor contract is live on a public
testnet; both Codex lanes need a restart.**
- **Base Sepolia (testnet) anchor contract deployed** by Astra. Contract
  `0x8432eba82b1a402f4da7680f6b8f9c9fae185cbe`, deployment transaction
  `0xfaa03b5a…` (status success; code confirmed on-chain by the coordinator,
  read-only). It was funded from the ETH Victor mined, bridged from Sepolia.
  No proof batch has been anchored yet; that comes once the app makes real
  proofs.
- **Sol stopped at 11:12 UTC on an OpenAI content filter** ("flagged for
  possible cybersecurity risk", `cyber_policy`). The ZK work's routine
  attack / forgery testing probably triggered it. **Astra's turn ended at
  06:44 UTC.** Both need a "continue" from Victor.
- Claude lanes: token round 16b frozen (the real classifier, exactly three
  policies); privacy gate round 19 on the real classifier is running.

**2026-10-29 08:47 UTC — the first real proof of a safety-classifier verdict
on a real post.** Mistral's Shieldstral-1.0-3B judged a 35-token ToxicChat
post under the moderate "sexual" policy. The proof shows the public verdict,
"not flagged", while the post's text stays hidden [MEASURED, n=1, this laptop,
nothing else running]:
- **prove:** 328 s (439 s including model load); receipt 848 MB in 28
  segments; soundness floor 96 bits; peak memory 8.15 GiB;
- **verify** in a fresh process: 36 s (68 s including model load), 2.3 GiB;
- the **owner check** (the proof matches the actual post) and the **label**
  step (whole post covered) both pass.

Category 1 of 3 has been through the app's whole flow. Violence and hate are
proving now. Not yet a privacy acceptance: the privacy gate on the real
classifier and the policy wording (strict vs moderate, Victor) come next.
**Update 09:31 UTC: all three categories passed the whole flow** (each
proof about 7.5 minutes, 848 MB). The round is frozen: 934 tests passed,
96.9 bits per whole run. Next:
- an independent review (running);
- the privacy gate on the real classifier;
- Astra making the app produce each post's activations from its own integer
  model.

Then the app switches from the stand-in to real proofs.

**2026-10-29 07:21 UTC — the accuracy round (R13) passed its soundness
review; the real Shieldstral classifier is being registered now.**
- **R13 accepted** at all twelve registered profiles. The reviewer's own
  integer model matches the prover exactly, including the real Shieldstral
  layers. Shieldstral proofs carry **97.3 bits at 128 tokens** and **96.1–96.3
  at 256**, over the ~95 floor.
- **Next (token round 16, running):** register the Shieldstral classifier on
  R13, then prove and verify real posts for all three categories on this
  laptop, with timings. After that comes the privacy gate on the real
  classifier, and then the app switches off its stand-in prover.
- **One open question for Victor (not urgent, not blocking the MVP):** the
  8B model at 512 tokens counts 94.5 bits (94.8 with DD), just under the ~95
  target. Sol is costing the cheapest way to reach 95.
- Astra: the full benchmark on the integer model continues (zero refusals so
  far). Sol: the split-width design (about 24% less proof data) is under an
  independent design check; then the verifier-commitment paper.

**2026-10-28 21:05 UTC — back after a two-day stop; the classifier proof
passes the privacy gate on all seven test captures.**
- **The stop:** the coordinator session stopped answering on 10-26 at about
  20:26 UTC, and the laptop then shut down cleanly at 20:33 (a normal power-off,
  not a freeze). Nothing ran until today's boot at 20:56. Every job queued on
  10-26 had already finished; nothing was lost. Sol and Astra resumed at 20:59.
- **Privacy gate, round 17:** all 7 test proofs of the classifier verdict stage
  (1- and 2-block models; verdict yes, no and a tie; one item split into 2
  chunks) pass: no commitment reveals more than expected, all 11 tamper checks
  fire, and the yes / no / tie runs look identical apart from the public verdict
  bit [MEASURED, n=1, shared box]. These are small test models, and this is not
  a privacy acceptance.
- **Classifier verdict stage on the new prover (token lane):** rebased onto
  native R12 and the full suite is green (819 passed, 0 failed). **Update
  23:11 UTC:** Sol froze R12b at 22:33. It is the fix that makes the prover
  recompute the classifier's tables from the model's pinned weights instead
  of trusting the files. The independent review accepted it on soundness with
  no fixes: 27 forgery attempts were refused, and an independent
  recomputation matches bit for bit. The token lane is now rebasing onto R12b
  and building R-C2, in which the classifier's verifier derives its scoring
  row itself. Not a privacy acceptance. **Update 23:45 UTC:** token round 13
  (R-C2) is frozen on R12b. The classifier verifier now rebuilds its scoring
  row, embedding, start token and final normalization from the model's
  pinned weights and the bound profile. Doctored tables are refused even when
  their fingerprints were updated to match: 4 tests failed first against the
  old stage and pass now. Full suite 832 passed, 0 failed [MEASURED]. On
  Astra's real Shieldstral export, the rebuilt tables match the native
  reference exactly. An independent review is running, and the privacy gate
  re-captures afterwards. **Update 00:56 UTC: R-C2 is accepted on soundness**
  with no required fixes: 51 forgery attempts were refused, and the old stage's
  flipped-verdict gap is shown closed. Next, token round 14 (running):
  - bind the tables inside the library functions too, not only the
    command-line tool;
  - fix the gate's capture tool;
  - support posts shorter than one chunk (today they are refused: 32–77% of
    short posts at the laptop setting).

  Then the privacy gate re-captures. **Update 02:14 UTC: round 14 is done**
  (frozen, under independent review):
  - the tie to the real weights is now enforced in the library too;
  - short posts are proved as one chunk with public padding, so by length
    every one of the 4,872 benchmark items is now admissible at both laptop
    settings (it was 0–67%);
  - full suite 845 passed, 0 failed.

  The privacy gate (round 18) is re-capturing the new classifier stage now.
  **Update 04:14 UTC: round 14 accepted on soundness; gate round 18 passed
  all 21 captures** on the new classifier stage:
  - covered: both test models, all three verdicts, a 2-chunk post, short
    posts of 1–22 tokens, and two runs through the command-line tool;
  - the verdict changes nothing but its public bit;
  - a short post discloses nothing beyond its public length;
  - every tamper check fires.

  Still owed before a classifier privacy statement: the Shieldstral profile
  (waits on Sol's R13), the statement text, an independent privacy review and
  the sign-offs. Sol and Astra (Codex) are idle since 03:09 and 01:29 UTC and
  need a "continue" from Victor.
- **Now running:** Sol on R12b, Astra on the Shieldstral benchmark report and
  the integer export (the one open range question: two layer-25 channels).
  **Update 23:39 UTC:** layer 25 is fixed, with one extra Shieldstral-only
  SiLU table and a re-quantized up-projection. The integer Shieldstral now
  runs all 192 calibration inputs through all 26 layers with **zero
  refusals** [MEASURED, n=1]. Still to come: whether the integer model gives
  the same verdicts as the float model on the 4,872 benchmark items.
  Separately, Astra's float benchmark report is done (strict vs. moderate
  policy wording: nearly tied; the choice is Victor's).

**2026-10-26 18:05 UTC — the work is split with GPT Sol and Astra; the
prover's Shieldstral features pass their golden and dense proofs; the
accuracy stack is chosen.**
- **Team:** after the weekly usage stop (10-21 06:30 → 10-26), Sol (prover)
  and Astra (models, app) took over lanes; split and live logs in
  `docs/zkmatrix-poc/ZK60_SOL_ASTRA_TODOS_20261026.md`.
- **Prover features for Shieldstral (native R12, Sol):** build, 207 focused
  tests, golden proof (41.6 s, 6.18 GiB) and dense proof (153.5 s, 6.59 GiB)
  all pass [MEASURED, n=1, shared box]. **Update 20:10 UTC:** frozen and
  independently reviewed — accepted with fixes on soundness (about 97.6 bits
  at T128, 95.0–95.4 at T512; existing proofs unchanged). One medium fix
  matters for the classifier: the prover must check that the output head is
  really the model's tied embedding, not just trust the export's declaration
  (fix in R12b, Sol). Not a privacy acceptance.
- **Resource guard fix installed (D42, 19:00 UTC):** jobs no longer block the
  shared lock while waiting for memory.
- **Accuracy (fidelity lane, final):** 8B uses **LOW + 24-bit h**: perplexity
  1.011x / 1.009x of float, LAMBADA 0.80 vs float 0.78, and the 2 refusals
  are fixed at no proof cost. It costs **+22.8% committed proof at 8B T128**
  (+24.9% against today's DD prover at T512). TinyLlama needs only LOW. One
  confirmation re-run with the two fixes is still owed. Report:
  `results/zk60_fidelity_parity_20261019/REPORT.md`; build spec for the next
  prover round R13: `S2_BUILD_SPEC.json` beside it.
- **Classifier verdict stage (token R-C1, Claude):** registry tests green;
  the freeze waits for one full suite run.
- **App (Astra):** canonical integer image preprocessing in (42/42 app
  tests); Base Sepolia (testnet) publisher wired up, nothing broadcast yet;
  Shieldstral strict-policy benchmarks continuing.

**2026-10-21 05:00 UTC — the media app runs end to end (on a stand-in prover).**
- `apps/proven-media/` (FastAPI + SQLite + plain JS; served locally at http://127.0.0.1:8765 on the laptop): compose
  text or image posts; each post is chunked (D41), labelled per category
  (explicit / violence / hate, D37), proved once at creation, verified in a
  fresh process, published to a content-addressed store, anchored in a
  hash-chained local "chain" (stand-in for Base), and served with an
  app-signed proof manifest; viewers set an audience (adult / minor) and
  restricted items are hidden with the reason; a "re-verify" button and an
  offline verify command check everything. Fail-closed per category.
- **Honest label:** today each post gets a real zero-knowledge proof of the
  TinyLlama next-token run as a stand-in; the labels come from a placeholder
  and are not yet bound by the proof. The real Shieldstral classifier proof
  (native R12 + token R-C1, in progress) swaps in through one interface.
- First stand-in post: prove 104 s, verify 19 s, 255 MB bundle; 36/36 app
  tests [MEASURED, shared box].

**2026-10-21 02:40 UTC — the full MVP is now a proven-safe media app (D37, D38).**
- **Direction (Victor):** the first application is safety classification: a
  media app whose posts carry public proofs that they passed a
  harmful-content classifier. **Model (D38):** Mistral's open classifier
  Shieldstral-1.0-3B (Apache 2.0), text only; the proof states that its
  yes-score beat its no-score by a public threshold; only the verdict, model
  and policy are public, the content stays hidden. Survey:
  `results/zk60_classifier_survey_20261021/REPORT.md`.
- **Lanes started:** model import + float reference + benchmark F1
  (calibration prep); prover features for Shieldstral's shapes (decoupled
  head size, YaRN rotary table, tied embedding; native R12); the classifier
  verdict stage with a public verdict bit (token round 12, design first);
  the media app with proof badges (`apps/proven-media/`, stub prover first).
- **Privacy:** D33 and D36 extended to frozen-r11 — both now cover the
  demo's exact binaries. DD passed the privacy gate on its first 8
  captures (gate evidence).
- **Fidelity:** 8B meets the amended bar (≤1.02x, zero refusals) with the
  LOW + 12-bit-score stack (1.011x / 1.010x); TinyLlama with LOW (1.009x /
  1.010x); cheapest DD-compatible 8B stack being measured; the chosen stack
  becomes the native build spec.

**2026-10-21 00:20 UTC — privacy accepted for a whole AI answer (D36); D33
extended to the current code.** Victor accepted both in the console:
- **D36, the next-token privacy statement:** a verifier who checks a proof
  of TinyLlama's next word (prompt lookup → all 22 trained layers → final
  norm → head → word choice, one proof) is never given the prompt, the
  activations, the scores or the word itself, and learns essentially nothing
  about them (~1 in 2^70 per run). Scope: TinyLlama, 32 tokens, calibration
  b4, public prompt length, CPU, round-9 code and its named binary
  `b56f1b71…`. Text: `docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_NEXT_TOKEN_TINYLLAMA_T32.md`.
- **D33 extended** to the round-9 code (same claim and limits).
- **Next:** a short re-pin reading so both name the demo's current round-11
  binary; the 8B and the accuracy-fix profiles need their own gate and
  statement later.
- **Fidelity:** the 8B now meets the perplexity bar with the HIGH stack
  (1.0045x / 1.0034x, 1 refusal from a calibration bound) at about +29% proof
  size; a cheaper stack (~+23%) is being measured; TinyLlama passes
  perplexity and LAMBADA (refusal fixes queued, no proof cost).

**2026-10-20 07:40 UTC — first configuration inside the fidelity bar (TinyLlama,
perplexity); the price of parity is now counted.**
- **Fidelity (D32 bar: perplexity <= 1.01x float, LAMBADA >= 99%, 0 refusals):**
  TinyLlama with the "LOW" stack — per-channel weight multipliers, per-group
  SiLU tables, 16-bit norm outputs, 12-bit softmax precision, 16-bit
  attention words — measures **1.006x / 1.008x** (FineWeb / WikiText) with 1
  refusal (a calibration bound, fix queued, no proof cost); LAMBADA not yet
  measured [MEASURED in the fidelity replica, 48+48 sequences; not yet a
  built proof profile]. 8B: the weight multipliers alone take it from 1.28x
  to 1.16x; the full stacks are being measured now.
- **What parity costs in proof size** (native count, exact against R9's
  layout): weight multipliers alone +10% (8B T128) / +7% (8B T512); the full
  stacks +22% to +29% (8B T128, prove time about +15% to +19%) and +18% to
  +26% (8B T512); TinyLlama LOW +21%. Softmax precision to 12 bits and the
  per-group SiLU tables cost nothing. Any such profile needs a soundness
  re-review and is outside today's privacy statements
  (`results/zk60_1b_native_20261017/r10/WEIGHT_RANGE_COST.md`, `r11/ACTIVATION_COST.md`).
- **Division dictionary (DD) accepted on soundness** (D24 review r9); privacy
  gate on DD captures in progress. Measured effect at 128 tokens: none
  visible (counted −3.9% committed at 8B); its payoff is at 512 tokens.
- **Demo kit measured on its final binary** (token round 11, `0c9f247c…`,
  frozen; REVIEW6 items closed): 8B 32-token demo prove 296 s with loading,
  verify 50 s; 8B 128-token demo prove 569 s, verify 55 s; both open token 11
  [MEASURED, n=1]. The presenter page now labels every speed ratio: the whole
  next-word proof is ~140–190x plain 8-bit inference at 32 tokens, ~80–100x
  at 128.
- **Waiting on Victor (console):** "extend D33 to frozen-r9" and "accept the
  next-token privacy statement" (both independently reviewed: yes / ready).

**2026-10-20 03:49 UTC — presenter demo kit ready; next-token prover hardened.**
- **Demo kit for presentations:** `results/zk60_token_io_r1_20261017/tools/demo_present.sh`
  (one command, narrates each step in plain words; options 8B 32-token,
  TinyLlama, 8B 128-token) and the one-page script
  `results/zk60_token_io_r1_20261017/DEMO_PRESENTER.md` (what is shown, what
  each step proves and hides, honest numbers, what NOT to claim, five Q&As).
  TinyLlama dry run: ~130 s of work end to end, token decoded for the owner
  [MEASURED]. Quiet the box before showing it.
- **Next-token prover round 9** (named CPU binary `b56f1b71…`): every refusal
  now happens before anything is written (privacy review PR4-4); the prompt is
  read from a protected file, never the command line; owner files live in
  `~/zk60-owner-private/`. Independent code review (REVIEW5): demo-fit, nothing
  affecting soundness; forged next-token proofs are rejected by the verifier
  in every tested case (8 of 8 on the old code, 4 of 4 on the new).
- **Privacy:** D33 re-pin onto the newer code reviewed YES — awaiting Victor's
  word ("extend D33 to frozen-r7"); next-token statement draft: 7 review items,
  most now closed (gate round 10 finishing the rest); D34 records the tiny
  input-dependent refusal term (~2^-117).

**2026-10-19 23:25 UTC — the next-token stages pass the privacy gate; first
128-token next-token proof.**
- **Privacy gate on the next-token stages** (prompt lookup, final norm + head
  + token choice, token endpoints; gate tools v10,
  `results/zk60_gate_tinyllama_20261017/token_io/TOKEN_GATE_REPORT_T32_v10.md`):
  all 10 captures PASS — TinyLlama T32 at 1, 2 and 22 layers and Llama-3-8B
  T32 at 1 and 2 layers, each with a real and a fixed prompt. The new
  commitments disclose nothing beyond the public lookup identity; the joint
  view across the shared planes is computed (0); full preimage on every
  commitment, 0 entries differing; 36 tamper controls fire on every capture
  [MEASURED, n=1]. Gate evidence, not a privacy acceptance: a next-token
  privacy statement is being drafted, then an independent review, then
  Victor. Not covered: the hidden-length variant, the GPU path.
- **First private next-token proof of a 128-token prompt:** TinyLlama
  (per-layer calibration), prove 192 s, about 0.67 prompt tokens/s (0.38 at
  32 tokens), integer and float references agree on the token (491, "by")
  [MEASURED, shared box]. **Llama-3-8B, 128-token prompt (01:12 UTC):** two
  exports proved end to end — b7voc0 501.6 s total (3.9 s per prompt token;
  8.3 s at 32 tokens) and the per-layer dg export 529.2 s; verify ~57 s;
  receipt 928 MB; whole-run floor 96 bits; owner decommits token 11 = integer
  and float references on both [MEASURED, shared box, n=1]. In tokens/s on
  the laptop CPU: 8B ~0.26 prompt tokens/s at 128 (0.12 at 32); TinyLlama
  ~0.67.
- **Fidelity, 8B with per-layer constants (dg):** perplexity 1.28x float (was
  1.63x / 1.77x), LAMBADA 0.69 vs float 0.78 (was 0.54) — about half the gap
  closed; bar (D32) is 1.01x and 99%. On TinyLlama the remaining loss is
  mainly the int8 weights (~1.5–2%); wider or better-rounded weights are
  being costed.
- **D33 re-pin** onto the tree the demo runs (R8 + token code): every pass at
  1 and 2 layers clean; 22-layer passes pending.

**2026-10-19 16:57 UTC — first privacy acceptance at a trained model's size
(D33).** Victor accepted the trained TinyLlama-1.1B T32 privacy statement in
the console. In plain words: a verifier who checks a proof of the 22-layer
trained TinyLlama stack learns nothing about the hidden prompt, activations or
output, except with odds around 1 in 2^70 per run (about 1 in 2^40 over a
billion runs). Scope is narrow on purpose: calibration pg_rot1, 32 tokens, the
CPU binary from native R7. Not covered yet: the per-layer recalibrations, the
next-token stages (gate round 7 running), Llama-3-8B, the GPU path; native R8
changed pinned files, so R8 needs a gate re-pin before it inherits this.
Text: `docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_TRAINED_TINYLLAMA_T32.md`.
- **Fidelity threshold ruled (D32, ~17:00 UTC):** integer perplexity <= 1.01x
  float (FineWeb and WikiText), LAMBADA >= 99% of float, zero refusals. Today
  [MEASURED]: TinyLlama b4 1.23x / 1.29x, LAMBADA 0.512 vs 0.628 (82% of
  float); 8B b7 LAMBADA 0.54 vs 0.78 on 100 items (69%). Far from the bar;
  the per-layer (dg) and GPTQ levers are being measured.
- **Same afternoon:** the 8B next-token demo ran end to end on native R8 with
  the recalibrated export (b7voc0: no layer-0 refusals over the whole
  vocabulary): prove 265 s, verify 81 s, owner reads token 11 = the integer
  and float references; token suite 748 passed / 0 failed [MEASURED, n=1].

**2026-10-19 16:18 UTC — the prover now carries the fidelity fixes.**
- **Both recalibrated stacks proved on native R8** (per-layer values for every
  calibration constant), bit-exact against the integer reference at every
  layer, verified in a fresh process from a verifier's copy, 11/11 controls
  refused [MEASURED, n=1]: TinyLlama `dg` T128 (every layer at its own
  constants) prove 183 s, receipt 498 MB; Llama-3-8B `b7voc0` T128 (b7 + the
  layer-0 vocabulary recalibration) prove 479 s quiet box, receipt 923 MB,
  verify 43 s. Receipt sizes are unchanged: the fixes cost no proof size.
- **The 8B layer-0 refusals are gone:** the recalibrated layer 0 accepts all
  128,256 vocabulary tokens (it refused " ." and "Tags" before) [MEASURED,
  exhaustive]. On the demo prompt, integer and float agree on the next token
  (11, margins 9.5 / 7.0 logits).
- **Fidelity is still far from parity** [MEASURED]: 8B b7 LAMBADA first 100
  items 0.54 vs float 0.78 (−24 points); TinyLlama b4 perplexity 1.23x / 1.29x.
  The `dg` per-layer calibration and the 8B dg build are being measured next.
- **Token lane round 6 done** (owner-directory race fixed, the demo reads its
  pins from an approval record, 8B demo passed end to end, full suite 740/0);
  round 7 moves it onto R8 and runs the demo on the recalibrated 8B export.

**2026-10-19 13:38 UTC — demo-ready CLI, honest baselines, fidelity target set.**
- **Demo flow for the trained 8B next-token proof** (`results/zk60_token_io_r1_20261017/tools/r4_cli_demo.sh`):
  `prove` 227 s (laptop CPU; 471 MB) -> `verify` 90 s (pinned to the trained
  model identity and the token-profile digest; the verifier publishes the
  statement itself) -> `owner` 83 s (re-verifies, then the prompt owner reads
  token 11) -> `input-owner` (the prompt owner confirms the proof used their
  32-token prompt). A layer-0 pre-check refuses the two tokens that overflow on
  today's 8B export (" ." and "Tags") by name before anything runs. Reviewed
  (token review rounds 1–4; round-4 fixes under confirmation).
- **Honest speed baseline** (`results/zk60_cpu_inference_baseline_20261019/README.md`):
  plain CPU inference of an 8B Llama at 8-bit takes ~1.55 s for 32 tokens and
  ~5.6 s for 128; the private proof takes 156 s and 433 s — about 100x and
  77x [MEASURED]. Tokens/s improves with prompt length up to ~128–256 tokens
  (~0.3 tok/s on the laptop CPU), then falls as attention grows.
- **Fidelity (D32: no performance degradation versus float).** Proposed
  threshold (for Victor): perplexity <= 1.01x float on FineWeb and WikiText,
  LAMBADA >= 99% of float, zero refusals. Today: TinyLlama 1.23x / 1.28x, 8B
  1.63x / 1.77x. Per-layer constants close ~52% of TinyLlama's gap (1.105x /
  1.121x) with no new proof planes; native round R8 is adding them for every
  shift. The 8B refused every WikiText window at layer 0 (token " ."); a
  vocabulary-wide recalibration of layer 0 (no proof cost) is in progress.
- **Privacy at trained TinyLlama size:** the statement is final after three
  independent review rounds and the gate's R7 re-gate; acceptance awaits
  Victor's word in the console.

**2026-10-19 10:20 UTC — first private proof of a trained Llama-3-8B's NEXT
TOKEN.** One proof: a 32-token hidden prompt -> the trained int16 embedding ->
all 32 trained blocks (streamed; layer 1 at its own score shift) -> final norm
-> per-row int8 head -> greedy token, sealed in a hidden output fingerprint;
the verifier sees no prompt, no activation and no token (D25). Token 11,
confirmed by three independent references (float head's top-2 margin 4.40
logits); bit-exact at all 32 layers; receipt 471,285,072 B; prove 191.7 s on
the laptop CPU, peak 3.44 GiB; fresh-process verify 43.4 s under a 95-bit
policy; 65 of 65 applicable tamper controls caught; whole-run soundness 97
bits; full suite 729 passed / 0 failed [MEASURED, shared box, n=1;
`results/zk60_token_io_r1_20261017/runs/r3/trained-ho00/`]. The integer head
meets D25 T4 at 8B (100% agreement with the float head wherever its margin is
>= 0.3; 99.1–99.8% overall). Independent review of this rung running.

**Also since 10-18:** the fidelity-improved 8B T128 block stack (layer 1 at
score shift 7; held-out top-1 0.651 -> 0.673) proved (471.6 s, shared box) and
was re-verified independently (identity 97c4acda…); quiet-box 8B stacks: T32
156.2 s, T128 432.5 s. Native R6 and R7 frozen and accepted / under review
(R7: stale-writer handling, backend allow-list). Privacy evidence at trained
TinyLlama size complete on R5b; the second independent privacy review lists
five closing items (re-pin and re-gate on R7, G-7, a 2-block root-rebuild
check, a text consolidation, owner confirmations D28/D29 — done); those are in
progress. GPU slot-18 kernel at 25.9 ms = 19.4% of 256 GB/s (laptop clock
capped at ~1.1 GHz); lane paused with a 5090 start plan. Victor's GPT
conversations yielded DD (per-row division dictionary, −20.8% committed at
8B T512, exact), admitted into the 8B T512 profile specification as D30; FN
withdrawn as a question.

**2026-10-18 01:42 UTC — first private proof of a trained model's NEXT TOKEN.**
TinyLlama-1.1B, a 32-token hidden prompt: hidden token ids -> embedding (indexed
lookup into the public int16 table) -> all 22 trained blocks -> final norm ->
per-row int8 head with 12-bit multipliers -> greedy choice (lowest-id ties),
the token sealed in a hidden output fingerprint, all **one proof under one
transcript**; the verifier sees no prompt, no activation and no token (D25).
Next token 29914, confirmed four independent ways (in-test reference, the
Python reference, the fidelity lane's integer head and its float head).
Receipt 255,258,816 B in 24 segments (equal to the counted lengths); prove
85.3 s on the laptop CPU, peak 2.45 GiB; fresh-process verify 10.6 s under a
95-bit minimum policy; a one-bit change refused; 55 of 55 applicable tamper
controls caught exactly where predicted; whole-run soundness 97 bits (meets
D27); full suite 708 passed / 0 failed [MEASURED, shared box, n=1;
`results/zk60_token_io_r1_20261017/runs/r2/ho00/`]. Built on the design that
passed two adversarial checks and on the tiny rung R1 that passed an
independent code review; the review of this rung (R2) is running. **Not yet:**
the hidden-length variant (D26), the privacy gate for the token stages
(G-1..G-7), and Llama-3-8B (rung R3). Not a privacy acceptance.

**2026-10-18 00:10 UTC — overnight checkpoint.**
- **First private Llama-3-8B stack at T128:** all 32 blocks, a 128-token
  hidden prompt, one proof: 607 s total on the laptop CPU with the R5b
  safeguards (487 s before them; the difference is a second witness build for
  the refusal-before-header rule), receipt 922,711,264 B, parity bit-exact,
  fresh-process verify with 11 tamper controls refused (0.21–0.26 proved
  positions/s) [MEASURED, shared box, n=1]. The T64/T128 profiles are under
  independent review (round 5).
- **R5b frozen (2026-10-18 00:06:31Z):** fixes the privacy review's blocker P-1
  (inadmissible inputs refused before the run header; the public statement is
  promoted only after a fresh verify), review r4's two verifier-DoS findings,
  and the gate's operating rules (allow-listed run label, hidden inputs kept
  out of the verifier's copy, refusal messages without data-derived counts,
  backend recorded). Suite 692 passed / 0 failed. Privacy gate re-capture and
  re-gate with tools v5 (pins now enforced) running on it.
- **GPU go/no-go:** 11.7% of the laptop GPU's bandwidth on the feed-forward
  zero-check, byte-identical to the CPU: improve kernels before porting more
  (register spills found; next round estimated 33–42%). Refitting the cost model
  on the 8B T128 stack confirms the plan: T512 on a 5090 is about 0.6–0.8
  positions/s with today's code, 6.6–8.6 with the whole prover on the GPU at
  today's efficiency, 9.4–11.8 with the attention-layout changes; 50 needs
  kernels near roofline.
- **Next-token proof:** rung R1 (tiny vocabulary) passes its full suite after
  census fixes and an independent code review (sound as built); review fixes
  TR-1..TR-4 and rung R2 (TinyLlama, 22 blocks) in progress.
- **Fidelity:** 8B T64 and T128 exports verified bit-exact; layer 1's weak spot
  traced to large negative attention scores setting a coarse scale; a per-layer
  score shift lifts held-out top-1 at T128 from 0.651 to 0.673 (KL 0.61 -> 0.50)
  with no layout change — native round R6 is adding it.

**2026-10-17 21:10 UTC — evening checkpoint: 8B stack 2.2x faster end to end,
security accounting corrected, five rulings recorded, next-token proof
designed and being built.**
- **Speed (startup cleanup, speed plan task 1 MET):** the private 32-block
  Llama-3-8B stack at T32 now takes **171.6 s total** (was 384.5 s this
  morning; target <= 180 s): weight digest pass 15.3 s (was 83.0), block
  reloads 16.0 s (was 79.2), witness 21.4 s, block proofs 118.8 s, in-process
  verify off (the fresh-process verify remains the check). Same statement
  identity 259dad7c…, same 465,815,776-byte receipt, parity bit-exact
  [MEASURED, shared box, n=1; `results/zk60_1b_native_20261017/r5/`]. That is
  0.19 proved positions/s at T32; the speed target (50/s on a 5090 at T512)
  still needs the whole prover on the GPU (speed plan).
- **GPU go/no-go (task 2), interim:** slot 18's zero-check runs on the laptop
  GPU with byte-identical rounds and seeded proof bytes at four shapes, 0
  silent fallbacks; a 22-block TinyLlama T128 stack with it proves and
  verifies fresh. Open: inside the stack the slot runs ~5x slower than in
  isolation; the bandwidth verdict waits for that diagnosis.
- **Reviews:** the independent review accepted the Llama-3-8B profile changes
  on soundness (round 3); its verifier-DoS finding (unbounded segment reads)
  is fixed in the frozen round-5 tree, which is under review now (round 4).
- **Security accounting (register D15, two notes):** the "106 bits per
  opening" ignored padding, and the lookup bound is now the checked
  (N + 2303)/|F|. Trained stacks are **about 97.4–98.2 bits whole-run**; an
  8B run at 512 tokens about 94.7 (about 99.7 as forger work per attempt).
  **Victor's D27:** about 95 bits whole-run is the MVP target at the named
  workload, 100 next, 128 for the product, with selectable tiers later for
  critical applications; throughput is not traded for bits at the MVP.
- **Rulings recorded today:** D23 and D19b accepted; D25 (next-token proof:
  one hidden token per run, hidden and sealed prompt length, lowest-id ties,
  per-row integer head matching the float head wherever its top-2 margin is
  >= 0.3 logits, private owner hand-off, BOS forced); D26 (security owner:
  the two-site input endpoint); D27 (soundness target).
- **Next-token proof:** design v3 passed two adversarial checks (three holes
  found and fixed before any code), paper reference 20 tests green; integer
  head fidelity measured on TinyLlama (98.9% overall, 100% wherever the float
  head is not a near-tie); the first native rung (tiny vocabulary, 2 blocks)
  is being built. Cost at 8B T32: about +3% proving time [MODEL].
- **Privacy gate (TinyLlama T32, 22 blocks):** the dense 22-block pass PASSES
  with every control family firing; the all-zero pass reconstructs every
  published value with 0 differing (25 million in the joint check); finding
  G-10 repaired. Owed before any acceptance: re-capture from the frozen
  round-5 tree (running), an independent re-read and adversarial review of
  the draft (running), and the remaining items of the draft's §10b. **No
  privacy acceptance at the trained shape yet.**

**2026-10-17 18:35 UTC — clean shutdown at 14:59, resumed at 18:21; no new
result yet.** The laptop shut down cleanly at 14:59:58 UTC (every guarded job
got SIGTERM; not a freeze) and booted again at 18:21. Correction to the 14:00
block below: the GPU go/no-go experiment had code written but **never ran on
the GPU** — its first device test was killed after 6 s by the shutdown. Also
cut off: the native round-5 test suite (never started), the 8B T64 calibration
export, and the review's last checks. The privacy gate's 22-block all-zero
pass finished before the shutdown: 0 differing values in the masking layer
(355,410 checked) and in the joint run (25,005,697); its FAIL flag appears to
come from controls that were not requested in that pass (being confirmed).
Everything uncommitted was pushed as snapshot 6 of
`snapshot/20261017-uncommitted`. Six lanes restarted behind the resource guard
(`ops/zkp-mvp/LANE_RULES_20261017.md`): GPU zero-check go/no-go, native R5
suite + startup cleanup + 8B T64/T128 phase ladder, review verdict on the 8B
profile, privacy gate controls and G-10, 8B calibration B6, and a paper design
for proving embedding, head and token choice (D13's next milestone).

**2026-10-17 14:00 UTC — how far from 50 proved tokens/s, measured-model
answer.** The costed speed plan ([ZK60_SPEED_PLAN_20261017.md](ZK60_SPEED_PLAN_20261017.md))
fits a per-phase cost model to today's TinyLlama ladder and predicts the
measured 8B T32 stack within 3.1%. Its projection for private Llama-3-8B at
T=512 on one RTX 5090 [MODEL]: today's code ~0.55 positions/s; the whole prover
on the GPU at this project's measured GPU efficiency ~7–9; with commitment
kernel and attention layout improvements ~11 (high end 22). **50 is reachable
only if every GPU kernel moves its counted bytes at about 23–34% of the 5090's
bandwidth** (today's commitment kernel: ~13% on the laptop). The plan's
go/no-go experiment — the FFN zero-check (slot 18) on the laptop GPU, with
measured bandwidth — started at 13:55 UTC; below ~10% the remaining levers
are design changes needing Victor's rulings (LogUp-GKR helpers, code rate
1/2, 16-bit range tables), which together still reach only ~13–16 [MODEL].

**2026-10-17 13:20 UTC — first complete private proof of a trained 8B model's
transformer stack.** All 32 blocks of Llama-3-8B (NousResearch/Meta-Llama-3-8B
rev 315b2009…, 8,030,261,248 parameters) proved as ONE bound private run at
T=32 (hidden input, output, activations and boundaries; public weights);
native witness bit-exact with the Python integer reference at all 32 layers;
calibration export `llama3_8b_pg_rot1_T32` (held-out top-1 0.62 FineWeb /
0.55 licence). Laptop CPU, shared box, n=1: total 384 s (weight loading 79 s,
witness 19 s, block proofs ~110 s, in-process verify 93 s), receipt
465,815,776 B in 32 segments, fresh-process verify 96 s, peak RSS < 2 GiB; 11
run-level tamper controls refused, honest run still verifies. Statement
identity 259dad7c…. Evidence `results/zk60_1b_native_20261017/r4/`.
The same stack on the laptop GPU (commitments on the device, "gpu: ON", 0
declines) took 391 s with the same statement identity: level with the CPU at
T32, where reloading the 8B weights (about 2.5 s per layer, three times per
run) dominates and the block proofs are 3.4–3.7 s each.
**Not yet:** speed (0.08 proved positions/s total; target 50 on a 5090),
T > 32, embedding/head (D13), fidelity (layer-1 attention sink), independent
review of the 8B profile changes, privacy acceptance at this shape, D23.

**2026-10-17 11:15 UTC — trained 1.1B stack 9x faster; first context ladder.**
Building the witness once and in parallel took the 22-block TinyLlama stack
from 529 s to 56 s at T32. Ladder on identical weights (CPU / laptop GPU,
shared box, n=1, each verified in a fresh process): T32 56 / 61 s, T64 85 /
89 s, T128 169 / 143 s — **0.76 proved positions/s on CPU and 0.90 with the
GPU at T128**, receipts 251 / 333 / 498 MB. The block proofs are now 72–81% of
the time; GPU commitments help from T128. T256+ needs more host memory than the
laptop has. D24 and the trained profile are accepted on soundness after two
independent review rounds. Next: Llama-3-8B calibration (running), an 8B
profile, and a T32 private 8B stack attempt on this laptop.

**2026-10-17 10:15 UTC — first complete linked proof of a trained model's
transformer stack.** All 22 TinyLlama-1.1B blocks as ONE private run (hidden
32-token input, output, activations and every block boundary; public weights),
calibration `pg_rot1` (held-out top-1 agreement with the float model 0.70–0.73,
no refused inputs). CPU, shared laptop, n=1: 528.9 s total, of which ~450 s is
building the witness twice on one thread and ~60 s the block proofs; receipt
251 MB; fresh-process verify 4.9 s; peak 2.15 GiB; 11 run-level tamper controls
refused. Before it, the independent review accepted the D24 norm rule but
found a real hole in the trained loader (an unchecked export constant let a
forged output verify); fixed the same morning (every export-chosen constant now
has a checked class; the forgery is refused) and under focused re-review.
**Not yet:** privacy acceptance at this shape, T above 32, GPU stack timing
(running), embedding/head (D13's next milestone), 8B.

**2026-10-17 05:20 UTC — first proofs of a real trained model's blocks.**
Every one of TinyLlama-1.1B's 22 transformer blocks was proved privately
(hidden 32-token input, output and activations; public weights) and each proof
verified in a fresh process from its bytes; the native prover's numbers equal
the independent Python integer reference bit for bit at every layer. Per block
on the laptop CPU: prove 3.2–4.2 s, verify 0.27–0.40 s, 11.6 MB, under 0.9 GiB
[MEASURED, shared box, n=1]. Layer 0 refused all 15 tamper/mismatch controls.
Full native suite 518 passed / 0 failed; frozen toy receipts unchanged.
**What it is not:** 22 separate one-block proofs, not a linked stack (nothing
yet ties block k's output to block k+1's input); proved on the low-fidelity
calibration `a` (held-out top-1 0.136 vs float); conditional on the independent
review of proposed ruling D24 (running); no privacy acceptance at this shape.
The calibration lane found a usable per-profile calibration (`pg_rot1`: top-1
0.698, perplexity 36.5 vs 29.3 float, no refusals) that needs four requant
shifts to become profile constants; the native lane is doing that now, then
the linked 22-block stack on CPU and GPU. Victor flagged arXiv 2610.08258
(zkLLMPoT, v2 11 Oct 2026): it hides weights with public audit inputs (the
reverse of our P1) and reports 41–59 s at 1.1–1.5B for "covered operators";
an assessment is running. Mac M3 Ultra (256 GB) not yet reachable; 5090 not
yet installed. [Checkpoint](ZK60_1B_CHECKPOINT.md).

**2026-10-17 02:20 UTC — work resumed after a 17-day gap; no new proof yet.**
Nothing native ran between 2026-09-30 01:38 UTC and today: the recovery session
of 09-29 ended abruptly (cause unknown; one minute earlier the resource guard's
memory cap had correctly killed an oversized test), and since then only the
hourly researcher worked (cycles 41–51, CPU-only arithmetic studies; none
changes the prover). The three answers are unchanged from the 09-30 block
below: **(1) workable proof:** complete private proofs exist for the tiny
block (two lines, privacy accepted only there) and for synthetic 125M-shape
stacks; **no trained block has been proved yet**. **(2) speed:** best complete
stack rate is 1.25 proved positions/s (synthetic 12-block 125M shape, laptop
GPU-assisted), about 40x short of 50 even at that small size; for 8B the
project's own projection is 0.6–1.2 tokens/s on a 5090 with today's code and
5–13 with every sumcheck on the GPU (not built), so **50 needs a design change,
not tuning**. **(3) what blocks the MVP:** a trained-model profile (norm
constants, calibration, weight loading), then the 22-block TinyLlama stack,
privacy re-checks at the new shape, and for 8B the RTX 5090 machine (Linux not
yet installed). Today: all uncommitted work since 09-23 was pushed as branch
`snapshot/20261017-uncommitted` (preservation only); the Llama-3-8B download
resumed; two lanes started — the native TinyLlama profile (proposed ruling D24:
lower the norm precision constant instead of adding a fifth limb) and the
calibration fidelity ladder with exports for a bit-exact parity check.
[Checkpoint and lanes](ZK60_1B_CHECKPOINT.md).

**2026-09-30 01:27 UTC: the box froze on 2026-09-29 (17:40 PDT); heavy work now goes through one
guard.** The machine died with five heavy jobs live, including the first
production 12-block GPU stack run, which therefore has **no result** (its log
stops after a GPU commitment; nothing was published). The exact cause is not
proven (no out-of-memory or GPU-memory error was logged); the fix is that
every build, proof, calibration and benchmark now runs through
`scripts/zk60_resource_guard.py`: one heavy job at a time, kernel-enforced
memory caps, GPU-idle checks and a permanent record of measured peaks
([rules and limits](ZK60_RESOURCE_PROTOCOL.md); 45 tests pass; Codex found and
we fixed a bug where the guard could have adopted its caller's session scope).
Nothing about proof speed changed. Best measured number is still the earlier
**synthetic** 12-block, 125M-geometry stack on this laptop's 4070:
1.25 proved positions/s over the whole test wall, about **40x short** of 50.
No trained 1B block or stack has been proved. Lane status: TinyLlama
calibration (Python reference) and the trained-profile prototype (five-limb
norm; its lost scratch work was recovered from a transcript, 7 fast tests pass)
are running again behind the guard; the production stack run waits for the
guard's small-shape canary. This is a stability fix, not a milestone.

**September 29, Tech Week demonstration:** the local browser demo now uses
real retained 785-byte Groth16 receipts for the small block and synthetic
two-block token model. Fresh-process verification and proof/policy tampering
controls pass. The HTTP path passes 32 checks across all three modes,
including artifact downloads and request boundaries; 69 demo and existing
zkVM-runner tests pass. Saved verification does not generate a new proof.
The live native synthetic-block option also passes, generating a 2,816,472-byte
proof and independently verifying it with tamper controls. Its 0.256-second
complete check is a shared-machine toy diagnostic, not a trained-model rate.
It uses a public fixture and the shared heavy-job lock; its first attempt
deferred while another proof held that lock. Trained
calibration/import and model-scale privacy/performance remain outstanding.
GPT-6.1-Sol supplied the demo backend/readiness review; the existing Sonnet 5.5
lane supplies the separate native stack CLI. The hourly research supervisor
was confirmed alive and unpaused on the host at 00:12 UTC September 30
(17:12 PDT September 29); its next cycle is due at 17:45 PDT.

**Latest direction, 2026-09-26.** Target a complete private **8B-parameter
forward-pass proof at >=50 proved tokens/s on an RTX 5090 or another high-end
GPU**. Victor explicitly permits more tokens to amortize initialization and
initial prefill. The old 512-token / 10.24-second window is a reference, not
a mandatory latency limit. Measure larger workloads, report both sustained
and total-workload throughput, and retain setup, witness, proof and verification
clocks. [Current target and workload accounting](ZK60_THROUGHPUT_TARGET.md).
D13's first MVP still covers the hidden transformer blocks; token generation
is the following milestone. No complete private 8B timing exists yet.

**2026-09-27 UTC, Sol team checkpoint.** Three GPT-6 Sol agents completed
their native fusion, keyed GPU commitment and memory/model-readiness batches. The
fusion candidate passes core debug/release, 512 native tests (17 ignored),
fresh/cross-version receipt verification and nine corruption refusals. Its
six-run CPU A/B completed: the fused evaluator was 1.66% slower in mean
proving and 10.38% slower in the softmax slot (two non-warm samples per arm).
It is demoted; the grouped baseline stays in place. The keyed GPU candidate
now passes resident, forced streaming, compact-pad and complete small tagged
block CPU/GPU receipt checks on the RTX 4070 Laptop. The first streaming
launch failure is retained separately; the corrected attempt passed and all
source/binary/log hashes were rechecked. Independent review found no concrete
static defect; core debug/release pass 74 unit + 2 integration tests each.
The broader device oracle passes all 189 cases. Native GPU-feature release
coverage is 491 passing tests plus one successful missing-fixture rerun,
17 ignored; it is not a single full-suite pass. All eight frozen legacy
proofs now match exactly across resident/forced-chunk configurations. One
runner falsely rejected v3's success marker; its failed report is preserved,
with an explicit source/log/proof-hash adjudication and six passing remaining
cases. Root rechecked the 184 source, six binary and six continuation log
hashes. The six-run dense CPU/GPU A/B is complete and all receipts verify.
Two non-warm samples per arm give mean proving **32.95 s CPU / 17.13 s GPU**
and whole test-process elapsed **39.895 s / 30.055 s**. Mean peak host RSS
falls from **10,524 MiB to 4,411.5 MiB**; VRAM peak was not measured.
This is one synthetic 125M block, two CPU threads, RTX 4070 Laptop, shared
host. One GPU witness build took 10.66 s versus 5.77 s in the other sample;
the hourly researcher was active. Each sample uses a fresh process, so
startup and verification remain in whole-process elapsed. This is not
steady-state throughput or a complete-model rate. Softmax proof work remains
roughly half the GPU-assisted prover's time. See the
[A/B evidence](../../results/zk60_sol_gpu_20260927/attempt-5-dense-ab/report.json).
No 5090, full trained 8B or larger-profile privacy result is established.
[Team/evidence map](ZK60_SOL_TEAM_20260927.md).

An allocation-free audit of the historical 7.24B Mistral geometry counts
25.70 GiB retained payload at 512 tokens and 70.57 GiB at 1,024 tokens,
before weights and some scratch. These are lower bounds for unregistered
layouts, not measured peak memory or 8B proofs. All 256 historical FFN
export tensor files are missing; their manifest survives. A trained full-
block importer/calibration and a literal 8B checkpoint remain outstanding.
[Model and memory audit](../../results/zk60_sol_model_20260927/layout-readiness.md).

Victor has both the RTX 5090 machine and the M3 Ultra available (256 GB
unified memory, corrected by Victor on 2026-10-17; earlier text said 512 GB).
The 5090 machine needs a fresh Linux installation; neither new machine has
been validated remotely. The [setup guide](ZK60_HARDWARE_SETUP.md) starts
with a USB Ubuntu installer made on the Mac, followed by driver and read-only
host checks. The Mac's first role is CPU reference/witness work; there is no
Metal proof backend. Memory-bounded commitments are an active follow-up.
A small CPU streaming-root/recomputed-opening prototype passes eight legacy
and tagged fixtures: identical leaves, roots, opening bytes, transcripts and
RNG continuation, with mutation refusals. Releasing A/H codewords would
reduce the T512 retained floor to 5.35 GiB. This is a test-only prototype;
production lifetimes, measured peaks and throughput still need validation.
The successful **GPU chunked path already streams codewords and recomputes
queried columns**. Its separate A/H retained bounds are 5.18/14.23 GiB on
host and 5.17/14.22 GiB in VRAM at T512/T1024; the earlier 25.70/70.57 GiB
floors describe materialized storage or CPU fallback. Host witness/helper
overlap remains at least 9.86/27.17 GiB before other scratch.
[Updated tier-specific audit](../../results/zk60_sol_model_20260927/gpu-chunked-memory-audit.md).

The persistent hourly research supervisor was resumed and its host process
confirmed alive; its first sandbox restart failed before research began, and
the host restart retains the hourly schedule. A separate session research
agent completed a [resource-budget handoff](../../research/zkp-efficiency/handoffs/20260926-forward-budget-and-traffic.md).
Its 14 arithmetic checks are not prover or GPU measurements. Raw-log correction:
the historical FFN-only 196.79 s is internal wall time; enclosing process elapsed
is 200.09 s. Both exclude the earlier witness export/inference work.

Implementation has resumed in an isolated Rust candidate: the research lane's
grouped-equality softmax evaluator is wired into the real SC_SZC slot. Core
debug/release tests pass (73 unit + 2 integration each), including masked
bytes/challenges/finals and a release work-count check (1,403 -> 1,148 expensive
bracket calls). Eight targeted native tests also pass: dense/padded block and
three-block-run verification, inconsistent-witness refusals, and independent
polynomial oracles at every registered shape. Fresh/archived receipts cross-
verify in four processes with nine corruption refusals. **The full native suite
has now passed: 512 tests, 17 explicitly ignored.** All nine validation steps
pass; 183 source hashes, three binaries and all nine log hashes were rechecked.
The dense grouped A/B has completed: all six proofs verify at 40,783,352
bytes. Two non-warm runs per arm show proving 37.63 / 36.84 s before versus
34.86 / 33.31 s after: about 8.5% less proving time on average in this
shared two-thread CPU diagnostic. The full softmax slot falls about 18.4%;
the known witness+prove+serialization sum falls about 7.2%. Warmup proving
times were nearly equal (34.69 / 34.38 s), and two samples per arm do not
establish a stable production speed factor or p95. Both binaries include
small-slot test oracles; no GPU/8B or privacy-scope result follows.
[Retained candidate and validation](../../results/zk60_grouped_rounds_20260926/README.md)
record the evidence and audited phase summary.

**Live work checked at 05:41 UTC:** the hourly GPT-6 Sol research supervisor
is alive and unpaused, idle between cycles; cycle 0013 completed and the next
is due at 05:52:33 UTC. The earlier implementation/benchmark batches are
finished; no full 8B proof or 5090 benchmark is running. Cycle 0013 tests a
synthetic device-round schedule for softmax sumcheck: 110 round-point checks,
91 final-table checks and eight mutation controls pass on CPU. It does not
implement the actual native polynomial, BLAKE3 transcript or CUDA path.
The next implementation gate is exact native masked-transcript parity before
a device round/fold implementation and whole-proof timing. The eleventh
cycle's direct-helper experiment has a roughly 3% parent-phase ceiling in
the cited earlier CPU workload. The ninth cycle's fused fold/next-round
proposal was implemented and measured above, then demoted after slower
results despite lower counted table traffic.
Victor requested periodic updates; active sessions report here in chat, and
each background cycle must refresh the durable
[progress report](../../research/zkp-efficiency/PROGRESS.md). Local reports
are not automatic chat notifications.

The separate R2a allocation A/B completed: all six dense 125M proofs verify
at 40,783,352 bytes. Non-warm proving seconds: old 44.51 / 40.27, new
39.73 / 40.10, two CPU threads. Native compilation overlapped part of this
shared-box measurement; no reliable end-to-end gain is established. These
conditions differ from the earlier 17.4–19.4 s CPU runs, which they do not
replace. No new privacy acceptance or private-model speed is claimed.

**Updated 2026-09-22, during shaped-block integration, by the Codex/Fable
loop (after the 01:04 laptop restart; see §3 item 4).** This page
answers three questions and is refreshed whenever the loop produces news.
Rulings are in [the decisions register](ZK60_DECISIONS.md); measurements
carry their labels ([MEASURED] a run happened, [COUNTED] arithmetic on
measured pieces, [MODEL] an estimate). Nothing here is a quiesced benchmark;
the laptop is shared with other jobs.

**Current speed and completeness (2026-09-22).** The latest dense synthetic
block at the 125M geometry proves in **17.4–19.4 seconds on CPU**, down from
27.7 seconds; its receipt is 40,783,352 bytes and verification takes
1.15–1.34 seconds [MEASURED, shared box]. The 17.40-second run separately
spent 5.24 seconds preparing the witness, so it is at least 22.64 seconds
before verification. The latest twelve-block dense run remains **397.71
seconds**, with 14.45-second verification and 484,107,456 receipt bytes; it
predates the latest speed changes and has not been re-timed with them. The
five-second goal concerns a model pass; the single-block clock alone does
not establish its distance from that goal.

All transformer-block operations and twelve-block chaining are implemented
and exercised on synthetic public weights with hidden activations. The
grouped-attention completeness repair has been independently reviewed.
Whole-proof privacy acceptance remains confined to the small CPU toy block;
the larger profiles' privacy argument, trained-model integration and the
production run interface remain unfinished. Main's host optimization is
accepted; the combined larger-block source at lane `fee1a8d` has passed its
16-step CPU integration baseline in `/tmp/wt-zk60-shaped-20260920`, with
source-pinned results under `results/zk60_shaped_integration_20260922/baseline/`
there. The retained logs and all 179 source hashes were checked again: no
mismatch. This is not final integration acceptance; device checks, wider
privacy acceptance and the production model run remain outstanding. No new
model-scale or GPU timing is implied by that integration work.

**2026-09-22, isolated sumcheck candidate:** an additive evaluator interface
and redundant-evaluation shortcut pass core debug/release checks, all 512
native tests across a full run plus a fixture-only rerun, and old/new receipt
verification. Four dense 125M block proofs also pass at the unchanged receipt
size. On two Rayon threads, the softmax sumcheck phase measured 9.05–9.26 s
before versus 8.55–8.59 s after (two samples each). Whole proving time varied
from 38.96–61.79 s before and 38.06–43.02 s after, so no reliable end-to-end
speedup is established. The candidate test binary includes extra small-slot
oracle checks. This is not yet integrated into main or a new privacy/GPU
acceptance; it does not replace the earlier differently situated CPU clocks
or the 8B target. [Source, tests and retained measurements](../../results/zk60_sumcheck_rounds_20260922/README.md).

**Target reaffirmed by Victor, 2026-09-22:** five seconds for an **8B-parameter
model on better hardware with a GPU**. The 125M CPU runs are development
measurements, not the target workload/hardware. Retain the current 512-token
prefill window when comparing throughput, and report proof generation,
witness preparation and complete readiness separately. The recorded public
Mistral-7B measurement is **58.40 seconds for FFN only**, or **8.77 proved
tokens/s** over that window; attention is excluded. Its complete logged wall
time is 196.79 seconds (2.60 tokens/s). There is no measured 54-second
FFN-plus-attention result. Five seconds over the same window would be 102.4
proved tokens/s; none of these rates measures autoregressive generation.

**Latest integrated speed work:** corrected direct-plane GPU uploads and
private host buffer/fold reuse pass 43 isolated validation steps, including
307 storage-feature tests, 189 actual-device cases and twenty frozen proof
comparisons. Main's separate rebuild and receipt checks also pass: two fresh
receipts, fourteen cross-version verifications and 24 GPU-feature private-IO
tests under all buffer/fold settings. Floors v11 pins the new inventory, with
89 tooling tests passing. [Evidence and limits](ZK60_HOST_PRIVATE_INTEGRATION_20260920.md).
These checks establish correctness; they do not measure private-model speed.

The preceding exact int8/int32 row folds pass all twelve
CPU/GPU proof-byte gates, fresh native receipt verification in both modes,
and repaired private-IO P1/P3 checks. Dense synthetic folds improve
2.32–2.42x; sparse cases are mixed. Full-model proving time remains
unmeasured. [Evidence and limits](ZK60_ROWFOLD_INTEGRATION_20260919.md).

> **CORRECTION, 2026-09-20 18:40 — read this before the 125M paragraphs
> below.** A defect was found today in the private block at every shape with
> more than one key-value head (both development sizes and the 125M shape;
> **not** the small accepted test block, whose acceptance D22 stands). **The
> verifier refuses an honest proof as soon as the hidden data differs between
> attention heads.** Every 125M result below — one block, two blocks, twelve
> blocks, tagged and untagged — was obtained on a synthetic input in which
> every head sees the same data, where the defect does not show. **So those
> results are true of the input they proved, and the 125M private block is NOT
> yet a working proof for general inputs.** The cause is understood (two
> attention steps treat a shared index as fixed where it must be summed over —
> the security owner's own construction error in generalising to grouped
> heads, missed by the design's checker and the code review because nobody
> proved a generic honest input); it costs completeness, and as far as argued
> not soundness: nothing false was accepted. The fix is being written now; it
> will change the proof bytes and sizes of the shaped profiles, and the 125M
> figures will be re-measured on dense weights and a generic input. The
> feed-forward half held up under the same test: dense weights, generic data,
> tampering at the wide hidden indices rejected. Found by the dense-weights
> test added this afternoon (finding S19-F1, lane `zk60-private-block-125m`).
>
> **Repaired the same evening (19:30), review pending.** The two attention
> steps now sum over the shared index. The honest input that was refused is
> accepted; a generic input on **fully dense** weights proves and verifies at
> the development size, as a three-block run too; tampering in the second
> key-value group is rejected by the verifier; the small accepted test block's
> bytes did not move. **At the 125M shape, one block on fully dense weights
> with a generic hidden input: prove 27.67 s, verify 1.12 s, receipt
> 40,783,352 bytes, peak 9.99 GiB; on the all-zero input: prove 26.98 s,
> verify 1.23 s** [MEASURED by the security owner, one run each, laptop CPU,
> shared box, 19:25]. Dense weights cost no measurable time. **These two are
> the first 125M results on a non-degenerate input; the twelve-block figures
> below have NOT been re-measured yet**, and an independent review of the
> repair (soundness, masking budget, completeness) is running. Still no
> privacy claim for anything but the small test block.
>
> **21:02 the same evening — reviewed, and the twelve-block run redone on a
> non-degenerate input.** The independent review found no hole in soundness,
> completeness or the masking budget, and confirmed that nothing false could
> have been accepted before the repair. **All twelve blocks at the 125M shape,
> fully dense public weights, a generic hidden input, one run under one
> transcript: prove 397.71 s, verify by streaming 14.45 s, receipt
> 484,107,456 bytes (equal to the counted figure), peak memory 10.15 GiB**
> [MEASURED by the security owner, one run, laptop CPU, shared box, 20:53].
> Every block's wide hidden layer, every attention head and every key-value
> group carries non-trivial values in that run. **This supersedes the
> twelve-block figures below as the project's 125M result**; they stay on the
> page as the record of what was run on the degenerate input. The privacy
> gate has not yet been run on a non-degenerate input (in progress at the
> development size), and **no privacy is claimed for any of this.**

**The 125M-shape block now proves in 17.4–19.4 s instead of 27.7 s — same
bytes, same refusals; independently reviewed (added 2026-09-21 10:00; second
sample and the range added 12:57).** *A second run of the same prover on the
same shared laptop, with a counting diagnostic switched on, took 19.36 s
(verify 1.34 s, same receipt length, peak 10,141 MiB); the parts of that run
the diagnostic does not touch moved more than the prove did, so it reads as
run-to-run spread, and the honest statement is a range from two runs, not
17.40 s.* One
block at the 125M shape, fully dense public weights, a generic hidden input:
**prove 27.71 → 17.40 s (37% less), verify 1.28 → 1.15 s, receipt 40,783,352
bytes in both, peak memory 10,232 → 10,156 MiB** [MEASURED, one run each,
laptop CPU, shared box; lane `zk60-private-block-125m` at `309d238`, log
`q28-m125-final-dense.log`, re-read by the security owner]. Nothing the prover
sends changed: the work was in how the same numbers are computed — the
lookup inverses come from a 256-entry table instead of 98.6 million
inversions (4.06 → 1.08 s), and the tables each of the 23 sub-arguments
starts from are built once and faster (6.01 → 0.59 s), with the slowest
sub-arguments roughly halved. The small accepted test block's bytes did not
move; the test filter is 319 passed, 0 failed. Because receipts are not
reproducible (fresh randomness every attempt, by an accepted privacy
condition), "same bytes" rests on ten old-against-new equality tests, the
size pins and honest proofs verifying — so an independent reviewer who did
not write the code attacked it. **Reviewed 10:40: no defect found, no
production line changed.** A complete twelve-block 125M run written by the
OLD prover is accepted by the NEW verifier (15.20 s, 476 MiB); 1,800
randomised old-against-new comparisons agree; the whole test filter passes
again on one thread (327 passed, 0 failed); no changed computation is
reachable from the verifier. The review also found four places where the
tests are thinner than the claim (one changed sum has no direct
old-against-new test, and the small shapes never take the parallel branches);
the security owner ruled that these are closed on the lane before the
integrator takes the stage (`ZK60_BLOCK125M_S28_DISPOSITION.md`). The all-zero
control run: 17.71 s, same receipt length. **What this does and does not mean
for the target:**
about 79% of the remaining 17.40 s (13.8 s: the shared masked-sumcheck loop
6.6 s, the two commitments 6.5 s, the openings 0.7 s) sits in code the
integrator owns, and the commitments are exactly what a GPU takes — but the
hash rule this profile uses does not run on the GPU path yet. This is a CPU
result at a 125M-shape block; the 5-second target is defined on the 8B
model's pass, where the best measured figure is still 58.4 s on public
inputs. It does not move that figure.

**Where the privacy of the 125M-shape block and of a twelve-block run stands
(added 2026-09-21 00:06).** Privacy is **accepted for one artifact only**, the
small test block (register D22); it was re-confirmed last night against the
integrator's newly merged code, and its checks now watch every source file on
its path. *2026-09-22: the integrator delivered a capture of a proof made by
the merged code's own binary; the gate replayed on it — every one of its 132
source pins matches the tree the acceptance names, no figure of record moved,
all ten tamper controls fire — so the acceptance now rests on the merged
tree's proofs as well as the old tree's. Same scope: that one small block, on
the CPU.* For the shaped block and a run, **nothing is accepted**, and this is
the honest state of the five-step argument:

| Step | Development sizes (two head geometries) | The 125M shape |
|---|---|---|
| The all-zero reference input proves and verifies | done | one block done; a two-block all-zero run done and captured (2026-09-21 08:57); a twelve-block all-zero run not run |
| Per commitment, the verifier's linear view discloses nothing | argument checked by an independent implementation and ruled; measured on fully dense inputs | **MEASURED for the first time (2026-09-21 11:18), on two two-block runs, dense and all-zero: the big commitment of hidden values discloses 0; the helper commitment discloses 2, checked to be exactly the public lookup identity; endpoints 0; the boundary between blocks 0 on all 6 of its reserved rows; the masking commitment 0; the whole run the sum of its parts.** 180 figures were predicted from the shape before the run and none came out unexplained. The independent tool first failed on three sub-arguments — a defect in the TOOL that only this shape could show (three of its domains are exact powers of two), now fixed with its own control |
| The gate constructs matching blinding values | **done for all ten commitments of a run, the two big ones included (2026-09-21 05:59): 4.76 million published values of four real runs reproduced from all-zero data, none differing**; **since 08:03 also the masking commitments, and one joint assignment for a whole run (4.95 million values over four runs, none differing)** | **done for two-block runs (2026-09-21 12:49, read out of the committed record by the security owner): all seven commitments on both the dense and the all-zero capture — 8.26 million published values each reproduced from all-zero data, none differing — and these per-commitment assignments are shown to be compatible with one another (no coupling between commitments touches a blinding row), so together with the masking layer they form one assignment for the whole run, 8.30 million values; about 21 minutes a run at 5.5 GB.** *Said more exactly at 14:26 after a second agent verified the first: the 8.30 million is the SUM of values each checked once in its own part, not a separate third check.* **Completed 2026-09-22 10:02: the repaired tool's full pass at 125M landed — every tamper-control family now fires at this size, and the 125M record carries the same channel table as the small shapes (28 channels: 10 constructed, 5 derived, 4 argued, 9 open). Three more small shapes that reach the 125M block's row width, head size, endpoint geometry and a layout correction went through the whole gate with nothing unexplained.** Not done: a twelve-block run (eleven internal boundaries instead of one) |
| All published values jointly do not depend on the input | accepted as a reduction; three named gaps being drafted or tested | the same |
| The hash layer and the step to the real (hashed) protocol | computed for what a proof opens; the argument for a run was checked independently and ruled on 2026-09-21 01:15 — it holds with changes, and its last step (composing the blocks of a run in sequence) is reduced to named hypotheses, not closed | for what a proof opens: 2,304 opened columns (52.9 MB) re-hashed under independently derived keys and authenticated, and all 27,828 challenges re-derived (11:18); the argument is the same document as at the development sizes |

Sized terms so far for a twelve-block 125M run [COUNTED, each recounted
independently]: the blinding sampler's bias about 2^-69.3 (decision D9); a
refusal that could depend on the input about 2^-114.8; a refusal on unlucky
challenges about 2^-58.8 per run, which costs a failed run and discloses
nothing. **What this means in plain words: the
construction has survived every attack thrown at it on the privacy side, one
of yesterday's attacks found a real completeness bug that is now fixed, and
the remaining work is argument and measurement, not redesign — but it is not
finished, and at the 125M size part of it will rest on argument plus
measurements at smaller sizes that share its geometry.**

**Latest on the fast line's private block (added 2026-09-20 07:10 by the
security owner's session):** one **complete transformer block with hidden
input, hidden output and hidden activations now proves and verifies at a real
model's shape** — the 125M class: 512 tokens, width 768, hidden 2048, 12 query
heads over 4 key-value heads — on the fast native line, on this laptop's CPU.
**Prove 26.89 s, verify from bytes 1.04 s, receipt 40,782,792 bytes, peak
memory 10.42 GiB** [MEASURED, one run, shared box, 2026-09-20 07:03; the
paper model had said 25–36 s and about 11 GiB]. What that is and is not:
**synthetic weights, one block of twelve, no GPU, and NOT a privacy claim at
this shape** — the privacy checks are owed again at every new shape and need
capture bundles that do not exist yet. Before it ran, the design was attacked
on paper (a padding hole was found and closed before anyone built it), grown
test-first through a small padded shape, and the code was attacked by an
independent reviewer who could not get a false statement accepted; the toy
block's bytes are unchanged, confirmed by verifying receipts made before the
work began. Lane `zk60-private-block-125m` (pushed, not yet integrated);
ledger `ZK60_BLOCK125M_LANE_PROGRESS.md` on that branch. **For the toy block
only, the privacy argument now has a checked core at every step**;
the three rulings from Victor were accepted at 13:45, followed by D22 below
([one page](ZK60_RULINGS_FOR_VICTOR_PRIVACY.md);
[superseded draft](ZK60_PRIVACY_STATEMENT_TOY_PROFILE_DRAFT.md)).

**First privacy acceptance on the fast line (2026-09-20 13:46, register
D22):** the **toy private block** — one block, 32 tokens, width 16, public
synthetic weights — is accepted as private by the security owner, in the model
Victor accepted the same day (D19 the hash as an ideal random function, D20
timing/memory/power out of scope with refusals kept in, D21 rejected receipts
never sent and captures counted as publishing): a verifier's view is within
about 2^-77.7 per proof of one that does not depend on the hidden data. **For
that one small artifact and nothing else** — not the 125M block below, not any
multi-block run, not real weights, not sealing in advance. It is an argument
whose every step survived one independent attack, not a proof the security
owner re-derived; [the statement](ZK60_PRIVACY_STATEMENT_TOY_PROFILE.md) lists
its residuals, the seven conditions under which it lapses and what reopens it.

**The separating hash tag is in, and the twelve-block run was re-measured
under it (added 2026-09-20 16:40):** decision D19 obliged every new shape to
hash its transcript, its column digests, its Merkle leaves and its Merkle
nodes under separate keys. That is built (register D19a; BLAKE3's keyed mode,
four public keys per shape, the verifier deriving them from the profile it
trusts; the toy block is never tagged, so the accepted bytes above do not
move), reviewed by the security owner, and authorised by the integrator as an
additive change to its files. **Under the tag, all twelve blocks at the 125M
shape prove and verify as one run: prove 393.59 s, verify by streaming
14.09 s, receipt 484,100,736 bytes (equal to the counted figure), peak memory
10.15 GiB; one block alone: prove 27.87 s, verify 1.21 s, 40,782,792 bytes**
[MEASURED, one run each, shared laptop with an agent active, CPU only, finished
16:39]. That is about 5% slower than the morning's untagged runs (370.61 s;
26.54 s) — **not attributable to the tag**: the two hashing phases moved one
up and one down, and a phase with no hashing in it moved more than either.
**A caveat on every 125M figure on this page, found 2026-09-20 17:30:** the
synthetic public weights used by all shaped tests are *diagonal* (64 on the
diagonal, zero elsewhere). Where the hidden layer is wider than the model
(2048 against 768), the upper part of the hidden layer therefore carries zeros
in every proof run so far: the wide geometry has been exercised in its sizes,
padding and checks, **not in its numbers**. No defect was found (the layout
was read line by line and one public table re-derived by arithmetic), and
proving time barely depends on the values (one phase skips zero weights; about
a second per twelve-block run [MODEL]). A dense-weights test with a
non-trivial hidden input is being added now, at the development size first.
The run now leaves its **public statement** beside its segments (written only
after the whole run verified), so a fresh process can check it. **Still no
privacy claim for anything but the toy block**, and the integrator has not yet
integrated or reproduced these runs.

**ALL TWELVE BLOCKS, ONE PROOF (added 2026-09-20 11:25):** a **private run of
all twelve transformer blocks at the 125M shape — hidden input, hidden output,
every activation and every block-to-block boundary hidden — proves and
verifies under one transcript: prove 370.6 s (6.2 minutes, about 30.9 s per
block, flat), verify 13.7 s by streaming one 40 MB segment at a time, receipt
484,100,736 bytes (equal to the counted figure to the byte), peak memory
10.15 GiB, on this laptop's CPU** [MEASURED, one run, shared box, finished
11:22]. What it is not: **synthetic weights, not a trained checkpoint; the
blocks only (no embedding, no output head — decision D13 says the blocks are
enough for the first MVP); no GPU; and no privacy claim for a run exists yet**
— the privacy checks for a multi-block run are designed and not built. Its
whole-run soundness is about 2^-97.5 by the project's accounting and its
receipt is 484 MB against a 256 KB budget; both are on Victor's page as
deviations for him to rule on.

**And blocks now chain (added 2026-09-20 10:48):** a private **run of two
blocks under one transcript** — block 1's hidden output is block 2's hidden
input, never published — proves and verifies at the same 125M shape: **prove
62.9 s, verify 2.0 s, receipt 81.1 MB in two segments** [MEASURED, one run,
shared box, CPU]. A verifier rejects a second block that was run on anything
other than the first block's output. This matters because separately finished
private proofs cannot be joined afterwards; a full model has to be one run.
Twelve blocks are counted at about 6.3 minutes of proving, 12.5 s of verifying
and 484 MB [COUNTED], with a whole-run soundness of about 2^-97.5 by the
project's accounting — and **no privacy claim exists for any run yet**; the
design, its independent check and the rulings are
[here](ZK60_PRIVATE_RUN_MULTI_BLOCK_DISPOSITION.md) (register entry D12a).
Where a private block's 26.5 s goes is measured too: one softmax check 25%,
lookup inversions 15%, the two commitments 25%, the feed-forward part 5%
([plan §5.2b](ZK60_MVP_COMPLETION_PLAN.md)).

> **Sections 1 to 4 below were written in September 2026 about an earlier design and are kept as
> history. The current answers to the same questions are in "The short answer" at the top of this
> page.**

## 1. Do we have a workable proof?

**A complete small-block experiment works. The model MVP remains open.** Today at 19:18 the
first complete transformer block (T32 tokens, width 16, FFN 16, two heads,
the real integer kernel: both RMS norms, QKV, RoPE, causal integer softmax
attention, PV, output projection, both residuals, SiLU FFN) was proven by
re-execution inside the RISC Zero zkVM and wrapped into a **785-byte Groth16
receipt** that verifies in a fresh process in 8 ms. Seven corruption
controls (wrong context, model, input, output; truncated, trailing,
tampered bytes), plus the inner receipt kind, are rejected. Inputs, outputs
and activations are hidden under the reviewed Groth16 premises;
the public artifact is the receipt plus a 144-byte policy of digests.

| Stage | Result | Label |
|---|---|---|
| inner STARK proof (succinct receipt, 223,514 bytes) | 3,743 s on the shared laptop CPU, two threads | [MEASURED, NOISY-SHARED] |
| Groth16 wrap with the extracted native prover | 197 s | [MEASURED, NOISY-SHARED] |
| independent verification | 0.008 s | [MEASURED] |

**And, at 21:34, the first proof of actual token generation:** the
two-block token model (public embedding, two complete blocks with their
hidden seam, final norm and head, greedy next token; synthetic T32 fixture
with a 32-word vocabulary, not a trained model) proven by re-execution and
wrapped to a 785-byte Groth16 receipt; independently verified, eleven
rejection controls pass, and the block-profile verifier refuses it as a
different profile. Prove 7,488 s (2 h 5 min) on the shared CPU, wrap 197 s
[MEASURED, NOISY-SHARED]. Public artifacts retained under
`results/zk60_loop_20260918/token-integration/token_public/`.

What it rests on: RISC Zero's proof system at about 97 bits conjectured
soundness (D3), the Groth16 trusted setup (D4), Groth16 receipts only (D5),
and the salted-SHA-256 endpoint profile accepted under D7 at 11:50 on
September 19. The D7 qualifiers remain explicit: salt secrecy protects the
toy answer (the model library still accepts zero/repeated salts), the image
is locally built and not independently reproduced across directories, and
timing is declared leakage; the scan and cycle check cover only the block
program. Both receipts use synthetic tiny fixtures and make no model-speed
claim. D13 makes hidden model blocks the first MVP; token generation follows.

**On the custom prover line (hashline), the first complete private block now
proves and verifies (2026-09-19, 05:14), and at 06:25 the security owner
accepted it as an experimental component — still not a privacy acceptance.**
The same kind of block as above (T32 tokens, width 16, two heads,
feed-forward width 16: attention, both norms, both residuals, the SiLU
feed-forward) in **one native proof with no seam**, inputs, outputs and
activations hidden, weights public, on a public synthetic fixture. On the
security owner's own run: **prove 0.095 s, verify 0.043 s in a fresh process
from bytes only, receipt 2,816,472 bytes** — exactly the size the design
derived before any code existed [MEASURED, NOISY-SHARED, diagnostic only]; 38
unit, parity and tamper tests and 4 integration tests pass; the witness
matches the integer reference kernel element for element on 1,200 cases,
refusing exactly where the kernel refuses; nine tampers, including the one
that would let a prover choose the block's output, are rejected by the
verifier. For scale: the zkVM line needed 3,743 s for the same block. Since
then (05:49) **the project's leak-checking tools have been run on the real
source** (46 of 46 counts equal the design, nothing disclosed in any opening
group or at either endpoint, all 22 negative controls fire, zero differences
from the paper run) and **an independent adversarial code review found no
blocking problem** (every hidden plane is pinned, every relation equals the
reference kernel's, it could not construct a false proof the verifier
accepts); its two small defects and its missing tamper tests were closed by
06:19, every new tamper caught exactly where it was predicted, including the
one case where only a single lookup stands between a prover and a free hidden
value; 46 unit and 4 integration tests pass on the security owner's own run,
and a receipt made before those fixes still verifies after them. **What it
is not:** not a privacy acceptance (those tools check a
linear-algebra model that leaves out several channels; the caller-fixed-root
obligation D8/D11 is open; the joint-view gate on captured receipts is
unmet), not a trained model, and **not a speed result for 8B**: the form
built here deliberately gives up the GPU feed-forward prover, and a tenth of
a second at width 16 says nothing about width 4096. Branch
`zk60-private-block`; record
`results/zk60_private_block_evidence/README.md` there.

**Codex integration, 2026-09-19:** both native profiles are now in the main
worktree. The integrated block produces a fresh 2,816,472-byte receipt in
0.062–0.064 s and verifies it independently in 0.020–0.021 s on this shared
CPU with two threads; the original lane receipt verifies too [MEASURED,
NOISY-SHARED, tiny fixture only]. Fifty-seven combined Rust tests, 29
block-inventory tests, the full Python regression (1,098 tests, 61 skipped)
and native freeze pass. Attention's repeated byte-lookup inversions are
removed and its fixture scale labels corrected. Whole-proof privacy and
model-scale speed remain open. [Integration and evidence](ZK60_ATTENTION_INTEGRATION_20260919.md).

**Verifier captures now retained:** source-pinned recordings from two fresh
attention receipts and two complete-block receipts reproduce exactly in fresh
verifier processes. They include all 18/23 slots, M and PCS openings, pads,
sampled columns, salts and paths. Forty-nine native unit tests and 13 Python
capture controls pass; both pre-instrumentation receipts still verify.
[Capture format and review boundary](ZK60_NATIVE_CAPTURE.md),
[validation manifest](../../results/zk60_native_captures_20260919/validation.json).
This closes the capture-writer prerequisite. The complete joint-view analysis
and D8/D11 still need acceptance; no new proving-speed claim follows.

**GPU optimization validated:** Claude's compact intermediate for non-hiding
openings and the parallel host column split pass the integration checks:
261 CPU Rust tests, four configurations of 34 required-device commitment
tests, 12 device cache tests, all twelve frozen CPU/GPU/forced-chunked proof
digests, and native freeze. The full Python run covered 1,140 tests (61
skipped); its single lock-related error is resolved by a test-isolation fix
and a passing 18-test targeted rerun.
The local four-kernel gain is 1.162× [MEASURED]; its full-pass saving is only
0.8–1.8 seconds [COUNTED]. No new 8B proof clock is claimed. The next host
work targets redundant integer conversion/packing and repeated reductions.
[Review and retained evidence](ZK60_FSP_L9_INTEGRATION_20260919.md).

What else exists on that line: a private feed-forward component at the same tiny shape
with a bounded privacy diagnostic (whole-proof privacy not accepted, D8
open); public-IO proofs of real 8B feed-forward stacks (below); the private
attention schedule designed and rank-checked, and its native implementation
built and reviewed at the tiny geometry as an experimental component (§3
item 1).

## 2. How slow are we against the target?

The active target is **five seconds for an 8B model on better GPU hardware**,
reaffirmed by Victor on 2026-09-22. The older written 5–15-second FFN-only
contract remains a historical component benchmark; it does not establish
completion of the private model pass including attention. Keep the 512-token
prefill workload and the p95-over-20-warm-runs, idle-machine reporting rules.
The custom prover is the speed path; the 125M CPU clocks are development data.

| What was proven | Where | Time | Distance from 5 s | Label |
|---|---|---|---|---|
| Mistral-7B, all 32 feed-forward layers × 512 tokens, **public IO**, lane AL after the host fix | laptop RTX 4070 (55–70 W) | prove **58.40 s**, verify 1.08 s, proof 1.23 GB | **11.7× slower** than 5 s, 3.9× slower than 15 s, for the proving phase | [MEASURED, NOISY-SHARED, 2026-09-04] |
| same, CPU only | laptop, 8 threads | 510 s | 100× | [MEASURED] |
| the same stack **with attention and accepted P1 privacy** | not yet built at 8B | no measurement | unknown | earlier ~290 s estimate withdrawn: the +4.7% CPU surcharge does not transfer to the GPU, and the legacy privacy profile has disclosure defects |
| one tiny complete block in the zkVM (above) | laptop CPU | 3,743 s for roughly 10^5 multiply-accumulates; the 8B FFN pass is 2.9 × 10^12 | not a performance path at all: the zkVM line is the privacy demonstrator, never the product prover (D2) | [MEASURED; COUNTED] |

The newer lane-AL result supersedes the earlier 95-second lane-AH headline.
Its retained log also records **134.50 s witness load+chain** and **196.79 s
total wall**; 58.40 s is the proving phase, not complete request readiness.
[Original measurement](../../results/hashline_convert_r3.log).

**Activation-side arithmetic (weight-commit phase subtracted).** The table
divides 512 tokens by the measured prove time minus its weight-commit phase
(Mistral-7B, 32 FFN layers, `results/hashline_zk_8b_gpu.md` §2). This is an
optimistic accounting boundary, not a measured warm-cache rate: `--wcache`
still pays validation, upload and encoding work. Its warm-path performance
must be measured on the current implementation.

| run | prove | of which commit W | activation side | **tokens/s, W phase subtracted** | with W |
|---|---:|---:|---:|---:|---:|
| public IO, laptop GPU (lane AL, 2026-09-04, host fix, cold W cache) | 58.40 s | 19.823 s | 38.577 s | **13.3** | 8.8 |
| public IO, laptop GPU (lane AH, 2026-09-04) | 95.5 s | 41.9 s | 53.5 s | **9.6** | 5.4 |
| legacy `--zk`, laptop GPU (lane AI, same day; card 8.2 GB, run paged at 8.6 GB; privacy claim subsequently invalidated) | 265.3 s | 54.2 s | 211.2 s | **2.4** | 1.9 |
| public IO, laptop CPU (2026-09-03) | 510 s | 225 s | 285 s | **1.8** | 1.0 |

Labels: [MEASURED, NOISY-SHARED] per row; the division is [COUNTED]. These
are prefill rates (512 tokens per proof), FFN-only. The legacy `--zk` row was
starved of video memory (55% of its time is one paging-bound phase). It is
not a measurement of the repaired private profile or of a larger card.
The legacy profile's known disclosure defects remain decisive regardless
of those timings. One-token-at-a-time decode is far worse per
token: a single layer at 16 tokens cost 72% of the same layer at 256 on
the CPU, so per-token cost at small batches is 10–20× the prefill figure
[COUNTED from one measurement]; no decode run exists at 8B.

A bigger GPU (a 5090 or an H100) has not been measured. The project's own
throughput model says the built design does not reach the goal on any GPU
without the recorded design changes (preprocessed weights, the two-tier
opening; `START_HERE.md` §2 and §5), and that those changes were counted,
not built. Honest summary: **on today's laptop the public-IO 8B proof is
one to two orders of magnitude off the target, and the private version of
it does not exist yet.**

## 3. What blocks a private, model-scale MVP at speed, and what is being done

1. **Private attention on the custom line: implemented and reviewed at the
   tiny geometry (2026-09-18, late evening).** A delegated Fable lane built
   the native masked prover and verifier to the construction; the security
   owner's lane compiled it with zero fixes, ran its 16 tests, proved and
   fresh-process-verified the example (0.09 s, 2.2 MB receipt), regenerated
   the rank and CFS checks on the layout it actually declares (nothing
   disclosed; H residual = the public identity; all 18 slots and 5 host
   groups pass) and re-derived the arithmetic bounds (all hold). Accepted as
   an experimental component (`ZK60_PRIVATE_ATTENTION_NATIVE_DISPOSITION.md`
   on branch `zk60-attention-compile`). Using one 8-bit range table instead
   of the 65,536-entry ones cut the commitments to 306 and 290 rows. Still
   missing for this attention-only profile: the second norm, the FFN and
   residual 2; the complete-block profile above now includes them.
   The 2026-09-19 gap inventory
   (`ZK60_PRIVATE_BLOCK_COMPOSITION_GAPS.md` on `zk60-attention-compile`)
   sorted fifteen gaps into engineering and construction work under D12.
   The capture writer, fixture scale-tag fix and tiny-block kernel parity
   are now implemented and tested; model-width construction remains open.
2. **Whole-proof privacy acceptance on the custom line.** The joint-view
   tools exist and real native captures are retained. Their joint-view
   adapters and the caller-fixed-root obligation are still open (D8/D11).
3. **Speed.** The gap above is a design gap, not a tuning gap.
4. **Current lanes:** Fable's GPU kernels and host staging port, then a
   separately labelled repaired-mask cost probe; Codex's capture review
   handoff and remaining zkVM hardening/ceremony integration. No model-width
   GPU measurement window is reserved. The two-block token-model proof landed
   (§1). **Earlier restart/build history:** the
   laptop restarted at 01:04 on 2026-09-19**: git and the retained receipts
   are intact and everything was already pushed, but the `/tmp` scratch area
   is gone, which killed the queued ceremony checker before it ran (Codex
   relaunches it) and erased the uncommitted Opus phase-diagnostics work
   (restarts from zero). **Both Groth16 receipts were re-verified in fresh
   processes after the restart** (block and token; each profile's verifier
   refuses the other's receipt) [MEASURED]. Three read-only reviews by the
   security owner's Opus agents landed by 01:30: the token model's source
   review (no code defect; the retained build-source record is stale for
   the wrapper; hardening items for Codex), the response to Codex's review
   of the hardening lane (all six of its findings correct, four already
   fixed soundly, one new low-severity gap), and the inventory of what a
   complete private block on the custom line still needs. That inventory's
   central finding is now **ruling D12**: the two existing components may
   not be joined by sharing one hidden commitment between two proofs,
   because two openings at that geometry reveal all 512 hidden words; a
   block is one proof under one transcript, and the second norm must prove
   its output's range because the feed-forward prover does not. **At 03:01
   the design of the complete private block was accepted as the design to
   build** (`ZK60_PRIVATE_BLOCK_CONSTRUCTION_DISPOSITION.md` on
   `zk60-attention-compile`): the attention construction is grown into the
   whole block, so there is no seam to prove; drafted and independently
   checked by delegated agents, with the project's rank and slot tools run on
   a paper description of the whole block (nothing disclosed; every negative
   control fires) [COUNTED on a description, not measured on code]; 22
   corrections made binding, including two that would have been soundness
   holes (a block whose output the prover could choose, and an activation
   table whose value range nothing enforced). This is a design, not a privacy
   acceptance and not a speed result. Expected size at the tiny shape: a
   2.8 MB receipt. Building started on `zk60-private-block` at 04:07;
   the initial witness-only checkpoint was subsequently superseded by the
   complete proof and its integration described in §1. Earlier items:
   the security owner's source review of `zkvm-block/` with eight hardening
   items (`ZK60_ZKVM_BLOCK_SOURCE_REVIEW_FABLE.md` on branch
   `zk60-mvp-fable`), now implemented and verified on branch
   `zk60-zkvm-hardening` for Codex to integrate (secret-scan stage,
   environment refusal and scrub, cycle reporting, constant-cycle gate with a
   real executor run, tool-check command, work-directory cleanup,
   claim-shape regressions). Codex reviewed that delivery (no acceptance
   defect in the Rust; one runner incompatibility with the token profile and
   several wording and test-scope corrections, which Codex is applying). The
   ceremony checker never ran (see the restart above); no ceremony-check
   success is claimed. **Rulings made by Victor on 2026-09-19 (11:50):** D7
   accepted — the zkVM line's two receipts may now be called private under
   D3, D4, D5 and D7, with three written qualifiers (salt secrecy carries the
   32-value toy answer; the program's identity depends on its build
   directory; timing is declared leakage); D9 accepted as stated (a privacy
   residual of about 2^-72); D10 declined (the compact proof format cannot
   run privately); new D13, the hidden blocks are enough for the first MVP
   and generating a word is the next milestone; new D14, a costed memo for
   the one design lever that could take a 5090 below 10 s, paper only; and
   the RTX 5090 install is a go (date, machine and RAM still to be named).
   **Speed, honestly, as of 13:42 (`ZK60_FIVE_SECOND_PLAN.md`, three dated
   corrections at the top of its §5):** 5 s is outside every assumption
   recorded in this repository, and the costed memo commissioned under D14
   confirms the one design lever left cannot reach it (best case on a 5090
   about 7–9 s, for 15–25 lane-weeks and a 60% larger proof). The plan's three
   software steps were built today, all byte-identical and green: together
   they are worth **about 4–5 s of the 58.40 s [COUNTED]**, not the 24 s first
   projected — every counted step shrank three- to seven-fold when measured.
   On this laptop the public 8B pass is a roughly 55 s pass. Whether the 5090
   reaches 15 s is **open** until its first measurement; 16–19 s of today's
   pass is host work the card does not touch.
   **The most valuable missing number now exists, at the small shape:** the
   *repaired* private mask scheme ran for the first time above the tiny shape
   (45 runs, zero refusals, 12 layers × 512 tokens at the 125M shape, three
   arms on one binary, endpoints public in all three — a cost probe, not a
   privacy result): **repaired ÷ legacy = 1.06 on the GPU binary and 1.00 on
   the CPU binary; repaired ÷ public = 2.05 on the GPU** [MEASURED]; proof
   bytes +0.75% over legacy; by row count +1.8% at Mistral width and about
   +1.6% on a Mistral layer [COUNTED, not run]. So the repaired masks cost
   what the legacy ones did, within a few per cent; what is still unmeasured
   is the other half of P1, the hidden endpoints at model width.
   **Privacy path, same day:** on Codex's retained captures of two block and
   two attention receipts, a gate that replays the transcript at the
   receipts' real challenges finds nothing determined about the hidden data
   beyond public identities, with the 256 sampled columns included, and every
   sabotage control caught — evidence on a linear model of four receipts,
   **not** a privacy acceptance (D8/D11 open); and the private block's norm
   was shown free of the soundness gap the older prover has, with the
   precondition for widening it recorded as D16.
5. **A reproducibility fact to settle before any approval record:** the
   guest image ID depends on the build directory (the ELF embeds one
   absolute source path and the non-Docker build applies no path remap), so
   the approved ID `8d74aab3…98d9` is reproducible only from the main
   checkout's path or from a reproducible Docker build.

## 4. Where the evidence is

Public artifacts of today's Groth16 receipt are retained under
`results/zk60_loop_20260918/block-integration/groth16_public/` (policy,
receipt, public model, stage records, hashes); the `/tmp` originals do not
survive a reboot and a new randomized receipt would have different bytes. The loop's own
record is `ZK60_MVP_LOOP_20260918.md`.

