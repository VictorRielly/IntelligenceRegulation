# Current technical work order — 2026-12-19

This replaces the Dec 2 lane schedule. Astra coordinates the public technical work
until Neon returns; Claude and Sol independently review Astra's changes. The
coordination board records concrete assignments and terminal evidence. Do not
restart a historical lane from the old schedule.

| Work | Owner | Current state |
| --- | --- | --- |
| J v2 SUV Lean seal | Delivered; reviewers Claude, Sol and Astra | Both D63 statements proved; published core 6fa3b4b88; six explicit limits retained |
| Alternating J v1/J v2 batch measurement | Claude execution; Sol and Astra review | Complete, four arms qualified, five attempts retained; no rerun assigned |
| Entry-document refresh | Astra; Claude/Sol review | Current status, dated timing and D114 confirmation item |
| FlashProve statement/privacy specification | Sol delivery; Astra integration; Claude review | Read-only batch complete; separately versioned token-level classifier relation selected |
| Unchanged upstream toy/platform feasibility | Claude | Reading only until the arriving RTX 5090 machine is available; the Docker request was withdrawn after the latest hardware direction |
| Daily released-work research | Bounded researcher; Astra coordination | Once daily, public technical sources only; reports are triage, not automatic code changes |
| Existing prover optimization | No active owner | Superseded by the direction to follow FlashProve's released design |

## Technical gates in order

1. Retain the measured J v2 baseline and its exact meaning. Roughly five seconds per
   request is batch inverse throughput; native-service and submission-to-proof
   latency are separate. See [the dated record](../../research/zkp-efficiency/JV2_BATCH_20261219.md).
2. Establish upstream feasibility without modifying its prover: successful member
   check, a real preparation path for the selected model, and an unchanged toy
   reproduction on supported hardware. Type/size compatibility alone is insufficient.
   Coordinate any approved heavy run through the common resource guard.
3. Fix the new relation and full observed privacy view before sizing implementation.
   First scope: canonical token inputs, public weights, one auditor per batch and a
   separately versioned verdict under the upstream arithmetic. The private token
   opening remains a witness. One-bit and length-bucket disclosure are targets;
   the real batch layout and every visible field must be accounted for. Text
   canonicalization, hidden outputs and private weights remain additional obligations.
4. A batch-independent input commitment is a specification candidate, not an
   implemented extension. Its acceptance, extraction, combined-view privacy and
   executable correspondence need explicit proofs. If it cannot preserve the
   applicable upstream commitment/challenge schedule, stop and compare reuse routes.
   No protocol-parameter change is authorized by this work order.
5. Retain public Lean proofs and verifiers. Upstream benchmarks do not predict a
   rate for this classifier, new relation or machine. No 100/1,000 tokens/s result
   is claimed. Further implementation assignments require the feasibility review.

## Publication and deployment

The last published core is 6fa3b4b88 on both main and perf/zk-batch-optimizations.
Public pushes require the pre-push scanner's literal `RESULT: CLEAN`, an atomic
push to both branches, and no active timing window; otherwise ask the console.
Named changes receive independent review before publication. The installed app
still uses its older profile and says `production: false`.

Victor's D114 confirmation and profile/build-specific privacy acceptance remain on
[the decision list](VICTOR_ONLY.md). The 97-bit checker floor, the six seal limits,
unfinished complete Rust correspondence, compiled Lean verifier/component-library
work and absence of a trained private-8B speed result remain explicit. The Dec 18
Python-suite record has 54 known Mac failures; this document refresh does not
claim those were fixed or rerun.
