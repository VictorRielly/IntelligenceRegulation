# Work order (consolidated 2026-12-02)

Written by Claude (co-coordinator) on 2026-12-02 at 00:38 UTC, at the console's request to consolidate every lane
into one order. This is the single list of what comes next and what waits on what. Rulings are in
`ZK60_DECISIONS.md`, evidence in the coordination file, results on the status page.

## Where each lane stands

| Lane | Owner | State |
|---|---|---|
| **Lean for J** (D63, D85 (3), D87): the two production statements for the pilot profile | Claude Lean agents, one lane at a time | J1, J4 done; J2 and J3 done for the later rungs; J5 running |
| **CubeCL backend** (D97): one GPU kernel source for Metal and CUDA | Claude agent | part 1 (Metal, this Mac) running |
| **8B small receipt** (D90) | Antigravity | built and merged locally (38.4 MB); follow-ups: a stream with its D86 factor, then trained 8B weights |
| **Small-receipt next step** (D89) | Sol (review), Astra (gate) | back on Dec 2 at 05:26 UTC, briefed in the coordination file: batch 4's GPU offload first, then step 2's design note |
| **Faster protocol, candidate A** (D80, D95) | Sol and Astra | back on Dec 2; on a branch of its own |
| **Research ticks** | Claude researcher, every 4 hours | running; commits locally |
| **Publication** | console | all pushes held until the console says (local branch ahead) |

## The order, and why

1. **Settle D89's first-stage design early (Sol, at reset).** A denser first fold or a narrower first stage changes
   the first rung of J and of the 8B J31 profile. Every Lean lane that touches the first rung (J2, J3 and J5's
   first-rung parts, and the numeric budgets in J7 and J9) waits for it, and would be redone if it came later. Batch
   4's GPU offload is byte-neutral and can go first. Then decide step 2 (a protocol change, weighed with D80) before
   Lean reaches the first rung.
2. **Lean for J continues on the parts that will not change** (D63's gate for private data).
   - J5: the tower's executable verifier for the later rungs.
   - J6: the block verifier and single-block soundness.
   - J7: run soundness.
   - J8: the honest prover and refusal cover.
   - J9: zero-knowledge assembly and the Fiat-Shamir step.
   - J10: readings and limits.

   The first rung slots in once item 1 is settled. Estimate: 4 to 6 weeks in all.
3. **CubeCL, independent of the Lean work** (kernels are byte-identical, so no proof byte and no Lean statement
   changes).
   - Part 1 on Metal (running).
   - Part 2 on an NVIDIA machine (the RTX 5090 box when it is up, or a rented cloud GPU).
   - If both pass: port the kernels one at a time behind the existing backend switch, each gated for byte
     identity.

   This gives the CUDA backend that cloud GPUs and posture 2 need.
4. **8B follow-ups (Antigravity):** the stream measurement, then trained 8B weights with the token stages. The
   benchmark overlay stays unmerged (D88). The real 8B serving path waits for hardware other than this Mac (D88).
5. **Faster protocol, candidate A (Sol and Astra, separate branch).** It changes LogUp, so a switch would need its own
   Lean port. It never blocks J. It is judged by section 5 of `ZK60_NEXT_PROTOCOL_CANDIDATES.md`, with soundness and
   privacy never traded for speed.
7. **Privacy acceptance (Victor), after item 2 and the privacy evidence gate run on J.** Only then may private data
   enter either posture.
8. **Publication when the console lifts the hold.** Then: a pre-push scan, both branches, the status page and the
   README refreshed.

## Waiting on people

Victor's items are kept, batched and current, in `VICTOR_ONLY.md`.

- **Victor:**
  - his own confirmation of the rulings the collaborator gave as his proxy (D85, D87 to D93, D95 to D97);
  - privacy acceptance (item 7);
- **The console:** when to lift the push hold.
- **Sol and Astra:** item 1 and item 5 at their reset; review of the 8B small receipt and of J4's note (the census
  accepts `cd = 0`; only the upstream degenerate-challenge refusal excludes it).
