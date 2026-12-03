# Decisions only Victor can make

Started by Claude (co-coordinator) on 2026-12-02 at 03:03 UTC, at the console's request, as the short batched list to
bring to Victor. Everything else runs on rules he has already set, or on the console's own calls. Keep it current:
when Victor answers an item, record the ruling in `ZK60_DECISIONS.md` the same day and strike the item here. The order
of all other work is in `WORK_ORDER.md`.

## 1. Confirm or change the rulings given as his proxy

The collaborator filling in for Victor gave these. Each is in force and being acted on, but marked "Victor's own
confirmation pending" in `ZK60_DECISIONS.md`. One answer per line is enough: confirm, or change.

| Ruling | In one line | State today |
|---|---|---|
| D85 | Small receipt: no large generated data published; the two Lean statements come next | conditions met; Lean for J under way |
| D87 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D88 | The 8B speed changes go into a real 8B serving path, later, not on the M3 Ultra | not started (needs other hardware) |
| D89 | Small receipt next: the GPU offload of batch 4, then a denser first fold or narrower first stage | for Sol and Astra at their reset |
| D90 | Build the 8B small receipt | built: 38.4 MB a request against 818.7 MB |
| D91 | Merge the 8B speed bundle | merged, switches off by default |
| D92 | Independent CPU checks may run in parallel under the guard | guard change not yet made |
| D93 | Servers recover in-process from an internal crash and quarantine the failing path | for the service, not yet built |
| D95 | Explore the faster protocol, candidate A then B, on its own branch, never trading soundness or privacy for speed | for Sol and Astra at their reset |
| D96 | The checker skips a repeated check on a pinned, unmodifiable block | built; 17% faster checking; audited |
| D97 | Write the GPU kernels once with CubeCL, so one source serves Apple and NVIDIA | part 1 passed on Apple; NVIDIA test open |

## 2. Privacy acceptance (P1) for the profile clients will use

**What it is.** His ruling that the written privacy promise holds for a named profile and named builds: a receipt
reveals only the verdict and a short declared list. He gave it once (D58, Nov 1) for an older profile on two CPU
builds. It does not cover J or GPU proving.

**Needed first:**
- the two Lean statements for J (in progress, estimated 4 to 6 weeks);
- the 18-part privacy evidence gate run on J;
- an updated statement for J, checked independently;
- the real-model refusal rate and the app's failure display.

**Until then,** pilots are public content only.

## 3. Mathematics and protocol choices (his expertise)

- **The next small-receipt protocol step (D89, step 2).** A denser first fold or a narrower first stage changes the
  first level of J's tower. Sol designs it. Victor judges it, because it changes the protocol and the Lean work
  waits on it.
- **The faster-protocol line (D80).**
  - Accept the "clearly superior" test in section 5 of `ZK60_NEXT_PROTOCOL_CANDIDATES.md`. Recommended: accept it,
    with x1.5 on speed as the bar.
  - Later: whether a candidate replaces the current protocol.
- **Whether a profile's Lean statements meet the production rule (D63).** Each is proved about a Lean model, with
  listed limits (README, "Formal verification"). Whether that meets the rule is his ruling, profile by profile, first
  for W16R2 and later for J.
- **(Resolved without a ruling, 2026-12-03: J's first-rung budget.)** All first rungs summed reach about 2^-99.47,
  above D63's query-free 2^-100, but Antigravity's Audit M (source reading, 03:24 UTC) found that D66(4)'s path-wise
  accounting charges only the doomed block's zone (a maximum over hand-off paths, as W16R2 already uses), and one
  block's zone fits at about 2^-101.3. What remains is a Lean proof step, not a ruling. It returns here only if that
  proof fails.
- **The joint endpoint for the 8B small receipt** (research ticks 85, 87, 89): one commitment for the input and output
  ends. It needs no change to the commitment scheme, but it is a protocol change with its own geometry and Lean. Build
  it or not.

## 4. Accounts, money and hardware

- **An NVIDIA machine for the CUDA test** (D97 part 2): the RTX 5090 box when it is up, or an hour or two on a rented
  cloud GPU, which needs his account.
- **Hardware for the real 8B serving path** (D88).

## Not on this list (the console decides)

- When to lift the push hold.
- Day-to-day order of work.
