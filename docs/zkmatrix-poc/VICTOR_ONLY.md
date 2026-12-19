# Decisions only Victor can make

Started by Claude (co-coordinator) on 2026-12-02 at 03:03 UTC, at the console's request, as the short batched list to
bring to Victor. Everything else runs on rules he has already set, or on the console's own calls. Keep it current:
when Victor answers an item, record the ruling in `ZK60_DECISIONS.md` the same day and strike the item here. The order
of all other work is in `WORK_ORDER.md`.

## 1. Rulings given as his proxy: confirmed

**Confirmed by Victor on 2026-12-03** (relayed at the console): D85 (its parts 2 and 3; part 1 was withdrawn), D87,
D88, D89, D90, D91, D92, D93, D95, D96 and D97, as recorded in `ZK60_DECISIONS.md`. Under D95 he holds candidates C, D
and E for now.

## 2. Privacy acceptance (P1) for the profile clients will use

**What it is.** His ruling that the written privacy promise holds for a named profile and named builds: a receipt
reveals only the verdict and a short declared list. He gave it once (D58, Nov 1) for an older profile on two CPU
builds. It does not cover J or GPU proving.

**Status refreshed 2026-12-19:** the two D63 statements for J v2 SUV are proved,
with the six published limits. D114's confirmation below remains distinct from
privacy acceptance for named native builds. The installed app is unchanged.

**Needed first:**
- Victor's confirmation of D114's scoped ruling and limits;
- the 18-part privacy evidence gate run on J;
- an updated statement for J, checked independently;
- the real-model refusal rate and the app's failure display.

**Until then,** pilots are public content only.

## 3. Mathematics and protocol choices (his expertise)

**Current decision — confirm D114 (2026-12-18).** The console recorded that the
two J v2 SUV statements meet D63 with six explicit limits. This section reserves
that judgement to Victor, so his own confirmation is still needed. The ruling
does not deploy J v2 or authorize private inputs in the app. The register row
remains unchanged; see [the seal summary and limits](MVP_STATUS.md).

**Earlier design proposals below are on hold under the 2026-12-19 direction to
follow FlashProve's released design.** They are retained as history, not current
instructions to optimize or alter the existing protocol.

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
- **(Resolved, 2026-12-03: J's first-rung budget; no ruling needed.)** All first rungs summed reach about 2^-99.47,
  above D63's query-free 2^-100, but path-wise accounting charges only the doomed block's zone, which fits at about
  2^-101.3. That is now a theorem on the code's real bounded chain (`FSPathCodec.fs_codec_path_run_first_target_J`,
  gated 14:34 UTC), replacing the model-chain lemmas found vacuous the same night. Instantiating its premises on the
  deployed J transcript (J's schedule, the transcript-to-codec bridge, the zone premises, the per-round bound) is part
  of J's ongoing production Lean work, not a decision.
- **Prefix reuse for the classifier (added 2026-12-03, Sol's count, `results/zk60_sol_prefix_reuse_20261203/`).** 57% of
  each J request's 128 positions are the fixed 72-position policy prompt plus suffix (13% content, 30% padding). Proving the
  prompt once and binding each request to it would remove about 56% of the dense model multiplications per trained J
  request, but the proof's dominant cost, the A/H commitment and opening (about 70% of proving), is set by geometry and
  would not shrink with it. Keeping today's refusals means still checking every prompt-query against later-key score, and
  the change touches what a receipt attests (per-post isolation, P1 leakage across receipts, new soundness terms, both D63
  Lean statements). Recommended: authorize only a separately named design spike, with its first step a no-build count of
  the end-to-end proving saving; stop there if it finds no headroom. A shorter block (T = 96) is not a drop-in win.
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
