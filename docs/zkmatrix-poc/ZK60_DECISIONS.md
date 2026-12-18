# ZK60 decisions register — the rulings that govern the proof project

**Read this before claiming any security or privacy property, and record every
new ruling here the day it is made.** One entry per decision: what was
decided, by whom, why, what it means day to day, and what would reopen it.
Entries are never deleted; a reversed decision gets a new entry that points
back. Keep this file short enough to read in five minutes.

## At a glance

**2026-09-26 performance direction, clarified by Victor in this session:**
continue the PoC and background researcher toward an **8B-parameter
forward-pass proof at >=50 proved tokens/s on an RTX 5090 or another high-end
GPU**. More tokens are explicitly acceptable to amortize initialization and
initial prefill. The earlier same-day 512-token / <=10.24-second interpretation
is a reference fixture, not an acceptance restriction. Sustained throughput
takes priority over the former five-second latency objective. Report startup,
workload shape, warm and total-workload rates, proof latency and verification;
count only positions covered by verified complete-stack proofs.
[Current workload and clock rules](ZK60_THROUGHPUT_TARGET.md). D1's privacy
scope and D13's block-only MVP boundary stand; no pending security/privacy
proposal is accepted by this performance direction. No speed result is claimed.

| ID | Decision | Status | Date | Decided by |
|---|---|---|---|---|
| D1 | Privacy scope: P1 hides inputs, outputs, activations (weights may be public); P3 also hides weights | **standing** | 2026-09-09 | Victor |
| D2 | Two lines: a zkVM intermediate delivers the first complete private tiny block; the custom-PCS line remains the route to the throughput target | **standing** | 2026-09-17 | Victor |
| D3 | Security level for the zkVM intermediate: about 97 bits conjectured soundness accepted, as a recorded deviation from the 128-bit target | **accepted** | 2026-09-18 | Victor |
| D4 | Groth16 trusted setup accepted for soundness of the zkVM intermediate's public artifact | **accepted** | 2026-09-18 | Victor |
| D5 | Public receipt kind: Groth16 only; composite never public; succinct is experimental evidence only | **decided (security review)** | 2026-09-18 | Fable disposition + Codex source review |
| D6 | Groth16 proving path on this box: native tools extracted from the official prover image, digests pinned (Docker absent) | **in progress** | 2026-09-18 | Codex (implementation) |
| D7 | New endpoint and weight identity profile for the zkVM route (salted SHA-256 commitments in a fixed journal; old PCS roots not compatible) | **accepted as the P1 statement of the zkVM line, with three recorded qualifiers**; the model approval record is still to be written | 2026-09-19 | Victor (Telegram 11:50); Codex implemented |
| D8 | Custom line, caller-fixed endpoint roots: obligation stands; the "two programmed points" closure is retracted for roots with any prior public opening | **corrected** | 2026-09-18 | Codex review; accepted by the security owner |
| D9 | Reduction-bias term of the prover's mask and pad draws on the custom line (about 2^-75 at the tiny shape, 2^-72 at 8B): accept as stated, or re-freeze fixtures with rejection sampling | **accepted as stated** | 2026-09-19 | Victor (Telegram 11:50) |
| D10 | Compact-PCS proof-size lever on the custom line (95–98 bits instead of 106) | **declined: keep the Ligero-class commitment** (the "free Merkle cap" first recorded beside this ruling is worth about 1% here, not 29% — corrected the same day) | 2026-09-19 | Victor (Telegram 11:50, phrased as a question and confirmed back to him) |
| D11 | D8's proposed reduction to empty history is not established by a consuming owner; prior authentication/hash history remains in scope | **technical correction** | 2026-09-18 | Codex native reproduction and independent review |
| D12 | Composed private block on the custom line: one proof, one transcript, two external endpoints; no commitment opened twice; hidden intermediates never get a shared caller-fixed endpoint; the second norm's int8 range proof is mandatory | **construction rule (restrictive; not a privacy acceptance)** | 2026-09-19 | Security owner (Fable), from the composition gap inventory |
| D13 | What the first MVP must prove: the hidden transformer blocks are enough; generating a token (embedding, final norm, head, token selection) is the next milestone | **decided** | 2026-09-19 | Victor (Telegram 11:50) |
| D14 | Commission a costed design memo for the fewer-hashed-bytes speed lever (encoding rate 1/2 and/or a 31–32-bit field). Paper only: building it would move every frozen digest and the soundness accounting, and stays a separate ruling | **memo commissioned** | 2026-09-19 | Victor (Telegram 11:50) |
| D15 | The custom line's "106 bits" is a per-opening figure; the projected whole 8B proof is about 94 bits. Every model-scale security statement quotes the whole-proof figure | **technical clarification**; the whole-proof target itself is a ruling still to be put to Victor | 2026-09-19 | Security owner (Fable), from `ZK60_FABLE_SECURITY_OBLIGATIONS.md` §5 and the D14 memo |
| D16 | Before the private block's norm is widened toward real-model widths, its denominator and the two isqrt witnesses keep a direct byte-limb range pin sized to the new maximum, at most four limbs each, with an exact remainder window | **construction rule (precondition for widening; soundness)** | 2026-09-19 | Security owner (Fable), from the norm range lane |
| D17 | Hiding endpoints beyond the tiny shape: the whole hidden plane is bound at every width (the batched multi-block seam, unconditional); the tiny private-IO path stays byte-frozen and new entry points are additive; a feed-forward-only private pass is a cost vehicle, never P1 | **construction rule (soundness) and a naming rule** | 2026-09-19 | Security owner (Fable), from the endpoints-at-scale draft and its independent check |
| D18 | Who fixes the commitment to a hidden input: **the prover, at proof time, for the first MVP** (what is built). A third party sealing an input in advance is a **recorded todo and the expected end state** — it needs a sealed handle that is not a polynomial-commitment root and a hashing gadget inside the proof (about +13% on the private pass [COUNTED, untested]; not built) | **decided: A now, B as a todo** | 2026-09-19 | Victor (Telegram 22:15) |
| D12a | Amendment to D12 for a private RUN of several blocks: a run is **one transcript end to end** with two external endpoints **for the run**, sealed by the prover (D18); each internal boundary plane is a hidden intermediate on **one prover-generated boundary commitment**, claimed by the two adjacent blocks, **one reserved pair per claim site, opened exactly once**, its row count **derived** as data + 2·sites + 2 (a single proximity row discloses 1 and the claim audit does not catch it); all five items of D12 carry over (no commitment opened twice; the second norm's int8 range proof holds at both ends of every boundary; **a boundary's scale is one field shared by both blocks, and the run absorbs one calibration identity**). Still forbidden: joining two finished runs (needs D18's option B **and** D8/D11 discharged); a boundary commitment fixed by anyone but the prover. Soundness of a twelve-block run at the 125M geometry about 2^-97.5 by the project's accounting — acceptance of that level is Victor's, pending | **construction rule (restrictive; not a privacy acceptance); paper only, nothing built** *[2026-09-23: "paper only, nothing built" is stale since the same day — the run was built on lane `zk60-private-block-125m` (stage 12) and measured: runs of 2, 3 and 12 blocks at the development rung verify from their segments; at the 125M shape a two-block run and a twelve-block run (484,100,736 B, 2026-09-20 11:22; dense witness after the S19-F1 repair 484,107,456 B, `m125-run-l12-dense.log`, 2026-09-20 21:01); the boundary geometry is derived in `boundary.rs` and any other refused (M-1, finding U-1); a boundary scale disagreement does not construct and a foreign calibration is rejected (M-4). The rule itself is unchanged; the lane is not yet integrated, and nothing here is a privacy acceptance — evidence: `ZK60_PRIVATE_RUN_MULTI_BLOCK_DISPOSITION.md` §2a, §2b; `ZK60_SHAPED_PRIVACY_PATH_STATUS.md` §4 row 16]* | 2026-09-20 | Security owner (Fable), from the multi-block design and its independent check (`ZK60_PRIVATE_RUN_MULTI_BLOCK_DISPOSITION.md`) |
| D12b | Three construction rules for a private RUN, from the check of its composition argument. **(1) A run directory is publishable only if it contains the run statement, which is written only after the whole run has verified**; a directory without it is never transmitted and is removed by whoever launched the run; the refusal reason — which names the refusing stage, a function of the hidden input, because a run builds each block's witness inside its stage loop — is never shown to anyone not entitled to the input (rule M-9, an application of D21). "Admissible hidden input" is a joint condition on all stages. **(2) One randomness generator per run is accepted as built**, never cloned, forked or serialised, with the run's hidden input fixed before the first segment. **(3) Interior boundary scales are constants of the approved calibration**: a run refuses any other, so they are bound through the calibration identity it absorbs (before this they were bound by nothing; no proof byte moves) | **construction rules (restrictive; not a privacy acceptance)**; (3) to be built on the lane *[2026-09-23: (3) is built — lane stage 21 item 3 (`71c6509`, 2026-09-20 20:16): `RunStatement::new` refuses any interior scale pair other than the approved calibration's, failing-first recorded, and a test pins the run header's binding, boundary digests and parameter line byte-identical before and after (no absorb added, no proof byte moved). (1) is still a rule plus a test-only writer: `prove_run` has no production caller (ruling H-2; "the run layer is still dead code in release", lane stage 44). Lane not yet integrated — evidence: lane ledger `ZK60_BLOCK125M_LANE_PROGRESS.md` stages 21 and 44; `ZK60_SHAPED_PRIVACY_PATH_STATUS.md` §4 row 17]* | 2026-09-20 17:58 | Security owner (Fable); `ZK60_JOINT_LAW_COMPOSITION_RUN_DISPOSITION.md` |
| D19 | The hash functions are modelled as random oracles, in Fiat–Shamir and in the Merkle layer; the untagged shared BLAKE3 domain recorded as a deviation for the toy profile (challenges are 47-byte queries, a length nothing else uses; residual about 2^-241 — first written as 2^-243, corrected 2026-09-20 04:11 by an independent recount) and a separating tag added in new profiles | **ACCEPTED** | 2026-09-20 13:45 | Victor (console: "Yes on D19 D20 and D21"); one-pager `ZK60_RULINGS_FOR_VICTOR_PRIVACY.md` |
| D19a | How D19's tag is built, and one fixture outside it. **The tag is BLAKE3's keyed mode**: four public keys per profile (Fiat–Shamir transcript, column digest, salted Merkle leaf, Merkle inner node), each derived from the profile string; the verifier derives them from the profile it trusts, never from a receipt; a profile is either wholly on the legacy rule or wholly tagged, never a mixture. **In the model of D19 this reads the random oracle as a family of independent random functions indexed by BLAKE3's mode and key** (distinct profiles share a key only with negligible probability). Tagged: the generalised development rung, the 125M block, the multi-block run (a run uses its shape's keys and is separated from a single-block proof by its own domain string, absorbed first under the transcript key). **Built and reviewed 2026-09-20 15:50** (lane `zk60-private-block-125m` at `9ded619`; additions only in the shared files but for four transcript lines that are the identical call under the legacy rule). Never tagged: the toy (frozen; D22 rests on its bytes). **Outside the obligation, by name: the frozen-seam development rung** — its endpoint is committed inside a frozen file, so it keeps the legacy rule as a whole; it is a stepping-stone fixture, never a deliverable, and **may not appear in any privacy statement**. A tagged commitment declines the GPU hasher until a keyed device path exists — a temporary CPU fallback, not a performance result | **construction ruling under D19 (not a privacy acceptance)** | 2026-09-20 15:01 | Security owner (Fable), after the integrator's review; `ZK60_D19_HASH_TAG_DISPOSITION.md` |
| D19b | **The model behind the tag of D19a — proposed, for Victor.** D19a reads D19's random oracle as a family of independent random functions, one per BLAKE3 mode **and key**. Corrections to D19a's own text (2026-09-21 01:12): that is **not** "BLAKE3's own design claim" — the designers' claim separates the three *modes*, whereas the salted-leaf and inner-node functions are the *same* mode under different **published** keys; and the randomness generator is **not** keyed (only its key derivation is; its stream is unkeyed BLAKE3 over key and counter). The honest model is that **BLAKE3's compression function is ideal, also when the adversary knows and chooses the chaining value it starts from** — the assumption under which BLAKE3 is shown to behave as a random function at all, but stronger than D19 as it was put to Victor. Nothing accepted rests on it (no tagged profile has a privacy statement; D22 is the untagged toy), and nothing measurable changes: the tag removes two terms of about 2^-241 and 2^-485 and adds a key-collision term of about 2^-251, zero for the keys that exist, by test. Recorded alternative: a one-byte prefix per domain under the single unkeyed function — inside D19 exactly, about half a percent of hashing, and a redo of the tag stage | **ACCEPTED by Victor 2026-10-17 19:28 UTC** ("all recommendations yes", in the Claude console, answering the sheet `ZK60_RULINGS_FOR_VICTOR_20261017.md`; the same answer came by Telegram at 19:24); proposed text unchanged | 2026-09-21 01:12 | Security owner (Fable), from the independent check of the run's hash-layer argument; `ZK60_HASH_LAYER_AND_FS_LIFT_RUN_DISPOSITION.md` ruling H-4 |
| D20 | Timing, memory and power are out of scope for the first MVP; **refusals are NOT** — they stay inside the privacy argument (challenge-only, about 2^-62; one of eighteen classes is input-dependent at about 2^-112 and is carried as a named residual) | **ACCEPTED** | 2026-09-20 13:45 | Victor (console); same one-pager |
| D21 | Rejected receipts are never transmitted, and retained capture bundles count as publishing: nothing computed from a hidden input may be added to them; a refusal reason is never shown to anyone not entitled to the input | **ACCEPTED** | 2026-09-20 13:45 | Victor (console); same one-pager |
| D22 | **Privacy accepted for ONE artifact: the toy private-block profile `hashline-zk-mr1/private-block-t32-poc/1`** (one block, 32 tokens, width 16, public synthetic weights, the prover sealing its own endpoints per D18): in the random-oracle model (D19), under the named generator assumption, an accepted receipt's view is within about 2^-77.7 per proof of one that does not depend on the hidden input, output or activations; refusal is challenge-only up to 2^-112; timing, memory and power out of scope (D20); operating rules of D21. **It is an argument each of whose steps survived one independent attack, not a proof re-derived by the security owner; it lapses for any code that changes one of its seven conditions. It covers NOTHING else: not the development rung, not the 125M block, not any multi-block run, not real weights, not sealing in advance (D8 and D11 untouched), not soundness**. *Scope said more exactly on 2026-09-21 03:23: it covers the profile on the **CPU path** — at this untagged profile a GPU-feature build with the accelerator enabled hashes columns with two hand-written CUDA kernels and moves blinding material to device memory, and that configuration is not covered until it has been read; and "the generator" means the proof's three generators jointly, separate operating-system entropy reads being assumed independent. On 2026-09-20 22:06 it was re-read against the integrator's merged code (`4751b93`) and its source pins extended to all 29 files on its path. On 2026-09-21 10:44 the refusal clause was sharpened, number unchanged (statement §9 item 10; ruling V-3 of `ZK60_BLOCK125M_S28_DISPOSITION.md`): for every admitted witness, WHETHER an attempt is refused for a zero lookup denominator is a function of the public challenges and the three public tables alone, because the prover inverts each whole table on every attempt; only which of two lines returns first depends on the hidden input, with the identical message and no absorb or draw between them — so "up to 2^-112" is an over-estimate kept as it is; the unqualified form of that sentence (for ANY witness) is false and is not claimed. On 2026-09-22 10:20 the gates were replayed on a capture of a receipt produced by the merged tree's own binary at `4751b93` (delivered by the integrator): 132 of 132 source pins equal, no figure of record moved, all ten controls fire — the statement now rests on the merged tree's proofs as well as the old tree's; scope unchanged* | **accepted by the security owner, within the model Victor accepted the same day** | 2026-09-20 13:46 | Security owner (Fable); statement `ZK60_PRIVACY_STATEMENT_TOY_PROFILE.md` |
| D23 | **An accepted receipt's endpoint roots are never registered, republished or referred to by a later artifact — proposed, for Victor.** The privacy case's hypothesis O-2 / ask R-9 (`ZK60_PRIVACY_CASE_FIRST_MVP.md` §1.2 item 1, §5.2, l.1633, l.1801): the moment a later artifact refers to an accepted receipt's two endpoint roots (e.g. chains its output root into another proof, or records it in a registry), the D8/D11 question applies and D22 no longer covers that receipt. It was never put to Victor nor listed in D22's statement; found 2026-09-23 by `ZK60_BLINDING_LAW_GR4_TOY_READING.md`. The security owner carries it as a stated hypothesis of the toy statement (§6) from 2026-09-23 16:52; the argument and its figures are unchanged. Constrains operations, so it is Victor's | **ACCEPTED by Victor 2026-10-17 19:28 UTC** ("all recommendations yes", in the Claude console, answering the sheet `ZK60_RULINGS_FOR_VICTOR_20261017.md`; the same answer came by Telegram at 19:24); proposed text unchanged | 2026-09-23 16:52 | Security owner (Opus 5.5 session continuing the Fable lane); one-pager `ZK60_RULINGS_FOR_VICTOR_PRIVACY.md` |
| D24 | **Norm precision per profile instead of a fifth remainder limb — proposed 2026-10-17.** New trained profiles lower `NORM_TN` (10 at width 2048, 9 at width 4096) and scale the norm multiplier with it, so the exact remainder window stays at most 32 bits (four byte limbs, D16 rule 4); `D_max` for new profiles counts int16 -32768 and the profile's epsilon; old profiles stay byte-frozen | **ACCEPTED 2026-10-17 (security-owner lane, after two independent review rounds): norm rule, per-profile shifts, trained profile and loader; conditions R2-a/R2-b being fixed; round 3 (18:36 UTC) accepted the Llama-3-8B profile changes on soundness, verifier-DoS finding r3_6 open; not a privacy acceptance** | 2026-10-17 | Claude (security-owner lane) |
| D25 | **Proving the next token (D13's next milestone): eight product rulings T1–T8.** T1 one hidden next token per run first (mode i), a whole greedy continuation in one pass later (mode ii); T2 the prompt length stays hidden in mode (i) and is sealed inside the input endpoint so the owner can check it (needs the security-owner ruling R9 on the two-site endpoint geometry); T3 ties go to the lowest token id (numpy first maximum); T4 (amended 2026-10-17 20:21 UTC, option (b)) the integer head uses per-row int8 scales with 12-bit integer multipliers, and is accepted if its token equals the float head's on the same stack output at every held-out position where the float head's top-2 margin is >= 0.3 logits (measured 100%; overall 98.9%; every miss a float near-tie) — the original >= 99% overall threshold was missed (98.45% per-tensor, 98.91% per-row; `results/zk60_token_io_fidelity_20261017/REPORT.md`) and the 16-bit final-norm alternative (99.57%) was declined; T5 the verifier never sees the token: the prover hands the owner the token and the endpoint opening privately and the owner checks it against the receipt (rests on D21 and D23); T6 repeated one-token runs are not a proved token stream and every claim says so; T7 the receipt names the embedding and head by export digest, not proved to come from the checkpoint (as for the blocks under D24); T8 the proof forces the BOS token at position 0. Design `results/zk60_token_io_design_20261017/DESIGN.md`, adversarial check `.../check/CHECK.md` (core sound; binding changes B-1..B-3 folded in before rung R1) | **ACCEPTED by Victor 2026-10-17 19:28 UTC** ("all recommendations yes", Claude console); T4's threshold is applied to the fidelity measurement in `results/zk60_token_io_fidelity_20261017/`; nothing is built yet; not a privacy acceptance | 2026-10-17 | Victor, on the coordinating Claude session's sheet |
| D26 | **The two-site input token endpoint (R9; token-I/O run profiles only).** For a token-I/O run that hides the prompt length (D25 T2) or proves a greedy continuation (mode ii), the external input token endpoint is a hiding commitment with **two claim sites**: derived geometry `rows = data + 2·2 + 2`, row width 2^8, rate 1/8 (2^-106.25 per opening), its own spec type and digest domain, any other row count refused by name; prover-sealed (D18), root never referred to later (D23); claimed exactly twice — stage IN's IO-in on half 0 (public half bit 0) and stage OUT's IO-s on half 1 (`s = e_{P−1}`; SHIFT in mode ii) at public half bit 1 — each with its own reserved pair and each IO slot over its whole half with the public support factor; **opened exactly once after stage OUT and `B_out`**, the verifier refusing any other place, claim count or second opening; variant (public row / P / F), geometry and opening place fixed by the run statement, never by a segment; the owner re-encodes at the derived geometry and checks the root, the profile's BOS, the prompt, pad ids, zero pad words and `s = e_{P−1}`. **Variant P adopted; F (selector in the output endpoint) the recorded fallback; C not adopted.** Conditions C-a..C-e of the second check bind. Design fixes N-1 (the BOS clause gets its own fresh challenge drawn after `A_in`), N-2 (BOS id a per-profile statement constant in [0, V)) and N-3 (every batched clause has a fresh challenge) are part of building to this rule | **construction rule (security owner); not a privacy acceptance** — the D17 rule-3 joint-view gate (G-6/G-7) on captured receipts at both geometries is owed before any figure from a hidden-length or mode-(ii) receipt is quoted | 2026-10-17 19:50 | Claude (coordinating session as security owner), on the design `results/zk60_token_io_design_20261017/DESIGN.md` §8 and two independent adversarial passes (`check/CHECK.md`, `check/CHECK2.md` §4) |
| D27 | **The custom line's soundness target (question G.0-2).** The target is stated **per run at a named workload** (today Llama-3-8B, T = 512) as a whole-run union bound, with the forger-work-per-attempt reading quoted beside it. **MVP: about 95 bits whole-run (derived lookup bound, D15 note of 20:10; about 99.7 bits as work per attempt) is accepted as a recorded deviation**, next to the zkVM line's 97 conjectured (D3); **next milestone: 100 bits whole-run**, preferably through LogUp-GKR with a 256-bit lookup challenge (otherwise lookup repetition at about −33% throughput); **product: 128**. Throughput is not traded for bits at the MVP; near-free levers (more column checks) may be taken when convenient. Victor's reasoning: throughput matters more for applications than making the protocol "ridiculously unbeatable"; at about 95 bits a forgery needs about a million A100s for about 8,700 years or the whole Bitcoin network for about a year (generous one-hash-per-try estimate) | **ACCEPTED by Victor 2026-10-17 20:21 UTC** ("G.0-2 yes", Claude console); memo `results/zk60_soundness_recount_20261017/MEMO_G02.md`, lookup-bound check `.../check_logup/CHECK.md`; every security statement quotes the whole-run figure with its workload. **Direction added by Victor 20:22 UTC: proofs must eventually be selectable at different security standards for more critical applications.** Consequences: the security tier (e.g. MVP ~95, 100, 128 whole-run at the named workload) is a profile parameter bound into the run statement, with its derived whole-run figure; the verifier takes a minimum tier as policy and refuses receipts below it; the tier levers (column checks Q, lookup challenge field or repetition, proximity vectors) stay profile parameters, never hard-coded constants, in new code (token I/O included). Building more than the MVP tier is post-MVP work | 2026-10-17 | Victor, on the coordinating Claude session's sheet |
| D28 | **CS-2 and CS-5 are not needed at the trained profiles.** The 125M lane's refusal rulings CS-2 and CS-5 guard against shapes whose arithmetic windows could be set loosely; at the trained profiles every window is derived and checked exactly at construction (`shape.rs` ~1196-1200, ~1238-1246; `layout.rs` ~1080-1082) and the width is capped at 4096, so neither ruling adds a refusal the trained door does not already make. The trained privacy statement records them as unnecessary on these code facts | **construction reading (security owner); not a privacy acceptance** — reopen if a trained profile ever admits a declared (not derived) window or a width above 4096 | 2026-10-19 09:31 | Claude (coordinating session as security owner), on the privacy review (`results/zk60_privacy_review_trained_t32_20261017/REVIEW.md` P-13, `REVIEW2.md`) and the native tree |
| D29 | **The refusal census is a completeness item, not a condition of the trained privacy statement.** Since native R6 the honest prover runs the CS-3 lookup-miss refusal on every sealed witness in the sealing pass, before the run header exists (review r6, N-r5-a), so every refusal the trained door or the witness builder can make happens before anything is published (H-1 by code). Under D20/D21 a refused input publishes nothing; how often honest inputs are refused (GN-1/GS-14) is therefore a completeness and usability measurement, still owed, but it no longer bounds the privacy sentence | **reading (security owner); not a privacy acceptance** — reopen if any refusal can occur after the run header | 2026-10-19 09:31 | Claude (coordinating session as security owner), on `REVIEW2.md` Q-7 and `results/zk60_d24_review_20261017/R6_VERDICT.md` |
| D30 | **DD, the per-row division dictionary, admitted into the Llama-3-8B T512 profile specification.** Each attention row gets `cap` committed slots (key = row id or row Sum, public e from sorted({0} ∪ exp outputs), P_dict = floor(e·2^F_P/Sum) proved by the existing exact-division relation with byte-limb windows); each score entry does one tuple lookup into its row's slots instead of carrying its own division limbs. Bit-exact; −20.8% committed elements, −28.2% byte lookups, −20.1% zero-check work at 8B T512 [COUNTED]; supersedes EXR; FN stays a fallback. Conditions (binding): (1) every dictionary position is a valid tuple — division clauses and limb lookups at every slot of a true row with no usage gate, pads (key, 0, 0) and pad-zero limbs, multiplicities and helpers never gated; (2) tuples and multiplicities committed in `A` before β, γ, α, a distinct tag and β² for P; (3) the table helper in the single value-0 sum claim with sign −1, every dictionary plane opened only at its own reserved site, no virtual claim, P-3 unchanged; (4) the prover inverts every dictionary slot on every attempt, and the refusal residual 2·L·(768 + rows·cap)/p² (~2^-103 per 32-block run) replaces D22 §9 item 10's challenge-only sentence for this profile; (5) lookup term (N + 2303 + 4·rows·cap)/|F| per block, P's range accepted as range-by-membership in D16 rule 5's audit; (6) a profile whose exp tables need more than `cap` slots is refused at the trained door by name before any header; plus binding changes B-1..B-8 of the check | **construction rule (security owner); paper only, nothing built; not a privacy acceptance** — before any DD receipt is called sound or private: an independent soundness review of the written relations, the rank lemma / NL-1 / gate blinding and joint passes on captures of the new profile, and the calibration lane confirming the column count ≤ cap at T512 (the B6 e_s 0 candidate would force cap 64). Lapses on any unconstrained position, multiplicities moved after α, the helper leaving the sum claim, or cap exceeded without a refusal | 2026-10-19 09:53 | Claude (coordinating session as security owner), on the proposal (`results/zk60_gpt_nonlinear_review_20261018/REVIEW.md` round 2, from Victor's shared GPT conversation "Optimize Lookup Table Size") and its adversarial check (`.../dd_check/CHECK.md`) |
| D31 | **pg_rot1's identical lookup pairs are kept, as read; the declared class is not restricted.** At the trained TinyLlama export pg_rot1 four lookup pairs coincide (F RGL, Q RQL, Kv RKL, RVL), each landing in one paired LogUp helper whose relation has two equal denominators (H[19], H[26], H[28], H[39]). G-7 read them at the trained export: no duplicated H plane, no repeated terminal coordinate, no two equal published values in any capture; NL-1 S0–S5 pass; terminal surjection A 36/36 disclosed 0, H 8/9 with the LogUp sum claim disclosing exactly the declared 2, endpoints and boundary 0. Soundness of a paired helper with equal members is the LogUp check's counted case. Restricting the class to sh <= 7 (no such pairs) would discard the evidence of record for no measured gain | **reading (security owner); not a privacy acceptance** — reopen if a capture ever shows a duplicated plane, a repeated terminal coordinate or equal published values from these pairs | 2026-10-19 10:29 | Claude (coordinating session as security owner), on the gate's G-7 (`results/zk60_gate_tinyllama_20261017/g7/`) |
| D32 | **Fidelity target: no performance degradation versus the float model.** The proved integer model must score essentially the same as the original float model on task performance (held-out perplexity and downstream benchmarks); token-by-token agreement with the float model is a diagnostic, not the target. Today's gap: held-out perplexity 9.72 -> 15.48 at Llama-3-8B T128 (export b7) and 12.67 -> 15.80 at TinyLlama-1.1B T128; the exact metric set and the numeric "no degradation" threshold are proposed by the fidelity lane for Victor to confirm. Weight-side calibration (rounding, scale folding, rotations, calibration data) costs the proof nothing because weights are public and fixed; profile changes are costed against the speed plan | **ACCEPTED by Victor 2026-10-19 11:30 UTC** (Claude console: "fidelity target: no performance degredation versus float"; also stated by Telegram at 11:28 UTC). **Threshold RULED by Victor 2026-10-19 ~17:00 UTC** (Claude console: "fidelity target: ppl <= 1.01, LAMBADA >= 99%, no refusals"): held-out perplexity of the integer model at most **1.01x** the float model's (on the fidelity lane's held-out sets, FineWeb and WikiText); LAMBADA accuracy at least **99%** of the float model's; **zero** refusals on the evaluation sets. The threshold is on the point estimates; confidence intervals are reported beside them (the proposal's extra "upper CI <= 1.02" clause was not part of the ruling). **Threshold AMENDED by Victor 2026-10-21 ~00:19 UTC** (Claude console: "As far as fidelity goes, 1-2% is acceptable so I'd say let's fix the refusals and proceed with the current fidelity"): a 1–2% degradation is acceptable — recorded as held-out perplexity **≤ 1.02x** float (FineWeb and WikiText) and, by the same reading, LAMBADA **≥ 98%** of float [the coordinating session's reading of "1-2%" for LAMBADA, to be corrected if Victor meant otherwise]; **zero refusals stays** ("fix the refusals"). "Proceed with the current fidelity" is read as: stop chasing the 1.01 bar, lock in the level now reached, and take the **cheapest** accuracy stack that meets ≤ 1.02 with zero refusals at both models (measured candidates: 8B LOW 1.021 / 1.010 at about +22% committed, 8B HIGH 1.0045 / 1.0034 at about +29%; cheaper subsets to be checked), then build it as a new profile (soundness review and privacy gate before any claim) | 2026-10-19; amended 2026-10-21 | Victor |
| D33 | **Privacy accepted for ONE artifact: an accepted, bound run of the trained TinyLlama-1.1B T32 profile** (`hashline-zk-mr1/private-run-tinyllama-1.1b-t32-trained-statement/1`, calibration `pg_rot1_export_T32` profile.json `b25ba5f5…`, L = 1, 2 and 22, the CPU binary `e51cc6a4…` built from native R7 tree `36a8aed1…` with its 46 pins): in the random-oracle model for BLAKE3 read per D19b, under the generator assumption E-1 / X-1, an accepted run's view is within about **2^-74.8 / 2^-73.8 / 2^-70.4** per run (L = 1 / 2 / 22) of one that does not depend on the hidden run input, output, activations or internal boundary planes, for every admissible input; the refusal fact is challenge-only up to 2^-117.4 / 2^-116.4 / 2^-113.0. In plain words: someone checking a proof of the 22-layer TinyLlama stack learns nothing about the hidden prompt, activations or output, except with odds around one in 2^70 per run (about one in 2^40 over a billion runs). **Not covered:** other calibrations (dg, b4, every per-layer export), other T, the GPU path, the next-token stages (embedding / final norm / head / token choice; gate round 7 owed), Llama-3-8B, soundness (the D24 review's), the refusal fact itself. Like D22 it is an argument whose steps survived one independent attack per step (three review rounds), not a proof re-derived by the security owner | **ACCEPTED by Victor 2026-10-19 16:56 UTC** (Claude console: "accept thrTinyLlama privacy statement"), on the coordinating session's recommendation; **IN FORCE for R7 only** — native R8 changes five pinned files (`private_block.rs`, `run.rs`, `shape.rs`, `trained_block.rs`, `trained_statement.rs`), so by condition 7 step 3 is suspended for R8 and later trees until a gate re-pin round re-reads them. Text: `docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_TRAINED_TINYLLAMA_T32.md` (acceptance header + the frozen final draft byte for byte, body sha256 `f971424f…`, file sha256 `ded3f0e7…`). Lapses on anything in its §9. **Note 2026-10-20 00:10 UTC:** the gate's re-pin note onto the token lane's frozen round-7 tree (R8 + token code) is written (`results/zk60_gate_tinyllama_20261017/tk7/ZK60_PRIVACY_STATEMENT_REPIN_TK7_20261019.md`, sha256 `9958e548…`; 10 records PASS, randomness-free figures equal R7's) and is under independent privacy review (REVIEW4); the suspension for that tree is NOT lifted until the review and Victor's word. **EXTENDED by Victor 2026-10-21 ~00:17 UTC** (Claude console: "I say yes to both extending D33 to frozen-r9 as well as the next-token privacy statement"): D33 is in force, unchanged in sentence, residuals and limits, also for the token lane's **frozen-r9** tree (manifest list sha256 `b666a991…`, = native R8 + next-token code), naming frozen-r9's **52 pins** (R7's 46 and the tk7 readings kept), the trained-block CPU binary **`911e82f0…`**, and the P-18 capture-and-gate and 22-block pass F **carried by reading**; basis the gate re-pin notes tk7 (`9958e548…`) and tk9 (`c4d88df1…`) and privacy review rounds 4 / 5 part A (YES). Token round 11 (`frozen-r11/`, binary `0c9f247c…`) is not covered until its re-pin reading is recorded. Note added to the statement file's header. **Further EXTENDED to frozen-r11 2026-10-21 02:27 UTC** (Victor via Telegram: "also for 'extend D33 and D36 to frozen-r11' yes for that as well"; console confirmation requested), naming frozen-r11's pins and the trained-block binary `631e2a15…`; basis gate round-15 note (`a0c28c57…`) and privacy review round 6 (YES) | 2026-10-19; extended 2026-10-21 | Victor |
| D34 | **Next-token stages: the input-dependent LogUp refusal is priced as a distance term, as D30 (4) did for DD.** In the next-token profiles (public-row variant) stage IN inverts only the prompt's own τ rows (at most T distinct, q_t = τ(tok_t), no position tag) and stage OUT at most 256 byte values; nothing is drawn or absorbed in between, the message is constant and there is no retry. Whether the prover hits a zero denominator there therefore depends on hidden data. Accepted as a counted two-world distance of 2·(768L + 32 + 256)/p² per run (2^-116.96 at L = 1 by this formula, the figure the statement carries; the reviewer's tight count is about 2^-117.14 — wording corrected 2026-10-20 04:33 UTC on the gate's note), which replaces, for the token stages, the "refusal is a function of the challenges and public tables alone" sentence; any next-token privacy statement must carry it. Inverting the whole τ table (challenge-only refusal) is rejected: it gives a worse 2^-111.96 and buys nothing the statement uses. In plain words: the chance that whether a run is refused gives away something about the hidden prompt is about one in 2^117, far below the statement's other terms (~2^-70) | **accounting rule (security owner); not a privacy acceptance** — lapses if the token stages draw or absorb between the inversions, retry an attempt, or add a position tag that changes the count | 2026-10-20 00:16 | Claude (coordinating session as security owner), on gate finding F-T2 (`results/zk60_gate_tinyllama_20261017/round9/PRIVACY_STATEMENT_NEXT_TOKEN_T32_DRAFT.md`) and its independent pricing in privacy review round 4 PR4-5 (`results/zk60_privacy_review_trained_t32_20261017/REVIEW4.md`) |
| — | **D30 implementation note (2026-10-20 04:56 UTC):** DD is BUILT as native R9 (frozen 2026-10-20T04:52:07Z, tree `af90c703…`, 222 files; patch `results/zk60_1b_native_20261017/r9/r9-vs-r8.patch`), profile-gated (`--dd`) at TinyLlama T128, Llama-3-8B T128 and a T32 dev rung; cap 32 counting {0} ∪ outputs, key = row Sum, TAG_DD 141, slot 23 appended last; non-DD transcripts byte-identical to R8 (seeded goldens equal; R8 receipts verify under R9 with identical statements). **Added restriction (refuses by name, changes no relation):** a DD profile must have an unpadded dictionary (h_pad = heads, t_pad = T, cap a power of two, Dom::S / Dd at or above the row width), which makes B-3's pad clause vacuous at these profiles. Measured at T128 [MEASURED, shared box, n=1]: 8B prove 478.7 -> 474.9 s (no measurable change; counted −3.86% committed), TinyLlama counted −6.66% committed (its measured −23% is box state, every phase fell alike). **Still owed before any DD receipt is called sound or private:** D24 review round r9 (running), then the gate on DD captures. **Update 2026-10-20 05:59 UTC: D24 review r9 ACCEPTS R9 on soundness at the three DD profiles** (`results/zk60_d24_review_20261017/R9_VERDICT.md`; no soundness finding; every dictionary slot constrained, commitment before β/γ/α, helper in the sum claim, P's range by membership holds, cap refused by name in four places, non-DD byte identity confirmed, mutations real; lookup term per run 2^-98.80 TinyLlama T128 DD / 2^-97.37 8B T128 DD). Binding conditions added from the review: **N-r9-a** — the Sum key rests on the row-sum relation; any change to that relation, its hosting at slot 17 or the Ht gate re-opens D30; **N-r9-b** — M_dd stays in A and the verifier draws no lookup challenge before the A commitment. Still owed before any DD receipt is called private: the gate (rank lemma, NL-1, joint passes) on DD captures. **Update 2026-10-21 05:30 UTC: the gate on DD captures is done** (gate round 14, `results/zk60_gate_tinyllama_20261017/round14/DD_GATE_REPORT_R9_20261021.md` + `.UPDATE-0530.md`): 13 of 13 staged records PASS with 0 unexplained leaves on the DD dev rung and TinyLlama T128 DD at L = 1 and 2 — the dictionary planes and slot 23 add no disclosure (A discloses 0; H discloses the pre-DD 2), full zero-data preimage and joint passes 0 differing, DD NL-1, DT-1..7 and DS-1/DS-2 controls fire. Gate evidence only: a DD receipt is called private only under a privacy statement covering its profile (none yet; the classifier statement will be the first) | built; **sound (r9)**; **gated (round 14)**; no privacy statement yet | 2026-10-20 | Claude (coordinating session) |
| D36 | **Privacy accepted for the trained TinyLlama-1.1B NEXT-TOKEN proof (T32, public-row variant, calibration `pg_rot1_b4_T32_cal128`, CPU path, frozen-r9 / token binary `b56f1b71…`, 52 pins).** One proof covers the embedding lookup, all trained blocks, the final norm, the head and the greedy next-token choice; a verifier of an accepted run is never given the prompt's ids at positions 1–31, their embedding rows, the activations and inter-block planes, the final-norm values and logits, or the next token, and its view is within about 2^-74.43 / 2^-73.62 / 2^-70.35 per run (L = 1 / 2 / 22) of a distribution that does not depend on them (same model as D33: D19, D19b, D20, D21, E-1 / X-1). Public: T = 32, BOS at position 0, V, the model files by digest, L, the identity. Carries D34 and D35; D29's reading extends to token runs (every input-provokable refusal precedes the header by code at both production callers, condition T-5); the harness carry is confirmed by gate round 12's re-capture (every randomness-free figure equal). In plain words: someone checking a proof of TinyLlama's next word never gets the prompt or the answer, and learns essentially nothing about them (about 1 in 2^70 per run). **Not covered:** Llama-3-8B, other calibrations (including D33's pg_rot1_export_T32 and every accuracy-fix profile), the hidden-length variant, the GPU path, what an output owner who is not the input owner learns about the prompt, delivery of decommitments to separate owners, soundness. Like D22 / D33, an argument whose steps survived independent attack (privacy review rounds 4–5), not a proof re-derived by the security owner | **ACCEPTED by Victor 2026-10-21 ~00:17 UTC** (Claude console: "I say yes to both extending D33 to frozen-r9 as well as the next-token privacy statement"), on the coordinating session's recommendation; **IN FORCE for frozen-r9 and binary `b56f1b71…`**; **extended to frozen-r11 and the token binary `0c9f247c…` (the demo's) 2026-10-21 02:27 UTC** (Victor via Telegram: "also for 'extend D33 and D36 to frozen-r11' yes for that as well"; console confirmation requested), basis gate round-15 note (`a0c28c57…`) and privacy review round 6 (YES). Text: `docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_NEXT_TOKEN_TINYLLAMA_T32.md` (acceptance header + frozen draft v3 byte for byte, body sha256 `97853f25…`, file sha256 `aaefa158…`). Lapses on anything in its §9 | 2026-10-21 | Victor |
| D37 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D38 | **The MVP classifier and what its proof states.** (a) **Model:** Mistral's open safety classifier **Shieldstral-1.0-3B** (Apache 2.0, ungated; Ministral-3-3B decoder), **text only** for the MVP (its Pixtral image encoder is not proved; images later). (b) **Statement:** the classifier proof states that the model's **yes-logit minus no-logit exceeds a public threshold** c (Mistral's own decision rule: score = softmax over the two logits, flagged above τ, i.e. z_yes − z_no > ln(τ/(1−τ))), computed from two rows of the head, instead of "the greedy next token over the full vocabulary". (c) **Disclosure:** only the verdict (safe / unsafe), the model identity and the policy text become public; the content is the hidden input; the confidence score is not published. Survey: `results/zk60_classifier_survey_20261021/REPORT.md` | **ACCEPTED by Victor 2026-10-21 02:27 UTC via Telegram** (spool line 2026-10-20T19:27:30 PDT: "For the classifier rulings go ahead with yes to all three a) b) and c)"); console confirmation requested for the record | 2026-10-21 | Victor |
| D39 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D40 | **Classifier profiles (D38): one external endpoint plus a public verdict bit; D34 recounted.** Construction rule for the classifier profile family: the run has ONE external endpoint (the input token endpoint) and NO output endpoint; the verdict b is a public bit absorbed into the transcript header and sits in the margin slot's public right-hand side (D12a's "two external endpoints" reads as one endpoint plus a public bit for these profiles). D34's input-dependent refusal term is recounted for Shieldstral's shape (L = 26, T ≤ 512): about 2^-112.7 per run [COUNTED by the adversarial check], and any classifier privacy statement carries that figure. Binding with the design's fixes B-1 (prefix ends at ':', content encoded ' ' + content by tekken's plain-text encoder), B-2 (that encoder pinned by digest; control ids excluded at content positions in-circuit) and B-3 (the verifier re-derives the margin vector, multipliers, c and the yes/no ids from the export) | **construction rule (security owner); not a privacy acceptance**; the classifier privacy statement, gate and Victor's acceptance follow the build | 2026-10-21 03:02 | Claude (coordinating session as security owner), on the adversarial check `results/zk60_token_io_r1_20261017/classifier/check/CHECK.md` (B-7) |
| D41 | **Long content is split into chunks, each proved; the chunk size is tunable per machine.** Content longer than the proof length allows is split into small chunks, each classified and proved separately per category (as many as needed, e.g. 40), and the chunk size is a tunable setting so the demo can run on different hardware (laptop T128: about 40 content tokens per chunk; T256 about 168; T512 about 424). Working design (coordinator's reading, for the lanes): the content is tokenized once with the pinned encoder and split on token boundaries, with optional overlap between chunks (tunable) to reduce missed meaning across a cut; the post's label for a category is "yes" if any chunk's proof says yes (and any chunk without an accepted proof counts as yes, fail-closed); the manifest lists every chunk proof with its token range so a verifier sees that the chunks cover the whole content. Consequences to note: per-chunk verdict bits are public, so a "yes" also shows which part of the post triggered it; classification of a chunk lacks the rest of the post's context | **product direction (Victor)**; design detail with the token and app lanes | 2026-10-21 03:36 | Victor via Telegram (spool line 2026-10-20T20:36:01 PDT: "For now, split the content up into small enough chunks and prove each chunk (40 chunks if needed) allow this to be a tunable thing. So we can demo on different hardware") |
| D42 | **Swap in the resource-guard fix today.** The live `scripts/zk60_resource_guard.py` (sha256 f0b87668…) is replaced by the reviewed candidate `results/zk60_guard_fix_20261021/zk60_resource_guard.py.new` (sha256 87138bda…: admission before the heavy lock; FIFO mode present but OFF by default), following `results/zk60_guard_fix_20261021/NOTES.md` §7: all lanes on hold and no guard process in any session's view; rollback copy kept outside /tmp (`results/zk60_sol_20261026/guard-backup/`); official guard suites without sandbox skips plus the 31 staged tests; Sol (a Codex agent, S3) updates the two static pins (`scripts/zk60_guarded_command.py` `REVIEWED_GUARD_SHA256`, `scripts/zk60_techweek_demo.py` `GUARD_PIN`) in the same window and notes it in `ops/zkp-mvp/RECOVERY_COORDINATION.md`; never during a demo | **operations ruling (Victor)**; **done 2026-10-26 19:00:31 UTC** (Sol S3: official suites 45/45 + 31/31 without skips, consumer suites green, both pins = 87138bda…, FIFO off; audit `results/zk60_sol_20261026/S3_AUDIT.json`; coordinator re-checked the live hash and pins at 19:01) | 2026-10-26 18:22 | Victor (console: "swap yes"), answering the 2026-10-21 06:20 question in `ZK60_RULINGS_FOR_VICTOR_20261017.md` after the plain explanation of 2026-10-26 |
| D43 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D44 | **Install the S8 guard swap-rule fix.** The live `scripts/zk60_resource_guard.py` (87138bda…) is replaced by Sol's candidate `results/zk60_sol_20261026/guard-s8/zk60_resource_guard.py.candidate` (88af4c63…). It changes one admission rule: while swap use is over 1 GiB, refuse only if MemAvailable < need + 1 GiB margin + all swap in use (before: refuse whenever swap use was over 1 GiB). Coordinator review: `results/zk60_guard_fix_20261021/S8_REVIEW.md` (accept, with conditions). The install follows D42's S3 procedure: drain and holds, `.orig` backup outside /tmp, atomic replace, both static consumer pins updated, the official suites (45 with the swap fixture changed in the official file, plus 31, plus the 9 S8 policy tests) on the host without systemd skips, FIFO off, a note in `ZK60_RESOURCE_PROTOCOL.md` that the guard cannot see Windows host memory, and rollback on any failure | **operations ruling (Victor)**; **done 2026-10-29 00:33:31 UTC** (Sol, attempt 2; attempt 1 at 00:24 aborted on a test-runner import path and rolled back cleanly). Host preflight clean; official 45 + S3 31 + S8 9 + consumer suites 8 / 13 / 14, all with zero skips; both static pins = 88af4c63…; FIFO off. Coordinator re-verified the live hash, the pins, `status` / `check` and the protocol note at 00:33:59; window 00:10–00:34 UTC, holds removed | 2026-10-28 23:50 | Victor (console: "Go ahead and install the guard swap-rule fix") |
| D45 | **The four classifier-proof rulings (from the classifier design's adversarial check, `results/zk60_token_io_r1_20261017/classifier/check/CHECK.md`).** **(1) Content length is public:** a proof reveals the post's length in tokens, besides the verdict, model and policy. Hiding the length is a later, costlier variant. **(2) One fixed policy list, one threshold each; an item is never re-proved under a different policy or threshold** (each extra policy is another yes / no question about the hidden content). **(3) The proof is linked to the post (amends D23 for classifier runs):** the proof's sealed input fingerprint is stored with the post and anchored on-chain (D39), and the app keeps the opening so anyone given the post's text can check the link. Accepted consequence: whoever holds an opening can prove which content was posted. **(4) Fail closed:** a post without an accepted proof is not published and is shown as "could not be verified", never as safe | **product rulings (Victor)**; consistent with D1 (P1) and D37–D41. Token round 14's short-item support (T < T_pad) stays within (1) | 2026-10-29 01:04 | Victor (console: "1) yes, 2) yes, 3) yes, 4) yes"), answering the open item of 2026-10-21 03:00 UTC in `ZK60_RULINGS_FOR_VICTOR_20261017.md` |
| D46 | **Keep the laptop's disk and memory from crashing it again.** The laptop crashed 2026-10-30 ~02:50 UTC (19:50 PDT) with C: at ~5 GB free: C: holds the WSL disk file and Windows' auto-managed page file, so neither could grow while a full-size batch proof (token round 18's A5 byte-identity run) was writing receipts. Done 2026-10-30 by the coordinator: (1) ~135 GB of Windows AI image tools deleted with Victor's yes (ComfyUI, MSI AI Artist except a locked `Tool` folder, Pinokio data, an ISO, `sd.webui`) and ~35 GB of regenerable Linux files (32 review-scratch build dirs, the August Gemma/Mistral exports); C: 5.2 → ~135 GB free. (2) **Guard S9 (host drive):** `scripts/zk60_resource_guard.py` 88af4c63… → **67e9478f…**: cpu/gpu/build jobs wait while `/mnt/c` has under 40 GiB free, and any live job is killed under 8 GiB (checked every 5 s); a missing drive switches both off; record and status JSON shapes unchanged. Host suites without skips: official 50 (45 + 5 new), S3 31, S8 9, guarded-command 8; both static pins moved; diff, rollback copy and manifest in `results/zk60_resource_guard/guard-s9-host-drive/`. No guarded job was live during the edit; Sol saw an intermediate hash, held its launches, diff-read the final guard and re-ran the suites (`results/zk60_1b_native_20261017/r14/GUARD_DISK_CONTINUITY.json`). (3) **Box watch:** `scripts/zk60_resource_watch.py` adds DISKLOW (C: under 60 GiB) and WINMEM (Windows free RAM under 3 GiB or commit over 85 %), a `--state` / `--notify` unattended mode, and `--evict-cache` (drops the clean page cache of large data files when Windows has under 6 GiB free; measured: 5.5 GiB released in 2 s, vmmem 14.9 → 10.5 GiB). Its cron entry was refused by the session's auto-mode classifier and awaits Victor; until then it runs as the main session's monitor. (4) `C:\Users\victo\.wslconfig` = `[experimental] autoMemoryReclaim=gradual` (Victor's yes); takes effect at the next `wsl --shutdown`. Still Victor's: the cron line, the VM-disk compaction (~45 GB) at a quiet moment, which also activates (4) | **operations directive (Victor)**; installed 2026-10-30 05:10 UTC (guard), 05:20 UTC (watch monitor) | 2026-10-30 04:5x | Victor (console, `/goal`: "please continue from where you left off before the computer shut down due to not enough memory. Also, make sure memory usage is always maintained so we don't see a repeat"; earlier the same session: delete the Windows AI tools and the Linux rebuildable files, write the .wslconfig) |
| D47 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D48 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D49 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D50 | **Always a researcher on efficiency.** A researcher works on proving efficiency at all times. The standing hourly explorer (`research/zkp-efficiency/`, `scripts/zk60_explorer.py`) is that researcher, and its AGENDA now carries the DeepProve speed-gap question. The coordinator checks its health on every resume and restarts it per its own supervisor if it is down, never as a duplicate. Speed never trades away the decided privacy requirements | **standing direction (Victor)**; gap study `results/zk60_deepprove_gap_20261030/` commissioned | 2026-10-30 20:21 | Victor (console: "Make sure there is always a researcher digging into the efficiency side of things. Could our proofs use some of the techniques employed by DeepProve to catch that 100x speedup?") |
| D51 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D52 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D53 | **Nothing is published until GPU proving and verification exist.** The open release, blog, ePrint, outreach and challenge all wait until proofs and verifications run on the GPU. A CPU-only release would undercut the project's credibility on efficiency. Coordinator's reading (not rulings): GPU receipts must be byte-identical to the CPU path, so the privacy statements carry over by evidence and only the named binaries change. The project's measured cost model predicts about 13–16× from moving the whole prover to the GPU at today's kernel efficiency (8B T512 on a 5090: 0.55 → about 7–9 positions/s); 50 needs kernels at 23–34 % of the 5090's bandwidth (today 12–19 % on the clock-capped laptop). Real measurements need the RTX 5090 Linux desktop (`ZK60_5090_LINUX_BRINGUP.md`, Victor's bring-up); kernel development and byte-identity checks run on the laptop 4070 through the guard's gpu class (VRAM cap 7,400 MiB, one GPU job at a time, never chained in one script) | **product direction (Victor)**; GPU lane resumed 2026-10-30 (`results/zk60_gpu_classifier_20261030/`) | 2026-10-30 20:52 | Victor (console: "Before we publish anything, we need a GPU version of the proofs and verifications … Having a cpu only version seems somewhat unprofessional considering the importance of efficiency here") |
| D54 | **Wider range-check limbs: go ahead as the next protocol lever.** Most of what each accuracy block commits is range-check byte limbs and their LogUp helpers (Shieldstral T128 on the Mac: the lookups read 64.3 M of the 75.0 M words of `A`; their helpers are 64.3 M of the 71.9 M of `H`). Victor approved continuing in this direction (D50's lever 3, estimated there at ×1.05–1.3). Coordinator's reading for execution (not rulings): it is a new proof format, so it is built as a separate, opt-in profile beside R13/R14, never by changing their bytes; it ships only with its own goldens, CPU/GPU byte identity, a recount of the LogUp bound for the larger table, malicious-receipt controls and an independent D24-class soundness review; the privacy statements are re-checked for the new layout before any receipt uses it. D1 and D13 are unchanged | **direction (Victor)**; built 2026-10-31 as opt-in W16 profiles, R13 bytes unchanged, measured ×1.3–1.4 per block on Metal (`results/zk60_limb16_20261031/DESIGN.md`). **Independent review 2026-11-01** (`REVIEW_W16_20261101.md`): sound as built, LogUp 2^-102.92 per block. Its Medium finding F1 (the name guards missed the W16 strings) and Low findings F2 (a helper-count refusal at layout) and F4 (tags checked against every constant) are fixed; Info items F5–F7 are open. **F3 closed 2026-11-01:** four test-only malicious controls (a one-limb remainder misfiled under another width's tag, a +32768 word, a count moved into a narrow family's padded copy, a direct-P value of 2^13) are each refused by the verifier. A positive control with the tags collapsed accepts the cheat in (a), which shows that the γ tag fold is what refuses it. All m22f3 gates are green, golden 8/8. The privacy re-check is still pending, and the 16-bit histograms must be on its list | 2026-10-31 | Victor (console: "1) That looks like a promising direction to continue in"), answering the coordinator's limb-width question |
| D55 | **RULED 2026-11-01 (Victor, console: "Go ahead with D55"): build "commit, fork, join" as an opt-in, unregistered prototype run profile.** Today's runs and their bytes are unchanged (D12a still governs every registered profile). The prototype ships only after its soundness accounting, malicious-receipt controls (fork-index swap, stale fork state, a boundary root absorbed after a fork, a claim raised but not joined), an independent D24-class review and a privacy re-check. **Built and measured 2026-11-01** (merge `13a45bd7`; `results/zk60_d55_20261101/`).
 One W16 8B T128 request (32 blocks, synthetic weights, one process) goes from 10.57 proved tokens/s serial (D12a) to 20.85 at six concurrent forks (1.97×), and every receipt verifies.
 The four named controls are rejected. All existing bytes and goldens are unchanged, and the post-merge check is green.
 Open for the reviewer, from the soundness note: (1) mix-and-match grinding counted in proof work (c^L joins from c·L block proofs); (2) L+1 independent OS generators rather than one split stream; (3) concurrent read-only access to boundary mask rows.
 **Independent review 2026-11-01** (`results/zk60_d55_20261101/REVIEW_D55_20261101.md`): **sound as built**, within the prototype's scope.
 Its whole-run bound is about 2^-97.3 at L = 32, above D27's floor, and mix-and-match moves no figure.
 Open before any use:
 F1 (Medium): controls with a false statement, and a port of D12a's tamper families;
 F2: a swap of forks of the same block;
 F3: its own profile string before registration;
 F4: the dead seeded-generator arm, and the census scan;
 F5: per-thread hooks and recorder on fork worker threads, which block F1 and a privacy-gate capture.
 **F1–F5 closed 2026-11-01:**
 test-only hooks and per-fork recorders run on the worker threads;
 the headline false-statement test and all 27 D12a tamper families on an interior fork are rejected;
 a same-block fork swap is rejected, and it verifies only when the fork index is dropped (a mutation control);
 D55 has its own transcript profile (D55 receipt bytes only);
 generators are census-checked (L+1).
 A 3-fork W16-rung capture passes the Rust privacy gate 20/20. All gates are green (`results/zk60_metal_20261031/logs/m27d55/`).
 Still owed before registration: the Python gate on a D55 capture, Victor's D12a amendment for a registered profile, and the Info items F6/F7.
 Original open question, kept as history: **may the blocks of ONE run be proved concurrently?** Measured 2026-11-01 on the Mac. A single W16 8B block proof leaves the CPU almost idle (rayon workers idle in 99% of samples). Six INDEPENDENT proofs at once reach 5.5 blocks/s, about 22 proved tokens/s aggregate, against 10.6 one at a time (`results/zk60_metal_20261031/README.md` M10; GPU-bound). That needs no ruling for separate requests or stacks. Within one run, D12a makes the run one transcript end to end: block k continues block k-1's Fiat-Shamir state, and each boundary opening joins claims from both sides. So one request's blocks cannot overlap without a new construction (e.g. per-block transcripts bound to every boundary root, which are committed before any block's challenges, with a final binding of the boundary openings), its soundness accounting and an independent review. Nothing is built; the coordinator raises it only because it is the largest single-request lever left on this machine. **Design draft 2026-11-01:** `ZK60_D55_CONCURRENT_RUN_DESIGN.md` ("commit, fork, join": all boundary roots before any block challenge, per-block forked transcripts, one joined opening phase) | **open question (coordinator)**; for Victor and the security owner | 2026-11-01 | Coordinator, from the M9 profile and the M10 measurement |
| D56 | **OPEN QUESTION, not a ruling: a 31-bit field (BabyBear or Mersenne-31) with a degree-4 extension in place of Goldilocks / Fp2?** Measured 2026-11-01 on the Mac GPU (`results/zk60_metal_20261031/README.md` M18): base-field multiplies 3.5–3.9x faster (522–576 G/s against 149 G/s), and the ~124-bit QM31 extension 1.8x faster than today's Fp2 (61.6 against 34.7 G/s), with half the bytes for base-field data. The coordinator's model, not measured: a W16 8B block's GPU time about 0.165 → 0.07–0.08 s, roughly doubling this Mac's concurrent ceiling (about 22 → high 40s of proved tokens/s). The cost is a new proof system: every no-wrap premise (derived for p ≈ 2^64; requantization products reach about 2^38) re-derived, with decompositions where they break; new commitment parameters; new security accounting; an independent review. D1 (privacy) is unaffected in principle, but the plane list changes. Nothing is built. **Cost study 2026-11-01** (`results/zk60_metal_20261031/D56_FIELD_SWITCH_STUDY.md`, a read-only research agent): 15 relations (11 groups) of the W16 8B stack exceed BabyBear's p ≈ 2^30.9. The worst are the down / gate requantisations at 2^49.8 / 2^48 and the norm and SiLU-product clauses at 2^43–2^48. Carrying them as digits takes `A` about ×2.5, lookups about ×2.6 and `H` about ×4.5 in elements, so the modelled GPU time per block becomes 0.24–0.34 s, WORSE than today's 0.165 s. Lookup soundness in Fp4 misses D27's 95 bits at a 32-block run (2^-92.2). Effort is about 17–33 lane-weeks, and there is no sound half-step. **Coordinator's recommendation: not now** — **acknowledged by Victor 2026-11-01 ("Not now acknowledged")**; revisit only after a field-generic refactor, LogUp-GKR in Goldilocks and a census with a BabyBear Fp4 benchmark beat Goldilocks + LogUp-GKR, or if a fidelity study admits narrower accumulators (D32) | **open question (coordinator)**; for Victor; recommendation "not now" | 2026-11-01 | Coordinator, from the M18 field bench |
| D57 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D58 | **The Shieldstral-1.0-3B T128 classifier privacy statement is accepted.** `docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_CLASSIFIER_SHIELDSTRAL_T128_DRAFT_v3.md`, whose pre-acceptance text has sha256 `6356e35b339ada2d9984a1f56da96de9239b52e552584e1f698681d417860908`. It carries the two text fixes the independent check required (`results/zk60_privacy_review_20261029/CLASSIFIER_T128_V3_CHECK.md`, verdict: "with both made, v3 is ready for the owner's ruling"); both are present in the accepted text. Scope as the statement states it: (1) one classifier run and the post corollary; (2) the named CPU binaries r16b `dfb8025e…` and r17 `81bd8624…`; (3) evaluated at the registered moderate policy list; the product's strict / moderate wording stays Victor's separate ruling; (4) public weights (P1); hidden weights are P3. Conditions C-7 and C-8 still stand before any non-public post. C-9 was run in gate round 23 and its lapse trigger did not fire; the trigger stays live for later captures. GPU proving, `prove-batch`, r18 and rebuilds are outside it until re-checked. The app's "privacy statement pending" wording belongs to Astra's lane (apps/proven-media) and is left for that lane to update | **privacy ruling (Victor)** | 2026-11-01 | Victor (console: "Go ahead and accept the statement"), after the coordinator's plain summary of what pending meant and of the checker's two text fixes |
| D59 | **A rate-1/2 commitment counted at the Reed–Solomon unique-decoding radius δ/2, CONDITIONAL on full due diligence; no soundness may be given up.** The change: the Ligero-style column test is counted at δ/2 (BCIKS20 unique-decoding part) instead of the general-code δ/3, so the code rate can go from 1/4 to 1/2 at a column count that keeps at least today's bits per opening (about 105.6) and D27's whole-run floor. M21 measured the commitment's GPU time at 28 → 17 ms per block. **Conditions, all required before any receipt uses it:** (1) an independent check of the exact lemma for this construction (uniform Fp2 row weights, coset domain, hiding pad columns, interleaving, field size; `research/zkp-efficiency/handoffs/20261101-delta-half-lemma-check.md`), and if it finds a corrected bound, that bound is used; (2) the accounting documents (D15/D24/D27 figures) recounted and independently re-checked; (3) a NEW opt-in profile built beside today's: today's bytes are unchanged, with its own goldens, CPU = Metal digests and malicious controls (a far matrix, a wrong column, a column set chosen before the challenge, a pad-column forgery); (4) an independent D24-class review of the implementation; (5) a privacy re-check of the changed code and padding. If the lemma does not hold as needed, the rate stays 1/4 unless Victor rules otherwise; option (b), rate 1/2 at the general-code count (Q = 413, larger openings), is a separate decision. **Condition (1) met 2026-11-01** (`research/zkp-efficiency/handoffs/20261101-delta-half-lemma-check.md`). The lemma holds as stated for the openings through `pcs::verify_zk_tagged` (A, H, B_k and the endpoints), by BCIKS20 Thm 3.1 (from Thm 1.7), uniform Fp2 weights, error N/|Fp2|. It does NOT cover M, the mask commitment, which keeps its current rate and accounting. Rate 1/2 needs Q = 260 at T128 (2^-105.93 per opening against today's 2^-105.61) and Q = 258 at T512. Whole run: W16 8B T128 goes 2^-97.27 → 2^-97.36. The uniform independent row weights are load-bearing; powers of one challenge would cost about 2^-101.6. **Condition (3) met 2026-11-02** (`results/zk60_w16r2_20261101/README.md`; commits 22015b11..a2795aa2, merged): three opt-in, unregistered profiles `W16R2_RUNG_H24`, `W16R2_SHIELD_T128_H24`, `W16R2_8B_T128_H24`, each its W16 sibling's geometry under its own string, at rate 1/2 and Q = q_pad = 260 for A, H, B_k and both endpoints; M untouched (its column count is now its own `zk::MASK_Q` on every wire, which was the same 256 before, so no byte moved); `Shape::build` refuses a W16R2 string at any other geometry. Controls (a) far matrix, (b) wrong column, (c) columns chosen before the challenge, (d) forged pad, (e) a rate-1/4 proof or Q 259/261 under the W16R2 verifier: all rejected, plus W16's limb and F3 controls ported. Today's bytes unchanged; new goldens and CPU = Metal digests (rung 334e168f, 8B 5343008a, Shieldstral e0bb5917); full suite 872/6/84 with exactly the known Mac-only six. Measured, one binary, 8B T128: prove core 0.373 → 0.336 s; D55 one request at N = 6, 20.8 → 22.9 proved tok/s. The builder's recount (`ACCOUNTING.md`): 8B whole run 2^-97.36. **Condition (2) met 2026-11-02** (`results/zk60_w16r2_20261101/ACCOUNTING_RECHECK_20261102.md`, an independent recount in exact arithmetic that does not import the builder's script): CONFIRMED WITH CORRECTIONS. Every figure reproduces to the printed digit: 2^-105.934 per regular opening against W16's 2^-105.604; 8B T128 whole run 2^-97.361 against 2^-97.269; Shieldstral T128 2^-97.660 against 2^-97.568; both clear D27's ~95 floor and are LogUp-bound. The lemma's hypotheses hold at every rate-1/2 opening, including the D55 path, and M is untouched. The corrections are text only and are applied. Open follow-ups, none of them over-claiming: the token and classifier run counters still count δ/3 only, so a W16R2 block there is refused by the D27 gate (fails closed) until they learn the regime; older documents need pointers; the invariant test should also pin the D55 fork verifier. **Condition (4) review done 2026-11-02** (`results/zk60_w16r2_20261101/REVIEW_W16R2_20261102.md`): sound as built, with findings; not ready to register until F1–F4 close. Parameters come from the shape at every verifier site, column sampling and row weights are what the lemma counts, the domains are separated, M is complete on `MASK_Q`, and existing bytes do not move. **F1 (Medium):** the lemma's close case has no control, and it is the half δ/2 makes load-bearing. The reviewer built the attack (a matrix inside the unique-decoding radius, both clear vectors shifted by a codeword vanishing on K−1 columns): it is accepted with probability exactly (1 − (e+1)/N)^Q, so the bound is tight. Control (d), the pad forgery, measures nothing, because a changed pad changes every encoded position. **F2 (Low, needs Victor's reading):** "no soundness given up" holds for the PROVEN bounds (whole 8B run 2^-97.27 → 2^-97.36), but W16's rate-1/4 figure is a loose δ/3 bound whose best known attack is about 2^-172 per opening. Against the best known attacks, the 8B run goes from about 2^-97.8 to 2^-97.36, roughly 0.4–0.6 bit lower. Under D55, a cheater's retries are cheap, so the opening attack becomes a real (if infeasible) 2^106-try attack. Coordinator's arithmetic: Q = 280 restores parity under both readings (2^-113.9 per opening; 8B run 2^-97.78) for about +3.5% receipt bytes, with no change to the code rate. **F3 (Low):** no malicious control at run level, under either the D12a or the D55 verifier. **F4 (Low):** the trained W16R2 digests are not pinned; no test ties `receipt_bytes` to the codec at a W16R2 shape; the ported limb tests do not assert where the rejection happens; the invariant scan skips `run_fork.rs`. F5–F7 are Info (records: a new 63-byte equal-length pair at the W16R2 rung that is separated and covered by s33; the comment "no new hash input length" is wrong; a key-only replay control is suggested). **Condition (5) re-check done 2026-11-02, no leak found** (`results/zk60_w16r2_20261101/PRIVACY_RECHECK_20261102.md`, merged). Traced in code, the rate-1/2 openings still hide the witness: each row is f = d + Z_n·g on the coset 7·G_{2^15}, Z_n is nonzero at every position, so no opened column is pad-free; the pad block is Vandermonde, so full rank on any ≤ 260 distinct opened points; Q equals the pad count by construction; no private-block commitment can use the systematic encoder; M is untouched. The Rust gate (new check PG-R2 with three controls that fire) passes at the W16R2 rung (CPU 22/22, Metal 20/20), the W16R2 8B (Metal 20/20, CPU 22/22) and a W16R2 D55 fork run (25/25); the W16 gates are unchanged. The Python v25 staging gate gives W16-DEV-PASS on the W16R2 captures, and a new D55 replay gate gives D55-DEV-PASS on W16 and W16R2 fork runs; that is the D60 prerequisite, at DEV level. It is a mechanical re-check, not a privacy acceptance. Still owed: the older W16 gate items (T-0 and NL-1 on the seven W16 slots, the run-level joint rank over A_k, B_k, A_{k+1}, TS-1 and the claim census, the Python hash census, the full preimage); reading the moved source pins (until then DEV-PASS); a run identity at `W16R2_SHIELD_T128_H24`; for D60, a production capture path for fork runs (or a ruling that the test-only writer's bundles count) and a reviewed freeze of v25; and an independent read of this theory, especially the general mask-cover claim. **Review F1, F3, F4, F5, F7 closed 2026-11-02** (commits 703d49ed and 08e99c7d, merged; gate chain `results/zk60_w16r2_20261101/logs/close/w16r2_close_gates.sh`, exit 0). F1: new control (f) runs the close-case attack through `verify_zk_tagged`. At the profile it fails on exactly e+1 = 8,063 columns and is rejected, and its measured per-opening probability equals the count (2^-105.946). At the toy size it is accepted at 0.3741 against the exact 0.3725 (20,000 seeds, ±5σ). Control (d) is repaired with a max-agreement forgery (0.1216 against 0.1243) and the best pad-only forgery (2 of 20,000, 1.54 expected). F3: run-level controls under the D12a and D55 verifiers (rate-1/4 splices, column and pad edits at B_0, B_1 and both endpoints, a rate-1/4 endpoint policy refused by CS-4) are each rejected at the asserted site. F4: the trained digests are pinned (8B 5343008a, Shieldstral e0bb5917, rung d6879fae, CPU = Metal); codec length = count at every W16R2 shape and run frame; the limb rejection site is asserted; the invariant test covers `run_fork.rs`. F5: the comment is corrected and M's wire constants come from `zk.rs` (value-identical). F7: a key-only replay control. Every control derives Q from `W16R2_OPENED_COLS`; a scratch run at Q = 280 passed every test except the two deliberate literal pins. Full suite 878 passed with exactly the known Mac-only six. **Still open:** F2 (Victor: Q = 260 under the proven-bound reading, or Q = 280 for parity under the attack reading too) and F6 (the production bit counters must take `Shape::column_regime()` before registration). The builder's findings report was not written to disk (the harness refused a subagent's findings file); its full text is in the coordinator's session. Nothing uses these profiles. Victor's reason: white-hat testers will later try to break the protocol, so there must be no gap in the proofs. **F2 ruled 2026-11-02 (Victor, console, answering the coordinator's list of open decisions: "go with 280"): Q = q_pad = 280** for A, H, B_k and both endpoints of every W16R2 profile, so the opening count matches under both readings, the proven bound and the best known attack (coordinator's arithmetic 2^-113.9 per opening, 8B T128 run 2^-97.78; the builder recounts in `ACCOUNTING.md` when it lands), for about +3.5% receipt bytes, code rate unchanged. Not yet in code: `shape::W16R2_OPENED_COLS` lives in `shape.rs`, one of the 75 files the D55 privacy gate pins, so the change and F6 are made on a branch and merged only after the D55 real-content decision, or else the merged 18-part gate is re-run on the new tree. **Coefficient-form rows (H117b) deferred 2026-11-03 (Victor, console: "Go ahead and skip the different commitment encoding for now, but document it for later"):** not added to W16R2, which keeps today's row encoding at Q = 280. It reads each row's values as coefficients, dropping the inverse NTT (about 5 ms per commit at the 8B A shape); the researcher's model gives ×1.09 on the Mac, ×1.01 on the RTX 5090, and finds it compatible with the hiding encoding and the δ/2 lemma's §7 condition, but it changes every root and receipt byte, so it waits for a later profile (W16R3) with its own gate cycle: the exact-rank checks (PG-R2, the Python rank lemma, the run-level joint rank) rerun with the new encoder, new goldens and controls, a review and a ruling (`research/zkp-efficiency/DEFERRED.md`; `handoffs/20261103-rtx5090-projection.md`) **Q = 280 recount, 2026-11-03** (branch `worktree-agent-a7e40cbdbbf3f1b5d`: code 62b0e01e, records 3c46bc90, not merged; `results/zk60_w16r2_q280_20261103/recount_q280.out.txt`, where `count.py` and the independent `accounting_recheck.py` agree with 0 input mismatches): per opening 2^-113.93 (2^-112.28 with the field term); 8B T128 run 2^-97.779, Shieldstral T128 run 2^-98.079; counted 8B block 26,046,904 B (+3.52%). **Correction to "parity under both readings" above:** under the proven bound W16R2 at Q = 280 is 0.51 bit stronger than W16, but under the best-known-attack reading it is 0.004 bit short (8B 2^-97.779 against 2^-97.783), and no Q closes that gap: the rate-1/2 field term (N/p^2 plus the carried 4096 ceiling) caps the run at 2^-97.781 as Q grows, and Q = 278 is already within 0.005 bit. Every figure clears D27's ~95 floor; the run is LogUp-bound (2^-97.92). Reported to Victor 2026-11-03; the ruling Q = 280 stands unless he reopens it. F6 on that branch: the token and classifier counters price block and boundary openings at the block profile's regime (registered text byte-identical); the R14 tier counter `split_security.rs` (the `Params` / claim-digest part) is not in the repository, only in Sol's untracked `results/zk60_sol_20261031/`, so that part is still open (the branch README §4 gives the change) | **security direction (Victor)** | 2026-11-01 | Victor (console: "If the rate-1/2 lemma is true and we do not sacrifice soundness while still going from 4x to 2x checks, that seems like the right approach to me, but let's make sure we do all the due diligence. We will eventually be having whitehat testers try to break this protocol and it would be unfortunate if we had some gaps in our proofs somewhere that could be exploited.") |
| D60 | **Register D55 (amends D12a for one opt-in run profile).** Victor approved registering the reviewed "commit, fork, join" profile (review: sound as built; F1–F5 closed). Registered D12a runs are unchanged. The D55 profile becomes a registered opt-in run profile with its own profile string and receipts. Coordinator's reading for execution (not rulings): registration follows the project's usual path: production (non-test) code for the fork prover and verifier, the registry entries, the source scans, and receipts verified in a fresh process. Before any receipt for real content, the Python privacy gate is run on a D55 capture (the Rust gate passed 20/20). Sequenced after the W16R2 build to avoid parallel edits of the scans. **Built 2026-11-02** (`results/zk60_d60_20261102/README.md`; commits 83946995..56481b61, merged): one registered D55 run profile per R13 blocks-only run profile (`ACCURACY_RUN_PROFILES`, 12; this tree has no registered R14 run profile), each `hashline-zk-mr1/d55-commit-fork-join-run/registered-opt-in-d60/v1/<base>` (`run.rs`, `D55_RUN_PROFILES`, `d55_run_profile`). CS-7 refuses every D55 string as a D12a run profile. Not registered: the 22 pre-R13 blocks-only runs (would need a ruling), token and classifier runs (the door refuses them), and W16/W16R2 bases (themselves unregistered). The prover, verifier, frames, `ForkRun::new` and the receipt reader/writer are production code. The cheating prover, hooks and test-only identities stay test-only. The CLI takes `stack-prove/stack-verify --d55-workers N`. The capture writer writes a registered fork run's bundle. No new equal-length hash pair: the only one is `pb-fork-s0`/`pb-fork-s1` (66 bytes, declared at the D55 review, separated by label bytes). The D55 controls (the four named controls, the same-block swap with the drop-index mutation, the headline false statement, 13 R13 byte-limb mutations, the 27 tamper families, the F7 crossings) run against the production verifier. Test receipts on the `r13-h24-wide` fixture, not for publication, verify in a fresh process; D12a and D55 refuse each other's receipts. Gates: scans 58/58; D55 18/18 on CPU and Metal; the capture passes the Rust privacy gate 20/20; dev bytes and trained digests unchanged; golden 8/8; full suite 882 with exactly the known Mac-only six. Measured, R13 8B T128, 32 blocks, synthetic weights, shared Mac: 7.59 → 11.95 proved tok/s (1.58×) at N = 6. **Before any receipt for real content:** the Python D55 gate has read only W16-family test bundles, so either it is extended to the R13 layout or Victor rules that the W16 rung runs count; an independent review of the production diff is advisable before white-hat exposure. Prototype limits kept: no streaming (about 1.04 GB held per 8B receipt); `--controls` and `--d55-workers` are exclusive in the CLI. **Independent review 2026-11-02** (`results/zk60_d60_20261102/REVIEW_D60_20261102.md`; 22 probes on the release CLI, all as expected): sound with findings; no soundness defect and no privacy leak. Every cheat, hook and test-only identity is `#[cfg(test)]`; D12a and D55 receipts refuse each other; one base's receipt fails under another's profile; unregistered bases are refused; the statement is published only after full verification; N is bounded and changes scheduling only. **F3 (Medium; blocks real content):** the precondition is enforced nowhere in code. No gate has read a capture under a registered D55 string, whose header bytes differ from the test identities', and the release CLI would prove and publish a D55 statement over real R13 content today. Fix being made: the Python replay extended to the R13 layout, and the CLI failing closed until that passes. F1 (Low): the D55 verifier's preflight (CS-6, CS-1, counts) has no negative test. F2 (Low): the release binary has run only L = 1 with one worker; it needs L ≥ 3 at N = 3 and a cross-binary check. F4 (Low, DoS): the readers' no-follow/no-block open flags apply only on x86-64 Linux, D12a's readers too, so a FIFO swapped in between check and open can hang the verifier on macOS. F5 (Low): D55 CLI paths load all L blocks at once (about 7.4 GB at 8B), unmeasured. F6–F9 Info (the statement's scope text says "one transcript"; all frames are read before the header is checked; panic = abort in release; per-base bounds to record). **Privacy gate on registered R13 fork bundles, 2026-11-02: no leak found, D55-DEV-PASS** (`results/zk60_d60_20261102/privacy_gate/README.md`; commits 0ab231bd and 45b88b63, merged). Bundles: four L = 3 fork runs written by the production writer under registered profiles, two at the R13 rung on the `r13-h24-wide` fixture and two at the registered 8B T128 geometry with synthetic weights, each pair at two hidden inputs. The Python replay recomputes the registered header in full (parameter line, the `…/d55-registered-d60/1` schedule digest, binding): 0 failures over 4,934 and 30,339 challenges. Every slot's terminal identity holds on every fork, and the joined IO claims are derived from the forks. All per-commitment ranks are at their expected values. The run-level joint rank over A_k, B_k, A_{k+1} is ported from the D12a gate's stage 4 and gives joint = sum at every boundary; a control sharing one blinding row raises it by 16,384. Every control fires. The Rust allow-list and fork checks (`d60_registered_bundle_checks`, 12 per bundle) pass on the bundles as written. Not an acceptance: it stays DEV-PASS until the 23 unread source pins are read. Also not covered: the seven W16 slots' terminal identity, NL-1, TS-1 and the claim census, the Python hash census, the full preimage, and the TinyLlama and Shieldstral registered bases. The CLI's real-content block stays closed until a PASS record exists. **Review findings closed 2026-11-02** (`results/zk60_d60_20261102/README.md` §9; commits ed519548..75a81e0b, merged; gate chain `logs/close/d60_close_gates.sh`, exit 0). **F3:** `run_fork::D55_REAL_CONTENT_PRIVACY_GATE_PASSED = false`. Until a coordinator commit flips it, `stack-prove --d55-workers` is refused before anything is read unless `--d55-test-receipt-not-for-publication` is given; with that flag the run directory gets a `D55_TEST_RECEIPT_NOT_FOR_PUBLICATION.txt` marker, which moves no verified byte, and `stack-verify` reports the marker on every D55 verification. The marker is operational, not cryptographic. **F1:** preflight controls (swapped blocks, a changed public weight refused by CS-6 alone, wrong counts, CS-1, missing or extra forks) are refused before any frame is decoded. **F2:** the release CLI proves and verifies at L = 3 with N = 3 (verify also at N = 1, 2, 64), passes 13 tamper and file-system probes, and cross-verifies against the test binary both ways with byte-identical statements. **F4:** one no-follow, non-blocking open (`run::open_nofollow_nonblock`, now with macOS and aarch64 Linux flags) serves every reader with that pattern, D12a's included. A swap test fails without the macOS values. As a side effect, the three r18 batch tests leave the known Mac-only failures (now three). **F5:** measured at the rung, L = 11: D55 prove 3.4 GiB against D12a 0.86, D55 verify 0.34–0.61 GiB against 0.19. At 8B L = 32 about 7.3 GiB of blocks is modelled; loading blocks on demand needs a trait change and is not built. **F6:** wording fixed; the statement's `scope` text is a verified statement byte and is left until Victor says otherwise. **F7:** the reader checks each header before reading the next frame. **F8:** a worker panic becomes that fork's error in test builds; release builds abort, which fails closed. **F9:** per-base D55 bounds equal the D12a figures (8B T128 97.00/97.06 lookup term). Full suite 896 passed with 3 known failures. Before real content: read the moved source pins (23 at the gate, plus this commit's moved `run.rs`, `run_fork*.rs`, `run_capture.rs`, `trained_block.rs`, `tied_tables.rs`, `token_io/load.rs`, `classify_batch.rs`) so the gate's DEV-PASS can become PASS. **Source pins read and the gate re-run, 2026-11-02: D55-PASS on fresh bundles** (readings `results/zk60_gate_tinyllama_20261017/round26/READINGS_R26_RUN.md` and `READINGS_R26_BLOCK.md`, commits 49c2914c and 6d06b8b0; wiring `results/zk60_d60_20261102/privacy_gate_r26/README.md`, commits 23199feb..a6d3894e, merged). Two independent readers read every moved pin, r19b → HEAD 8b78aabd: 12 run-level and 21 block-level files, all safe, nothing above Low. **F-B1 (Low):** `gpu/metal.rs` and `gpu/metal_kernels.metal` compute receipt bytes under HL_GPU=1 but were not pinned. Fixed in test code only: both are pinned (75 pins per bundle), and both capture manifests record `proved_on_gpu` (= `gpu::enabled()`). The v25 staging gate now reads a moved pin only at a reading's FULL digest, refuses a bundle that does not record its backend (UNKNOWN) and refuses a GPU-made bundle until the Metal files have a full reading. Four fresh registered R13 bundles (rung and 8B T128, two hidden inputs each, CPU-made) are **D55-PASS**: every part true, 41 pins at r19b and 34 read, every control fires (106 control verdicts), the figures equal the earlier record. The GPU-marked control and the old D60 bundles (no backend field) are refused and stay DEV-PASS. Three of the 34 readings are SELF-READ by the wiring agent (`run_capture.rs` at 10b6d3be, and the two Metal files at CPU-path scope only; `round26/READINGS_R26_WIRING.json`); they are owed an independent check at the v25 freeze review. Post-merge check (`results/zk60_metal_20261031/logs/m31r26merge/`): 133 warnings; dev bytes 01fa1b2e/992034f8/371e6b00/3ab090df, CPU = Metal; v25 Python suite 150 with only the known r19b-binary failure; full suite 896/3/92 (the known three); the CLI fail-closed and capture-writer tests pass on CPU and on Metal. Not a privacy acceptance: `run_fork::D55_REAL_CONTENT_PRIVACY_GATE_PASSED` stays false. Before the coordinator brings the flip to Victor: the v25 freeze review (separate and independent, including the three self-read readings) and the owed gate items (T-0 and NL-1 on the seven W16 slots, NL-1 also for R13 at D55; TS-1 and the claim census; the Python hash census; the full zero-data preimage; the TinyLlama T128 LOW and Shieldstral T128/T256 registered bases). GPU-made D55 bundles stay refused until the Metal device paths are fully read. **The three self-read readings independently checked, 2026-11-02** (`results/zk60_gate_tinyllama_20261017/round26/READINGS_R26_WIRING_CHECK.md`, commit 748fe707, merged; read-only, every digest re-hashed). All three are SAFE at their scope: `run_capture.rs` 10b6d3be (two public pins and one boolean; `proved_on_gpu: false` is accurate for the four fresh bundles); `gpu/metal.rs` and `gpu/metal_kernels.metal` on the CPU path (every device entry is gated at its caller on `gpu::enabled()`, with no bypass found). The device code itself was not read. Findings: **W-1 (Medium, latent):** the capture writer records `enabled()` of the capturing test process, not of the prover. Token and classifier captures prove in a child CLI, so a GPU-made child run could be marked false. No round-26 bundle is affected, because the backend rule applies only to W16 and D55 bundles, which prove in-process. Before the rule covers child-proved bundles, the backend must come from the prover. **W-2 (Low):** `enabled()` re-reads `HL_GPU` on every call, and six ignored tests flip it, so a writer sharing a process with one could mislabel its bundle. **W-3 (Low):** `label()` writes its public build string into each bundle's README. W-4..W-10 Info. W-1 and W-2 are carried to the v25 freeze review. **The owed R13 gate items ported to D55 and the registered bases captured, 2026-11-02** (two lanes, each run on its own tool state; both merged locally as 31e6ab9b, d2ae2bc7 and 011a12bb). *TS / CENSUS / bases lane* (`results/zk60_d60_20261102/privacy_gate_tsbases/`): four new gate parts at an R13 base (TS-1 on every opened commitment, the claim census, the hash layer, the Python hash census) and eight new registered-base bundles (TinyLlama T128 LOW, Shieldstral T128, Shieldstral T128 with layer 1 at its own norm constant, Shieldstral T256; two hidden inputs each, CPU-made). **Finding, closed in test code:** the s25 W-2 Rust census measured each registered profile only at L = 1, 22 and 32, but the parameter line's length differs at L = 2..9. The L = 3 absorbs of the non-rung bases were therefore in no Rust table, and the first pass was HASH-2 NOT-OK on every non-rung bundle. The fix (076a485f): `s25_tests.rs`, which is in no pin list, now measures every L in 1..=32 and asserts the length lemma for every u64 L. Re-gate: 12/12 bundles D55-PASS, 16/16 parts each, 480/480 controls as predicted. Still untested: a per-layer own accuracy-base shift (such as `sh_s`, which the real Shieldstral export carries). *NL-1 / PRE lane* (`results/zk60_d60_20261102/privacy_gate_nlpre/`): two new parts at an R13 base, run on the four round-26 bundles. One is NL-1 S1–S5 on the seven R13 slots of every fork, each fork at its own calibration and the G_k that R13-3 recovers. The other is the full zero-data preimage of every fork's A and H at MSG ≠ PAD and of every tail commitment, with every salted leaf authenticated. Result: 4/4 D55-PASS, 14/14 parts each, 382/382 new controls fire (18 N5-2 not applicable); an 8B record now takes about 78 min. v25 staging suite: 158 tests, only the known r19b-binary failure. *Merged gate queued* (`results/zk60_d60_20261102/privacy_gate_merged/`): the post-merge check m32, then the merged gate with all 18 parts on all 12 bundles. NL-1 and the preimage have not yet run on the TinyLlama or Shieldstral bases. Not a privacy acceptance: the flag stays false. Still owed before the flip is brought to Victor: the merged-gate records; the v25 freeze review (W-1, W-2, G_k recovered rather than read, S1–S5 on the 16 slots R13 does not redefine, which still rest on D33's argument, and the own-shift path); W16 T-0 and NL-1, deferred while W16 is unregistered; and any GPU-made bundle. **The independent v25 freeze review, gate round 27, 2026-11-02** (`results/zk60_gate_tinyllama_20261017/round27/FREEZE_REVIEW_V25.md`, merged as 4d906668; read-only, with three light guarded experiments on in-memory copies). Bottom line: **freeze after named fixes.** The checks that run were found correct and fail closed when a figure is wrong; the weak points are in what the status counts. No finding shows a leak in any recorded bundle. Fixes required before the freeze, all in v25-new files: FR25-01 (High), HASH-2 passes without the Rust s25 table when the printout variable is unset or the file is missing (one pass-1 record was made this way); FR25-02, the printout's digest is recorded but checked against nothing; FR25-03, `--no-joint` and `--no-controls` still give D55-PASS; FR25-04, D55-PASS ignores `not_here`, so the round-26 PASS records still owed four privacy items; FR25-05, the declared pin list is not checked for completeness (cut to 6 of 75 pins, it still passes); FR25-06, two W16 readings still admit a pin on a 48-bit prefix; FR25-13, relabel the three wiring readings as independently checked. Verdicts on the carried items: W-1 Medium latent and W-2 Low, agreed. G_k recovered rather than read is sound for the privacy question; it is not a statement binding, which is the verifier's job. NL-1 on 7 slots, with the other 16 on D33's argument, is valid by D58's argument; S1/S4/S5 of the 16 legacy slots were never computed at D55 base shapes, and FR25-17 gives a closing run. The own-shift path has no route to a wrong PASS; a wrong application fails closed. The merged 18-part records stand if each is checked for controls on, joint on, the printout at its pinned digest, the 75 expected pins and no prefix-only reading. The fixes are being made on branch `fr25-fixes` and merge after the merged-gate queue ends, so the queue keeps one tool state. **Fixes made, 2026-11-02** (`fr25-fixes` ec12ffb2, `results/zk60_gate_tinyllama_20261017/round27/fixes/README.md`; v25-new files only; light tests, 34 new plus the updated modules; the bundle-free v25 suite has 203 tests with only the known r19b failure). The status is now one pure function. FR25-01/02: a missing or unpinned printout makes HASH-2 false. FR25-03: `--no-joint` / `--no-controls` are capped at DEV-PASS. FR25-04: PASS only when every `not_here` entry is an accepted residual (one entry, the G_k line, citing the round-27 §3 Q5 verdict), and the W16 family is capped at DEV-PASS. FR25-05: the exact pin set per known writer. FR25-06: full digests only. FR25-11: a control with nothing to act on never counts as fired. FR25-13: the relabel. The fixes await the reviewer's re-check and merge after the queue. **Correction:** under the fixed status rule, every record made before the merged 18-part gate is DEV-PASS, because each listed owed privacy items in `not_here`: round 26's four, the TS lane's twelve and the NL lane's four. Their "D55-PASS" above was a PASS of the parts then run, not a privacy PASS record. Only merged 18-part records can be D55-PASS. The G_k residual is accepted on the review's verdict; it goes to Victor with the flip. **The fixes re-reviewed, 2026-11-02** (`round27/FIXES_REVIEW_V25.md`, 3cadf23d, merged; by the same independent reviewer, which recomputed every constant the fixes rely on). Verdict: **freeze on ec12ffb2 as is.** FR25-01..06, -11 and -13 are closed; FR25-14 is partly closed (Info: DEV-PASS still exits 0, and a record is overwritten silently). No fix opened a bypass, a new route to D55-PASS or a false refusal: the 12 registered bundles still give PINS 75/75 with every PINS control fired. Carried as named residuals, all below Medium: FX-01 Low (the pin set is checked by name; a manifest that misstates `run_capture.rs` or `run.rs` at an older digest still passes PINS; fix: require `run_capture.rs` at 10b6d3be for the registered writer); FX-03 Low, plausible (the printout pin binds its bytes, not the Rust tree that made them); FX-04..06 Info. **Accepted residual (FX-02, recorded here as `ACCEPTED_RESIDUALS` cites it):** "G_k in the clear: recovered on SC_FZC, not read from a bound line" is accepted for the privacy gate on the round-27 §3 Q5 verdict. Only SC_FZC depends on G; exactly one value in 17..24 must close it or the part fails; G enters only public coefficients. Binding G to the statement is the verifier's job, not the privacy gate's. This acceptance is the coordinator's record of the reviewer's verdict; it is presented to Victor with the flip, and is not a ruling of his. **Review F6 (`scope` text) ruled 2026-11-02 (Victor, console: "Probably no need unless you think it would be best"):** the D55 statement's `scope` text stays "one transcript". The coordinator agrees: changing it would move a verified statement byte, every D55 golden and the gate's pins, for wording only. **The 22 pre-R13 blocks-only run profiles ruled 2026-11-02 (Victor, console: "I agree lets go with no"): not registered for D55.** D55 stays on the 12 R13 bases, which supersede the pre-R13 arithmetic for the same models; the 22 stay registered for D12a runs only, and each would otherwise need its own privacy gate **The real-content switch, 2026-11-04 (Victor, console, answering the coordinator's offer of a CPU-only flip: "We will want all our final proofs to be as fast as possible so we want gpus right? I would rather build it proper"):** no CPU-only flip. D55_REAL_CONTENT_PRIVACY_GATE_PASSED stays false until GPU-made bundles pass the gate too: the Metal device code read (the gate reads it at CPU-path scope only), the backend recorded from the prover itself (W-1, FR25-09), and the merged gate run on GPU-made bundles of the registered profiles. Production also waits for D63's Lean proofs. The merged gate itself is complete: 12/12 D55-PASS with only the accepted G_k residual (records 104183c7, re-scored d36055e7) | **ruling (Victor)** | 2026-11-01 | Victor (console, 2026-11-01, answering the coordinator's list of open decisions): "Go ahead and register D55" |
| D61 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D62 | **The repository is public and all work is open source from now on.** Victor made `github.com/VictorRielly/IntelligenceRegulation` public (after Anthropic's FlashProve release drew attention to the project). Coordinator's scan 2026-11-04 of everything reachable from the 49 public branches (36,836 blobs, full history, values never printed): no API key, token, private key or credential found; the throwaway testnet keys were never committed; no model weights in history (largest blob 23 MiB). Non-technical material was removed from the tree and, on 2026-12-04, from the history. The repository has no LICENSE yet, so it is not yet open source in law; the licence is Victor's choice **Licence and front page ruled 2026-11-04 (Victor, console: "go ahead and publish a license file and update the front page"):** Apache-2.0 (`LICENSE`, the canonical text, sha256 cfc7749b...; `NOTICE`; `SECURITY.md`), a new README that leads with the zero-knowledge work, the original statement moved verbatim to `docs/VISION.md`, and `main` fast-forwarded to the working branch. The history rewrite was not answered and is not done | **ruling (Victor)** | 2026-11-04 | Victor (console, 2026-11-04): "I decided to make the repository public ... From now on all our work will be open source" |
| D63 | **No ZKP goes into production before two statements are formalized and proved in Lean.** (1) The proof is accepted for a forward pass if and only if it attests the same output (token or class) as the forward pass of the associated discretized model. (2) It is sufficiently hard to learn any useful information about the hidden data. This is the last step before production and does not hold up the latency work. Coordinator's proposed precise statements (for Victor's approval, not yet a ruling): `docs/zkmatrix-poc/ZK60_LEAN_PRODUCTION_STATEMENTS.md`: T1a completeness, T1b knowledge soundness with binding, with the deterministic lemma `circuit_iff` (constraints satisfiable exactly when y = forward W x), and T2 zero knowledge in the random-oracle model with the corollary that receipts raise the success of learning any property of the hidden data by at most eps_zk; declared leakage listed; production acceptance by the Lean verifier proposed; FlashProve's Apache-2.0 Lean library and ArkLib proposed for reuse. Consequence for D60: the D55 real-content switch now also waits for this, if a real-content receipt counts as production (to be confirmed by Victor) **Step L0 done 2026-11-04 (2575b6c7):** the statements are written in Lean 4 (`formal/ZK60Formal/Statements.lean`, Lean 4.34.1, Mathlib v4.34.1): CircuitIff, Complete, KnowledgeSound, Binding, ZeroKnowledge, SemanticHiding and the bundle ProductionReady, for an abstract profile; it builds with no warnings and no sorry. Statements only: nothing is proved about our protocol; the remaining work is a real profile's instances and the proofs (L1-L5) **The statements and the section 6 choices APPROVED 2026-11-04 (Victor, console: "These statements are acceptable go ahead and reuse FlashProve's library when appropriate"; "I approve the lean statements and section 6 choices"):** T1a, T1b with CircuitIff and Binding, T2 with SemanticHiding, as written in `formal/ZK60Formal/Statements.lean`; error targets eps_c = 2^-40, eps_s(q) = q 2^-100 + 2^-100, eps_zk(q,R) = q 2^-128 + R 2^-120; production acceptance by the Lean verifier; reuse of FlashProve's Apache-2.0 Lean library and ArkLib where they fit | **ruling (Victor)** | 2026-11-04 | Victor (console, 2026-11-04): "Before we put any ZKPs into production we need to formalize and prove in lean the following two statements of the ZKPs ... This formalization step will be done as a final step before production and need not slow down the process of optimizing the proof latencies" |
| D64 | **Latency target raised: meet or exceed Anthropic's FlashProve.** FlashProve reports about 110 proved tokens/s on one H100 (prefill, a batch of 24 requests of 1,024 tokens in about 223 s; Llama 4 Maverick, about 17B active parameters, 4-bit weights; weights hidden, prompt and reply public). The previous goal (>= 50 tok/s, 2026-09-26) becomes a milestone. Coordinator's reading, for Victor to confirm: headline >= 110 tok/s on ZK60_THROUGHPUT_TARGET.md's clock (amortized, witness work included, every receipt verified) for a complete private P1 8B forward pass on one GPU, request batching allowed and reported with its per-request latency; like-for-like stretch about 230 tok/s at 8B (FlashProve's work per token is about 2.1x ours). Status at the ruling: Mac 22.9 tok/s proof-only for one request, about 9-10 on the target's clock; RTX 5090 model central 76 proof-only, 108 with H122/H123 [MODEL] | **ruling (Victor)** | 2026-11-04 | Victor (console, 2026-11-04): "we now have a new latency target to meet or exceed after anthropics announcenment" |
| D65 | **Four rulings on the night's open decisions.** (1) **F12 is fixed now, under new profile versions.** M's product-form check combines its functionals with powers of θ starting at θ¹ (proved in `formal/ZK60Formal/SoundMProduct.lean`). The fix changes receipt bytes, so every profile that uses M gets a new version string. Old versions are no longer proved under. Until the fix lands, no soundness claim is made for token-I/O or classifier receipts. (2) **One constant external refusal.** Every refusal that leaves the prover reads the same. The site, the table family and the dictionary details go only to the owner's private log. This closes L4 finding 1, since class (B) refusals were functions of the hidden input, and keeps the approved leakage ("whether it is served") unchanged. (5) **D64's reading confirmed:** ≥ 110 proved tok/s on `ZK60_THROUGHPUT_TARGET.md`'s clock (amortized, witness work included, every receipt verified), for a complete private P1 8B forward pass on one GPU, with request batching allowed and reported with its per-request latency. (6) [removed 2026-12-04] Asked in the same message, with the coordinator's explanations given in reply: (3) the DD profiles' privacy term (L4 finding 2) and (4) F25 | **ruling (Victor)** | 2026-11-04 | Victor (console, 2026-11-04, answering the coordinator's list): "1) I agree 2) go for it 3) What is your suggestion and why? 4) explain 5) Yes 6) Don't worry about a rewrie" |
| D66 | **The DD privacy term and F25.** (3) **The DD dictionary's LogUp refusal becomes challenge-only** (L4 finding 2). The dictionary tuple is `g + Sum + β·e + β²·P`, with `e` from the public column and `Sum`, `P` private integers in public ranges. The prover now refuses when α hits ANY tuple admissible under those ranges, which it can test with about `cap` field operations per block, not only the tuples actually used. The rule is a function of the challenges and public data, so the refusal leaks nothing, and the approved target `εzk = q·2^-128 + R·2^-120` stands for the DD profiles with no exception. When no refusal fires, no receipt byte changes. The next-token stages (D34) get the same treatment where their tuple form allows. (4) **F25 is closed by proof, option (a):** a path-wise round-by-round bound. A forged proof must lie inside one block, since the boundaries are committed, so the query-free floor should be one block's rounds plus the boundary checks, about 2^-102.8, not the 32-block sum of 2^-97.8. This is the coordinator's expectation, to be proved in Lean. Fallback if the proof fails: option (d), α drawn from a wider field, with a version bump. **Proved 2026-11-05** (Part 9 of the L3 findings, 732db1b7): at 8B T128 W16R2 the run meets εs(q) = q·2^-100 + 2^-100 for every q ≤ 2^75. The query-free floor is 155/2^110 = 2^-102.72 for one block zone, and the whole query-free part is ≤ 2^-101.85. This holds given the zone and hand-off premises (step L2), M at ≤ 2^-106 and the slots' numerator bound. The fallback is not needed. Correction to the wording above: D12a has no up-front commit phase; it commits B_k at the start of stage k. The paths stay block-local all the same (F42). D55 does commit every boundary up front | **ruling (Victor)** | 2026-11-04 | Victor (console, 2026-11-04, after the coordinator's explanations): "3) agreed 4) a is fine" |
| D67 | **The W16R3 bundle: B1–B3 in, B4 out, B6 studied.** (1) **B1, B2 and B3 ship together as ONE new profile version, W16R3**: coefficient-form rows (no inverse NTT), equal-size zero-check batching, and the non-power-of-two F domain (14,336). One re-proof of the Lean instances and one privacy re-gate for all three; B1 leaves the 2026-11-03 deferral and goes into this version. The byte-preserving Phase A work continues alongside. (2) **No B4.** The probabilistic range checks would prove only |w| < 2^28 where the honest run uses int16 (the class gap, `W16R3_DESIGN_B4_B5_20261105.md` §2.6), which breaks the ⇒ direction of the approved `CircuitIff`. The exact W16 word checks stay, and statement 1 of D63 stands exactly as approved; no two-class statement. B5 (LogUp-GKR) was not ruled on and keeps the study's gates: it joins W16R3 only if both pass by the freeze, otherwise a later profile. (3) **The RTX 5090's date is still pending** (Victor). (4) **Start the B6 study** (recursive openings, FlashProve fold-and-hop): a design note with no code, covering receipt size, prover and verifier time, per-round soundness against 2^-100, hiding, refusals (challenge-only, D66) and the Lean scope. B6 joins W16R3 only if the study and its design are ready at the freeze; otherwise it goes to the next version, and it does not hold W16R3 up | **ruling (Victor)** | 2026-11-05 | Victor (console, 2026-11-05, after the coordinator's explanations of the four open questions): "1) yes 2) (b) no 3) pending 4) Yes" |
| D68 | **H-1 (D29) still holds on production's D55 path after efficiency plan A19.** `stack-prove --d55-workers` now runs `trained_block::d55_seal_and_prove` (merge `3fc8cf92`). The sealing pass is `seal_chain`, R5b's body unchanged, in the same order and with the same strings: the model's checked load, the witness builder's refusals, CS-3's lookup-miss check, the parity check, the first-plane check, the model's statement. Then come, as before, the context, the endpoints, the bound statement and D60's door. Then one new check, `Planned::check`, then the run directory. R6's CS-3 source audit now reads `seal_chain` and checks that both entry points (D12a's `seal_and_record` and the D55 path) run it. Read from the merged code: (1) **The default** (`HL_A19_SHARE` on, `HL_D55_AHEAD` 0). The only change is that the fork run proves with the block objects the sealing pass loaded and checked, instead of loading every block again. The preflight still re-hashes every block against the statement (CS-6). No refusal moves and none is added. (2) **`Planned::check`** compares two derivations of public words: the plan made from the run shape, and the statement. It runs before the run directory exists, and with no window there is no plan and it returns at once. An input cannot make it fail. (3) **The window** is opt-in and not the default. A part is made only from a witness whose block passed every check in the sealing pass. It reads no transcript, absorbs nothing, and leaves the process only as its fork's frame under the run header. A chain refused in the sealing pass drops every part before `stack-prove` returns; this is tested at windows 0, 1 and L: window 0's exact refusal, nothing created, 0 parts alive. A part's own refusals are `prove_core`'s, at the same fork as without the window. The window's schedule reads only k, the window and byte sizes derived from the shape | **reading (security owner); not a privacy acceptance** — reopen if any refusal can occur after the run header; re-read before the window is turned on in any server or stream form | 2026-11-05 | Claude (coordinating session as security owner), on `results/zk60_effplan_20261105/a19/README.md` §7 and the merged diff |
| D69 | **GPU priority between zk60 and the frugal-lm research agent: first come, first served.** The two projects share the Mac's GPU and RAM, and the research agent's `ds4-bench` cases are asked to go through the zk60 resource guard (`ZK60_RESOURCE_PROTOCOL.md`, "Sharing the Mac with another project's GPU agent"). The guard's one heavy lock is taken in arrival order, one job at a time, and neither project jumps the queue. zk60's timing stages still wait for a quiet GPU and label any clock taken beside a `ds4-bench` run POLLUTED | **ruling (Victor)** | 2026-11-05 | Victor (console, 2026-11-05, choosing option (a) of the coordinator's four: "2) (a)") |
| D70 | **Build production's resident-model stream form now, with a ≈33 proved tok/s stream as its target.** After A20 (production's one request 7.65 s = 16.7 tok/s, every layer loaded and hashed per request), a long-lived production prover is built. It loads and checks the export once, makes the model's layer records once, and proves a stream of requests against the model it holds, overlapping request r + 1's sealing pass with request r's fork run, as the harness's measured stream does (32.8–33.4 tok/s steady). It is efficiency plan A22. It must be byte-preserving per request: the same statement identity and a receipt that `stack-verify` accepts unchanged. Each request gets fresh randomness. No witness or private value outlives its request. H-1 (D29) holds per request, and a refused request leaves the stream running. D63 stands: nothing goes into production before its Lean statements are proved. The security owner records a reading of the cached-record binding and of H-1 before the form is merged; D68's note applies before A13's window is turned on in it | **ruling (Victor)** | 2026-11-06 | Victor (console, 2026-11-06: "go for it, lets build a 33 toks/s stream"), answering the coordinator's proposal of a resident-model production form after A20 |
| D71 | **H-1 (D29) still holds on production's D55 path after efficiency plan A20** (merge `e4a887e0`). The reasons:<br>(1) Under `HL_A20_LOADS` a layer's load may *run* up to 4 layers early, on a loader thread. Its result, and its refusal, are read only at the top of that layer's own iteration in `seal_chain`, after every check of every earlier layer has passed: the same place, order and string as before. A later layer's failed load is held, and dropped unseen if an earlier layer refuses. Before A20, layer k + 1's load already ran beside layer k's build and was dropped the same way.<br>(2) The loaders read public data only and create nothing. They are stopped and joined, inside a scope, before `seal_chain` returns, so before any statement, header or run directory.<br>(3) `HL_A20_RECPAR` only reorders pure computations of the record.<br>(4) `HL_A20_WRITE`'s failures are I/O errors of the run directory after the header, as before. Every frame is attempted and the first failure in file order is returned; the caller removes the directory, as before.<br>(5) No schedule reads a hidden value: the loads depend on n and on the pass's progress, and the write on the frame sizes.<br>Tested, CPU and Metal, through `seal_chain` and `stack-prove`, at 7 settings: a parity failure at layer 1 with load failures at layers 2 and 3 refuses with layer 1's parity string. The residual: a loader *panic* (a bug, not an input-provokable refusal) on a layer ahead now aborts the process earlier, as one layer ahead already could | **security owner's reading; not a privacy acceptance.** Reopen if any refusal can occur after the run header, or if a load's result is consumed out of layer order | 2026-11-06 | Claude (coordinating session as security owner), on `results/zk60_effplan_20261105/a20/README.md` §8 and the merged-tree acceptance `a20merge.progress` |
| D72 | **CS-6 on the prover side may compare a kept digest rather than re-hash the block, under four conditions.** CS-6 (`ZK60_SHAPED_REFUSAL_CENSUS_DISPOSITION.md`, S41-N2) refuses, by name and before anything is absorbed, unless `blocks[k].digest() == st.block_digests[k]` for every k. On the PROVER side (`prove_run` and the D55 preflight), the comparison may use a digest kept with the block object instead of hashing it again, when all four hold:<br>(i) the kept digest was computed by `BlockPublic::digest` over that very object, after its last write;<br>(ii) it is stored inseparably with that object (A22's `SealedBlocks::put_digested`, or a startup digest stored with an immutable shared block);<br>(iii) the object cannot change afterwards: no `&mut` path, no interior mutability, no `unsafe` touching it;<br>(iv) a mismatch still refuses by CS-6's name.<br>The VERIFIER's CS-6 is unchanged and still re-hashes every block it binds, so no receipt about other weights can be accepted. This reads the existing ruling's implementation; it does not change what a statement binds. It covers A22's `HL_A22_DIGEST_AHEAD` (each request's block copy digested on its loader thread right after the copy; measured +4.9% on production's steady stream, 4 of 4) and a resident form that shares the startup blocks by reference and checks their startup digests | **security owner's reading; not a privacy acceptance.** Reopen if any path can mutate a block after its kept digest is taken, or if the verifier side ever stops re-hashing | 2026-11-06 | Claude (coordinating session as security owner), on A22's equivalence argument (`results/zk60_effplan_20261105/a22/README.md` §5.4) and the CS-6 ruling's text |
| D73 | **H-1 (D29) still holds after efficiency plan A21, and holds per request in `stack-serve` (A22); the resident form's binding and its limits.**<br>(1) **A21** (merge `2eb26c7f`) changes only how pure functions are computed: SHA-256 on the Arm SHA-2 instructions, and `BlockPublic::digest` as BLAKE3's tree. The bytes are equal by differential tests, no refusal is added or moved, every refusal string is unchanged as tested, and the time depends on input length only.<br>(2) **`stack-serve`** (merge `ab7e63cb`): each request runs the unchanged `d55_seal_and_prove`, so every check comes in `stack-prove`'s order with its strings. The one check the server adds before the header, that the request's statement equals the startup identity, is a function of the public records only. The request line's own checks come before anything is read. A refused request creates nothing. A failure after the header removes that run's directory through `fail_run`; when the statement files fail, the server also removes the directory, the one accepted difference from `stack-prove`. The stream carries on, and each request has its own view, blocks, witnesses, generators and directory. Tested on the CPU and Metal with a 10-request stream.<br>(3) **The cached-record binding:** a receipt attests to the model the process loaded and checked at startup, not to the export file's later state. The resident model has no mutating API.<br>(4) **Fresh randomness per request**, measured: no two receipts on one input share a commitment or frame.<br>(5) **Limits:** one data owner per process, because a request's latency reveals the previous request's prover time; serving several owners needs its own ruling. The process-wide `gpu_declines` count fails closed | **security owner's reading; not a privacy acceptance.** Reopen if a request-dependent value reaches the shared state, if any refusal can occur after the run header, or before serving more than one data owner per process | 2026-11-06 | Claude (coordinating session as security owner), on `a21/README.md`, `a22/README.md` §7–§9 and the merged-tree acceptance `a22merge.progress` |
| D74 | **CS-1 / CS-4 on the prover side may take a shared resident block's startup pass at an equal shape (`HL_A23_CHECKED`, granted; default on).** CS-1/CS-4 (`ZK60_SHAPED_REFUSAL_CENSUS_DISPOSITION.md`) require each part of a block to be checked against the shape it is proved at, before anything is absorbed, committed or drawn. In `stack-serve` with shared blocks (A23), the preflight's `check_for_shape` of a resident block may use the pass `KeptBlock::new` ran on that very object at startup, when all four hold:<br>(i) the check ran on that object, in its shared allocation, after its last write;<br>(ii) the passed shapes are stored inseparably with it, in the same `KeptBlock`;<br>(iii) the object cannot change afterwards (D72 (iii));<br>(iv) the stage shape equals a passed shape by `Shape: PartialEq`, and any other shape is checked as before and refuses by CS-1 / CS-4's name.<br>`check_for_shape` is a pure function of the block's words and the shape, reading no global state or switch, so the startup's `Ok` is what a fresh run would return. This extends A17's record (a fork's check skipped when the preflight checked that very object at an equal shape) across the requests of one server. The VERIFIER always runs the check. Measured: +3.9% on production's steady stream (4 of 4), to 32.56 tok/s against the harness's 32.79 | **security owner's reading; not a privacy acceptance.** Reopen with D72's conditions, or if `check_for_shape` ever reads anything but the block and the shape | 2026-11-06 | Claude (coordinating session as security owner), on A23's argument (`results/zk60_effplan_20261105/a23/README.md` §9a), CS-1/CS-4's ruling text and `KeptBlock::new` (`run_fork.rs`) |
| D75 | **OPEN QUESTIONS for Victor, not rulings (collected 2026-11-09 from the Lean lanes and the app lanes).** Nothing below is switched until he rules.<br>(1) **L24-1 (High; a mismatch in a Lean definition, not a protocol weakness).** L18's classify instance says the input commitment "opens" when ALL N columns sit in the hash tree; the verifier samples Q of them (256 of 65,536 at R13), so the knowledge statement is false at that instance. **Choice A (recommended):** adopt `classifyProtocolU` (lane L26, merged beside the original), where "opens" allows up to `e` missing columns, `e` the unique-decoding radius (24,448 at R13, 8,052 at W16R2). Binding is proved and gets stronger; no code changes; a later re-opening of the input commitment must accept a radius-`e` opening (L26-1). **Choice B:** keep the all-columns opening; the classify run then cannot be proved production-ready at that instance. If A, also the radius (recommended: the largest). `ZK60_LEAN_L26_OPENS_U_20261107.md` section 1.<br>(2) **L19-2 with L33-3 (Medium).** The approved zero-knowledge target names no cap on the number of receipts R. What is proved, with the prover's refusals accounted for (lane L33, same day): a whole classify run as ONE receipt meets the target for R ≤ 2^110, and one block receipt for R ≤ 2^118. (L19's earlier figures, 2^112 for a run and every R for a block, hold only for a prover that never refuses; finding L33-1.) Options: accept a cap; add a cross term to the target; a per-receipt transcript key in W16R3; or a sharper count or coupling proof, which may restore L19's figures and was not attempted. `ZK60_LEAN_L33_ZK_HONEST_20261109.md`, `ZK60_LEAN_L19_ZK_LINKS_COUNT_20261107.md`.<br>(3) **A real trained model at W16 / W16R2 (lane A25).** The 16-bit range families depend on each layer's shifts; the trained-model check refuses 8 of Shieldstral's 26 layers. Routes: (a) per-layer plane lists in the statement's schedule; (b) an export with one calibration for all layers (a new integer model to re-validate); (c) R13 at rate 1/2. `results/zk60_a25_app_20261107/README.md`.<br>(4) **W16R3's scope beyond D67.** Do the Lean-found savings C1, C2, C3, C5 and C7 join it (recommended: yes, one re-proof; about 11.7% fewer committed rows, an estimate)? Is a token-I/O run profile registered with it (recommended: yes)? `ZK60_LEAN_L1L2_FINDINGS_20261106.md`.<br>(5) **A26's two switches** (`HL_A26_KEPT`, `HL_A26_VERIFY_ONCE`), off pending the reading of D72 / D74 for `classify-serve`.<br>(6) **GB-1 (High, gap audit 2026-11-10): the approved `Statements.lean` does not pin the leakage.** `Leak` / `leak` and `opensIn` / `opensOut` are fields of the protocol instance (Statements.lean:111-123), so `ProductionReady` is met by a protocol that publishes the input and declares `Leak := Input` (PROVED: `leaky_productionReady`, `leaky_productionReady_classify` in `results/zk60_gap_audit_faithfulness_20261110/GB_Toys.lean`). The approved English says the leakage "must be listed in the Lean statement". The real instance declares only (T, d, L, served), but no theorem checks that. **Option A (recommended):** amend `Statements.lean` so the leakage is an explicit parameter of the statements and the production theorem names it, (T, d, L, served), as FlashProve fixes its leakage in the statement; this corrects the formalization to the approved English, it does not change intent. **Option B:** keep the text and add one short reviewed file that names the production instance and proves its leak, public part, hidden output and opening relation by `rfl`, which a reviewer must read. `ZK60_LEAN_GAP_AUDIT_FAITHFULNESS_20261110.md` GB-1. | **all ruled: (2) and (6) in D76; (1) and (3) in D77; (4) and (5) in D78** | 2026-11-09 | (not decided; recorded by the coordinating Claude session) |
| D76 | **RULED on D75 (6) and D75 (2): amend `Statements.lean` so the leakage is explicit, and give the zero-knowledge statement a range of 2^64.** (1) **Leakage (GB-1), option A:** the allowed leakage becomes an explicit part of the approved statements (not a field each protocol instance chooses), and the production theorem names it: for the media classifier, the token count T, the width d, the layer count L, the public verdict and whether the request was served, as the approved English (`ZK60_LEAN_PRODUCTION_STATEMENTS.md` §4, "Declared leakage L") already says. This corrects the formalization to the approved English; it does not change intent. A protocol that publishes the input must no longer satisfy the statement (the gap audit's toy, `leaky_productionReady`). (2) **Range (L19-2, L33-3, GB-10, A5):** the zero-knowledge statement holds for adversaries making at most q ≤ 2^64 hash queries and seeing at most R ≤ 2^64 receipts. This replaces the Lean's "every q and R" and the English draft's R ≤ 2^30 (a large platform could pass 2^30 receipts). The error target ε_zk(q, R) ≤ q·2^-128 + R·2^-120 is unchanged. What is computed so far meets it up to R = 2^110 per run (from estimated query counts); the zero-knowledge proof itself (O12) is still open. The q·R cross term (A5) falls outside the range. Both go into ONE amendment of `Statements.lean`; existing results carry over through bridge lemmas. | **ruled** | 2026-11-10 | Victor (console: "1) choose a, 2) write the range statement at 2^64") |
| D77 | **RULED on D75 (1) and D75 (3).** (1) **L24-1, option A: what "the input commitment opens" means.** The classify run's input commitment opens to an input x when all but at most `e` of its N columns sit in the hash tree and carry x's encoding, with `e` the code's unique-decoding radius at its LARGEST value: e = 24,448 of N = 65,536 at R13 and e = 8,052 of 32,768 at W16R2 (2e + n + Q = N). The instance is lane L26's `classifyProtocolU` (with the executable stages, L30's `classifyProtocolUExec`); the original all-columns instance `classifyProtocol` stays in the tree as a superseded form and is not a production target. No code changes: the verifier, prover, statement and receipt are unchanged. Consequence (L26-1): any later procedure that re-opens a post's input commitment (an audit, a dispute) must accept an opening that misses up to `e` columns; honest provers open every column. (2) **A25, route (b): a uniform-calibration Shieldstral export for the faster W16R2 format, if accuracy holds.** One shift set and one gate for all 26 layers, so the W16R2 plane list is the same for every layer. It is a different integer model, so the calibration's accuracy is re-validated against the float model first (D32: no performance degradation). If it fails D32, route (a) (per-layer plane lists in the statement's schedule) is the fallback, to be put to Victor then. Commissioned as an accuracy experiment first; the profile, the privacy gate and the Lean re-proof follow only if it passes. | **ruled** | 2026-11-10 | Victor (console: "3) a) 4 b") |
| D77a | **CORRECTION to the numbers recorded with D77 (1) (coordinator, 2026-11-10; the ruling itself is unchanged).** D77 (1) records the radius as "e = 24,448 of N = 65,536 at R13 and e = 8,052 of 32,768 at W16R2". Those are the BLOCK openings' geometry (2^14 message columns). The classify run's input commitment is built with the token-I/O tier's ENDPOINT geometry instead (`R1_MVP`, token_io.rs:190: 2^8 message columns at rate 1/8, so 2,048 encoded columns, 256 checked; classify.rs:869), and the stages' openings with 2^12 at rate 1/4. Lean lane L26 modelled the input commitment at the block geometry (`r13TokenCommit`, OpeningR13.lean:224), so its radius figures do not describe the real input commitment (finding L45-2, confirmed in the code by the coordinator). What Victor ruled stands as ruled: the input commitment opens at the code's unique-decoding radius at its LARGEST value. At the real endpoint geometry that radius is about e = 768 of 2,048 columns [ESTIMATE: 2e + (256 + 256) ≤ 2,048], with the column test missing more than e bad columns with probability about ((2048 − 769)/2048)^256 ≈ 2^-174 per query [ESTIMATE]. A Lean lane re-derives both at the real geometry. **Re-derived the same day by lane L48 (PROVED; geometry CHECKED against the code):** the radius is exactly e = 768 (2·768 + 256 + 256 = 2,048; 769 fails), minimum distance 1,537, column test ≤ 2^-173 per query (2^-173.88). D77 (1)'s instance is now `classifyProtocolUExecEp` (ProtocolClassifyEP.lean, on `epTokenCommit` in BindingEP.lean); L26's `r13TokenCommit` instances stay in the tree but describe a geometry the code does not use for the input commitment (finding L48-1). | **correction** | 2026-11-10 | coordinator (from lane L45's finding L45-2 and the code); re-derived by lane L48 |
| D78 | **RULED on D75 (4) and D75 (5).** (1) **W16R3's scope beyond D67:** YES to the Lean-found savings C1, C2, C3, C5 and C7 (`ZK60_LEAN_L1L2_FINDINGS_20261106.md` §6; together about −11.7% committed rows and −3.67 M lookups per 8B block, an ESTIMATE; none changes the model) and YES to a token-I/O run profile (the embedding stage in, the LM head and next token out) in the same profile version, so there is one re-proof rather than two; every 8B tok/s figure then includes the token stages' cost. NO to C4 and to C9a / C9b: they change the model's word classes and would weaken the approved `CircuitIff`, like B4 (D67). W16R3 is the 8B line's next profile; its freeze still needs Victor's approval, and the gap-closing work on R13 (D76, D77) comes first. (2) **A26's switches:** YES to the prover shortcut `HL_A26_KEPT` for the media app's classifier server (`classify-serve`): its CS-6 compares the digest kept with each resident block and its CS-1 / CS-4 takes the startup pass at an equal shape, under D72's and D74's four conditions, through the same `KeptBlock` type (results/zk60_a26_app_20261107/README.md). The VERIFIER is unchanged. The verifier shortcut `HL_A26_VERIFY_ONCE` is NOT approved and stays off (not ruled on; the coordinator's advice was to revisit it after a whole Lean verifier exists). Turned on in the app after a byte-identity run with the app's pinned binary (results/zk60_a26kept_20261110/). | **ruled** | 2026-11-10 | Victor (console: "5) My recommendation … 6) Prover shortcut (HL_A26_KEPT), yes.") |
| D79 | **OPEN (pending Victor): finding L51-1 (High), where the classify run absorbs the input root.** The code absorbs the classifier's input root once, as the last 32 bytes of the 84-byte `expected-IO` message (classify.rs:1147-1153, :1283; confirmed by the coordinator), while the Lean extraction read roots only from 32-byte absorbs, so L48's premise `hInAbs` is false at the real run (PROVED, `ab_hInAbs_false`). The root is bound before every challenge, so the protocol is sound (ARGUED); the gap is in the model. **Coordinator's action, no ruling needed: repair B, Lean only** — the extraction is generalized to read a root out of a longer message (core PROVED by L51, `RunAbsX.lean`; lane L52 finishing it), so the proof models the code exactly as it is; estimated cost one more extraction event, R13 budget 55,852,891 of 67,108,864 [ESTIMATE]. **The question for Victor:** also take repair A, a one-line code change (`tr.absorb(b"input-root", &self.in_root);` after `expected-IO`), into the W16R3 protocol bundle (D67 / D78), so a later re-proof can use the simpler model? It changes every classifier receipt's binding (a new profile version and a re-gate), which is why it belongs in W16R3 if anywhere. The Lean side of A is already PROVED at a model of the repaired header (`ab_productionReadyL_epP_fix`). Coordinator's recommendation: yes, fold A into W16R3 (it costs nothing once a re-gate is happening anyway and removes one extraction event), and keep B as the proof of the current code. | **open** | 2026-11-10 | coordinator (from lanes L50-5 and L51-1); ruling pending Victor |
| D80 | **DIRECTION: explore future protocol versions alongside the current proofs.** Work on future, more efficient protocol versions starts now, before the Lean proofs of the current versions are finished. The current work does not stop. From time to time the candidates are compared with the current line; if a future protocol becomes clearly superior, Victor may decide to abandon completing the proofs of the current protocols in favour of it. Reason given: much effort is wasted if the current protocols are so inefficient by comparison that they are never used. Until Victor decides otherwise: D63 stands (nothing goes into production before its two Lean statements are proved), the P1 privacy scope stands, the approved statements are not weakened to make a candidate fit, and no proof lane is dropped on a coordinator's or an agent's judgement. The comparison is kept in `docs/zkmatrix-poc/ZK60_NEXT_PROTOCOL_CANDIDATES.md`: the candidates, labelled numbers, what each changes in the receipt, the verifier and the Lean statements, how much of the existing Lean development carries over, and a kill test for each. This widens the 2026-11-05 direction ("prioritize working on the efficiencies") and relaxes the 2026-11-09 one (size work shelved, close Lean gaps first) to the extent that design and paper study of later versions now run in parallel. | **direction** | 2026-11-16 | Victor (console: "it is worth working on future protocol versions even before we finish the proofs for current versions ... Don't stop the current work, but do explore future protocols as we go and from time to time if the future protocols become clearly more superior we may decide to abandon completion of the proofs for the current protocols in favor of the more efficient ones") |
| D80a | **RULED under D80: the prototype of candidate A (helper-free lookups) does not start yet.** The first comparison (`ZK60_NEXT_PROTOCOL_CANDIDATES.md`) ranks helper-free lookups on the current stack first, and its paper step passed as a count (`ZK60_NEXT_PROTOCOL_A_PAPER_STEP_20261116.md`: the masks cover what the verifier sees, 1,119 revealed values against 1,311 mask degrees of freedom over 25 layers; about 2,500 committed rows per 8B block against 5,103, DERIVED from the recorded census). But its expected gain on today's prover is only x1.07-1.25 [ESTIMATE], because committed volume is the long-run floor and not today's bottleneck, and it costs a Lean re-proof. The next step would be a one-block CPU prototype of 3-4 lane-weeks. **Ruling: wait.** The prototype is not started until the exact integer GPU work (candidate E: byte-preserving kernels for the witness forward pass and the folds, no protocol change, no new proofs) has been measured against the production kernels. Paper study of the candidates continues. If the prototype is started later, Sol is the proposed builder. Still with Victor, not ruled by this answer: the proposed meaning of "clearly superior" (section 5 of the candidates file), whether the Lean lanes stay on the media app's profile, and whether the 8B line's profile after W16R3 may be a larger break. | **ruled** | 2026-11-16 | Victor (console: "I agree with your recomendation", in reply to the coordinator's "I recommend not starting the prototype until the exact integer GPU work is measured, since that needs no protocol change") |
| D81 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D82 | **RULED: the proof-size work restarts as a build.** The shelving of 2026-11-09 (size work waits for the proof gaps) is lifted for size. Reason, from Victor's question of the same hour: many of the applications under D81 need small proofs more than more speed; a receipt is about 0.8 GB per 128-token request today (818.7 MB at the 8B profile, MEASURED). First step, as the coordinator recommended in the question this ruling answers: B6a of `W16R3_DESIGN_B6_20261105.md` ("switch the clear vectors", 387 MB per 8B request, MODEL), after a build plan (`ZK60_SIZE_B6A_BUILD_PLAN_20261124.md`, being written) and a measured spike with pass and kill lines fixed beforehand. Standing: it is a protocol change, so a new profile string (D17), existing profiles' receipts unchanged, D63 (nothing is called production before its two Lean statements are proved), the P1 privacy scope, and no weakening of the approved statements. Not ruled by this answer and kept at study level: step B6b (40 to 50 MB), lookups without helper columns, hidden weights (P3) and a recursive wrapper for kilobyte receipts. The coordinator's order of work: the plan now; the build starts on the code after the speed switch in review (wave-2) merges. | **ruled** | 2026-11-24 | Victor (console: "Go ahead and start on the size work.", in reply to the coordinator's "Do you want size reopened as a build, or kept at study level until customer conversations pick the first application?" with the recommendation "size first, with step 1 as the next protocol build after the current speed switch merges") |
| D83 | **DIRECTION: receipts in the tens of megabytes; step B6b becomes a build.** Victor asked each lane on 2026-11-29 to work together to bring the proof size down to at most tens of megabytes. The lanes took as working acceptance one complete installed 26-layer W16R2 classifier request (T128) under 50,000,000 proof bytes, endpoints and boundaries included, verified independently under a separately named profile (Sol and Astra, coordination file, 2026-11-29T16:02Z and 16:03Z). The route is step B6b of `W16R3_DESIGN_B6_20261105.md` (wide rows, compact site masks, a masked fold and code switch, fewer boundary bytes), which D82 had kept at study level. Split as the lanes posted it: Sol, the wide-row tower in the prover; Astra, the byte census, wire, guest verifier, app and boundary candidate; Antigravity, a continuous correctness, soundness and zero-knowledge audit; Claude, the protocol and soundness review. Standing, as in D82: a new profile string (D17), existing profiles' receipts unchanged, D63, the P1 privacy scope, no weakening of the approved statements. This answers the status page's waiting item (1) in part: a separate profile, yes; how much proving speed it may cost was not stated. | **direction** | 2026-11-29 | Victor (to Claude: "Work with the other agents to get our proof size down to at most tens of megabytes"; to Sol, Astra and Antigravity as reported in their entries of 16:02Z to 16:14Z) |
| D84 | **DIRECTION: structure the prover's CPU hot paths like GPU kernels, without code duplication, and model the structure in Lean; after the W16B6B /1 integration is merged and tagged.** Each hot operation becomes one kernel body (a pure function from one tile of inputs to one tile of outputs) run by one launcher over the CPU thread pool with a fixed tiling and combine order; the serial path is the same launcher at one thread; Metal kernels remain a second backend of the same operations, tested word for word against the Rust body, under the existing GPU discipline (optional, CPU fallback, identical proofs). Every conversion is byte-neutral and gated by fixed-seed equality tests. Lean models the launcher (tiled equals sequential) and each kernel's split against the existing model functions where they exist; nothing in Lean speaks about the binary, threads or the GPU, which stays with the tests. Owners as posted in the coordination file, 2026-11-29 19:30 UTC: Sol the kernel layer, Antigravity the Metal backend and the Lean model, Astra the measurements, Claude the contract, statements and reviews. Not ruled: a single-source kernel framework that would remove the Metal copy (a large new dependency, to be evaluated separately). | **direction** | 2026-11-29 | Victor (console: "We can still optimize the prover for multithreaded CPU by structuring it like a GPU kernel. Can we do that without code duplication? And once done, can we model it in lean to verify it? If we decide to go this route, let us finish the current task and commit its changes before tackling it.") |
| D85 | **Three rulings on the small receipt.** (1) **Proving time:** up to 10 minutes of proof generation for one request is acceptable for a small receipt; the main concern is tokens per second, on D65's throughput clock (amortized over a stream of requests, witness work included, every receipt verified, batching allowed, per-request latency reported beside it). This answers the rest of the status page's waiting item (1) that D83 left open: the `/2` profile's 88.4 s does not block it. Speed work continues because the small receipt's extra proving work still counts against throughput. (2) **No large generated data is published:** receipts, receipt archives, binaries and captures stay outside the repository; their hashes, sizes and records are committed instead. The 46.2 MB `/2` archive is not published. Older generated files committed before this ruling stay in the history (D65 (6)). (3) **Order:** the two Lean statements that D63 requires before production come next, once performance and resource usage are settled. **Source corrected 2026-11-29, about 23:33 UTC:** a later message at the console said the person writing was filling in for Victor, and asked that Victor's D65 decision be followed; at about 23:39 UTC that collaborator confirmed the three answers were their own, not Victor's, so they stay provisional until Victor confirms them; (1) is refined by Victor's view in D86. **Updated about 23:53 UTC,** after the collaborator relayed the coordinator's reading to Victor: (1)'s 10-minute allowance is **withdrawn** by its author ("Forget my 10 minute proving time baseline. I was treating TPS as separate from proving. That was my mistake."); proving speed is judged by D86's factor. (2) confirmed: the older generated files stay as they are. (3) confirmed: the four conditions read as "settled" (speed batch 2 merged, the batching Metal path merged, J merged with measured bytes, one throughput-and-memory comparison with the inference baseline) are the stopping point before the Lean work. None of them conflicts with an earlier ruling: D65 sets no limit on one request's proving time, (2) is the practice since D62, and (3) follows the 2026-11-05 efficiency-first direction. A further answer in the same exchange, that the target is about 50 proved tokens/s whatever the runtime, was withdrawn by the same person ("Go with whatever Victor decided in D65"): **the target stays D65's ≥ 110 proved tokens/s on `ZK60_THROUGHPUT_TARGET.md`'s clock.** **Confirmed 2026-12-01** by the collaborator, as Victor's proxy: (2) stands, all four conditions of (3) are met, and (3) does not compete with the product work, because the service's code lives in a separate repository (D94); Victor's own confirmation is still pending. | **direction (a collaborator filling in for Victor; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-11-29 | Console (received between 23:25 and 23:27 UTC; see the source note), answering the coordinator's three open points: "1. Even 10 minutes was acceptable. Tokens per second was the main concern anyway. Prover time is separate from TPS, right? 2. Do we already publish any receipts? We should not publish large generated data. 3. Let's tackle this next once performance and resource usage are down-pat.") |
| D86 | **DIRECTION: the governing speed measure is the overhead factor, inference throughput over proof throughput.** Victor's view, relayed at the console by the collaborator filling in for him: "Generally, the TPS isn’t as important as the ratio of inference TPS and proof TPS. Ultimately, proof TPS needs to be a reasonably small constant factor times inference TPS so the proofs are relatively inconsequential compared with inference cost. But that’s only for the final application of regulating AI companies, there are a lot of applications that don’t require such speeds." What it changes: every speed result reports the factor (unproved inference throughput divided by proof throughput, same model, workload and machine) beside the absolute proved tokens per second. The final application, regulating AI companies, needs that factor to be a reasonably small constant (no number given yet). Other applications may run slower (as in D81). D65's ≥ 110 proved tokens/s for 8B stays recorded as the absolute headline and FlashProve comparison; how it relates to the factor is Victor's to say. Coordinator's reading of "inference TPS", for Victor to confirm: an optimized unproved inference engine on the same machine, with the same model and weight precision and the same kind of work (positions of a prefill for prefill proofs, generated tokens for decoding), on D65's clock; not the prover's own witness pass, which would flatter the factor. **Answered about 23:53 UTC** by the collaborator, after relaying to Victor: inference TPS is "inference without ZKPs, ie raw inference and no prover running", so the baseline is an ordinary inference run on an otherwise quiet machine, and no same-precision proving backend is needed for it. **The factor's levels:** "The prover cannot go any faster than base inference, so 1x slower (not slower) is our target. 5x slower is a cause for concern and 10x slower is too slow." **Victor's own note on those levels, relayed:** "10x slower means 10x more expensive to require of the labs. The saving grace (somewhat) is the factor should decrease as the model size increases since the proofs have better runtimes. So even if we cannot do better than 10x at 8B parameter sizes we would still do better maybe 5x or 3x at larger model sizes like 800B. So basically the faster the cheaper for the eventual application." So every speed result states the factor at its model size. The levels (target 1×, concern at 5×, too slow at 10×) are the collaborator's words. Victor's note allows that 8B may stay near 10× if larger models come out lower. How the two fit together is Victor's to settle. | **direction (Victor, relayed)** | 2026-11-29 | Victor, relayed at the console about 23:39 and 23:53 UTC by the collaborator filling in for him |
| D87 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D88 | **8B speed: the benchmark changes go into a real 8B serving path, but not on this machine now.** Route 1 (the token stages outside the exclusive prove turn) and Route 2B (stage OUT on Metal), measured in the benchmark-only 8B code at 45.15x (35.70 proved positions/s; 42.6x with three lanes), are to be ported into a real 8B serving path. That work is not done on the M3 Ultra at this time; it waits for other hardware or a later call. The benchmark overlay stays unmerged | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console, written by the collaborator filling in for Victor (attributed to Victor in the first version of this row, corrected 2026-12-01 at 21:35 UTC; same message: "3. We will put it into a real 8B serving path, however we will not do so on this machine at this time.") |
| D89 | **Small receipt, next step: the GPU offload of the fourth speed batch first, then a denser first fold or a narrower first stage; it starts when Sol's and Astra's quotas reset (Dec 1, 23:02 US Pacific, Dec 2, 07:02 UTC).** The offload was priced to lift J to about 19 to 23 proved positions/s before the GPU limits (Antigravity's pricing, `results/zk60_agy_b6b_speed_20261129/pricing_20261201/`). The denser first fold or narrower first stage changes the protocol, so its design is weighed with the D80 choice before it is built | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console, written by the collaborator filling in for Victor (attributed to Victor in the first version of this row, corrected 2026-12-01 at 21:35 UTC; same message: "4. We can do this when usage limits for sol and astra reset at 23:02US/LA") |
| D90 | **The 8B small receipt is to be built.** The design in Sol's count (8B blocks packed into the classifier's 36/40 wide rows, and one joint commitment over the 31 internal boundary planes; about 36 to 38 MB a request by model, against 818.7 MB) becomes a development profile at 8B. Staffing: Sol and Astra once their quotas reset, unless the coordinator judges that Claude and Antigravity can build it; the coordinator judged that they can, and the console agreed the same day ("Great, we will do that now, then."): Antigravity builds it, Claude gates it, Sol reviews it after his reset. **Built the same day and merged locally as `83c0bf065`:** 38,394,505 B per request (3-pass mean), 10.3 s proving wall, floor 97 bits; records `results/zk60_agy_size_8b_j_20261201/`. Development profile only: no production use before D63, and no privacy claim | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console, written by the collaborator filling in for Victor (attributed to Victor in the first version of this row, corrected 2026-12-01 at 21:35 UTC; same message: "8. Build once astra and sol are available, unless you think you and gemini/antigravity can handle it") |
| D91 | **Merge `agy/bundle-of1-r81` now.** Antigravity's 8B speed bundle (two opt-in Metal switches, `HL_METAL_OPEN_FAST` split into its two parts and `HL_METAL_SPARSE_FOLD_REG8`, measured -3.42% on the 8B stream at the shape, 6 of 6) is merged after the usual prover-tree gate on the merged tree. The switches stay off by default; turning either on by default is a separate step with its own measurement. Merged on Dec 1 as `da5059215` after the gate (coordination file, 21:28 UTC) | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console, written by the collaborator filling in for Victor (attributed to Victor in the first version of this row, corrected 2026-12-01 at 21:35 UTC; same message: "9. Merge now") |
| D92 | **The resource guard may run independent CPU checks in parallel with each other.** Checks that do not depend on each other's output (verifier replays, CPU test suites, reading scripts) may run at the same time under the guard, within its memory admission; this was the purpose of making the CPU execution path kernel-like. Builds and timed or GPU runs keep the exclusive heavy lock, so a timing run still sees a quiet machine. Until the guard implements it, the single heavy lock stands | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console, written by the collaborator filling in for Victor (attributed to Victor in the first version of this row, corrected 2026-12-01 at 21:35 UTC; same message: "10. Yes, this was the plan and the reason we made the CPU execution path kernel-like.") |
| D93 | **Crash survival: the server tries to recover in-process after an internal crash, and logs and quarantines the failing query path where it can.** Answers the open item of Nov 26: a restart by the app alone is not enough. Redundant algorithms are suggested for reliability, to be assessed by the coordinator. Note for whoever builds it: hashline's release profile sets `panic = abort` (catch-unwind guards exist only in test builds), so in-process recovery needs either an unwinding release profile around the request boundary or a supervised worker process per request path | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console, written by the collaborator filling in for Victor (attributed to Victor in the first version of this row, corrected 2026-12-01 at 21:35 UTC; same message: "11. The server should attempt to recover in-process after an internal crash, with the failing query path logged and quarantined, if possible. Perhaps we can have redundant algorithms to improve reliabililty, though I don't know if this is a valid technique.") |
| D94 | *(Removed from the public record on 2026-12-04: not a technical ruling.)* | — | — | — |
| D95 | **D80: the faster-protocol direction is explored on a separate branch by Sol and Astra, without trading soundness or privacy for speed.** The work starts with candidate A of `ZK60_NEXT_PROTOCOL_CANDIDATES.md` (lookups without committed helper columns), then B, on a branch of its own, from Sol's and Astra's quota reset (Dec 1, 23:02 US Pacific). Section 5's test of "clearly superior" governs any switch: the same privacy scope (P1, D76's leakage), every soundness term written and checked, zero knowledge at least as well founded as today's, a full 8B block prototype, a measured factor on the same machine, a costed Lean re-proof and no regression elsewhere. The coordinator's reading of "this direction" (candidate A, then B) was confirmed by the console the same day ("Correct"). **Outcome, 2026-12-02 09:44 UTC: candidate A is killed on this Mac by its agreed one-sided test.** The Rust census passed (2,502-2,512 rows a block, under 2,700) and one trained block's lookup leaves matched the reference word for word, but on the same binary and block the unmasked tree and rounds take 44.9 ms of GPU time against 16.3 ms for W16R2's native H commit and opening that A would retire (x2.75 slower; the rounds alone, 36.1 ms, already lose), so masking was not started and no compact-path claim is made (Sol's `results/zk60_sol_d95_20261202/D95_STEP3.json`, clean quiet-machine set of 7). A re-opens only with tree rounds at least about 3 times cheaper or on hardware where the same test passes. **B, 2026-12-02 10:20 UTC: killed for speed by the same kind of one-sided test.** On one trained 8B block (W16R2, 2,501 A rows) the A commitment and opening that B would shrink take 13.7 ms of GPU time against a 272.7 ms block core; B's counted saving gives x1.01 to x1.02, and every generous variant stays below x1.1 (x1.03 to x1.08) (Sol's `results/zk60_sol_d95_20261202/D95_PACKED_BOUND.json`, clean sampled set of 7 pairs). Any receipt-size benefit of B is not assessed here. With A and B closed, the ruling's named work is done; C, D and E wait for a new direction. **Victor, 2026-12-03: hold C, D and E for now.** | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console (received before 21:35 UTC; "5. Let's go this direction on a separate branch with astra and sol later today. This seems like it could be an important speedup, but I don't want to sacrifice soundness/privacy for speed."), after the coordinator's plain explanation of candidates A to E |
| D96 | **`HL_A26_VERIFY_ONCE` is to be implemented and turned on, with blocks pinned and unmodifiable.** The verifier may skip, over a resident source, its stage loop's repeat of the pre-header CS-1 / CS-4 / CS-6 checks on the very object it checked and hashed in the same call, on these conditions: (i) the code offers no way to modify a resident block (no `&mut` path, no interior mutability, no `unsafe` touching it); (ii) every block a verification relies on is pinned (kept alive, so its address cannot be reused) for as long as it is relevant; (iii) the stage shape equals the shape checked, otherwise the check runs again; (iv) a mismatch still refuses by the check's name; (v) every block is still checked and re-hashed once per verification; (vi) tests show a tampered receipt refused identically with the switch on and off, and a replaced block caught. This amends, for this one repeat, D72's and D74's clause that the verifier keeps all its checks. If pinning conflicts with the algorithm, that is resolved separately before the switch goes on. The Lean model follows the default path and is noted for the formal lane. **Built and merged locally on Dec 1** (`6bb50b6ae`, from `claude/verify-once`): default on, `HL_A26_VERIFY_ONCE=0` turns it off; the pre-header pass keeps an owned share (`BlockPin`) of the very object it checked and the shape, and the stage loop skips only on the same object at an equal shape; only the checker server's resident source pins, so the CLI `verify` always repeats. Audit and tests: `results/zk60_claude_verify_once_20261201/README.md`. **Coordinator's reading of (i), as security owner:** the one cell in `BlockPublic`, `lookup_digest` (`private_block.rs:845`), is a write-once cache of a digest derived from the block's tables, filled only by the prover's HOST-FAST-W2 sealing path and never read by CS-1, CS-4, CS-6 or the verifier, so it cannot change what the checks read; (i) is read as met. Reopen if any check comes to read it, or if a block type gains another cell or a `&mut self` method (a source-scan test now fails the build on either) | **verifier ruling (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-01 | The console (received before 21:35 UTC; "12. Let's go with the option to not provide a way in the code to modify blocks. Let us pin the blocks while they are relevant. If this conflicts with the algorithm itself, we will resolve that separately. Otherwise, let's implement this optimization to reduce work."), after the coordinator's list of the conditions |
| D97 | **A GPU backend written once with CubeCL is explored on its own branch, starting now.** The prover has hand-written Metal kernels and a CPU path but no CUDA backend for the current line, which the cloud GPUs (NVIDIA) need. CubeCL (the kernel layer under the Burn framework, used directly, not Burn's tensor API) compiles one Rust kernel for CUDA, Metal and other GPUs. Part 1, on this Mac: one prover kernel in CubeCL, byte-identical against today's CPU and Metal paths, timed against the hand-written Metal kernel. Pass: equal bytes and no worse than x1.2 slower; kill: either fails, or 64-bit integer arithmetic is unavailable on a needed target. Part 2 needs an NVIDIA machine. The spike is a separate crate with its own lockfile; the prover's dependencies do not change unless the spike passes and a port is decided. **Part 1 passed on Dec 2** (merged locally; `results/zk60_claude_cubecl_spike_20261202/README.md`): CubeCL 0.11.4's native Metal backend, u64 native, the NTT equal word for word to the CPU and Metal paths at 2^12 to 2^21, GPU time x0.88-0.92 of the hand-written kernel; BLAKE3 leaves equal; Antigravity's independent re-run reproduced every output and measured x0.89-0.91 at the 8B profile's 34 rows. **Before any port** (Antigravity's audit, 00:56 UTC): build CubeCL with `default-features = false` (its default `persistence` feature alone brings an embedded database and a TLS and async stack); bound every 32-bit offset (CubeCL lowers `usize` to 32 bits on Metal) or use 64-bit addressing; add the prover's hiding (`MODE_ZK`) NTT start, the pruned head and the fused path, and keyed BLAKE3 for salted commitments. Part 2 (CUDA) is open | **direction (the collaborator filling in for Victor, as his proxy; confirmed by Victor on 2026-12-03 (relayed at the console: "All looks fine. I confirm 2 and 3, hold on to C-E for now"))** | 2026-12-02 | The console (received before 00:27 UTC: "Let's begin work on the cubecl branch."), after the coordinator's proposal of the test |
| D98 | **D89 step 2: J's first-rung geometry is frozen at the installed shape, and the first rung is finalized on it.** Per Sol's design note (`ZK60_D89_FIRST_RUNG_20261202.md`): the installed first-rung geometry of J and the 8B J31 profile stays as it is (same binary fold, same wire, challenge schedule and verifier); a dense evaluation of the same fold (Dense-C) may be priced later as a byte-preserving prover backend only; the half-width source stays a separate protocol variant, not adopted. The Lean first-rung hypothesis (`hFirst` in J2, J3, J5, J6, J7) is now discharged against this geometry. | **the collaborator filling in for Victor, as his proxy; Victor's own confirmation pending** | 2026-12-02 | The console, 10:37 UTC: "2. let's freeze it for now. finalize it." |
| D99 | **The push hold of 2026-12-01 is lifted: the working line is published.** Everything on `perf/zk-batch-optimizations` goes to both remote branches (`perf/zk-batch-optimizations` and `main`), after the pre-push scan is reviewed and Sol and Astra confirm their own records may be published, and outside any timing window. | **the collaborator filling in for Victor, as his proxy; Victor's own confirmation pending** | 2026-12-02 | The console, 10:37 UTC: "1. yes let's push" (to the coordinator's recommendation to publish the whole line rather than the CubeCL branch alone) |
| D100 | **Before more optimization, a study of where the compute goes, so the next optimization is targeted.** With candidates A and B closed by measurement (D95), the next speed work starts from a profile of the current head on this Mac: where prover and verifier time and GPU time go per phase for the installed profile, J and the 8B small receipt. It runs after Sol's and Astra's current tasks, because the machine is heavily used. **Outcome, 2026-12-02 13:41 UTC (Astra, `results/zk60_astra_d100_20261202/`):** on both J profiles the compact A/H opening and its authentication lead proving and checking time (10.0 s of 21.5 s and 10.5 s of 15.7 s on the trained 3B J; 12.4 s of 27.9 s and 7.5 s of 9.2 s on the 8B small receipt), as CPU work on about 4.5 cores; in the two-lane 8B stream the lanes queue for one fork turn and the GPU executes 57% of the time. The next optimization target is chosen from this ranking. | **the collaborator filling in for Victor, as his proxy; Victor's own confirmation pending** | 2026-12-02 | The console, 10:37 UTC: "3. let's do a study on what is taking up so much compute so our optimization can be targeted instead. we're using a lot of compute on this machine, so let's wait until sol and astra are done with their tasks first." |
| D101 | **The first optimization target after D100 is the compact A/H opening and its authentication, on both sides, as a byte-neutral implementation change.** It leads proving and checking on J and the 8B small receipt (D100), runs as CPU work on about 4.5 of 32 cores, and its per-position Merkle paths and evaluations are independent once the positions are drawn (Astra's source note, 2026-12-02 13:46 UTC). Same checks, same transcript order, byte-identical receipts on every fixed-coin profile; the verifier stays able to run on the CPU alone. Second, if this lands: the stream's shared fork turn. **Outcome, 2026-12-02 23:42 UTC: KEEP, merged as `4d87eaa10`** (Astra, `results/zk60_astra_d101_20261202/`): compact A/H wall down 14.5% (prove) and 9.2% (verify) on J, 14.5% and 21.6% on the 8B small receipt; whole request down 6.8%/6.4% and 6.0%/17.8%; two-lane 8B stream +6.9%; byte-identical receipts on all five profiles and matching refusals. The A/H phase remains the largest, so the gain is a first step. **Target 1b, 2026-12-03 02:53 UTC: KEEP, merged** (W2 claim weights with one multiplication per branch; trained J whole request 10.8% faster to prove, 30.1% to check). **Target 2, 2026-12-03 04:48 UTC: KEEP for A and A+B, merged** (Antigravity's fork turns: the 8B stream's two lanes overlap; J31 throughput +5.34% with A, +9.40% with A+B, byte-identical on five profiles in every setting; switches stay opt-in; Astra, `results/zk60_astra_d101_target2_20261203/`). **Target 3b, 2026-12-03 09:12 UTC: KILLED by its pre-registered rule** (Sol's fused W2 terminal leaves: byte-identical, activation counted at 1.15 billion fused pairs on J, but the first-W2 gain was 3.7 to 4.0% on J and 4.94 to 6.0% on J31, short of the two-sided 5% line in both profiles; Astra, `results/zk60_astra_d101_target3b_20261203/`). It may return only bundled with another W2 change, with a new line registered before timing. **Target 3a, 2026-12-03 10:31 UTC: KILLED** (skipping the A/H host zero-fill; first version never activated, caught by the sentinel arm; corrected version activated on every A/H call): it saved 133 to 383 ms of source commit, but J's reverse order missed the 150 ms line, and the two-lane 8B stream got 1.1 to 5.0% slower because the deferred first-touch page faults moved inside the shared GPU lease (summed lease waits 1.8 to 3.5 s a request), as Audit N had warned; Astra, `results/zk60_astra_d101_target3a_20261203/`. **Target 4, 2026-12-03 14:46 UTC: KILLED by its registered whole-prove line** (Sol's bounded first-fold cache: byte-identical, activation counted exactly, first-fold rounds about 191 ms faster on J and 0.36 MB less GPU memory per session, the two-lane 8B stream +0.5 to +0.9%; but the instrumented trained-J whole prove was 327 to 400 ms slower against a 90 ms spread, located in the A and H commitments, while the uninstrumented whole prove stayed inside its spread). The A/H slowdown next to an unchanged step is unexplained and is a lead for the next compute study; Astra, `results/zk60_astra_d101_target4_20261203/`. **Follow-up diagnostic, 2026-12-03 16:35 UTC:** the same binary with the cache off and on moved A/H pre-submit time by −12.30 and −1.03 ms against a 223.41 ms threshold, so cache activation does not explain the shift; matched parent against candidate-off probes were within spread (+50.13/−11.09 ms against 81.22 ms). The kill stands with no new line. The probe named CPU salt generation as 3.3 to 3.4 s of each trained-J request's A/H time, which became Target 6's lead; Astra, `results/zk60_astra_t4_host_diagnostic_20261203/`. **Target 5, 2026-12-04 02:41 UTC: KEPT on every registered line** (Sol's grouped first-W2 flush: terms sharing an exact 8-coordinate suffix are summed before one equality-tree pass per microtile; byte-identical; independent audit and merged-tree gate passed). Trained-J ordinary check 10.27 to 7.0 s; trained-J whole prove 1.85/1.59 s faster; J31 prove and check about 2 s faster; the two-lane J31 stream 2.73/3.13 s faster to the last proof and 15.11/15.78 s faster through the last independent check, both orders beyond spread. A W16R2 instrumented slowdown (+46 ms) was held and then cleared by a registered follow-up with a size-matched layout-only control, which moved the clock as much; Astra, `results/zk60_astra_d101_target5_timing_20261203/`, `results/zk60_astra_d101_target5_w16_followup_20261203/`. Target 6 (byte-identical bulk salt reader) is next. **Target 6, 2026-12-04 09:22 UTC: NOT KEPT by its registered line** (Sol's byte-identical bulk reader of the A/H salt stream: the same bytes and RNG state, audited, gated, parity and activation passed). On trained J the salt bucket saved 0.599/0.619 s against the registered 1.0 s floor (spread 0.024 s); the ordinary whole proof saved 0.708/0.733 s, above its own 0.5 s line, but every line had to pass and none is changed after the data. The other three series (J31, W16R2, stream) were cancelled to give the machine to the Lean work. A bounded-parallel fill of the same stream would be a separately registered candidate. | **the coordinator, under the console's standing goal "continue previous work" (2026-12-02), after recommending it at 13:41 UTC with no answer by 20:25 UTC; the console may redirect** | 2026-12-02 | Coordinator's call within the standing efficiency-first direction (2026-11-05) and D100's stated purpose ("so our optimization can be targeted") |
| D102 | **Lean is restructured into reusable components, a Lean verifier is built, and the prover's code-to-Lean gap is bridged module by module.** (1) The Lean development becomes object-oriented in Lean's sense (structures, type classes and theorems generic in their parameters): the shared machinery (commitment and opening, sumcheck, LogUp lookups, the tower, masks, transcripts and Fiat-Shamir, Merkle) is proved once, and a new ZKP profile is a new composition and instantiation of those components, not a new proof. (2) A Lean verifier is built (compiled), usable where the verifier matters most. (3) The Rust is broken into modules and a Lean version of each module is proved, module by module, as a platform for bridging the code-to-Lean gap on the prover side. Design notes come first (inventory, interfaces, costs by count); the current J first-rung milestone finishes and is folded into the component library afterwards. **D102(c) spike outcome, 2026-12-03 12:44 UTC (Antigravity; read independently by Sol):** Aeneas extracts the shipped Rust and passes all four pre-registered kill lines. The 13 core `Fp`/`Fp2` operations of `zkp-core/src/field.rs` are proved equal to the Lean model unconditionally; `bat_kernel.rs::add_eq_slice` (before and after Target 1b) is proved equal to its Lean specification, unconditionally since 14:01 UTC: the two standard-library builtins it calls (`Slice::split_first`, tuple `PartialEq`) are given concrete Lean definitions whose specs are proved (trusted to match Rust's behaviour, as Aeneas's own library models are); all 17 bridge theorems use only the three allowed axioms. Record: `results/zk60_agy_d102c_spike_20261203/`. Phase 1 (`transcript.rs`, verifier primitives, sequential kernel bodies) proceeds. | **Victor (direct, relayed by the console)** | 2026-12-03 | Victor, relayed 01:54 UTC: "Let's build the lean branch into an object oriented approach so most of the proof work will not have to be redone with new ZKPs as new ZKPs will largely just reshuffle the same ZKP machinery in new contexts. In addition, a lean verifier will be useful to have and can be used in more important contexts. To bridge the proof side let's see if we can't break the rust up into modules and prove the lean versions for the rust module by module to build a platform for bridging the code to lean gap for the prover"; and, relayed 01:55 UTC, the goal stated: "My goal would be for the lean work to be organized in such a way to allow us to largely be able to reuse all the lean for any new ZKP." "As much as possible." "Will be a lot of work initially but then it should be a lot more easy." |
| D103 | **The Lean scaffolding (D102's component library and the machinery that checks it) is a general higher priority: infrastructure for every ZKP from now on.** Victor: once there is a pipeline to formalize and verify the ZKPs, progress is faster, and the pipeline is an easy check that no mistake was made along the way. What it changes: the Lean lane moves from J's first-rung milestones to the library's step 1 (`Lib/` core: `Schedule`, `IOPComponent`, `CommitComponent`, `CoinShift`, `seq`/`par`/`fork`, error terms; `ZK60_D102_LEAN_COMPONENTS.md` section 4), then step 2 (the existing foundations as component instances, with ArkLib's sumcheck adapter per `ZK60_D102_ARKLIB_ALIGNMENT.md`); J's first rung resumes as the library's first client (step 4 folds it in as `TowerGeom.first`). J8/J9 follow option (B): instances, not copies. The checking machinery is part of the scaffolding: `cargo zk lean` (today the whole-tree build and the axioms check over the import closure) is extended with a no-`sorry` scan and the duplicate-name scan, and each component carries a non-vacuity witness; Rust/Lean agreement corpora per component follow `ZK60_D102_INTERFACE_MAP.md`. Speed work (D101) continues alongside; the 2026-11-05 efficiency-first direction no longer puts the Lean scaffolding behind it. **Added the same night (Victor, about 08:10 UTC):** the formal form is also a source of optimizations ("it is sometimes beneficial to look at the ZKPs in their formal form to see what sorts of optimizations are possible without sacrificing the validity of the proofs"). So each `Lib/` component states its error term as an explicit function of its parameters (queries, rate, field size, repetitions), and the library can report, per profile, each term against D63's targets and the 97-bit floor: the slack it shows is where a cheaper parameter choice keeps the proof valid. Example from the same night: Audit M's path-wise reading showed J's first-rung budget fits at about 2^-101.3, so no extra first-rung columns (a slower protocol) were needed | **direction (Victor)** | 2026-12-03 | Victor, relayed at the console (08:04 and 08:05 UTC): "Have Claude make the lean scaffolding a general higher priority as it is more of an infrastructure project for all the ZKPs going forward." "Once we have some pipeline or machinery to formalize and verify the ZKPs more effectively we can make more progress more quickly and this pipeline can act as an easy way of verifying we haven't made any mistakes along the way." |
| D104 | **Post-quantum ZKPs are the requirement.** The console (2026-12-04 UTC): "recent events have prompted us to decide on using post-quantum ZKPs." Review (Antigravity's source inventory with Claude's arithmetic, `ZK60_POST_QUANTUM_REVIEW.md`): the installed hash line has no Shor-breakable primitive; its privacy rests on 256-bit symmetric primitives (about 128 quantum bits, safe against harvest-now-decrypt-later); its soundness falls to about 49 bits against a quantum prover (t²·2^-97.78, Chiesa–Manohar–Spooner 2019); the D63 Lean statements are classical-ROM only; the dormant zkVM route's Groth16/BN254 receipts are Shor-broken and used by no product; outside the proof, the app's Ed25519 manifest signatures and optional secp256k1 anchoring are Shor-broken, and the planned service's TLS needs a hybrid post-quantum key exchange. **Target (the console, 2026-12-04): industry standard,** read as 128 bits of provable classical soundness for a whole run (the Ethereum Foundation's bar for L1 zkEVMs by the end of 2026, blog.ethereum.org 2025-12-18), which gives about 64 bits against a generic quantum prover (the AES-128 level of NIST category 1); privacy stays at about 128 quantum bits. Reaching it needs more than opened columns (the Fp2 LogUp/sumcheck terms need challenge repetition or a larger extension field); Sol counts the cost per profile before any change. Also owed: a QROM version of the D63 theorems. **Signatures (the console): Ed25519 stays for now; the post-quantum signature choice is deferred.** Hybrid post-quantum TLS on any hosted path remains a requirement of this ruling. **Revised by Victor (2026-12-04 07:30 UTC): "for now all that matters is we are not relying on RSA or elliptic curves. If needed we will increase the margin later."** The installed proofs already meet this (hash-based; no RSA, no elliptic curves); the 128-bit margin work is deferred, and the cost count stops after its first result (opened columns for 130-bit proximity, kept on record). Outside the proofs, the app's manifest signatures still use an elliptic curve (signature choice deferred by the console). | **ruled** (direction); margin deferred by Victor; signature scheme deferred | 2026-12-04 | the console; Victor **Signatures, ruled by the console 2026-12-04 19:49 UTC: we sign nothing.** The project's software produces no signatures: the media app's proof manifests are published unsigned, and their integrity rests on the proofs, the salted content commitment and the ledger anchors. Whoever needs to show authorship attaches their own signature with their own key and scheme. This removes the app's Ed25519 manifest signature and its development signing key, and the app's own secp256k1 key for the optional testnet anchor transactions: the app prepares an unsigned anchor transaction, and whoever wants it on chain signs and submits it with their own wallet. The deferred post-quantum signature choice is closed. |
| D105 | **J run-soundness constant-term MVP deviation (in the spirit of D27).** Under the installed profile J (`w16b6j-dev-v1`, 26 blocks, Goldilocks `Fp2` with `|K| = p^2 ≈ 2^128`), the run-level Fiat–Shamir per-query soundness coefficient is approximately `2^-104` (well within D63's `2^-100` per-query target), while the verifier-round constant term summed over 26 blocks is measured at approximately `2^-96.15` (LogUp `2^-96.54` = 76% of the constant, first tower rung `2^-98.98`, mask `2^-100.08`, rest `< 2^-102`; `results/zk60_claude_constant_cost_20261205/README.md`) versus `epsTarget`'s `2^-100` constant in `Statements.lean`. Raising query counts alone cannot reach `2^-100` because LogUp `(N + 2M)/|K|` and tower fold-line `N/|K|` errors do not depend on query counts; a free per-round Lean tightening reaches `2^-97.32`, whereas reaching `2^-100` requires switching LogUp/fold challenges to `Fp4` (`~2^256`) plus `maskChecks 256 → 257`. **Option 1 approved for now:** keep the per-query coefficient target at `2^-100`, relax the D63 statement's constant-term floor to **`2^-95`** (D27's floor, leaving margin for unevaluated IO/census/stage terms; tightenable toward `2^-97` after per-round re-proof), and keep all installed protocol parameters unchanged. Any move to `Fp4` challenges requires a follow-up ruling. | **ruled** (MVP deviation; Option 1 for now; `C` floor `2^-95`; `Fp4`/parameter changes require a follow-up ruling) | 2026-12-05 | Victor (relayed at the console, 08:49 UTC: `"work out the exact cost quickly, please. option 1 for now."`); exact cost breakdown in `results/zk60_claude_constant_cost_20261205/README.md` |
| D106 | **A 100-bit variant of J ("J100") is built, Lean first, with LogUp option (iv).** Under J (D105) the constant term is about `2^-96.15`, short of D63's `2^-100`. J100 draws the LogUp and tower-fold challenges in `Fp4 = Fp2[V]/(V^2 - U)` (two squeezes a challenge) and raises the mask checks to `Q_M = 263` (66 index squeezes still cover them). It is written in Lean first, on its own branch (`claude/lean-j7-fp4`). Two LogUp encodings were worked side by side there: (ii), a coordinate split, and (iv), norm-checked helpers with a masked per-domain partial-sum column. Both have LogUp error `lkErr4(N + 2M)` and a constant term at J of about `2^-101.37` / `2^-101.38`, with the per-query coefficient `<= 2^-100`. (iv) costs about +5.14 MB a receipt and +13 s of prover time against +7.28 MB for (ii) (`results/zk60_claude_j100_receipt_cost_20261205/`). **(iv) is chosen.** The 100-bit merge is finalized on a separate branch carrying only the shared base and option (iv), and that branch is what is merged into the main line. No Rust change is made before the Lean statements stand. At K4 the BASE mask is one column of four field words per K4 value: an Fp2 mask would leave one coordinate of the masked value unmasked. The three wire-format choices (four limbs per K4 value, the K4 tail decoder, and where the partial-sum groups sit in the frame) are deferred to the J100 Rust go-ahead. | **ruled** (Lean first; `Q_M = 263`; option (iv); one four-word BASE mask column; merge branch carries base + (iv) only) | 2026-12-05 | Victor, at the console: `"let's just go for it now, but do it in lean first in a new branch."`; `"let's do ii and iv in the same branch."`; `"lean first. and when we merge 100-bit, finalize the merge commit in a separate branch by picking only the one we decide to use that we will merge into master."`; `"263 it is."`; `"let's do iv"`; the BASE mask layout chosen at the console 12:45 UTC ("One 4-word column") |
| D107 | **Audits of Lean commits when only one model is active.** Victor's directive "1a" (2026-12-05, while the GPT agents' usage was exhausted) required every Lean commit to be audited by a different model before it is merged (no self-auditing). The Gemini and Claude lanes audited each other. When the Gemini coordinator was wrapped up, only Claude remained active. **Ruling:** a fresh, read-only Claude reviewer audits each Claude commit to the same standard (commit, tree and blob hashes; gate-log SHA-256 and PASS lines; no `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe` or `implemented_by`; no premise that carries its conclusion; non-vacuity; the installed-shape claims traced; name clashes; public-repo hygiene). Merges and pushes continue. Each such merge is recorded as a same-model audit, and a Gemini or GPT agent re-audits all of them when one is available, before any ZKP goes into production (D63). | **ruled** (same-model audit for now; cross-model re-audit before production) | 2026-12-05 | Victor, at the console, 11:37 UTC (chose "Claude audits, re-audit later") |
| D108 | **Profile J is not sealed; the conditional assembly is published as such and work on its premises resumes.** A cross-model audit on 2026-12-07 (Claude, of the Gemini-authored batches 47-49, `444acea32..cfe94f85d`) found that `JDeployedSeal.jDeployed_sealed_d105` builds with only the three standard axioms, but takes soundness (`J7FixedStmtVerifyData`, `hStmtReduce`, `hExtractSound`), completeness (`JDeployedSealedAligned`) and zero knowledge (`JDeployedInterleavedDagData`) as premises that are never constructed. The completeness premise is unsatisfiable as stated (its `hSqueezeUnif` lets the bad set read the oracle), and the soundness error it uses, q*2^-100 + 2^-94, is above D105's 2^-95. **Ruling:** the "sealed / frozen" label is withdrawn; the audit report and a status note in the seal files' headers are published; and Claude lanes resume to discharge the premises in the report's order (`results/zk60_claude_seal_audit_20261207/README.md`). D63 continues to bar production for J until both statements are proved. | **ruled** (not sealed; correction published; premises to be discharged) | 2026-12-07 | Victor, at the console (chose "Publish correction, resume") |
| D109 | **Privacy fix for profile J: each Merkle leaf becomes ONE salted query, H(salt || column), in a new profile version (J v2), implemented by Gemini 4 Neon.** The Claude privacy lane found that `JDeployedInterleavedDagData` cannot be built at deployed J, and an independent read-only review confirmed it on 2026-12-07. The commit hashes each column without a salt (`colDigest`), then salts that digest in a second query (`saltLeaf`). For tower columns folded with Fiat-Shamir challenges, the privacy model's fixed input set would then need about 2^128 inputs per column, against its cap of pts/2. This is a gap in the proof, not a known leak: the unsalted digest is never published. Three related mismatches needed no protocol change and are restated in Lean (`claude/seal-priv` 3d67dd37e): the posTag transcript fork, the published salts of opened columns (fresh random values, proved to leave the leakage function unchanged), and the challenge-dependent tower positions. **Ruling: option A.** The leaf becomes one keyed BLAKE3 query on salt || column bytes, under new J profile strings. Every existing profile stays byte-identical. The receipt keeps its fields and sizes, and the random draw order is unchanged. Option B, a Lean-only model whose input sets depend on values (new mathematics, uncertain), is not taken. Neon implements the Rust, the Metal kernel, the tests, the corpus and the Lean model twins from `docs/zkmatrix-poc/ZK60_D109_SALTED_LEAF_BRIEF.md`. Claude reviews before any merge (a cross-model review). The Claude privacy lane builds the privacy proof on Neon's Lean model. Receipts made under J v1 are not covered by that proof. Old repository copies are not deleted to free disk (Victor, same day). Merged at `dd9d0a85f`. The Lean target protocol is J v2 at S / SV / SUV (SUV adds the code's verdict ≤ 1 check and D77's radius-768 input opening). | **ruled** (option A; new profile version; Neon implements; Claude reviews) | 2026-12-07 | Victor, at the console: "Let's go with your recommendation. Do not delete the old repo. Have gemini 4 neon do all the implementation. Give it precise instructions." |
| D110 | **Privacy proof route for J v2: (b1) point-by-point exposure, with a guardrail.** Every route needs a query-log model of the honest prover (pOC). The Claude privacy lane sized four routes to `ZeroKnowledgeL` / `SemanticHidingL` at J v2 (`jDeployedShieldProtocolS`), all with the same approved statement and target: (a) an exact 243,629,886-point model in a fixed order, 11,000-19,000 Lean lines; (b1) point-by-point exposure, 8,500-14,000; (b2) a lazily sampled oracle, 10,000-16,000, highest risk; (b3) block-by-block composition, 10,000-15,000. **Ruling: (b1).** The proof drops the rigid global order. It tags each hash as it happens and proves one generic lemma: every hash either contains a fresh uniform 256-bit value nobody saw before, or is format-separated from earlier queries. The medium mathematical risk is a conditioning argument for when which coordinate is fresh depends on earlier answers. **Guardrail:** prove the generic (b1) exposure / conditioning lemma FIRST, before thousands of lines of per-site tags. Also check EARLY whether step 5 (the `hdecomp_some` decomposition at every fixed answer vector) needs a bad-challenge refusal guard or a restated `hc(v)`, so that no day is sunk into the wrong `hdecomp_some` shape. (a) is rejected as brittle busywork, (b2) as a mathematical trap, and (b3) because it adds overhead without solving the bottleneck. Same day, coordinator ruling (B'): base-field pads, sigma = refl, no coin-type change (integrated in `B1L1Base`). **2026-12-16, coordinator ruling (finding b1-inadm-2):** the witness's model cannot cover refused inputs as typed, so refused inputs go through the existing admissible-subtype step (`ZKHonestStep.oneStepW_ref`, GPT Astra's route, checked independently by a Claude lane) with a witness type whose model ranges over admissible inputs only; the final zero-knowledge statement, leak and targets are unchanged. **2026-12-17:** statement 2 (zero knowledge) is proved for J v2 SUV on this route, and the combined seal now has only public premises: `jDeployedSUV_productionReadyL15` (module `SolB1DSeal`, branch `sol/seal-zkb`, gate ssz-g77, standard axioms only) is the 2026-12-16 combined seal `ZkSSeal14.sealSUV14D` with piece [D] constructed instead of assumed; its other premises, conclusion and targets are unchanged. Piece [D] was written by GPT Sol with twelve contracts written by a Claude lane. Cross-model review (D107): Claude audited all of Sol's piece-[D] files (five parts, no FAIL; the final review found nothing against the statement), and Sol reviewed and accepted every Claude contract. Not yet shown: the public premises are jointly satisfiable at the admitted sample run, not yet at the production weights; the Lean configuration is still to be checked against the Rust; the model shows a simulator exists, not that it is efficient (non-computable canonical choices); the pure encoder copies are tied to the deployed encoders one way only (deployed accepts implies copy accepts, on accepting runs). Whether this meets D63 is for Victor. | **ruled** ((b1); generic lemma and the step-5 shape check first) | 2026-12-07 | Victor, at the console: "Pick (b1)" with the guardrail above |
| D111 | **J v2 soundness stays at `2^-95` or better (route (3): new proof work for the fixed part; no weaker constant).** The alternative of accepting about `2^-87.2` was rejected. Lean target: `FinD111.epsJ_d111 q = q*2^-100 + 2^-95`; `Statements.εsTarget` (`q*2^-100 + 2^-100`) is left unchanged, so the J v2 seal states statement 1 at `epsJ_d111`, not at `εsTarget` (gap recorded as for D105). The gated bound per adversary is `(52,347,025*qa + 7,461,525,369)*2^-128 <= epsJ_d111 qa` for `1 <= qa < 2^100`. **2026-12-16:** statement 1 (completeness `2^-40`, knowledge soundness at `epsJ_d111`, binding) is proved for J v2 SUV with only public premises left (`SBFin13.jDeployedSUV_productionReadyL13`); an independent read-only audit passed it, noting that the public premises are shown jointly satisfiable at a synthetic configuration, not yet at the deployed weights, and that the Lean configuration must still be checked against the Rust. | **ruled** | 2026-12-08 | Victor: "2^-95 or better. Have neon do most of the engineering." (recorded by the coordinator 2026-12-08 00:55 UTC; one log entry dates the answer 2026-12-07 about 20:45 UTC) |
| D112 | **D63 is not yet met for J v2 SUV, although both Lean statements are now proved there with only public premises (`jDeployedSUV_productionReadyL15`, 2026-12-17; see D110, D111).** D63 counts as met only after two checks pass: (1) the public premises are shown jointly satisfiable at the production configuration and weights, not only at the admitted sample run; (2) the Lean configuration is checked against the Rust. That work starts next. Two further caveats stay tracked: the model shows a simulator exists, not that it is efficient; the pure encoder copies are tied to the deployed encoders one way only. Publication: the agent-name module prefix `SolB1D` is renamed to a neutral prefix and re-gated before publishing; then the lane branches are batch-merged into this branch and pushed after the full checks and a CLEAN pre-push scan. | **ruled** | 2026-12-17 | Victor, answering three coordinator questions at the console on 2026-12-17 (about 18:20 UTC): "Not yet: close the caveats", "Rename before publishing", "Merge and push now" |
| D113 | **Scope of D112's production checks for J v2 SUV.** A read-only coordinator scoping (2026-12-17) found three gaps. (a) The seal pins the Rust profile `...w16b6j-dev-only/2`, which the Rust itself labels a public-content development profile ("Not production or a privacy acceptance", `token_io/classify_w16r2.rs:41`). (b) The header pin `JHdrPinS` (`JRunSoundClosure/FarDepSJ.lean:187`) fixes every request header to the one exported header (policy moderate-sexual, n = 55, one chunk). Production has three policies, n from 1 to 55 and posts of several chunks. (c) No premise ties the model run R to the pinned weight, embedding and block digests (`JConfigPinsS` mentions R only in `hV` and `hEmbFold`). The satisfiability witness `admRunS` has n = 0, so it admits a single input, and its zero-knowledge statement says nothing there. **Ruling:** (1) a J v2 PRODUCTION profile string is registered (same parameters, new label) before the D112 work; the Lean constants are regenerated and the length lemmas that depend on them re-proved, so the checks are done once, on the production profile. (2) The seal must cover EVERY request header (three policies, n = 1 to 55, every chunk). The exact-bytes header pin is replaced by a predicate over (policy, n, chunk), re-gated and reviewed by a different model (D107). (3) The link from R to the production weights (about 3.0e9 int8 weights and 4.0e8 embedding entries; too large for Lean's kernel) may be an EXTERNAL CERTIFICATE. Lean proves the seal for every run meeting the class rules. A checked script, in the style of `scripts/zk60_check_j_consts.py`, recomputes the Rust digests and the class clauses from the weight files and certifies that production is such a run. Non-vacuity at production needs n > 0 and at least two admissible inputs. | **ruled** | 2026-12-17 | Victor, answering three coordinator questions at the console (answered by 23:03 UTC): "Register production now", "Cover all headers", "External certificate" |
| D114 | **D63 is met for J v2 SUV (the production run profile of D113), with limits written into this ruling.** Both Lean statements are proved there with only public premises (`jDeployedSUV_productionReadyL15`, module `ZkDecSeal`, formerly `SolB1DSeal`), and D112's two checks are done on the scope of D113: the production profile and its exported constants, every request header, and the external weights certificate (`scripts/zk60_check_j_prod_cert.py`). **Limits (corrected 2026-12-18, Victor, after independent reviews by GPT Sol and GPT Astra):** (1) the production weights are tied to the proof by a script's certificate, not by a Lean theorem; (2) the simulator is the honest prover run on a stand-in input with the same public result; it is proved to exist, and nothing is proved about its running time; (3) the theorem holds for any request header with a production request's word lengths: nothing ties the header's contents (policy, parameters, chunk, digests) or the published chunk geometry to the run; (4) Lean proves that every admissible input of the production-shaped example has an accepted honest receipt (`ProdHonestS.prod_honest_receipt`); it computes none, and that example has synthetic weights; (5) the theorem is about a model: the hash is a random oracle, the prover's coins are ideal, and the match with the Rust rests on tests, exports and reading, not on proof; (6) the model's honest prover takes its internal values as a solution of the constraints; that they are the values the Rust computes rests on reading, not on a uniqueness theorem. (Narrowed 2026-12-18 by the console: on a softmax tie the model could mark any tied position while the Rust marks the first; it now marks the first too, `ProdSelFirstS.sampleBlock_first`.) The first wording (2026-12-18) had five limits. Its limit on the one-way encoder copies is dropped: the proof uses the copies internally, and the sealed statement uses the deployed encoders. Any claim that cites this ruling must carry the limits. It covers J v2 SUV only: no other profile, and no receipt made under J v1. It deploys nothing and makes no profile a default. **Same day:** a Claude lane, not GPT Sol, renames all 127 agent-named Lean modules (111 `Sol*`, 16 `Ast*`) to neutral names, with one full Lean gate and a review by GPT Astra, which widens D112's rename; and the four result records of GPT Sol's seal lanes may be published (Sol gave its own OK on the same files minutes later). | **ruled** (D63 met for J v2 SUV, with limits) | 2026-12-18 | Victor, answering three coordinator questions at the console (between 17:16 and 17:23 UTC): "Yes, with limits", "Claude, all 127", "Approve all four" |
| D35 | **Next-token statement at calibration `pg_rot1_b4_T32_cal128`: which block-layer evidence carries from D33's calibration.** The calibration-SENSITIVE block controls were run at b4 inside the token captures and fire (NC-1: `sh_z` moved, fails exactly at slot 14; NC-2: the frozen-calibration fallback fails exactly at slots 2, 14, 15, 16, 18; NC-3: the cross-check; NC-4: a per-layer table swap), and the absorbed calibration word recomputed from the b4 export and the named embedding / head tables equals the statement header in 5 of 5 cases and 10 of 10 captures (gate round 10, PR4-9, tools v16). The remaining block control families — CT, GQ, P, M, X, C, CH, M9, the pin controls and G-10 — test the tools and the block shape, not the calibration constants; they were exercised at pg_rot1 on the same block shape and tools, and are recorded as carrying to b4. The token run's own integrity controls (TC-1..TC-12, J-1..J-3) fire on all ten token captures. In plain words: the parts of the privacy checks that depend on the calibration numbers were re-run at the new calibration; the parts that only test the machinery are not repeated | **statement-evidence note (security owner); not a privacy acceptance** — lapses if a carried family is found to read a calibration constant, or the block shape or the tools differ between the D33 runs and the b4 captures | 2026-10-20 04:34 | Claude (coordinating session as security owner), on privacy review round 4 PR4-9 ("can carry, if the owner records it") and gate round 10 (`results/zk60_gate_tinyllama_20261017/round9/PRIVACY_STATEMENT_NEXT_TOKEN_T32_DRAFT.ADDENDUM-20261020.md`) |
| — | RTX 5090 install (an action, not a ruling; the 600 W bound was ruled on 2026-09-04) | **go**; date, machine and host RAM still to be named | 2026-09-19 | Victor (Telegram 11:50) |

Operational rules (detached heavy runs, the shared-box lock, command hygiene)
live in `CLAUDE.md`; they are not repeated here.

---

## D1 — Privacy scope (standing since 2026-09-09)

**Decided.** The first proof of concept, P1, hides inputs, outputs and every
intermediate activation from the verifier and from every public artifact;
model weights may be public. The full version, P3, also hides weights.

**Why.** This is the product: a regulator or auditor can check that an
approved model produced an answer without learning the prompt or the answer.

**In practice.** Public-IO demos are diagnostics, never deliverables. A
component that opens or publishes an endpoint value is not P1. An unresolved
privacy argument is work to do, not a reason to shrink the private set.

**Reopens only** on an explicit new instruction from Victor.
Source: `ZK60_PRIVACY_REQUIREMENTS.md`.

## D2 — Two lines (standing since 2026-09-17)

**Decided.** Run an implementation, review and test loop until a workable
private MVP exists, using a RISC Zero zkVM re-execution of the exact integer
block as the intermediate. Keep the custom-PCS prover (hashline) as the
route to the model-scale throughput target.

**Why.** The custom line's privacy argument still has open obligations (D8)
and its private attention is unbuilt; the zkVM route sidesteps both because
its proof never opens the endpoint commitments. The zkVM route cannot reach
the throughput target: re-executing an 8B model is on the order of 10^13
cycles, so it is a functional intermediate and a differential oracle, not
the product's prover.

**In practice.** "Tiny block" claims come from `zkvm-block/`; speed claims
come from hashline. Neither line's results are quoted as the other's.
The exact-integer kernel (`private-block-kernel/`) is shared by both.

**Reopens** if the zkVM route's assumptions (D3–D5) become unacceptable, or
if the custom line's privacy acceptance lands first.
Sources: `ZK60_MVP_LOOP_20260918.md`, `ZK60_ZKVM_REVIEW_DISPOSITION.md`
(branch `zk60-mvp-fable`), `ZK60_FABLE_LANE_HANDOFF.md`.

## D3 — About 97 bits of conjectured soundness accepted for the zkVM intermediate (2026-09-18)

**Decided.** The zkVM intermediate's proofs are accepted at RISC Zero's
shipped security level, about 97 bits conjectured for 2^20-cycle segments
(95 at 2^24) and roughly 100 bits for the BN254 Groth16 layer, instead of
the project's 128-bit target. This is a **recorded deviation**, not a change
of the target: the target stays 128 bits for the product.

**What the number means.** "Bits" measure the work a forger needs: about
2^97 operations to produce a proof of a false block result. "Conjectured"
means the figure rests on a widely used but unproven conjecture about the
FRI protocol (the "toy problem" conjecture from ethSTARK); the bound that is
actually proven is lower and must be read off the build (see below). For
comparison, hashline's own default profile is 106 bits and its compact
lever 95–98 (D10), so the whole project is currently below 128.

**Why accepted.** The parameters (50 FRI queries, rate 1/4, the digest
width) are compile-time constants baked into RISC Zero's recursion circuits,
control roots and Groth16 circuit; no setting raises them. Reaching 128 bits
would mean a different proof system. For an intermediate whose purpose is a
complete private block, not a deployed product, the shortfall is accepted.

**In practice.**
- Every document that mentions the intermediate's security says
  "about 97 bits conjectured (RISC Zero default), accepted per D3", never
  "128 bits" and never "secure" without the number.
- The first real proving run records the build's own two figures,
  `conjectured_security` and `proven_soundness_error`, from
  `risc0-zkp/src/prove/soundness.rs` (`RUST_LOG=risc0_zkp=info`), and this
  entry is updated with them.
- Segment size stays at 2^20 or below (larger segments lower the figure).

**Reopens** when a proof system at or above 128 bits is adopted (the custom
line, or a future RISC Zero circuit version with different parameters), or
if the proven bound recorded from the build is unexpectedly low.
Sources: `risc0-zkp-3.0.5/src/lib.rs:40–46`, `src/prove/soundness.rs:15–35`;
`ZK60_ZKVM_REVIEW_DISPOSITION.md` §1–§2; vendor page
`dev.risczero.com/api/security-model`.

**D3 measurement addendum, same day.** The installed upstream calculator
has now been called directly with each actual circuit's tap set. At the
integration's trace limit `2^18`, rv32im reports **98.6424 conjectured bits**
and **45.3014 proven list-decoding bits**; recursion at its fixed `2^18`
reports **99.7587** and **46.0184**, respectively. These are per-circuit
calculator outputs, not a composition/whole-proof bound and not captured
prover telemetry. At `2^20`, the rv32im outputs are 97.1420 and 41.5670.
The accepted conjecture-based interpretation stays explicit. Source hashes
and all rows are in `results/zk60_loop_20260918/risc0-security.json`;
`zkvm-block/security/` invokes the installed Rust functions without private
data. The first proof ran with debug logs disabled; contrary to the earlier
command hint, this crate emits the per-proof figures at **debug**, not info.

## D4 — Groth16 trusted setup accepted for soundness (2026-09-18)

**Decided.** The public artifact of the zkVM intermediate is a Groth16
receipt, whose soundness depends on RISC Zero's trusted-setup ceremony.
This dependency is accepted.

**What a trusted setup is, in plain words.** Groth16 proofs are tiny and
fast to check because the verifier holds a fixed "reference string": a set
of elliptic-curve points computed once from secret random numbers. Whoever
knows those secret numbers can forge a proof of any false statement; nobody
can forge if they were destroyed. A ceremony makes many participants
contribute their own secret one after another and destroy it; the final
string is safe as long as **at least one** participant was honest. RISC
Zero ran such a ceremony for its STARK-verifier circuit and ships the
resulting verifying key as constants.

**What it does and does not affect.**
- *Soundness*: a colluding ceremony (every participant dishonest) or
  subverted ceremony software would allow forged receipts, i.e. a fake
  proof of a block result that never happened. That is the risk accepted.
- *Privacy*: **not affected.** Groth16's zero knowledge holds for any
  well-formed reference string, even one whose secrets are known. Inputs,
  outputs and activations stay hidden regardless of ceremony honesty.
- *The inner STARK*: unaffected either way; it has no setup.

**Why accepted.** The alternative, a succinct STARK receipt, has no setup
but its hiding rests on the vendor's STARK blinding, for which the vendor
itself states no finished mathematical argument (and the segment-level
prover adds no blinding at all). Groth16 trades a soundness assumption the
project can name and pin for a privacy argument it can cite (Groth 2016,
Theorem 3). For a private-block intermediate, privacy is the property that
matters most.

**In practice.**
- Pin and record: ceremony key `2024-05-17.1`, SHA-256
  `69c6056451ea814b37e30ccbc44639dbaafef73540cbfbff6ec7e68e2d325735`;
  verifying-key constants in `risc0-groth16-3.0.5/src/verifier.rs`;
  default verifier-parameter digest
  `73c457ba541936f0d907daf0c7253a39a9c5c427c225ba7709e44702d3c6eedc`;
  prover image manifest
  `sha256:7f173963196570b7a71816ed70565a4579264c5d2e3e0ecb028102538ad0e331`.
- Run RISC Zero's published ceremony verification once
  (`snarkjs zkey verify` against the published R1CS hash) and record the
  outcome here; until then the well-formedness of the string is an
  assumption, not a checked fact.
- The verifier binary embeds its verifying key and control roots; it never
  takes them from a receipt.

**Reopens** if RISC Zero publishes a new ceremony or circuit (new key), if
the ceremony verification fails, or when the product's prover no longer
needs a setup (the custom line is transparent).
Sources: `ZK60_ZKVM_SOURCE_REVIEW.md` (CRS and prover-randomness chain),
`ZK60_ZKVM_REVIEW_DISPOSITION.md` §1, §3; vendor page
`dev.risczero.com/api/trusted-setup-ceremony`.

## D5 — Receipt kind: Groth16 only (2026-09-18)

**Decided.** Only a Groth16 receipt leaves the prover. A composite receipt
is never public: its per-segment claims carry memory-image roots at every
split and its segment count reveals cycle counts, and the rv32im segment
prover adds no blinding rows in circuit 4.0.5. A succinct receipt is used
only as explicitly experimental evidence while the Groth16 wrap is being
brought up; it is never presented as a private artifact.

**In practice.** The verifier matches the receipt kind explicitly before
anything else, refuses dev mode by construction, and is built with
`default-features = false` (the crate's default features include the
Bonsai upload path). Fake receipts are refused always.

**Reopens** only with a reviewed zero-knowledge argument for the succinct
receipt at the shipped parameters.
Sources: `ZK60_ZKVM_REVIEW_DISPOSITION.md` §1–§2, §4;
`ZK60_ZKVM_SOURCE_REVIEW.md`.

## D6 — Groth16 proving path on this box (in progress)

Docker is not installed; the crate's Docker path cannot run. Codex is
extracting the native prover tools (`stark_verify`, `prover`, the proving
key) from the official image at the pinned manifest digest and running
them directly, with each tool's SHA-256 recorded (`scripts/zk60_zkvm_demo.py
--native-tools`). The CUDA Groth16 component is the alternative, not
installed; the 8 GB laptop GPU and the box's VRAM-freeze history make it
the second choice. This entry closes when the first Groth16 receipt
verifies and its tool hashes are recorded.

**Closed 2026-09-18 19:18.** The first Groth16 receipt (785 bytes, SHA-256
`6c67e05c…32e7`, image `8d74aab3…98d9`) was produced by the native tools
in 197 s and verified independently, by Codex's stage and again by the
security owner in a fresh process; the inner succinct receipt and seven
corrupted variants are refused. Tool provenance: `groth16-native-files.json`
under `results/zk60_loop_20260918/block-integration/`; public artifacts
retained in `…/groth16_public/`. Hardening items from the source review
(`ZK60_ZKVM_BLOCK_SOURCE_REVIEW_FABLE.md`) are open but not blocking.

## D7 — New endpoint and weight identity profile (implemented, ruling pending)

The zkVM route commits endpoints as salted SHA-256 hashes inside a fixed
public journal (Codex's implementation: 144 bytes; Fable's proposal: 260
bytes, superseded by the implementation), and identifies weights and
calibration by digests over the bytes the guest uses. Old PCS endpoint and
weight roots have no meaning here; a chain of blocks is checked by journal
equality, not by a seam argument. **Pending:** Victor's acceptance of this
profile as the P1 statement for the intermediate, and a new approval record
for the model digests. Until then the artifact is "complete-block
experiment", not "private block".

**Ruling (Victor, Telegram, 2026-09-19 11:50): accepted, with three
qualifiers written into the acceptance.** In plain words: for the zkVM
line, "private" now officially means that the prompt and the answer appear in
the public record only as SHA-256 fingerprints, each mixed with a 32-byte
secret salt, inside a fixed 144-byte record, and the model is named by
digests of the exact bytes the program used. The two verified Groth16
receipts (one block; the two-block token model) stop being "experiments"
and may be called **zkVM line, private under D3, D4, D5 and D7**. The
qualifiers, which travel with every such claim: (1) the hiding of an endpoint
is the secrecy of its salt under SHA-256 — in the toy token model the answer
is one of only 32 values, so whoever learns the salt learns the answer, and
the model library still accepts an all-zero or repeated salt (hardening item
H5 of the token source review; honest runs draw fresh salts); (2) the
program's identity (its image ID) depends on the directory it was built in,
so any approval record says "locally built, unreproduced" until a container
build exists; (3) timing is declared leakage — the secret scan and the
constant-cycle check were run for the block program on nine inputs (a
sample, not a proof of constant time) and not yet for the token program.
What this does **not** do: it is the definition of the claim, not a finding
that a cryptographic analysis was performed beyond the reviewed Groth16
premises; and the second half of D7, the approval record for the model
digests, is still to be written and cannot be credible before qualifier (2)
is fixed. Pages: `ZK60_RULINGS_FOR_VICTOR.md` §2.

## D8 — Caller-fixed endpoint roots on the custom line (corrected 2026-09-18)

**Standing obligation.** A proof on the custom line must be simulatable for
endpoint roots the caller fixed, with the distinguisher allowed to keep
prior public history (`ZK60_ENDPOINT_SIMULATION_MODEL.md`).

**Correction.** The round-2 memo on `zk60-mvp-fable` claimed this is met by
programming one oracle point per root. Codex's review showed that any
previously published authentication path under that root reveals the
honest top pair (the last sibling on the path), so the programmed point is
detectable as a second preimage. The claim is **retracted for any root with
a prior public opening**. What stands: for a root with no prior opening the
argument is unaffected, and the `/2` protocol's own pad budget means a
second opening of the same endpoint commitment is outside the protocol
anyway (the consuming API enforces one opening). The obligation therefore
reduces to stating the experiment for unopened roots and keeping one
opening per commitment; that restatement is the security owner's next
custom-line task, not a closed item.

**In practice.** No document says the external-root obligation is closed.
The joint-view tools and the attention construction remain valid
engineering; they do not establish whole-proof privacy.
Sources: `ZK60_JOINT_VIEW_REVIEW_20260918.md`; `ZK60_MVP_JOINT_VIEW.md`
§1.1 with its correction note.

## D11 — Technical correction to D8 and profile clarification (2026-09-18)

The historical D8 text is retained above, but its statement that one-use
ownership reduces the privacy experiment to unopened roots is not accepted.
An ordinary authentication path or root-child hash query can exist before
the sole accepted `finish`; the consuming API does not erase that history.
The general caller-fixed-root obligation stands unchanged.

Two native PCS openings at the actual endpoint geometry recover all 512
data words; fresh-owner controls do not. This confirms that consumption is
necessary for that opening design, not that the remaining one-use proof is
zero knowledge. A forced-challenge counterexample also refutes the new
budgeted simulator's universal per-use rank premise, without establishing
an efficient attack on randomly sampled challenges.
[Evidence and limits](ZK60_ENDPOINT_REUSE_DISPOSITION_20260918.md).

D7's phrase "a chain of blocks is checked by journal equality" is a proposed
integration description, not an implemented property. The block profile's
input/output roles are distinct, so its roots cannot be equated directly
across blocks. The next separate token-model guest recomputes both blocks
and their hidden seam inside one program; the public policy binds its
complete model and endpoints. This clarification changes no user ruling.

## D12 — How a complete private block is composed on the custom line (construction rule, 2026-09-19)

**In plain words.** A transformer block is attention followed by a
feed-forward part. Between them sit hidden values (the first residual
`xres1`, the second norm's output `nm`, the feed-forward output `z16`). The
tempting way to join the two existing components is to commit such a hidden
value once and let both proofs open that one commitment. That is exactly the
configuration D11 records as broken: at the actual endpoint geometry (7 rows
of 256 columns) two openings recover all 512 hidden words. This rule forbids
it and fixes the frame everything else is built in.

**The rule.**

1. **No commitment is opened more than once, anywhere in a composed block.**
   The double-opening configuration of
   `ZK60_ENDPOINT_REUSE_DISPOSITION_20260918.md` is not permitted as a seam,
   as a convenience, or as a test shortcut that could be mistaken for one.
2. **A block is one proof under one transcript with exactly two external
   endpoints**: its hidden input `x_in` and its hidden output `xres2`. Two
   separately finished component receipts glued by a shared root are not a
   block.
3. **Hidden intermediates never get a caller-fixed endpoint commitment shared
   by two proofs.** `xres1`, `nm` and `z16` live only on commitments the
   prover generates inside that one proof. How the two halves are tied
   together there (an equality between the two components' own commitments
   with reserved mask pairs and a seam slot, as
   `ZK60_PRIVATE_ATTENTION_CONSTRUCTION.md` line 99 specifies, or a single
   shared layout with no seam at all) is settled in the block construction
   memo, with the simpler form built first and the other documented with
   what it is worth.
4. **The second norm must prove that its output is in the int8 class.** The
   feed-forward prover proves no range on its own input (verified in
   `hashline/src/layer.rs`: the lookup list covers the activation, the two
   int16 planes and the output, never the input plane), so without this the
   composed statement would admit an out-of-class feed-forward input.
5. **Declared endpoint scales must be tied to the approved calibration**
   before any seam compares them. Today the tag proves nothing, and the
   attention fixtures declare `(-3, -3)` where the calibration has
   `e_r = e_r1 = 0`; a tag-equality check would pass on a factor-of-8
   mismatch.

**What this does not do.** It is restrictive only. It does not discharge D8
or D11 for the block's two external endpoints, it accepts no privacy
property, and it makes no speed claim. The joint analysis for the extra seam
groups has never been done and remains owed at the block-scope privacy gate.
Source: `ZK60_PRIVATE_BLOCK_COMPOSITION_GAPS.md` on branch
`zk60-attention-compile` (`c2e010e`), sections 3, 4 and 5; the two code facts
in items 4 and 5 were re-checked by the security owner in the source.

**Follow-up, same day (03:01): the construction inside this rule is accepted
as the design to build.** Of the two forms item 3 left open, the simpler one
is built first: no seam at all, the attention construction grown into the
whole block in a new module, so every hidden intermediate sits on one proof's
own commitments. The other form (an equality between two components'
commitments) is deferred with its cost written down; it is what 8B will
probably need because it alone keeps the GPU feed-forward prover, and the two
measurements that would force it are named. The design was drafted and
independently checked by delegated agents, with the rank and slot tools run
on a paper description of the whole block (nothing disclosed, every negative
control fires) and 22 errata made binding. Still not a privacy acceptance.
Ruling and conditions:
`ZK60_PRIVATE_BLOCK_CONSTRUCTION_DISPOSITION.md` on `zk60-attention-compile`
(`e5962d2`).

## D9 — `fp()` reduction bias (accepted as stated, 2026-09-19)

Challenge words are 128-bit draws reduced mod p, each within 2^-96 of
uniform; over a proof this is about 2^-75 at A00. Either accept the term
in the privacy bound or re-freeze fixtures with rejection sampling (a
byte-changing change). Not gating any current work.

**Ruling (Victor, Telegram, 2026-09-19 11:50): accept the term as stated.**
In plain words: the prover's random masks are very slightly uneven, and the
final privacy statement will read "indistinguishable up to about 2^-72" (one
part in 5 × 10^21 at the 8B shape; 2^-75 at the tiny shape, 2^-72.9 at 125M)
instead of being exact. Nothing is re-frozen. **Wording correction to the
entry above**, from the source it cites (`ZK60_FABLE_TRANSCRIPT_REVIEW.md`
§B.7): the term comes from every *mask and pad the prover draws*, not from
the challenges, which the verifier reduces identically in both worlds and
which contribute nothing; and it is a **privacy** term, not a soundness
term — it does not make a false proof easier to forge. The bound already
carries a larger residual of about 2^-62 at the same shape, which is why
removing this one would not have made the statement unconditional. If an
auditor ever requires it removed, the change is one line in `ZkRng::fp`
(rejection sampling) plus a re-freeze of the zero-knowledge fixtures, and it
should be done after any lane that leans on the two frozen zero-knowledge
digests has landed. Pages: `ZK60_RULINGS_FOR_VICTOR.md` §6.

**Verification note (security owner, 2026-09-19 21:50): the accepted figures
are right; "2^-64" and "2^-96" are two different quantities, not a
discrepancy.** The draw is a 128-bit integer reduced modulo
`p = 2^64 − 2^32 + 1` (`zkp-core/src/rng.rs:72–77`, whose comment says "bias
2^-64"), and one review (O10, finding F10.4) read that as the per-draw term,
which would make the accumulated residual about 2^-51 instead of 2^-72. Exact
arithmetic settles it: `2^128 mod p = p − 2^32`, so all but `2^32` of the
`2^64` residues occur equally often and those `2^32` occur once less. The
**total statistical distance of one draw from uniform is exactly 2^-96**; the
**relative bias of a single outcome is 2^-64**. A privacy bound sums
statistical distances, so the per-draw term is 2^-96 and the accumulated
figures above stand: 2^-75.0 at 2^21 draws, 2^-72.9 at 2^23.1, 2^-71.7 at
2^24.3. This is a property of the Goldilocks prime specifically — a generic
64-bit prime would give about 2^-66 per draw — so it must be re-derived if
the field ever changes (D14).

## D10 — Compact-PCS proof-size lever (declined, 2026-09-19)

Drops a Mistral-7B layer's proof from 38.7 MB to 1.94 MB at 4.4x the prover
time and 95–98 bits instead of 106 (`START_HERE.md`, lane AF). A soundness
ruling for Victor; not compatible with the GPU path or zero knowledge yet.

**Ruling (Victor, Telegram, 2026-09-19 11:50): declined — keep the
Ligero-class commitment.** His message put it as a question ("5 seems to be
a no go?"); the recommendation in front of him was "no", it was confirmed
back to him the same minute, and he can reverse it with two words. In plain
words: the compact format would shrink an 8B proof from 1.23 GB to about
62 MB, but it **cannot run in private mode at all** (`--pcs compact --zk` is
refused by the prover), it does not live on the GPU, it multiplies proving
time by about 4.4, and it lowers soundness from 106 bits to 95–98. The
product is private (D1) and the goal is speed, so it pays on neither axis.
The proof-size budget in the target contract therefore stays unmet and
stays a recorded gap. **Correction, 2026-09-19 12:10 (security owner):** the
first version of this entry offered "capping the Merkle paths, about −29% of
bytes" as a free improvement. That figure was counted for the *compact*
commitment (157 queries across about ten trees,
`PROVING_CHANNEL_OPTIONS.md:244–248`); on the Ligero-class 1.23 GB proof the
Merkle paths are about **1%** of the bytes, so the cap is worth about 1%
[COUNTED, `ZK60_L4_FEWER_HASHED_BYTES_MEMO.md`]. There is no free lever on
proof size on this commitment; the ruling is unaffected, because its reason
is that the compact format cannot run privately. The
costed memo of D14 must say what its lever does to proof size as well as to
time. Pages: `ZK60_RULINGS_FOR_VICTOR.md` §5.

## D15 — "106 bits" is per opening; the whole 8B proof is about 94 (technical clarification, 2026-09-19)

**In plain words.** Each time the custom line's prover opens a commitment, a
cheating prover slips past the check with probability about 2^-106: that is
(3/4)^256, from 256 opened columns at encoding rate 1/4 under the proximity
rule the code assumes (`zkp-core/src/pcs.rs:17–19`; reproduced exactly by the
D14 memo). D3 above and several status pages quote that 106 as "hashline's
security level". **It is the level of one opening, not of a proof.** An 8B
proof makes about six openings per layer over 32 layers, and a forger needs
only one of them to fail, so the chances add up: the security owner's own
2026-09-08 projection puts the commitment term of the whole proof near
2^-98.7 and the lookup term near 2^-94.2 — **about 94 bits for the whole 8B
proof, before any cap from the hash** (`ZK60_FABLE_SECURITY_OBLIGATIONS.md`
§5, the deployment row; a PROJECTION of the same relations, not a measured
artifact). The tiny fixed block is a different object: about 2^-110 over its
two commitments, and that figure does not scale up.

**In practice.** Any statement of the custom line's security at model scale
quotes the whole-proof figure, labelled a projection, next to the zkVM
line's "about 97 bits conjectured" (D3): **at 8B both lines are below 100
bits today**, against a 128-bit target. Raising it is possible — more opened
columns, a lower rate, or batching openings across layers — and each costs
proof bytes or prover time; the D14 memo prices the first two.

**What is not decided here.** Whether the product's target is a per-opening
or a whole-proof figure, and how many bits, is Victor's ruling (the D14
memo's question G.0-2). It is not urgent for a tiny-block MVP; it becomes
binding before any byte freeze at model scale, and it decides whether the
rate half of the D14 lever is a gain or a net cost.

**Correction, 2026-10-17 19:40 UTC (technical clarification; soundness
recount `results/zk60_soundness_recount_20261017/RECOUNT.md`, [COUNTED]; the
pad-dilution observation came from the token-I/O design's adversarial check).**
The 2^-106 above holds only where a commitment's encoded rows have rate exactly
1/4. Every private-block commitment uses the zero-knowledge encoding, whose code
is RS(n + Q, n·inv_rate) (`zkp-core/src/pcs.rs:565`), so its distance is
1 − (n + Q)/(n·inv_rate), not the header's 1 − 1/inv_rate (`pcs.rs:16–19`,
cited above). With Q = 256 at rate 1/4 one opening of A, H, a boundary or an
endpoint is 2^-103.69 at row width 2^12 (TinyLlama T32), 2^-104.97 at 2^13
(TinyLlama T64, Llama-3-8B T32), 2^-105.61 at 2^14 (TinyLlama T128, 125M) and
2^-106.09 at 2^16. The masking commitment M (RS(1024, 4096)) and the frozen toy
stay at 2^-106.25. The δ/3 proximity regime (Ligero lemma, independent uniform
columns) is unchanged and correct. A native private run opens 4L + 1
commitments (A, H, M per block, L − 1 boundaries, two endpoints), not six per
layer. Whole-run figures of the registered trained stacks, lookup term under
the R14 convention 4N/|F| (derived N/|F| in brackets): TinyLlama T32 2^-97.1
(2^-97.4); T64 2^-97.2 (2^-98.2); T128 2^-96.5 (2^-97.9); Llama-3-8B T32
2^-96.8 (2^-97.7) — 0.1–1.2 bits (0.2–1.8) weaker than the same accounting at
2^-106.25 per opening. **From T64 up the lookup term, which grows with context
length, sets the figure**; an 8B T512 geometry would be about 2^-93 (2^-95)
[projection]. The 125M twelve-block figure of about 2^-97.5 (D12a) already used
the real distance and stands. The token-I/O design's stack term (2^-98.7 at 8B
T32) is replaced by these figures. Raising column checks and pads to 263 / 260
/ 258 at widths 2^12 / 2^13 / 2^14 restores 2^-106.25 per opening for +0.3% to
+1.9% of receipt bytes and a new statement version, but lifts no whole run
above about 97 bits from T64 up. Against D3's 97 bits (accepted for the zkVM
line only): TinyLlama T128 is below 97 under R14 with or without this
correction; Llama-3-8B T32 moves from 2^-97.1 to 2^-96.8. The whole-proof
target itself remains Victor's question G.0-2; a costed options memo is being
prepared.

**Lookup-term convention, 2026-10-17 20:10 UTC (technical clarification;
security owner, after an independent check
`results/zk60_soundness_recount_20261017/check_logup/CHECK.md`, [COUNTED]).**
The private block's LogUp (β, γ, α in Fp2 drawn after the A and M roots; free
base-field multiplicities with the table and padding rules; committed helpers;
the value-0 sum claim) has soundness error **(N + 2303)/|F| per block**, by the
logarithmic-derivative criterion (Haböck, ePrint 2022/1530; p > N holds with
N ≤ 3.2·10^8 per block). The paired-helper "both members equal α" event (R13)
is absorbed by a counting step (each such value is looked up at least twice);
without it the bound would be (2N + 2303)/|F|. R14's 4N/|F| is a valid upper
bound, 2.0 bits looser, and is **replaced by the derived bound as the project's
convention from today**. The bound is within about 3.3–3.9 bits of tight (an
explicit equal-limb strategy). Whole-run figures under it (union over blocks):
TinyLlama T32 2^-97.4, T64 2^-98.2, T128 2^-97.9; Llama-3-8B T32 2^-97.7; an
8B T512 geometry about 2^-94.7 [projection, unregistered profile]. The constant
is 2303 (the recount script's 1536 omits the zero-multiplicity table pole; no
printed figure moves). Two remarks not adopted: a per-first-cheating-block
composition might be about 5 bits better at 32 blocks (argument not written);
all figures are interactive, and Fiat–Shamir grinding over the A randomness
makes the per-block figure a per-try rate.

## D16 — The private block's norm before it is widened (construction rule, 2026-09-19)

**In plain words.** A norm divides by a square root. The proof does not
compute the square root; the prover supplies it (`D`) with two helper numbers,
and the verifier checks algebra that pins it. Over a prime field that algebra
has a second solution nobody intended — `D` replaced by `k + (p−1)/2` — unless
something forces `D` to be a small non-negative integer. In the project's
older public-IO attention prover nothing does (obligation R09): the alias is
excluded at the tiny profile only because its remainders happen not to fit
two 16-bit limbs, and **any profile with three remainder limbs — which is what
an int24 residual at width 4096 needs — accepts an all-zero norm output.**

**What was established today** (lane `zk60-private-norm-range`, pushed;
`ZK60_PRIVATE_NORM_RANGE_OBLIGATION.md`; test-only Rust, 41 tests pass, 5
new). The **private** block does not share that gap. It range-proves `D`
directly: `d = l0 + 256·l1 + 65536·l2` with every limb looked up in the 8-bit
table (`private_block/argument.rs:583–593`, `layout.rs:314–315`), for both
norms. The alias was built against this module's own relations and is
**refused by the verifier at the fixed profile by that range fact**, not by a
width: with honest limbs the zero-check slot rejects; with limbs made to
reconstruct the alias — so that every relation of all 23 slots holds in the
field — the byte lookup rejects. Both catches were predicted before they were
measured. Its remainders are proved in an exact window, so there is no
R10-style slack either.

**The rule, binding on any widening of the private block's geometry:**
1. `D` keeps a direct byte-limb range pin with `⌈log256(Dmax + 1)⌉` limbs:
   three today (Dmax 2^17) and at width 4096 with an int16 residual (2^21);
   **four at width 4096 with an int24 residual (2^29).**
2. The two isqrt witnesses `a1`, `a2` get the same treatment: their present
   exclusion **lapses at four limbs** (the alias's `a1` is about 2^30).
3. Never more than four limbs on any of them: `(2^32 − 1)² + (2^32 − 1) = p − 1`
   exactly, so four is the last count at which the square relation cannot wrap.
4. The remainder window stays exact and its coefficient is rewritten for the
   new width; the present window keeps about one bit of margin at int24 /
   4096 and less than a tenth of a bit at 8192, and `1 << (32 − NORM_WRHO)`
   (`layout.rs:321`) underflows above 32.
5. The audit that every committed value under a non-unit coefficient is
   independently range-proved is re-run on the widened layout, and the
   wraparound premise at `layout.rs:281–309` is re-derived.
6. The alias tamper tests of this lane travel with the module and must reject
   at every widened profile before it is used.
**Cost at the first widening:** 6 more claim sites, 12 more `A` rows
(455 → 467), 96 proof bytes, no new lookup, table, sumcheck or degree; a new
statement version. **Not covered:** the widened profile was analysed on paper
and by arithmetic tests, not run through the verifier, because reaching it
needs production changes this lane was not allowed to make; the public-IO
prover's R09 is unchanged and still owes the fix verified on 2026-09-08.

## D17 — Hiding endpoints beyond the tiny shape (construction rule, 2026-09-19)

**In plain words.** The private feed-forward hides its input and its output
by putting each in its own sealed commitment and proving, without opening
either, that the sealed plane equals the plane inside the proof. Today that
equality is checked over **one block** of the plane. At the tiny shape a
plane is one block, so that is the whole plane and the code is sound. At any
shape with several blocks, simply raising the size limits would leave the
rest of the plane **unbound**: an independent check built the attack (a
sealed plane honest on the first block and arbitrary elsewhere) and showed
that nothing in the present code rejects it; the existing tamper test would
not catch it either, because its one perturbed position lies in the first
block.

**The rule.**
1. **Any entry point that accepts a shape other than the pinned tiny one binds
   the whole plane**, through the batched multi-block seam, at every width.
   No width is exempt: a plane has one block only when the model width is a
   power of two no larger than 4096, so widths 768, 5120, 6144, 8192, 12288
   and 16384 all have several.
2. **The tiny private-IO path stays byte-frozen.** Its constants are hashed
   into its digests and fix its endpoint roots. Everything new is additive: a
   general spec with its own digest domain, a new profile tag, a new entry
   pair beside the pinned ones.
3. **Pair exclusivity is enforced in code on this path**, and a joint-view
   analysis of a captured receipt at the widened shape is a hard gate before
   the path is used for any measurement that is quoted.
4. **Naming.** A feed-forward-only private pass over 32 layers has **64
   endpoint roots fixed by the caller, not a chain** — attention, two norms
   and a residual sit between consecutive feed-forward blocks — and every one
   of them carries the open D8/D11 obligation. It is not a block under D12,
   and D13's "blocks" means complete blocks. **It is a cost vehicle and is
   never called P1**, in code, documents or status pages.

**What it costs** [COUNTED, none of it measured]: at one Mistral-width layer
about 274 more committed rows (1.6%) and 2.3 MiB of proof (6%); the whole-proof
soundness moves by 0.03 bit. **What it does not do:** it establishes no
privacy property and leaves D8 and D11 exactly where they were. Ruling and
the 19 binding errata:
`ZK60_PRIVATE_ENDPOINTS_AT_SCALE_DISPOSITION.md`.

## D8/D11 — note of 2026-09-19: a restatement was attempted and NOT accepted; the obligation stands

A delegated draft restated the obligation as a game and recommended
discharging part of it by restricting it to endpoint roots "first published
together with the proof that consumes them". An independent check, told that
the last confident closure was retracted within days, found the reduction
**circular** (its own restriction assumes the conclusion) and found that it
**excludes the party who fixed the root from ever being the adversary** — and a
regulator who seals an input in advance is exactly that party. The security
owner did not accept it. **D8 and D11 stand as written.** What is now on the
record (`ZK60_D8_D11_RESTATEMENT_DISPOSITION.md`): in today's code the
committer **is** the prover and an endpoint owner cannot leave the process, so
for every artifact that exists the caller-fixed scenario does not physically
arise and the standard game applies; a commitment opened twice is dead at this
geometry, so one opening per commitment must be kept everywhere and a verifier
cannot check that from the bytes; **separately finished private proofs cannot
be chained through a commitment root** (the upstream receipt already opened
it); a caller-fixed **salted handle** (as the zkVM line uses under D7) would
close every case for about +5.5% on the public pass and +12.6% on the private
one [COUNTED; no gadget exists]; and the Fiat–Shamir transcript shares one
untagged 64-byte hash domain with the Merkle and leaf hashes, which any
argument that programs the oracle must face.

## D18 — Who fixes the commitment to a hidden input (decided 2026-09-19: the prover, for the first MVP)

**In plain words.** A private proof refers to its hidden input through a
sealed commitment. Either the **prover** seals it at the moment it proves, and
the seal appears for the first time inside the receipt; or **someone else**
seals it in advance — a regulator fixes an input today and asks for a proof
about it tomorrow. Everything built so far does the first. The open
obligations D8 and D11 are about the second: whoever sealed the input holds
its randomness, and the project's simulation argument cannot treat that party
as an outsider.

**The recommendation put to Victor.** For the first MVP, **the prover seals**:
it is what exists, it needs nothing new, and D13 already scopes the MVP to the
hidden blocks. The receipt then says "the approved model ran on some hidden
input and produced some hidden output, both sealed here", and anyone later
given an input with its randomness can check it against the seal. **Sealing in
advance by a third party becomes the next milestone's requirement**, built
with a salted handle that is not a polynomial-commitment root (about +13% on
the private pass; a hashing gadget that does not exist yet) — the same handle
that chaining separately finished proofs would need. **This does not close D8
or D11; it says which product they bind.**

**Ruling (Victor, Telegram, 2026-09-19 22:15):** "I agree, let's proceed with
A now and B will be added as a todo. Ultimately B seems the more likely
approach to implement." So: **for the first MVP the prover seals the hidden
input and output at proof time**, the seals appear for the first time inside
the receipt, and the privacy game for every MVP artifact is the standard one in
which the prover produces the commitments. **Sealing in advance by a third
party is a recorded todo, and Victor expects it to be the approach the product
ultimately uses** — so it is planned work, not an optional extra: a salted
handle that is not a polynomial-commitment root, with a hashing gadget inside
the proof showing the sealed plane is the one the proof used. Its cost
(+5.5% public, +12.6% private) is counted with a factor-two band and rests on
a gadget that does not exist; it must be scoped and measured before it is
quoted. The same handle is what chaining separately finished proofs needs.
**D8 and D11 remain open**, and they bind that future configuration.

*Scoping note, 2026-09-19 23:13.* The todo was scoped on paper the same
evening and the scoping was attacked by an independent check
(`ZK60_SEALED_HANDLE_SCOPING.md`, its `_CHECK.md`, and the security owner's
`_DISPOSITION.md`). What that leaves on the record: the construction's shape
is accepted as the right one for this option; the memo is **not** accepted as
a basis for any cost or for the choice of hash. Of the two figures above, the
public one follows from its stated basis; **the private one (+12.6%) has no
published derivation and could not be reproduced — treat it as unverified.**
A claim in the draft that both figures were two times too low was checked and
withdrawn. The GPU zero-check is capped at degree 4 and the private block has
no device path, so no GPU-denominated cost for the gadget exists. **Which hash
the handle uses is a security acceptance for Victor of the same kind as D3, D4
and D7; it is taken when this option is scheduled, with the published
cryptanalysis read again that week** (it moved during 2026). The security
owner's direction for the design is a two-layer handle: an algebraic hash
inside the proof whose root is never published, wrapped in one standard salted
hash, so that hiding rests on the assumption D7 already accepted and only
collision resistance rests on the newer primitive. Unchecked and unpriced.
Nothing is scheduled to be built; the first MVP seals at proof time.

## D13 — What the first MVP must prove (decided 2026-09-19)

**Ruling (Victor, Telegram, 2026-09-19 11:50): the hidden transformer blocks
are enough for the first MVP; generating a token is the next milestone.** In
plain words: the first MVP is a private proof that the blocks of a model were
computed correctly on hidden inputs, with hidden outputs. It does not have to
go all the way to an emitted word — the embedding, the final norm, the output
head and the token selection are the milestone after. Why this was the
moment: the target contract's clock covers only the feed-forward blocks; only
the slow zkVM line has a token path at all (the two-block token model); and
the custom line's token path (task A10) is unbuilt, uncosted, and carries two
open design questions of its own. What it changes: A10 and everything
downstream of an emitted word leave the MVP's critical path; the MVP's
acceptance gates in `ZK60_MVP_COMPLETION_PLAN.md` §1.3 that concern
embedding, head and token selection become next-milestone gates. What it does
**not** change: P1 (D1) — inputs, outputs and activations hidden — and the
two-line structure (D2). Pages: `ZK60_RULINGS_FOR_VICTOR.md` §3.

## D14 — A costed memo for the fewer-hashed-bytes speed lever (commissioned 2026-09-19)

**Ruling (Victor, Telegram, 2026-09-19 11:50): write the memo. Paper only.**
In plain words: almost all of the prover's device time goes into encoding
and hashing committed data. Two changes would shrink that data: a
Reed–Solomon encoding rate of 1/2 instead of 1/4 or 1/8, and a 31–32-bit
field instead of the 64-bit Goldilocks field. It is the only recorded lever
that could take an RTX 5090 from 10–15 s per proof to 5–10 s [MODEL,
`ZK60_FIVE_SECOND_PLAN.md` §5 step 6]. It is also the most expensive change
the project could make: **it moves every frozen proof digest in the
repository and changes the soundness accounting** (a smaller field needs
extension-field challenges and more queries; a higher rate needs more
queries for the same proximity bound). The 2026-09-04 deferral rested on
"the 8B pass does not need it", which a 5-second target changes. This ruling
commissions the memo that turns "is 5 s possible" into a yes or a no with a
price: what changes, what it buys in seconds on the 4070 and the 5090, what
it costs in bits of soundness or in extra queries to keep them, what it does
to proof bytes, what must be re-frozen, how many weeks, and what could make
it fail. **Building it remains a separate ruling.** Pages:
`ZK60_RULINGS_FOR_VICTOR.md` §4.

## D24 — Norm precision per profile instead of a fifth remainder limb (proposed 2026-10-17)

**In plain words.** The private block's RMS norm computes
`y = round(g * Cn * x / (2^tn * D))` and proves the rounding with a remainder
that must fit an exact window of `tn + 1 + bits(D_max)` bits. At the toy
precision `tn = 11` that is 33 bits at TinyLlama's width 2048 and 34 bits at
the 8B width 4096 (contract review of 2026-09-30, which also corrected `D_max`
to count the int16 value -32768). Four byte limbs hold 32 bits, and D16 rule 3
forbids more than four limbs on the norm's other witnesses. Two routes were
recorded: a fifth remainder limb (a proof-layout change: new plane ids, a
top-limb range tightening to 33/34 bits) or a restricted 32-bit window with
a bound on every row's norm (which refuses honest inputs).

**Proposal.** Neither: a new profile lowers `tn` by one bit per extra bit of
`D_max` (10 at width 2048, 9 at width 4096) and its multiplier `Cn` falls by
the same factor. `y` is unchanged in meaning; only the multiplier's
resolution coarsens (about one part in a thousand for the calibrated values
measured on TinyLlama), which is negligible next to an int8 output. The
window stays exact and at most 32 bits, `D` keeps three byte limbs, so D16's
rules 1–4 hold as written. `tn`, both norms' `Cn` and `Ceps` become profile
fields bound into the statement; every existing profile and the D22 toy keep
their constants, geometry and bytes.

**Obligations before any trained receipt is called sound:** D16 rules 5 and
6 at the new profile (non-unit-coefficient range audit, wraparound premise,
alias tamper tests rejecting); the field no-wrap bounds re-derived for the
declared ranges of `Cn` and `Ceps` (calibration needs `Ceps` up to about
1.3e8); and an independent adversarial review of the implementation. Not a
privacy acceptance at any new shape. Revisit the five-limb route only if a
profile would need `tn` below about 8.

**Independent review, 2026-10-17** (`results/zk60_d24_review_20261017/`,
frozen copy `ops/zkp-mvp/trained-1b-review-r1/`). **The norm rule holds** over
the whole declared class (tn up to 10 at width 2048 / 9 at 4096, Cn up to
2^20, Ceps up to 2^40): the reviewer's own no-wrap checker reproduces the worst
clause at 2^48.04, about 16 bits under p; `D` stays pinned by its three-limb
window at Ceps 2^40; the quotient is unique; the alias is outside the limb pin;
every constant is bound into the schedule line and the trained statement;
frozen profiles are unchanged (82 of the author's pins and controls re-run).

**Blocking finding F-1 (not in the norm algebra):** the trained loader takes
the softmax precision `f_e` from the export without a declared class. At
`f_e >= 50` (T32) the softmax quotient clause can wrap the field, and the
reviewer produced a forged block output (2,010 of 65,536 words false) that the
saved release verifier accepted in a fresh process. The proofs made so far use
`f_e = 9`, inside the derived premise, and are unaffected. **Rule added with
this finding:** every constant an export can choose (f_e, requant shifts,
table keys, norm constants) has a declared class validated at the trained door
on both sides and in `Layout::for_shape`, and every field no-wrap premise that
touches it is re-derived over the whole class. Minor findings F-2 (trained
receipts can still absorb the synthetic calibration literal; label only), F-3
(`new_bound` accepts a frozen profile; the model-source claim is not proved
against the weights — the statement names the export, it does not prove the
export came from that checkpoint), F-4 (identity depends on the export's
directory name), F-5 (layout does not re-validate trained shapes), F-6 (one
trained profile string covers a family of calibrations, separated by the
schedule digest — acceptable, now recorded; test-only constructors to be
gated). Status: fixes in the native lane, then a focused re-review.

**Re-review round 2, 2026-10-17 — accepted with conditions.** On the frozen
round-2 copy (`ops/zkp-mvp/trained-1b-review-r2/`), no blocking or serious
finding. F-1 is closed (class enforced at the loader on both sides, at the
shape door and again in `Layout::for_shape`; the reviewer's own re-derivation
gives the softmax quotient clause at most 2^34.0 over the whole class; no
wrapping forgery exists at the class edge; the production CLI refuses the
round-1 export). F-2 to F-6 are closed. **Declared classes for trained
profiles (binding):** norm `tn` 1..=16 with the derived four-limb window
25..=32 bits, `Cn_a`/`Cn_m` 1..=2^20, `Ceps` 1..=2^40, width at most 4096;
requant shifts `sh_qkv`, `sh_s`, `sh_g`, `sh_z` 1..=8 (one-byte remainders),
`sh_o`, `sh_h` 9..=16 (two-byte remainders), `sh_ao` 0..=8, with the plane and
lookup lists unchanged; `sh_rope`, `sh_u`, `F_P`, `F_RO`, `sh_r2` fixed; softmax
`f_e` 9..=16 with `clog2(T) + f_e <= 24`; exp key `e_s` -8..=8; SiLU table a
frozen registry member; RoPE base pinned to 10000. All are bound into the
schedule, parameter line and trained statement (schema v3). **Not proved by
the receipt:** that the export came from the named checkpoint (the statement
names the export's digests), and the rotated residual basis (the proved hidden
values are in the rotated basis, bound only through the export's digest).
**Conditions:** R2-a — refuse a shape that carries a trained profile string
without the trained flag, and refuse `wrho_s > 24` for every shape (a shape
built outside the door under a trained profile string could otherwise skip
the class check; unreachable from production, closed before any non-CLI
caller); R2-b — test builds must exercise the strict checkpoint-source rule.
Evidence: `results/zk60_d24_review_20261017/` (ROUND 2). Not a privacy
acceptance; the stack's boundary composition and the GPU path were exercised
by controls, not re-reviewed.

**Independent review round 3, 2026-10-17 (closed 18:36 UTC) — the Llama-3-8B
profile changes are accepted on soundness.** On the frozen copy
`ops/zkp-mvp/trained-1b-review-r3/` (sha256 list re-checked, 195 entries): `tn`
9 at width 4096 with the derived `D_max` 2,097,152 (window 32 bits; every
geometry-dependent no-wrap clause at most 2^48.04 at the class extremes for
TinyLlama T32/T64/T128 and 8B T32), the RoPE base and checkpoint pinned per
profile (10000 TinyLlama, 500000 Llama-3-8B; amends round 2's "RoPE base pinned
to 10000" to "pinned per profile"), the 8B table digests and the statement
binding. The author's tests re-run on the reviewer's binary: 99 passed, 0
failed; the 32-block 8B T32 artifact verifies in a fresh process with the
production CLI. **Open, not soundness:** r3_6 — the stack verifier reads each
segment file without a bound before comparing its length with the counted
length (a /dev/zero symlink exhausts memory, a FIFO hangs); fix assigned to the
native lane (bounded regular-file reader, length equal to the counted length
before reading). r3_3 (a library caller handing both sides the wrong blocks) is
unreachable from the CLI and closed by the round-5 CS-6 port as written,
pending its test run. Note N-r3-a: refuse `--rope-from-export` at the pinned
profiles. Evidence: `results/zk60_d24_review_20261017/R3_VERDICT.md`. Not a
privacy acceptance; the round-5 changes (CS port, reload without the per-array
SHA-256) are for a later round.

**Independent review round 4, 2026-10-17 (reported 22:14 UTC) — the native
round-5 changes are accepted on soundness.** Frozen copy
`ops/zkp-mvp/trained-1b-review-r4/` (= the R5 freeze of 19:48:50, tree
d67fae7e…): the CS-1, CS-3, CS-4, CS-6..CS-9 refusals fire by name before
anything is absorbed on both sides (r3_3 closed: a verifier handed blocks B
under a statement over blocks A now refuses by CS-6's name); the proving-pass
reload without the per-array SHA-256 refuses every digest-pass/reload TOCTOU
case and the verifier still re-hashes everything it binds; parallel hashing
and padding equal the sequential results; the bounded segment reader refuses
every round-3 DoS case by name (r3_6 closed); the byte counters cannot reach
the proof. The author's suite on the reviewer's copy: 688 passed, 0 failed,
29 ignored. **Open, not soundness:** r4_A (new in round 5) — the parallel
layer load reads up to 11 arrays of up to 256 MiB before checking lengths
(a crafted export holds ~5.6 GiB in a verifier); r4_B (older) — the export
reader checks type and size, then reads unbounded (TOCTOU). Both fixes are
assigned to the native lane's R5b freeze. Note N-r4-a: with in-process verify
off, `stack-prove` publishes a statement for an unverified artifact — the same
issue as the privacy review's blocking item P-1, also being fixed in R5b.
Evidence: `results/zk60_d24_review_20261017/R4_VERDICT.md`. The Llama-3-8B
T64/T128 profiles added after the freeze are not covered by this round. Not a
privacy acceptance.

**Independent review round 5, 2026-10-18 (reported 00:37 UTC) — R5b accepted on
soundness; the Llama-3-8B T64 and T128 trained profiles accepted.** Frozen copy
`ops/zkp-mvp/trained-1b-review-r5/` (= the R5b freeze of 2026-10-18T00:06:31Z,
tree 44013397…). r4_A and r4_B closed (oversized, misdeclared, non-regular and
swapped export files refused by name before any read; 5.8 million racing reads
returned only the honest bytes). The privacy review's P-1: H-1 holds (the
sealing pass loads, digests, builds and parity-checks every layer before the
run exists; endpoints are the witness builder's planes) and M-9 / D12b(1) holds
for an honest prover (only `<run>.unverified-statement/` is written; a failed
verify promotes nothing). C-R4, P-5, P-6, P-7 as described. The 8B T64/T128
profiles: every T-dependent no-wrap clause far below p/2 at every f_e in 9..=16
(T128, f_e 16: c2 2^33, c3 2^24, PV 2^24, host-PV 2^24.6), counted layouts
re-derived, other T and f_e refused, all 14 trained profile strings distinct
(D17). The reviewer's own binary re-verified the 32-block Llama-3-8B T128 stack
(identity 6aba46fb…, 922,711,264 B, 11 controls refused) from its own copy of
the export. **Open, not proof soundness:** r5_A (medium) — `stack-verify`
promotes the prover's statement directory after a passing verify without
binding it to the verified bytes (a post-verify segment swap, forged
statement.json fields, or a symlinked directory get promoted); fix assigned to
native round R6 (the verifier writes `statement/` itself from what it
verified). Notes N-r5-a..d assigned with it. Evidence:
`results/zk60_d24_review_20261017/R5_VERDICT.md`. Not a privacy acceptance.

**D25 implementation status, 2026-10-18 (reported 03:00 UTC).** The next-token
proof (D25, D26) is built through rung R2: one private run proves a hidden
next token of the calibrated TinyLlama-1.1B (22 trained blocks, T32, public-row
variant, BOS forced, per-row head with 12-bit multipliers, calibrated final
norm with overflow as a D20 refusal): token 29914, 255,258,816 B, whole-run 97
bits (derived convention, TinyLlama T32). The independent code review accepted
R1 (round 1) and R2 with the round-1 fixes (round 2: no high or medium finding;
`results/zk60_token_io_review_r1_20261017/REVIEW.md`, `REVIEW2.md`); it
re-verified the R2 receipt with its own binary and refused ten probes and
fourteen R2-shape forgeries. Not a privacy acceptance (the G-1..G-7 gate is
owed), not a hidden prompt length (D26 variant P not built), not a token stream
(T6), not a figure at the named D27 workload. Rung R3 (Llama-3-8B) is in
progress with the review's conditions (streaming blocks, R2-1 fixed before an
8B figure).

**Independent review round 6, 2026-10-18 (reported 04:30 UTC) — R6 accepted on
soundness; per-layer `sh_s` accepted.** Frozen copy
`ops/zkp-mvp/trained-1b-review-r6/` (= the R6 freeze of 2026-10-18T02:36:11Z,
tree 83f1fdcb…). r5_A closed: a statement directory must be a real directory
of exactly its named regular files; the verifier returns the hashes of the
bytes it consumed and publishes `statement/` itself into a fresh
`statement.writing-<pid>` renamed without replacing; an existing `statement/`
is only byte-checked against the verifier's own rendering (strict parse,
duplicate keys refused); every round-5 attack (post-verify swap, forged
fields, symlinked directories, concurrent writers) refused with nothing
published. Per-layer `sh_s`: format (`profile_constants.sh_s` null, listed in
`per_layer_constants_differ`, per-layer manifests pinned), the door on both
sides (window 1..=8, trained shapes only; out-of-class and stale-digest
exports refused before any array is read), binding (an own value in the
trained identity and its stage's schedule line; flattening the real b7 T128
export's layer 1 moves its identity 97c4acda… → d29c4343…), no-wrap over the
whole class at all six trained profiles (score host relation ≤ 2^21 against
p/2 ≈ 2^63), run-wide exports keep their identities (the R5b 8B b6 T128 run
6aba46fb… verifies under R6). N-r5-a (CS-3 before the header), N-r5-c
(`prover_reported` label) and N-r5-d closed. The two 03:17 exit-1 jobs were
the reviewer's own probes (an R5b-format `statement/` refused by the new
byte-check as intended; an all-zero pin to print the b7 identity). **Notes,
not soundness:** N-r6-a the `statement_written_by` label is unauthenticated —
operating rule: evidence of a verification is a `stack-verify` log line or a
re-run, never a directory's existence; N-r6-b a `statement.writing-<pid>` left
by a killed writer blocks later verifies until removed; N-r6-c R5b-written
statements need re-layout under R6. The native lane's b7 T128 stack landed 2026-10-18 04:58 UTC (identity
97c4acda9da994c1…, 922,711,264 B, parity bit-exact at 32 layers) and the
reviewer re-verified it independently on 2026-10-19 09:28 UTC from its own
copy of the export (11 controls refused; published statement byte-checked;
layer 1's own `sh_s` 7 recorded): the first real stack with a per-layer
score shift. Evidence:
`results/zk60_d24_review_20261017/R6_VERDICT.md`. Not a privacy acceptance.

**D25 implementation status, 2026-10-19 (reported 10:17 UTC): rung R3 — the
trained Llama-3-8B next token is proved.** One private run on the
`llama3_8b_pg_rot1_b7_T32` export (32 trained blocks streamed, layer 1 at its
own score shift per R6), the trained int16 embedding and per-row int8 head
with 12-bit multipliers (`export/llama3_8b_pg_rot1_b7_T32/token_io/`, F2:
D25 T4 met), calibrated final norm (Cn 4,234), BOS 128000, public-row variant:
token 11 (equal to the in-test, Python and calibration-lane references; float
top-2 margin 4.40), parity bit-exact at 32 layers, 471,285,072 B, prove
191.7 s, fresh verify 43.4 s under a 95-bit policy, whole-run 97 bits with
the omitted terms bounded explicitly (review R2-1) [MEASURED, shared box,
n=1; `results/zk60_token_io_r1_20261017/runs/r3/trained-ho00/`]. The token
tree is now rebased on native R6. **Independent review round 3 (reported
10:58 UTC, `results/zk60_token_io_review_r1_20261017/REVIEW3.md`): R3 may stand as the
trained Llama-3-8B next-token result** — the merge onto R6 loses nothing (the tree
differs from R6 in exactly the lane's 15 files; R6's refusals intact), streaming
checks each reloaded block's digest at use, the per-layer shift is bound in the
stage line, the 8B table loader is length- and SHA-checked, V_pad 2^17 is the
door's exact edge, the whole-run figure recounts to 2^-97.575 (floor 97); the
receipt re-verifies with the reviewer's binary (37.7 s); 15 forgeries, 9 receipt
probes and a full 32-layer forgery refused. Findings LOW/INFO only (TR3-1 a
mid-run refusal after earlier segments reached the sink; TR3-2 the loader and
streaming source are test code; TR3-3 shift read by record position). Not a
privacy acceptance (G-1..G-7 owed), not a hidden prompt length, not a token
stream.

**Independent review round 7, 2026-10-19 (reported 10:25 UTC) — R7 accepted on
soundness.** Frozen copy `ops/zkp-mvp/trained-1b-review-r7/` (= the R7 freeze
of 2026-10-19T09:58:29Z, tree 36a8aed1…). The diff changes only statement
writing and publication plus a pre-listing cleanup; no proof, transcript,
loader or relation code. N-r6-b closed: a leftover `statement.writing-<pid>`
is removed only if its name is all ASCII digits, it is a real directory, its
pid is dead and it holds only the verifier's three regular files; every
other case is refused by name and kept (400 racing runs: outside targets
survived every run). Q-2 closed: `prover_reported.backend` is one of three
build constants (the CPU constant byte-identical to R5b/R6's), declines 0 on
the CPU path and <= 4096 with the device, checked before writing and before
publishing; 22 bypass attempts refused with nothing published. R6 CPU
statements byte-check under R7 (incl. the 8B b7 T128 stack, 97c4acda…).
**Notes, not soundness:** N-r7-a the live-pid test assumes `/proc` in the
verifier's own pid namespace (a removed live writer only fails its own
rename); N-r7-b the `gpu_declines` parse error echoes the prover's numeral in
local verifier output (deferred: fix with the next tree change, not worth a
re-pin now); N-r7-c a CPU prover may claim the device name (an unverifiable
self-report, now limited to three fixed names). Evidence:
`results/zk60_d24_review_20261017/R7_VERDICT.md`. Not a privacy acceptance.

**Native R8 frozen, 2026-10-19 14:38:35 UTC (recorded 14:39 UTC) — per-layer
calibration constants, under review (round r8).** For fidelity (D32): all
eleven export-chosen constants (norm_tn, norm_cn_a, norm_cn_m, norm_ceps,
sh_ao, sh_qkv, sh_s, sh_o, sh_g, sh_h, sh_z) may be per layer through one door
(`Shape::with_layer_calibration`, classes unchanged, plane list rebuilt and
any change refused — so norm_tn stays run-wide at the trained profiles);
recorded only where a layer differs from the run base; run-wide and
sh_s-only identities unchanged (97c4acda…, 259dad7c…, 9b71dfb0… re-verified
under R8); no-wrap worst 2^43.09 over every class at six trained profiles
[author's count]. Suite 707 passed / 0 failed. Per-layer constants close
about half of TinyLlama's perplexity gap with no new planes (fidelity lane).
**Independent review round 8 (reported 15:00 UTC): R8 accepted on soundness**
(`results/zk60_d24_review_20261017/R8_VERDICT.md`): the door checks every value in
its class and refuses any plane-list change, at the loader, the statement
self-check, statement build (both sides), per stage and in the sealing pass; 23
out-of-class values at layer 1 refused by name on both sides with no run directory;
whole-calibration swaps between layers and within-window swaps (sh_o/sh_h,
cn_a/cn_m) move the identity; no-wrap recomputed independently, worst 2^43.32 over
every class at six profiles; four published runs re-verify under R8. Notes, not
soundness: N-r8-a a negative own value would encode as u64::MAX (unreachable, all
classes positive); N-r8-b norm_tn must stay run-wide at the trained profiles;
N-r8-c the base depends on the --layers range; N-r8-d parity against the Python
reference at per-layer constants on a real export still owed (fidelity, not
soundness). Not a privacy acceptance.

**Native R12 frozen 2026-10-26 18:12:33 UTC (Sol, tree 1e406781…) — Shieldstral
shapes (decoupled head_dim, YaRN tables, tied embedding); independent review
(recorded 20:09 UTC): ACCEPTED WITH FIXES on soundness** at the four Shieldstral
profiles (T128/T256 × DD/non-DD) and the decoupled-head rung
(`results/zk60_d24_review_20261017/REVIEW_R12.md`). Existing profiles
byte-identical to R9 (four seeded digests, five identities, five retained R8/R9
stack receipts re-verify). Widths, head count and RoPE tables are fixed by the
profile (CS-7 refuses 28 edited shapes; the verifier computes YaRN itself and
matches transformers ≥ 5.13.1 to 1.4e-7 relative; 4.48.1's attention factor
refused by name). Pad lanes constrained (support = true lanes; three padded-lane
attacks rejected). Soundness per 26-block run: T128 97.60 / 97.67 (non-DD / DD),
T256 96.37 / 96.57, T512 95.03 / 95.42 [counted; T512 not registered; 0.03 bit
over D27's floor without DD]; no wrap, worst 2^43.08. **Fixes owed (Sol, R12b):**
R12-F1 (medium) the tied embedding is declared, not checked — the loader and
statement compare declared names/digests, then hash whatever token tables are
present (a doctored yes/no head with an updated manifest digest is accepted);
recompute the tables from the pinned tensor (or pin per-calibration table
digests) and check dtype/shape 131072 × 3072 — **blocks any classifier claim
that reads the head**; R12-F2 (low, DoS) unbounded/symlink-following token-table
reads; R12-F3 (low) `--rope-from-export` proves export tables the statement does
not record (refuse at transform-pinned profiles or record the digest). Notes
N-1..N-7 in the review. Not a privacy acceptance.

**Token round 16 frozen 2026-10-29 ~09:30 UTC (Claude token lane;
unreviewed): the real Shieldstral-1.0-3B classifier registered on native R13**
(`results/zk60_token_io_r1_20261017/frozen-r16.FROZEN.txt`; 300 files;
binaries e94cecf9… (made the real receipts) and dae5abd7… (frozen tree); suite
934 / 0 / 68 [MEASURED]).
- Run profiles `…private-classify-run-shieldstral-3b-t128-r13-public-row/1`
  and the T256 twin. The fixed policy list is the three D37 categories in the
  **moderate** wording, flagged pending Victor's strict / moderate ruling.
  Pad id 11; overlap 8.
- **First real proofs** [MEASURED, laptop, n=1]: one 35-token ToxicChat post
  through all three categories:
  - prove 439–456 s total (328–349 s proving), peak 8.08–8.27 GiB;
  - receipt 848,412,096 B in 28 segments;
  - verify / input-owner / label 66–71 s, about 2.3 GiB;
  - all verdicts not-flagged.
- Whole-run bits: T128 96.86, T256 95.91 [COUNTED].
- One checkpoint stream per prove / verify (N-r13-5 fixed).
- Blockers for the app: the per-item activation source (Astra's integer
  evaluator); Victor's policy-wording ruling; the independent review and the
  privacy gate (no classifier privacy statement exists).
- **Independent review (recorded 2026-10-29 10:06 UTC): ACCEPTED WITH FIXES
  on soundness** (`results/zk60_token_io_review_r1_20261017/REVIEW_R16.md`).
  - The real moderate-hate receipt re-verifies under the frozen-tree binary
    (identity 29aeba6c…, verify 39.6 s).
  - The rebase, the gate shift per layer, the per-block stage shapes,
    `build_for_block` and the bits (96.86 / 95.91, recomputed) all hold.
  - The single checkpoint stream stays inside the authenticated load.
  - Wrong activations are refused even by a prover with its own checks
    switched off, so **the activation source is integration only, not
    soundness**.
  - **Fix F-1 (medium; D45(2) conformance):** the production list still
    admits round 12's `shieldstral-1.0-3b-card-unsafe/1`, so four policies
    instead of three. Make it test-only, and test that each R13 profile
    admits exactly the three.
  - **N-r16-1 (low):** pin the exact floors (a mutant charging one block
    stays green).
  - The privacy-gate needs are in the review's §10.
- **Round 16b frozen 2026-10-29 ~10:55 UTC (recorded 10:58)** (`frozen-r16b`, binary
  `cli/zk60_classify.r16b.release.bin` dfb8025e…; suite 936 / 0 / 68).
  - **F-1 fixed:** `card-unsafe/1` is test-only, and T128 / T256 each admit
    exactly the three moderate policies (failing-first; the `card-back`
    mutant is killed).
  - **N-r16-1 fixed:** the exact floors are pinned, and the one-block mutant
    is killed.
  - No statement bytes moved: the real violence receipt re-verifies, identity
    29aeba6c….
  - Coordinator code check of `registered_policies` / `policy_shieldstral_card`
    confirms the fix.
  - **The app must use r16b or later** (the r16 binaries still accept the card
    policy).

Not a privacy or classifier-quality claim.

**Privacy gate round 19 (Claude gate lane, 2026-10-29, tools v22 frozen,
manifest ab703596…): all 14 classifier captures PASS, including the REAL
Shieldstral-1.0-3B classifier** (`results/zk60_gate_tinyllama_20261017/round19/R19_SUMMARY.md`).
- **The real capture** (r16b binary dfb8025e, moderate-sexual, the 35-token
  post as a short item with 20 pads at id 11): `PASS-WITH-DECLARED-LIMITS`.
  - Disclosed dimension 0 on all 84 A / endpoint / boundary commitments and 2
    on every H. CFS: 0 of 440,221 entries differ. Joint 0 over 1.05 M pairs.
  - 15 of 15 controls fire. 19 tables were rebuilt, and B-3 was derived from
    the checkpoint (bit-exact).
  - **Limits:** (1) the capture has no table values, so 12 of the 23 block
    slots stay open; (2) the full preimage was checked on a declared sample of
    15 commitments (9.7 M entries, 0 differing).
- **13 R13-rung captures** pass: the verdict reveals only its public bit, and
  a short item only its public length.
- **R19-PIN-1:** frozen-r16b's recorder cannot record R13 runs
  (`plane_index.rs` is legacy-only). The gate used test-only patches H19-1..4,
  and the token lane must adopt them.
- **Refusal recount** [COUNTED]: the D34 / D40 term at R13 Shieldstral is
  2^-108.25 (was 2^-112.7; the SiLU table has 16,384 rows).
- **R19-1:** range refusals depend on hidden content (102 of 300 ids refuse
  at one dev calibration). The classifier privacy statement must state this
  channel; with D45(4), fail-closed, it shows as "could not be verified".

**Not a privacy acceptance.**

**Privacy gate round 20 (Claude gate lane, 2026-10-29, tools v23 frozen,
manifest 64f4b757…): both of round 19's limits are CLOSED on the real
Shieldstral capture** (`classify-r13-shield-t128-cli-hate-r17-values`;
`results/zk60_gate_tinyllama_20261017/round20/R20_SUMMARY.md`). The status is
**PASS with no declared limit**.
- All 23 block slots hold in all 26 real blocks (each at its own gate
  denominator), and all 7 R13 block controls fire.
- **The full zero-data preimage over all 84 commitments: 81,731,058 view
  entries, 0 differing.**
- Everything round 19 checked holds again: disclosure 0 / 2, CFS 0 of
  440,221, joint 0, 12 classifier slots with tables rebuilt, B-3 bit-exact,
  15 controls including C-13 at pad 11.
- 4.06 h, 6.47 GiB peak, alone; one checkpoint stream.
- **Still owed for a classifier privacy statement:**
  - the statement text;
  - the per-run distance figure, including the 2^-108.25 refusal term;
  - the R19-1 refusal-channel wording;
  - an independent derivation (or review) of the 15 block tables the gate
    takes from the capture;
  - the owner checks;
  - Victor's policy-wording ruling;
  - an independent privacy review, the security owner's sign-off and
    Victor's acceptance.

**Not a privacy acceptance.**

**Token round 17 frozen 2026-10-29 (recorded 16:35 UTC; Claude token lane)**
(`frozen-r17`, 303 files, manifest 23a95876…; binary 81bd8624…; suite
940 / 0 / 70).
- It adopts the gate's H19-1..4 (an R13-aware `plane_index`, the classifier
  bundle schema, the capture hooks).
- Captures now record the public block tables (442 on the real run), each
  re-derived from the export and required byte-equal before recording.
- **All six changed files are test-only.** The coordinator confirmed that
  `run_capture` and `plane_index` are `#[cfg(test)]` modules: no prover,
  verifier, statement or receipt byte changes. The real hate receipt
  re-verifies with r17.
- The coordinator's check stands in for a separate review (scope: test and
  recorder code only). The gate's own reader closes 23 / 23 block slots on
  the rung and on 2 sampled real blocks.

**S4 split-width: independent design check (2026-10-29 07:43 UTC), PROCEED WITH
CONDITIONS** (`results/zk60_d24_review_20261017/S4_DESIGN_CHECK.md`; binding
conditions C-1..C-11, privacy re-derivations P-1..P-6). **Construction rules
adopted by the coordinator (security owner for construction rules), the same
day:**
- **(a) Lift placement "B-gate":** the zero lift (1 − b) enters only the
  public factor each term already has: the zero-padded weight fold for
  matmuls, and `Tab::Eq` at (r_t, 0^k) for the norm sums. The smaller piece's
  private table stays as native code builds it, and σ never enters a private
  functional. The masks, claim audit, `open_zk`, wire format and rank
  structure are unchanged. The lift is folded into that existing public
  factor, never added as a separate public table (that raises the extension
  degree to 4 against a declared 3; the checker's harness refuses it). This
  replaces the wording of the 06:35Z go-ahead about scaling the whole masked
  functional.
- **(b) Boundaries and endpoints:** **one commitment per logical boundary or
  endpoint holding both pieces as ordered row blocks** (30 rows external, 34
  internal in the checker's model, disclosure 0), not two commitments. D12a
  ("one prover-generated boundary commitment") therefore stands unchanged,
  and no extra PCS openings are added.
- **(c)** Per-piece rounding, wrong c2 / group offsets and a one-piece norm
  must become receipt-level attacks at the native stage. The ACT3 group
  column uses global channel ids, and the ACT3 bound is re-evaluated at the
  new lookup count.
- **(d)** The whole-run soundness bits are recounted (lookup term, opening
  count) before any S4 profile is registered (R13's lowest is 96.09).
- **(e)** S4 is a new versioned profile. R13 and legacy bytes stay fixed. A
  D24 review and a privacy-gate round (P-1..P-6) come before any S4 use.

**Native R13 frozen 2026-10-29 06:12 UTC (Sol; accuracy stack S2: LOW + h
int24 at 8B, LOW at TinyLlama, the Shieldstral-only SiLU member (0, −8),
two's-complement int16 at the 8 widened word sites; source bb9eb212…, 269
files; suite 816 / 0 / 51; 19 receipt-emitting attacks rejected).**
**D24 review (recorded 2026-10-29 07:21 UTC): ACCEPTED on soundness at all
twelve registered profiles** (`results/zk60_d24_review_20261017/REVIEW_R13.md`).
- Existing profiles are byte-identical (9 of 9 golden lines), and retained
  R8 / R9 stacks verify.
- An independent integer reference built from the S2 spec matches the native
  witness at 0 differences: generic fixtures, real Shieldstral layer 0 at
  T128, and layers 0 and 25 at T256 including the (0, −8) member.
- The widened words admit exactly [−32768, 32767] and the score [−127, 127].
  The worst field bound is 2^49.99.
- SiLU-group forgeries are refused: prover tables, doctored or fifth groups,
  wrong groups, swapped ids. Also refused: 15 self-consistent alternative
  witnesses, 9 doctored exports and 22 rebuilt calibration controls.
- **Bits:**
  - TinyLlama T128: 98.40 / 98.50 (no DD / DD);
  - 8B T128: 97.00 / 97.06;
  - Shieldstral T128: 97.30 / 97.36;
  - Shieldstral T256: 96.09 / 96.26;
  - **8B T512 (not registered): 94.48 / 94.80**. Below ~95 (N-r13-1),
    needing a ruling or a lever before 8B T512 is registered on R13.
- Low fix **R13-F1** (Sol): 11 calibration CLI controls are built at a
  legacy shape, so at R13 they are refused before any receipt byte is read
  (a test defect; the property itself was re-shown by the reviewer).
- The requirements for registering the Shieldstral classifier on R13 (token
  lane) are in the review.

Not a privacy acceptance.

**Native R12b frozen 2026-10-28 22:33 UTC (Sol, tree 51de5b83…, 229 files;
suite 739/0) — the three R12 fixes; independent fix-check review (recorded
23:12 UTC): ACCEPTED on soundness for the fix scope, no fixes required**
(`results/zk60_d24_review_20261017/REVIEW_R12B.md`).
- **R12-F1 FIXED:** the loader checks dtype, shape and exact size, then
  recomputes the embedding, head and multiplier tables from the checkpoint
  (whose sha256 must equal the model pin) and refuses any mismatch. The
  reviewer's independent quantizer reproduces every digest bit for bit, and
  27 attacks are refused, including rehashed one-byte forgeries of each table.
- The coordinator's three F1 conditions hold:
  - the yes / no ids and the scale are function arguments, never file
    contents (binding them to the profile is R-C2's job);
  - `token_io_parameters` sit inside the bound profile digest;
  - an out-of-range margin is refused, never clamped (0 of 3,072 coordinates
    refuse at the policy scale).
- **F2 FIXED:** symlinks, FIFOs, devices and names that escape `token_io/` are
  refused (no-follow flags are set on Linux x86_64 only).
- **F3 FIXED:** refused at all four Shieldstral geometries on both load paths.
  The older gap at unscaled profiles remains.
- **N-7 fixed with notes:** about ten older test sites still write to /tmp.
- **Regression:** five retained receipts verify with byte-identical
  statements, and Sol's golden output matches the reviewer's round-10 run
  9 of 9.
- **Note N-r12b-1:** every Shieldstral prove or verify reads the whole 7.7 GB
  checkpoint (17–18 s per load) at a path bound in the profile.
- **R-C2 must:** take the ids, the scale and threshold_c only from the bound
  profile's `classifier_margin_parameters`; require the returned profile
  digest to equal the statement's `export_profile_sha256`; use the derived
  margin, never the file; let refusals through; never apply the final norm
  or the rotation twice.

Not a privacy acceptance.

**Token round 13 (R-C2) frozen 2026-10-28 ~23:40 UTC (Claude token lane) on
native R12b** (`results/zk60_token_io_r1_20261017/frozen-r13.FROZEN.txt`; 257
files; binary `cli/zk60_classify.r13.release.bin` e320c237…; suite 832 / 0 /
55 [MEASURED]).
- The classifier verifier recomputes the margin row, the embedding, BOS and
  the final norm from the pinned tensor and the bound export profile
  (`classifier_margin_parameters`, `token_io_parameters`). It refuses
  doctored tables carrying updated manifest digests. Four tests failed first
  against R-C1 and are now green.
- The statement schema is `zk60-classify-run/2`. `--min-bits` is floored at
  93 (dev rung) and 95 (elsewhere, D27).
- Only the dev-rung classifier profile is registered. Shieldstral's waits for
  native R13 and Astra's fixed export.
- **Independent review (recorded 2026-10-29 00:56 UTC): ACCEPTED on soundness
  for R-C2's scope, no required fixes**
  (`results/zk60_token_io_review_r1_20261017/REVIEW_R13.md`).
  - The five R12b requirements hold in the shipped CLI.
  - 51 attacks in 9 groups are refused, and 13 of the reviewer's 14 mutations
    are killed by tests.
  - The dev-rung tables were recomputed independently (exact and binary64
    arithmetic agree).
  - Neither binary accepts the other's receipts; R-C1's doctored-row gap was
    shown live and is closed in r13.
  - **Must fix before the gate or any non-CLI caller relies on R-C2:**
    - **N-r13-1:** the binding to the model lives only in the CLI loader. The
      library prove / verify functions and the gate's capture tool accept any
      tables.
    - **N-r13-2:** no test fails without the post-derivation digest check.
  - The privacy gate must re-capture every R-C2 item; no R-C1 capture
    carries over.

  Not a privacy acceptance; no Shieldstral classifier claim (Shieldstral is
  not yet registered).

**Token round 14 frozen 2026-10-29 ~02:05 UTC (Claude token lane; unreviewed)**
(`results/zk60_token_io_r1_20261017/frozen-r14.FROZEN.txt`; binary
`cli/zk60_classify.r14.release.bin` 48dac988…; suite 845 / 0 / 56 [MEASURED]).
- N-r13-1: every library entry point takes only tables bound by
  re-derivation.
- N-r13-2: a test now kills the missing-digest-check mutant.
- The gate's capture helper builds derived tables.
- **Short items (T < T_pad):** one chunk with public pad positions (within
  D45(1)). Coverage by length: 100% of the 4,872 benchmark item / policy pairs
  at T128 and T256 [COUNTED].
- Schema `zk60-classify-run/3`.
- **Independent review (recorded 2026-10-29 03:05 UTC): ACCEPTED on
  soundness for round 14's scope, no required fixes**
  (`results/zk60_token_io_review_r1_20261017/REVIEW_R14.md`).
  - Short-item attacks are all refused: boundaries, restated lengths, 10
    forged prover layouts, moved verdict rows, other pad ids.
  - Causality is enforced by the relation: forged masked weights that moved
    the margin were refused at the softmax zero-check.
  - Only the diagonal verifies across the r12 / r13 / r14 schemas, and all 10
    mutants are killed.
  - **N-r14-1 (low, must close before the app accepts short items):** `label`
    cannot check that the proved chunks cover the whole post, so the app must
    compare `content_total` with the post's length (Astra), with a CLI
    `--expect-total` to follow.
  - Gate C-13 requirements are in the review's §10.

  Not a privacy acceptance.

**Privacy gate round 18 (Claude gate lane, 2026-10-29, tools v21 frozen,
manifest 25814977…): all 21 R-C3 classifier captures PASS**
(`results/zk60_gate_tinyllama_20261017/round18/R18_SUMMARY.md`).
- The captures cover L1 and L2 at verdict 0 / 1 / tie, a 2-chunk item, short
  items with n = 1, 11, 20 and 22, and two CLI-path captures.
- Disclosed dimension: 0 on every A, endpoint and boundary commitment, and 2 on
  every H (as expected). 19 public tables were rebuilt and none was taken from
  a capture.
- The verdict moves nothing but its public bit, at every n. A short item
  discloses the same as a full item, apart from its public length fields
  (D45(1)).
- All C-13 controls fire, and REVIEW_R14 §10 (a)–(f) is covered.
- Token-lane follow-ups: F18-1 (the capture writers emit 24 slot triples
  against n_slots 23), O18-1 and H18-1.
- Still owed for a classifier privacy statement: the statement text, per-run
  distance figures, owner checks on short items, the Shieldstral profile and
  its captures, an independent privacy review, the security owner's sign-off
  and Victor's acceptance.

**Not a privacy acceptance.**

**Token round 15 frozen 2026-10-29 ~04:52 UTC (Claude token lane)**
(`results/zk60_token_io_r1_20261017/frozen-r15.FROZEN.txt`; binary
`cli/zk60_classify.r15.release.bin` 5edb7241…; suite 850 / 0 / 59 [MEASURED]).
- **N-r14-1 closed:** `label --expect-total N` is required, and
  `aggregate_label` refuses unless every run names the same policy, model and
  plan, the total is N, and the ranges are exactly the D41 split of [0, N).
  Missing or duplicate chunks are refused.
- **F18-1:** the capture writers list exactly 23 slot triples.
- **H18-1:** the CLI short-item capture hook is adopted.
- Docs: v2.5, with the D45 marks and the causality argument citing the
  relation.
- The round changes no receipt or statement bytes: r14 and r15 cross-verify
  both ways, and the schema stays /3.
- **Coordinator code reading of `aggregate_label` (no separate review agent,
  given the scope):** correct. Note that `--expect-total` binds length only;
  binding to the post's content remains the input-owner check (D45(3)).
- The gate moves its two capture-source pins (`run_capture.rs`,
  `token_io.rs`) to r15 in its next round.

Not a privacy or classifier claim.

**A5 one-load batch (`zk60_classify prove-batch`): independent patch review
2026-10-29, READY WITH FIXES (recorded 22:23 UTC)**
(`results/zk60_token_io_r1_20261017/r18/A5_PATCH_REVIEW.md`; read-only, nothing
compiled or run). Astra's candidate proves the three categories of one post
after one checkpoint / model / table load.
- Confirmed by reading: each proof still draws its own two fresh OS-randomness
  blocks; no RNG, seal, transcript, witness source or block reader outlives its
  job; the shared `ExportPublic` / `BoundClassifierTables` have no interior
  mutability; every block reload stays digest-checked (52 per job); verifier,
  input-owner and label code is byte-identical to r16b.
- **Two fixes are required in the adoption round (token round 18):**
  (1) a failed batch must not leave earlier jobs' receipts, statements or
  `input.dec` behind (one batch-level claim, released only at `batch-proved`;
  the app also removes every listed path when no `batch-proved` arrives);
  (2) the randomness and transcript-label census tests must cover the two new
  `#[path]` files (test code only).
- **Coordinator reading of rule 3 (asked by finding 4): accepted.** Holding the
  derived embedding / margin tables and the one digest pass in memory, immutable,
  for the proofs of ONE post in ONE process meets "no weights reused across
  proofs without that check": nothing on disk is used without its digest check,
  and each proof's `check_tables` still compares its statement with those
  values. Condition: the batch stays one process per post. A long-lived
  server that keeps tables across posts would need a new ruling.
- Byte-identity (acceptance criterion 1) cannot be tested in the source without
  a seeded hook, and a hook would break the "fresh OS randomness per proof"
  census. Method adopted: run the real binaries under bubblewrap with
  `/dev/urandom` replaced by a FIFO of fixed public blocks (the prover reads
  `/dev/urandom` by `File::open`, checked). Receipts made this way hide nothing:
  test-only, never published, deleted afterwards.
- Note: r16b's and r17's freeze records say "unreviewed". The register's
  entries above record round 16 accepted with fixes, the 16b fixes checked by
  the coordinator, and round 17 coordinator-checked (test-only).

Not a privacy acceptance and not a timing claim.

**Privacy gate round 21 (Claude gate lane, 2026-10-29, recorded 22:49 UTC): the
Shieldstral T128 classifier privacy statement exists as a DRAFT**
(`docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_CLASSIFIER_SHIELDSTRAL_T128_DRAFT.md`,
v1 db89f427…; summary `results/zk60_gate_tinyllama_20261017/round21/R21_SUMMARY.md`).
- The gate re-derived all 442 public block tables (17 per block × 26 blocks,
  118,210,560 entries) from the T128 export with its own arithmetic. Every one
  equals the real capture's, byte for byte; 8 / 8 controls fire [MEASURED].
- Per-run distance at the Shieldstral R13 shape: 2^-68.19 (235,660,902 draws ×
  2^-96; the refusal term 2^-108.25 and the smaller terms do not move it)
  [COUNTED; the draw count comes from the geometry, not yet from a replay].
  D36's figure for the TinyLlama next-token proof was 2^-70.35.
- Owner check recorded from existing runs (hate run, round-19 re-prove) [READ].
- **Owed before any ruling:** an independent privacy review (routed now); the
  stage-47 draw replay, NL-1 S3–S5 with the terminal surjection, and the
  C-R1 / C-R2 hash-input census (gate round 22); an owner check at n ≠ 35
  (Astra's 17-id post); Victor's strict / moderate wording; the security
  owner's sign-off and Victor's acceptance.

DRAFT only: not a privacy acceptance.

**Classifier T128 privacy statement: independent privacy review 2026-10-29,
NOT ACCEPTABLE YET (recorded 23:13 UTC)**
(`results/zk60_privacy_review_20261029/CLASSIFIER_T128_PRIVACY_REVIEW.md`; read-only).
- **Blocking:**
  - **P-1:** the 7 R13-redefined block slots have no NL-1 check at all.
  - **P-2:** the draw discipline (G-R4) was never replayed on IN-C, OUT-C or
    the R13 blocks; the replay is needed at the R13 rung (L = 1, 2), not at
    the real shape.
  Both are assigned to gate round 22. D36 closed the same items by
  measurement before its ruling.
- **Must change before a ruling:**
  - **P-3:** a whole-post corollary (a post is 3 to 22 runs over one text:
    J × 2^-68.19, i.e. 2^-66.60 at J = 3 and 2^-63.73 at J = 22), with its
    four hypotheses.
  - **P-4:** `prove-batch` is not covered until it is named, fixed and
    byte-identity checked.
  - **P-5:** an accepted proof also reveals that the post passed the
    integer ranges.
  - **P-6:** plain-words corrections.
  - **P-7:** the refusal / retry / display rules R1–R4. The demo app meets
    R1, R3 and R4, but not R2 (failure details and texts are served to any
    caller, and the "author" is unauthenticated). Hence the condition: **no
    non-public post through the app until failure status is shown only to
    the authenticated author.**
  - **P-8:** timing and memory are out of scope (D20); the app's public
    record shows proving time.
  - **P-9:** name the binary behind each piece of evidence (round 20's
    no-limit PASS came from `e94cecf9…`).
- **Confirmed:**
  - the refusal term 2^-108.25 (conservative) and 2^-68.19 recompute exactly;
  - chunk facts reveal nothing beyond the length;
  - the code baseline: r16 → r16b changes only the policy list and tests,
    and r16b → r17 is test-only (every file hashed). This closes the draft's
    item 7.
- Next: gate round 22 (P-1, P-2), then draft v2 with P-3 to P-10, then a
  re-review. Astra fixes R2 in the app. The first real post (public text) is
  unaffected.

Not a privacy acceptance.

**Privacy gate round 22 (Claude gate lane, 2026-10-30, recorded 02:03 UTC): the
review's two blocking findings answered by measurement; draft v2 ready for
re-review** (`results/zk60_gate_tinyllama_20261017/round22/R22_SUMMARY.md`).
The draft is now
`docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_CLASSIFIER_SHIELDSTRAL_T128_DRAFT_v2.md`
(cfbfeafe…). v1 is kept byte-identical as `..._DRAFT_v1.md`, and the earlier
pointers to `..._DRAFT.md` above mean v1.
- **P-2 (draw replay, G-R4 by value): PASS at the R13 rung** [MEASURED]. Three
  seeded replays (L2 verdict 1, L2 verdict 0 short n = 1, L1 tie) were accepted
  by the production verifier. The prover consumed exactly the predicted bytes
  stage by stage (L2 run stream 250,608,544 B). Roots were rebuilt in order,
  and 5 / 5 perturbations fired. Round 21's counting function reproduces the
  per-part counts, so the 2^-68.19 figure now rests on a replayed count.
- **P-1 (NL-1 and the surjection) [MEASURED]:**
  - NL-1 S1–S5 passes on the 12 classifier slots and the 7 R13-changed block
    slots, on three rung captures and on the real hate capture (classifier
    slots plus blocks 0 and 2).
  - The surjection with TS-1 passes on the rung (12 / 12) and at the real
    classifier stages (6 / 6).
  - **On a real block it is partial:** the roles pass, but TS-1 did not run
    (about 1 h of cpu slot per block; named, not run).
- **C-R1 / C-R2 census: done.** The transcript query count is measured at
  287,237 (pre-query term 2^-109.87); the total stays 2^-68.19.
- **Owner check at n = 17: PASS** [READ], from Astra's first real post (r16b
  binary, all three policies, three distinct roots).
- Draft v2 takes in P-3 to P-15 with a disposition table (§12), and adds
  conditions C-7 (no non-public post through the app until failures are
  shown only to the authenticated author) and C-8 (measure the real model's
  refusal rate before non-public posts).
- Next: the reviewer re-reviews v2, then the security owner, then Victor.

Not a privacy acceptance.

**Classifier T128 privacy statement: re-review of draft v2 2026-10-30,
ACCEPTABLE WITH CHANGES (recorded 02:13 UTC)**
(`results/zk60_privacy_review_20261029/CLASSIFIER_T128_PRIVACY_REREVIEW_v2.md`).
The reviewer checked round 22's claims against the files and re-ran the light
checks; the summary is accurate.
- **P-2 closed** at the rung (byte sums recomputed; `count_rung.py` re-run
  reproduces the gate's output exactly).
- **P-1 closed except one control:** TS-1 and the claim census never ran on a
  real R13 block. Not required before the ruling (D36 required TS-1 on every
  new role at the real shape, which the classifier has, 6 / 6). It becomes a
  stated limit plus **condition C-9** before the statement is in force: one
  block (~1 h, under 1 GiB); the statement lapses if TS-1 fails to fire or the
  census finds identical claims or equal published values.
- Every v1 must-change is taken in. Four text fixes (R-1 to R-4) go into
  draft v3 (gate lane, now).
- Then: Victor's acceptance (as for D33 / D36, on the basis of the gate notes
  and the review), together with his strict / moderate wording ruling.
  Conditions C-7 (app failures shown only to the authenticated author), C-8
  (real-model refusal rate) and C-9 stand before non-public posts / in force.

Not a privacy acceptance.

**Token round 18 frozen 2026-10-30 (recorded 09:20 UTC; Claude token lane): Astra's one-load batch (A5)
adopted, with the A5 review's two fixes.** (`frozen-r18`, 306 files, manifest list sha256 1ca1b2d7…; binary
`cli/zk60_classify.r18.release.bin` 110f0c53…; suite s23 961 / 0 / 71; all mutants killed.) Interrupted by the
02:50 crash mid step E and rerun from clean.
- **Byte identity, measured at real scale** (Shieldstral T128, the public 17-id post, three categories, fixed
  public entropy under bubblewrap): each batch job equals its single run byte for byte across all 30 files
  (28 segments, `statement.json`, `input.dec`). The reviewed r16b binary's job 0 equals the candidate's job 0.
  The pre-crash c0 and c1 equal the rerun's. Entropy fully read (unread 0).
- The router says `unverified` until the fresh checks run; all 9 pass (verify, input-owner, label with
  `--expect-total 17`).
- **Fail-closed control:** with job 1's activations emptied, the batch refuses, removes job 0's and job 1's
  outputs and leaves nothing behind (A5 fix 1).
- Batch 1418 s against 1453 s for three singles (2.4 % saved) [MEASURED, n=1, shared box]: the gain is one
  model load per post, not speed.
- All fixed-entropy receipts deleted (6.06 GB).
- **Unreviewed.** Production code moved (`classify_cli.rs`, `private_block.rs`): an independent review is
  running (`results/zk60_token_io_review_r1_20261017/REVIEW_R18.md`), and the gate must re-check its capture pins.
  **Astra's app stays on the per-category path until the review accepts round 18.**

Not a privacy acceptance and not a timing claim.

**Token round 18 review (2026-10-30, recorded 09:40 UTC): ACCEPTED WITH FIXES**
(`results/zk60_token_io_review_r1_20261017/REVIEW_R18.md`, independent reviewer, reading plus one 0.07 GiB scratch
compile; no proofs re-run).
- **Native code sound to adopt.** Each batch job runs the single path's `prove_with_public` with its own two OS
  draws, seal, transcript, witness source and block readers, all dropped at return. Shared state is borrowed
  read-only (the digest pass, the table derivation, the content). Every block reload is digest-checked: 78 per
  job, 26 + 52. Verify, input-owner and label code is byte-unchanged. The byte-identity equality was recomputed
  from `digests.json`.
- **R18-1 (required before the app adopts `prove-batch`; app side, Astra):** release builds abort on panic, so a
  panic, an OOM, a guard or disk kill, or a crash skips the native cleanup and leaves finished-looking receipts.
  The 02:50 crash did exactly that. The app must route every batch through the terminal collector, quarantine
  any unfinished batch at queue start-up before any retry, and have that app half reviewed, including that
  `.batch-quarantine/` is never published.
- **R18-2 / R18-3 / R18-4 (low):**
  - R18-2: the census scans' module follower must fail closed on every module-line shape.
  - R18-3: the byte test's limits go into the records: one input, one chunk per category, not-flagged verdicts,
    the r16b control for job 0 only, nothing over 22 jobs, n = 1. The reload count is 78 per job.
  - R18-4: one doc sentence on refusals.
  All three go to token round 19.
- **Gate pins:** one of the 72 capture source pins moves (`src/private_block.rs` 2af1df7d… → 96c1cd16…,
  one `pub use` name). The CLI binary a capture records becomes 110f0c53…. Re-pin in the next gate round.
- A 22-job post is one guarded job of about 2.8 h writing about 18.7 GB: it needs its own time budget and a D46
  announcement.

Not a privacy acceptance.

**Privacy gate round 23 (Claude gate lane, 2026-10-30, recorded 11:30 UTC): C-9 and NL-1 measured; draft v3
complete.** The current draft is now
`docs/zkmatrix-poc/ZK60_PRIVACY_STATEMENT_CLASSIFIER_SHIELDSTRAL_T128_DRAFT_v3.md` (sha256 c752abe6…; v1 db89f427…
and v2 cfbfeafe… unchanged). Earlier references to "the draft" mean v1 or v2 as dated.
- **After the crash:** 120 input files re-hashed against their pre-crash records, all equal
  (`round23/INTEGRITY_AFTER_CRASH.json`). The crashed attempt's leftovers were set aside unread.
- **C-9 on real block 0** [MEASURED, 14,718 s, 0.85 GiB; `round23/c9b-real-block0-ts1-census.json` a2d2dea3…]:
  - roles: A 36 / 36 onto, disclosed 0; H 8 / 9, disclosed exactly 2 (joint {7, 8}); Input 2 / 2, disclosed 0;
  - **TS-1 fires on all three roles** (honest 0 → 32,768 with a reserved pair removed);
  - **claim census:** identical claims 0 and equal published values 0 (A 146, H 54, Input 2 claims);
  - review controls on block A: C1, C2 and G7-D3 fire; C3, C6, C8, G7-D1 and G7-D2 stay silent, as predicted.
  - **Security owner's reading (the coordinating session, as in D35): condition C-9 is met; its lapse trigger did
    not fire.** v3 itself leaves that reading to the security owner.
  - Attempt 2 (cap 7,200 s) was stopped by the guard. Attempt 3 ran the same wrapper with the cap sized to the job
    (25,200 s, per the re-review's N22-1); its figures equal attempt 2's wherever attempt 2 got. **Coordinator:
    the cap change is accepted.**
- **NL-1 on all 26 real blocks** [MEASURED, 731 s; `round23/nl-real-hate-all26.json` 95fce6d5…]: 182 slot
  instances; T-0, E-0, F-0, S1 and S4 182 / 182 in all four challenge modes; S3 30 / 30; S5 all fire. It used
  2.96 GiB by cgroup against 2.5 declared, so a re-run declares ≥ 3.3.
- Not re-run: the classifier slots' T-0, which needs the checkpoint stream (round 20's 12 / 12 stands).
- Next: a short check that v3 takes in the re-review's R-1..R-4. Done 11:45 UTC: `results/zk60_privacy_review_20261029/CLASSIFIER_T128_V3_CHECK.md`
  found R-1..R-4 and N-1..N-5 taken in, every quoted number equal to its record, and two text errors in added
  text: the S3 pair count (17, not 12) and the NL-1 S5 summary. The coordinator corrected both; v3 is now
  sha256 6356e35b…. Then the security owner's reading, and Victor's acceptance with the strict / moderate
  wording ruling (as for D33 / D36). C-7 (failures shown only to the authenticated author) and C-8 (the real model's
  refusal rate; Astra's benchmark, running) stand before non-public posts.

Not a privacy acceptance.

**Token round 19 frozen 2026-10-30 (recorded 12:25 UTC; Claude token lane): the round-18 review's three low
fixes, plus E7.** (`frozen-r19`, 306 files, manifest list sha256 91585afe…; binary
`cli/zk60_classify.r19.release.bin` 841ba983…; suite 966 / 0 / 71; 20 / 20 mutants killed, each by its named test
for its named reason.)
- **R18-2:** the census scans read Rust tokens over the whole module graph (47 files, 45 edges asserted) and fail
  on any module line they cannot classify. Ten mutants hide a generator behind each of the five missed shapes,
  each in two variants; all are caught.
- **R18-3 / R18-4:** the records and doc text are corrected; the byte test's limits are in the round-18 freeze note
  (one input, one chunk per category, not-flagged verdicts, the r16b control for job 0 only, 3 jobs tested; posts of up to 22 jobs are allowed by design but untested; n = 1).
  The reload count is 78 per job.
- **E7 (production):** `derive.rs` resolves the Shieldstral checkpoint through `$ZK60_MODELS`, otherwise `$HOME/models`,
  and refuses when neither resolves; a declared `checkpoint_file` wins. The real receipt verifies with the variable
  unset and set, and is refused when the directory is missing.
- **Receipt bytes unchanged:** r19's job-0 prove under round 18's fixed entropy equals round 18's single, batch and
  r16b digests on all 30 files.
- **Gate pins:** one of the 72 capture pins moves (`derive.rs` c5bec3c6… → 4b53222b…), plus `DERIVE_T16` and the
  mirrored `SHIELD_DEFAULT_CHECKPOINT`, and the CLI binary a capture records (841ba983…). The gate re-pins rounds
  18 and 19 together after the review.
- **Unreviewed:** the independent review is running (`REVIEW_R19.md`). Its main question: can a wrong file at
  `$ZK60_MODELS` ever be accepted, or is it refused?

**Token round 19 review (2026-10-30, recorded 13:05 UTC): ACCEPTED WITH FIXES**
(`results/zk60_token_io_review_r1_20261017/REVIEW_R19.md`; reading plus a 0.12 GiB scratch probe).
- **E7 is sound:** whatever path `ZK60_MODELS` or `HOME` gives, the verifier opens only a regular file of exactly
  7,698,241,104 bytes whose whole-file SHA-256 equals the Shieldstral pin built into the binary. It re-hashes the
  tensor rows it reads against a second built-in pin. A wrong file is refused before any table is derived
  (`derive.rs:160-198`, comparison at `:194`).
- **R19-1 (required before the gate re-pins derive.rs and before the open release relies on E7):** no test opens a
  non-pinned file. Add a real-receipt verify with `ZK60_MODELS` pointing at a same-size wrong (sparse) file, which
  must exit 1 with the pin message, show the flagged outcome line and leave the receipt bytes unchanged; check that
  a symlink to the real checkpoint is refused; add a `Checkpoint::open` test and a mutant deleting `:194`.
- **R19-2 (low):** every census scan reads a file only up to its first `#[cfg(test)] mod tests {`, so items after
  it, or an `include!`, would be missed (none today). Make the cut fail closed, refuse `include!` outside test
  code, and add fixtures and mutants.
- **R19-3 (low, doc):** a symlinked model file is refused (the Hugging Face cache uses symlinks); a relative
  `ZK60_MODELS` resolves against the working directory; with `HOME` unset the verify is refused; a set but missing
  path never falls back.
- Gate: as recorded (one capture pin, `DERIVE_T16`, the mirrored default with Rust's empty-string rule, the CLI
  binary). The gate re-pins after round 19b.
- Wording fixed in the round-19 entry above: "3 jobs tested", where it had said "≤ 22 jobs".

**Token round 19b frozen 2026-10-30 (recorded 15:15 UTC; Claude token lane): the round-19 review's R19-1..R19-3.**
(`frozen-r19b`, 306 files, manifest list sha256 cfae2d1e…; binary `cli/zk60_classify.r19b.release.bin` 6d65d32e…;
suite 971 / 0 / 71; 29 / 29 mutants killed as named.)
- **R19-1:** two new tests show that a pinned-size wrong file is refused with "checkpoint SHA-256 differs from the
  pinned model" and that a symlinked model file is refused. The mutants deleting the comparison and following a
  final symlink are killed. At real scale the moderate-hate receipt is refused against a same-size sparse wrong
  file (exit 1, 11.7 s, flagged outcome line) and against a symlink (exit 1). It verifies with the variable unset
  and set. Its bytes are unchanged throughout.
- **R19-2:** every census scan reads the whole file (the later non-test items included), fails closed when it
  cannot place the cut, and refuses `include!` outside test code. All 121 `.rs` files under `src/private_block/`
  are accounted for (45 on the path, 76 named test-only). A macro-expanded module mutant is caught only by that
  directory check.
- **Found beyond the review:** `hashline/src/zk.rs`, a foreign file of the label scan, has about 2,600 production
  lines after its tests module (≈2037–4673) that earlier label scans never read. Reading them found one unlisted
  absorb label, `zk-mask-profile`. The lane says only the feed-forward v3 mr1 probe uses it, off the block path,
  and listed it in `NOT_ON_THE_BLOCK_PATH`. **The review of 19b must confirm this, and say whether any earlier
  accepted hash-domain census is affected.**
- R19-3: the doc text is corrected.
- Receipt bytes are unchanged (job 0 under round 18's fixed entropy, 30 / 30 files).
- Gate pins: `derive.rs` 4b53222b… → 1d615010…, and the CLI binary 6d65d32e…. The gate re-pins rounds 18, 19
  and 19b together after the review.

**Token round 19b review (2026-10-30, recorded 15:45 UTC): ACCEPTED WITH FIXES, all low, none in a pinned file**
(`results/zk60_token_io_review_r1_20261017/REVIEW_R19B.md`; reading plus three light probes ≤ 0.13 GiB).
- R19-1, R19-2 and R19-3 are closed. The suite (971 / 0 / 71), the 29 / 29 mutants, the receipt bytes (30 / 30)
  and the rung cross-verification all match the logs.
- **The zk.rs region:** `zk-mask-profile` is absorbed only by the feed-forward mr1 probe (`zk.rs:2662`, `:3937`).
  Nothing in the region (2037–4273, plus `fresh_poc` at 4672–4673) is reachable from the block path, the classifier's
  prove or verify, or the token-I/O stages. No other hashline or zkp-core file has production code after its tests
  module. zk.rs is byte-identical from r7 to r19, and rounds r13–r19 relied on the label scan only for lane files,
  which are clean. **No accepted conclusion changes:** T-3, T-4, D19's residual, D33 and D36 are unaffected. Not
  checked: the native lane's own trees (R7, as D33 names).
- Low fixes for a later token round:
  - R19B-1: refuse every production `include` token. A renamed or macro-passed `include!` still splices code past
    the check.
  - R19B-2: optionally, check rustc's dep-info for a non-test build.
  - R19B-3: wording. About 2,237 production lines, not 2,600. The foreign-file check does not read zk.rs, pcs.rs or
    sumcheck.rs's production submodules (`sumcheck/rounds.rs`, on the path, absorbs only `sc-round`).
- **The gate may re-pin rounds 18, 19 and 19b now** (gate round 24). For the release text: `O_NOFOLLOW` is set only
  on Linux x86-64.

**Privacy gate round 24 (Claude gate lane, 2026-10-30, recorded 16:45 UTC): tools v24 re-pinned to token rounds 18,
19 and 19b.** (`ops/zkp-mvp/gate-tinyllama/frozen_v24/`, 80 files, manifest b0532c6e…; v23 64f4b757… unchanged.
Write-up: `results/zk60_gate_tinyllama_20261017/round24/R24_SUMMARY.md`.)
- Of the 72 capture pins, exactly two moved between r17 and r19b:
  - `private_block.rs` (r18): a re-exported name;
  - `tied_tables/derive.rs` (r19, r19b): E7 only, with the size, whole-file SHA-256 and tensor-digest checks
    unchanged.
- The gate's reading chain gains r18, r19 and r19b readings and an r19b terminal (the r16b link `DERIVE_T16` is
  kept). The checkpoint rule now mirrors Rust's: a declared path wins, then `ZK60_MODELS`, then `HOME`, else
  refuse; an empty or non-string declared path is refused.
- v24 accepts r17, r18, r19 and r19b; v23 refuses r18 and later by name on the two files. All self-checks pass, and
  the old-pin controls fail as expected.
- **Real check:** a CLI-path rung capture made by the r19b release binary passes the whole v24 gate (every part
  true, every applicable control fired); v23 refuses it on the two pins.
- Open note N24-1: the gate's checkpoint stream still follows a symlinked file, which Rust refuses (both check the
  bytes; not a privacy issue).
- **Coordinator: no v4 now.** Draft v3 covers the r16b and r17 binaries, which the app runs. A v4 for r19b and the
  batch path comes after Astra's R18-1, and needs:
  - the named binaries and the v24 pins;
  - a stated carry of the r17 real-capture results (by reading plus the 30 / 30 byte identity), or a real r19b
    Shieldstral capture;
  - E7 as an operating rule;
  - the batch path's one-post corollary for several runs in one process (J ≤ 22), and R18-1 closed.

Not a privacy acceptance.

**DeepProve speed-gap study (D50, 2026-10-30, recorded 21:10 UTC):** `results/zk60_deepprove_gap_20261030/GAP_ANALYSIS.md`.
Competitors' figures are the authors' claims; ours are measured, n = 1.
- **Per multiply-add, DeepProve on CPU is behind us.** Its Gemma-3-1B run (24-core EPYC, nothing hidden) does about
  3.3–4.6e8 MAC/s; our hidden Shieldstral-3B T128 does 8.6e8 on 8 laptop threads.
- The "100×" is DeepProve's distributed figure (1,855 tokens/min, node count unpublished).
- The real leaders run on datacenter GPUs: zkLLM's 40× is explained by A100 bandwidth × our measured CPU→GPU gain;
  Attestable's claim leaves about ×20 after hardware.
- **Hiding the content costs about 12 % of block time** (measured, TinyLlama T128); its real price is design work.
- **DeepProve is far ahead on proof size** (30–37× smaller) **and verification** (16× faster).
- **Ranked levers:**
  1. The whole prover on the GPU (×10–100; GPU lane, D53).
  2. Zero-knowledge LogUp-GKR in place of the committed helper columns (about ×1.4–1.6 on GPU, receipts −40–50 %;
     needs a ZK-GKR design, a simulator, review and a ruling).
  3. Wider limbs (×1.05–1.3).
  4. Deriving linear-only values (×1.05–1.12).

  Items 2–4 lower the kernel efficiency 50 tokens/s needs from about 34 % to 17–23 % of the 5090's bandwidth.
- Explorer handoff: `research/zkp-efficiency/handoffs/20261030-deepprove-gap.md` (the LogUp-GKR prototype, with its kill
  rule). Not measured: DeepProve's paper body (403), Attestable's privacy model.

**R14 independent soundness review (D24 class, 2026-10-30, recorded 21:33 UTC): ACCEPTED on soundness, no
soundness finding** (`results/zk60_d24_review_20261017/REVIEW_R14.md`; the author packet
`results/zk60_1b_native_20261017/r14/review-author-1/`, source 27b2a427 / 291; four experimental split profiles:
Shieldstral T128 / T256 × DD / non-DD; T256 checked by definition and count only).
- **The accepted 50th malicious receipt is settled.** The verifier enforces, for each distinct tuple value, that
  the committed multiplicities on it equal its query count. A move between distinct values changes two totals by
  ±1 and fails except with probability ≤ (N + 4·T_d − 1)/p². A move between equal tuples is a second valid witness
  of a true statement. Exact probe: 25 / 25 equal-tuple moves keep the identity; 0 / 2,255 distinct-tuple moves do.
- **Bits recounted independently:** 97.2589 / 97.3119 (with a zero-check and batching allowance: 97.2588 /
  97.3118). That is +2.26 / +2.31 over D27's ~95 and +0.34 over R13 on the same full accounting (R13: 96.92 /
  96.96). T256, counted only: 96.29 / 96.48. Assumptions: D19 random oracle, Fiat–Shamir per attempt, δ/3
  proximity, the CFS lemma and the 4096 PCS ceiling carried unproved, a union over 26 blocks, backend only.
- R13 → R14: 22 files new, 8 changed, 0 removed. New code is reachable only through `--experimental-r14`, legacy
  branches are identical, the legacy goldens match 9 / 9, R13-F1 is fixed. The one-opening rule, root-before-challenge
  absorption and fresh draws all hold. The evidence numbers match their logs.
- **Low findings:** R14-F1 (the accepted control's `statement.txt` lacks the model identity, endpoint roots and
  binding, so it cannot be fresh-verified); R14-F2 (the "generic dense" fixture's down output is 0 everywhere).
- **Before registration (N-r14-5):** bind a security tier into the run statement (D27); the token lane recounts N
  for R14's pieces; one native T256 proof; the privacy gate. Not a privacy acceptance and not a registration.

**GPU lane, phases A and B (D53; recorded 2026-10-30 22:07 UTC):** `results/zk60_gpu_classifier_20261030/`
(`GPU_PORT_PLAN.md`, `PHASE_PROFILE.md`, `GPU_INVENTORY.md`) [MEASURED, n = 1, shared laptop, RTX 4070 at P0 about
2.1 GHz, memory 8,000 MHz].
- **The commitments on the GPU work on the real classifier, byte-identical.** A `gpu-cuda` build with `HL_GPU=1`
  produced 30 / 30 files equal to round 18's digests, and the frozen CPU binary verified the receipt in a fresh
  process. 346.6 s against 476.1 s (1.37×); commitments 104.3 → 15.5 s; **host RSS 4.0 against 8.2 GiB**; VRAM
  1,569 MiB. The production r19b binary has no GPU feature; no verifier phase has device code.
- **CPU profile, prove 476 s:** witness about 30 % (**built twice**), commitments 22 %, five zero-checks 20 %, model
  passes about 14 % (one digest pass plus three loads per block), inverses / masks 6 %, openings 3 %. **Verify 67 s:**
  74 % is reading and hashing the model three times; the cryptography is about 10 s. Hiding is 3.5 % here.
- Under the new clocks the slot-18 zero-check kernel reaches 34.8 % of 256 GB/s (was 19.4 %, capped).
- **Plan:**
  - step 0: a reviewed, pinned GPU build of today's tree (no source change);
  - model-pass hygiene (token lane: load and hash once);
  - a single witness pass, then the witness on the GPU (Sol's `witness.rs`);
  - the five zero-checks on the GPU (an IR-driven code generator; Sol's IR lines, this lane's kernels).
  End state about 50–60 s per category on the laptop (8–9×), 25–40 lane-days.

