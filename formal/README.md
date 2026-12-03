# `formal/`: the D63 production statements in Lean 4

Ruling D63 (Victor, 2026-11-04): no ZKP goes into production before two statements are formalized and proved in
Lean.

**`ZK60Formal/Statements.lean`** states them precisely, for an abstract registered profile:
- `CircuitIff`, `Complete`, `KnowledgeSound` and `Binding`: "accepted exactly when the output is the
  discretized model's output";
- `ZeroKnowledge` and `SemanticHiding`: "the receipts teach nothing useful about the hidden data";
- `ProductionReady`: all of them together, with the error targets as parameters.

The plain-words version, the modelling choices and the open decisions are in
`docs/zkmatrix-poc/ZK60_LEAN_PRODUCTION_STATEMENTS.md`.

**Status (updated 2026-12-03; the status page `docs/zkmatrix-poc/MVP_STATUS.md`, section 3, has the dated detail):**
- The approved production statement (`ProductionReadyL`) is proved about a Lean MODEL of the prover and verifier for
  two classifier profiles: R13, and W16R2 (the profile the app runs; top theorem `shdP_honest_productionReadyL`,
  `HonestShieldTop.lean`, with the honest prover, the refusal cover and zero knowledge none of them assumed, since
  2026-11-29). Limits: a random oracle and ideal coins; nothing in Lean speaks about the Rust or Metal binary (model
  equals code rests on readings and agreement corpora); no compiled Lean verifier yet; the further limits listed on the
  status page. Whether this meets D63 is Victor's ruling; the app says "production: false".
- J (the small-receipt profile): lanes J1 to J7 are merged; the first-rung hypothesis `hFirst` is still open
  (milestones 1 to 4 of its port merged); J8 to J10 remain. The 8B profile is not started.
- The history below records the ingredients as they were proved, beginning with step L4 (zero knowledge) and L3
  (knowledge soundness) on models of our commitment, our IOP and its Fiat–Shamir step.
- Proved so far (step L4, zero knowledge; every file builds with no `sorry` and no warnings, and `#print axioms`
  shows only `propext`, `Classical.choice`, `Quot.sound`):
  - `Hiding.lean`: the opened columns of a masked row are EXACTLY uniform for every message
    (`openedValues_uniform`), when the `Q` opened points are distinct and outside the message domain. This is the
    D59 pad-block property, now a theorem.
  - `HidingRows.lean`: the same with FEWER distinct points than pads (`openedValuesAt_uniform`), with the verifier's
    sampling WITH REPLACEMENT (`sampledValues_law_eq`), for SEVERAL ROWS with independent pads
    (`rowsOpenedValues_uniform`, `rowsSampledValues_law_eq`), and on the protocol's coset domain
    (`coset_rowsSampledValues_law_eq`).
  - `HidingOpening.lean`: the clear vectors of one opening TOGETHER WITH its opened columns. A reserved pair of
    base-field rows hides one Fp2 clear vector (`pairMask_uniform`); a single base-field mask row does not: the clear
    vector then determines a one-row table exactly (`singleMask_reveals`, `singleMask_law_injective`). The joint law
    of the group vectors, the proximity vector and every opened column is the same for every data matrix
    (`openingView_law_eq`, `openingView_law_eq_of_points`): the zero-witness simulator, for one opening.
  - `HidingOpeningSum.lean`: the same for `H`, whose LogUp sum claim is masked by the zero-sum pair `u`; the view
    then depends on the data only through the public identity the sum claim proves (`openingViewH_law_eq`).
  - `HidingSumcheck.lean`: one round of a CFS-masked sumcheck: the round's own mask coefficients make its
    non-constant coefficients uniform (`cfsRound_tail_uniform`, `cfsRound_law`).
  - `HidingM.lean`: the mask commitment `M`, whose pads sit in message positions of `G_512` and reach the opened
    points through the Lagrange basis (a scaled Cauchy block). The pad block of `k ≤ Q` distinct points outside
    `G_512` has full row rank (`mPadBlock_surjective`, by a degree count rather than the Cauchy determinant), so one
    a-row's opened values are exactly uniform for every message (`mOpened_uniform`), and so are several a-rows'
    jointly, with sampling with replacement and each row's own pad positions (`mRowsOpened_uniform`,
    `mRowsSampled_law_eq`). `mRowMsg_eq` checks the code's layout (coefficients, pads, zeros) and
    `mask_aRows_law_eq` is the statement on `M`'s coset `7·G_4096`.
  - `HidingSumcheckJoint.lean`: the masked sumcheck over ALL its rounds. The closed forms of `CfsMask` are a
    consistent sumcheck of the mask (`cfsMask_roundSum_zero`, `cfsMask_roundSum_succ`, `cfsMask_terminal`). The joint
    law of (the total `G`, every round message, `g(ρ)`) depends on the unmasked rounds only through their chain
    defects, `(S, 0, F)` for an honest prover (`cfsView_law_eq`, `cfsView_values_law_eq` in the code's value form);
    with the scalar sent as `S + c·G`, not even on `S` (`cfsViewMasked_law_eq`). The joint forms
    (`cfsView_joint_law_eq`, `cfsViewMasked_joint_law_eq`) compose with the rest of the view. With the last-round
    extension, a private slot's view depends on its data only through `poly` of the masked terminals
    (`slot_chainDefect`, `slot_view_law_eq`).
  - `HidingMerkle.lean`: salted Merkle hiding in the random-oracle model, with `Statements.lean`'s `OC`. One level of
    salted leaves: an adversary seeing every leaf digest and the opened salts, with `q` queries, gains at most
    `n·(n + q)/|S|` over fresh random leaves (`saltedLeaves_real_ideal`), so two leaf vectors that agree on the opened
    leaves are told apart with advantage at most `2·n·(n + q)/|S|` (`saltedLeaves_hiding`). The tree: any `t`-query
    view of the leaves costs `t` more queries (`saltedLeaves_view_hiding`), and the whole tree over `N = 2^h` leaves,
    every root and path, costs `N − 1` (`merkleLevels_bounded`, `merkle_hiding`).
  - `HidingMOpening.lean`: `M`'s WHOLE opening view, as `mask_open` sends it: the clear product polynomial `q'`
    (masked by the zero-sum blinding row `b`), the proximity vector (masked by `u`), and every opened column of every
    row (the a-rows, `b_re`, `b_im`, `u_re`, `u_im`). Its joint law over the pads, `b` and `u` depends on the CFS mask
    coefficients ONLY through the functional value `V` that the verifier computes itself (`mOpenView_shift`,
    `mOpenView_law_eq`; the joint form with the rest of the view, `mOpenView_joint_law_eq`; on the code's layout,
    `G_512` and the coset `7·G_4096`, `mask_open_law_eq`). The proof is a coin shift: the a-row pads absorb the
    coefficients' opened values, `b` absorbs the change of `Σ p_a·p_W` and keeps its zero sum exactly because `V` is
    unchanged (`sum_eval_nodes`, `rootsOfUnity_powSum`), and `u` absorbs the change of the proximity vector. The Fp2
    reading: a code pair `(c0, c1)` is `c0 + U·c1` with `U² = 7` (`fp2_mul`); `{1, U}` is a basis when `[K : F] = 2`
    and `7` is a non-square (`fp2_bijective`; `adjoinRoot_finrank` for `F[u]/(u² − κ)`); a uniform pair is a uniform
    Fp2 value (`fp2_uniform`); the hypothesis stated in Fp2 (`mOpenView_law_eq_fp2`).
  - `HidingRefusal.lean`: the refusal bit. Every refusal site of the private-block prover, classified (header): public,
    input admissibility, challenge-only, a structural assertion, and the data-dependent LogUp denominators. A refusal
    that is a function of the challenges alone leaks nothing, jointly with the served transcript (`attempt_law_eq`);
    a data-dependent one moves every probability by at most the chance that the two refusal predicates differ
    (`attempt_prob_le`); with public tables the LogUp refusal is challenge-only (`logup_refusal_iff_table`), and with
    `N` and `N'` data-dependent denominators it costs at most `(N + N')/|K|` (`logup_attempt_prob_le`). About the
    approved `ZeroKnowledge`: two inputs with the same public part and leakage but different deterministic refusals
    force an advantage of at least `1/2` (`refusal_output_must_be_leaked`), so the declared leakage must determine the
    refusal OUTPUT.
  - `HidingBlock.lean`: the composition of one block's layers (openings, a private slot, `M`): if each layer is
    simulated from the one below, the whole view has the same law for every data as for zero data
    (`map_pair_eq_bind`, `block_view_law_eq`); with the slot and `M` layers instantiated by the proved lemmas and the
    two links of the instance as hypotheses (`block_view_law_eq_slot_M`).
  - What these lemmas assume, and what L4 still needs (Fiat–Shamir, the links of the registered layouts, several slots
    and blocks, the run structure and receipts, and the instance that connects them to `ZeroKnowledge`), is in each
    file's header and in `docs/zkmatrix-poc/ZK60_LEAN_L4_FINDINGS_20261104.md`.
  - A sanity check: the trivial arithmetization satisfies `CircuitIff`.
- Proved so far (step L3, soundness of the IOP, foundations; interactive, with uniform independent challenges, no
  Fiat–Shamir yet; same build and axiom checks as above):
  - `SoundSchwartzZippel.lean`: a nonzero polynomial of degree `≤ d` over a finite field vanishes at a uniform point
    with probability `≤ d/|F|` (`schwartzZippel`, `schwartzZippel_ne`), and the counting-to-probability lemmas the other
    files use.
  - `SoundSumcheck.lean`: the sumcheck as `zkp_core::sumcheck` runs it. Round messages are `d + 1` values at
    `X = 0, …, d`; the verifier's `interpolate_eval` is the Lagrange interpolant (`interpEval_eq`), so the degree bound
    is automatic once `d < char F` (`roundPoly_natDegree_le`). For a false claim and ANY prover strategy the verifier
    accepts with probability `≤ n·d/|F|` (`sumcheck_sound`; one round, `sumcheck_sound_one_round`). The bound is
    unchanged for the CFS-masked sumcheck on `f + c·g` with the claim `S + c·G` (`sumcheck_sound_masked`), and is
    `(n + 1)·d/|F|` with the last-round extension (`sumcheck_sound_extended`), which is sound only because every slot
    polynomial vanishes once its public inputs are zero (`extension_halves`).
  - `SoundMultilinear.lean`: the same theorem in the code's own terms: tables on the cube, `poly` of total degree
    `≤ d`, the terminal check `poly(finals)` (`sumcheck_sound_tables`, via `indDegLE_mle_comp`).
  - `SoundLogUp.lean`: the LogUp identity `Σ_i 1/(X − a_i) = Σ_j m_j/(X − t_j)` in `RatFunc F` holds iff every value's
    lookup count equals the table's multiplicity mass there (`logup_iff_counts`); with fewer lookups than `char F`
    every looked-up value is then in the table, whatever the multiplicities (`logup_mem_of_eq`); the multiset form
    with natural multiplicities (`logup_iff_multiset`); and a failing identity holds at a uniform non-pole `α` with
    probability `≤ (|S| − 1)/|F| ≤ (N + M − 1)/|F|` (`logup_challenge_bound`, `logup_challenge_bound'`).
  - `SoundLogUpBlock.lean`: LogUp with the code's helper columns (single and pair helpers, table helpers, the value-0
    sum claim) and the `(β, γ)` tuple fold. A looked-up tuple outside the table survives `β, γ, α` with probability
    `≤ (N + 4M − 1)/|F|`, `M` the distinct table tuples (`logup_block_bound`): the count's per-block LogUp term
    `(N_lk + 4·T_d − 1)/|Fp2|`.
  - `SoundZeroCheck.lean`: Schwartz–Zippel for the multilinear extension (`mle_zero_prob`, `n/|F|`), the zero-check
    composed with the sumcheck (`zerocheck_sound`, `(n + n·(d + 1))/|F|`), and batching with independent coefficients
    (`batch_prob`, `1/|F|`).
  - The comparison with the counted figures, the code's departures from the textbook protocols, the findings and what
    L3 still needs (the PCS, composition over slots and blocks, Fiat–Shamir, the instances) are in
    `docs/zkmatrix-poc/ZK60_LEAN_L3_FINDINGS_20261104.md`.
- Proved so far (step L3, the polynomial commitment's tests; interactive, uniform independent challenges, the
  committed matrix fixed before them; same build and axiom checks):
  - `SoundColumnTest.lean`: `Q` column indices drawn uniformly WITH replacement (`challenge_indices`) miss a set `D`
    of the `N` columns with probability exactly `((N − |D|)/N)^Q` (`column_miss_prob`), so a re-encoded vector that
    disagrees with the combination of the committed rows on `≥ e + 1` columns passes with probability
    `≤ (1 − (e + 1)/N)^Q` (`column_test_sound`), `count.py`'s exact integer form; at rate 1/4 that is at most the
    counted `((2N + K)/(3N))^Q` (`third_column_le`).
  - `SoundProximity.lean`: for ANY linear code of minimum distance `d` with `2e < d`, a bound of `A ≥ e + 1`
    exceptional values for lines gives the bound `A/|E|` for independent uniform weights on any number of rows, with
    no loss (`comb_close_prob`): the step from BCIKS20's line theorem to its Thm 1.7 / Thm 3.1 form. With the
    Roth–Zémor line bound at `3e < d` this is the δ/3 lemma (Ligero/AHIV style), `(e + 1)/|E|` (`proximity_third`).
    The affine form `u + Σ r_i·U_i` of the mask commitment `M` costs `A/(|E| − 1)` (`affine_proximity_third`).
  - `SoundProximityRS.lean`: our Reed–Solomon code (degree `≤ K` at `N` distinct points, distance `N − K`): δ/3,
    `(e + 1)/|E|` for `3e + K + 1 ≤ N` (`rs_proximity_third`); **δ/2, the unique-decoding radius (D59, BCIKS20
    Thm 3.1), `N/|E|` for `2e + K + 1 ≤ N`** (`rs_proximity_half`, from FlashProve's proof of BCIKS20 Thm 4.1); and
    the code's field split, rows over `F_p`, weights over `F_p²` (`close_of_close_lift`, `rs_proximity_*_ext`).
  - `SoundOpening.lean`: one opening, the two tests composed. For any prover, the verifier accepts while the
    committed matrix does not decode to rows that satisfy the claim with probability
    `≤ A/|E| + (1 − (e + 1)/N)^Q` (`opening_sound`; the far and close cases exclude each other); for our code at
    rate 1/4 and rate 1/2 (`opening_sound_rs_third`, `opening_sound_rs_half`), and at rate 1/4 in `count.py`'s own
    terms with its carried ceiling (`opening_sound_rs_third_counted`).
  - `ThirdParty/FlashProve/`: 15 files adapted from FlashProve's Apache-2.0 Lean library (`lean/`, commit
    9e2bdd8f, version 0.16.0): `Prob/Cnt`, `Prob/Count` (cut to its counting part), `Code/Agree`, `Code/Third`
    (Roth–Zémor up to a third of the distance, `cnt_close_le`, `mca_third`), `Code/Mutual`, `Code/Half` (BCIKS20
    Thm 4.1 for Reed–Solomon codes, `caOn_rsCode`, `mca_rsCode`) and the nine files of `Code/Lines/` (its proof).
    FlashProve was written for Lean 4.29.1 and an older Mathlib; the port needed four one-line fixes (deprecated
    names, a `simpa` and a `convert` that the newer versions leave open). Each file says what was changed; the
    repository's `NOTICE` has the attribution (FlashProve, and ArkLib as FlashProve credits it). No new lake
    dependency.
  - What these lemmas assume and what L3 still needs (Merkle binding, the λ batching inside a group, `M`'s
    product-form test, composition over openings, slots and blocks, Fiat–Shamir) are in the findings document's
    second part.
- Proved so far (step L3, the Merkle layer in the random-oracle model, with `Statements.lean`'s `OC` and `prH`; the
  challenges still interactive; same build and axiom checks):
  - `SoundRO.lean`: the random oracle. A point the event names but has not yet fixed lands in a set of `m` values
    with probability `≤ m/|D|` (`prob_fresh_mem_le`); along an adaptive run, a first-time query lands in a set of
    `m t` values computed from the log before it with probability `≤ Σ_{t<T} m t/|D|` (`freshHit_prob_le`). Hence
    collision resistance: a `q`-query computation's queries collide with probability `≤ q(q − 1)/2 / |D|`
    (`collision_prob_le`), it OUTPUTS a collision with probability `≤ (q + 2)(q + 1)/2 / |D|`
    (`collision_out_prob_le`); a fixed target is hit with probability `≤ q/|D|` (`preimage_query_prob_le`); an
    output preimage at a point never asked has probability `≤ 1/|D|` (`preimage_out_prob_le`). Also the log lemmas the
    other files use (`runLog_bind`, `runLog_take_agree`, `runLog_eq_of_agree`, `replay`).
  - `SoundMerkle.lean`: the tree as `merkle.rs` / `pcs.rs` build and verify it (column digest, salted leaf, inner
    nodes, the position's low bit choosing left or right, the path-length check). Two openings of one root at one
    position with different columns contain a collision among the verifier's queries (`opens_collision`), so a
    `q`-query adversary produces them with probability `≤ collBound (q + 2(h + 2))` (`merkle_binding`). Only the
    injectivity of each of the three input encodings is assumed, no separation between them. Without the path-length
    check binding fails for EVERY encoding, keyed or not (`mixed_depth_opens`).
  - `SoundExtract.lean`: the straight-line extractor. It reads only the commit phase's log and descends from the
    root (`descend`, `extractCol`). An opening that verifies equals the extracted column unless a verifier's query
    collides with a logged one or a never-logged query hits one of the at most `3q₁ + 1` digests named in the log
    (`extract_of_opens`); so with a commit phase of `q₁` queries and a later phase of `q₂` that opens `n` columns, some
    verifying opening differs from the extraction with probability `≤ collBound T + T(3q₁ + 1)/|D|`,
    `T = q₁ + q₂ + n(h + 2)` (`extract_sound`).
  - `SoundOpeningRO.lean`: `opening_sound` with the matrix EXTRACTED from the commit log instead of fixed: a
    three-phase prover (commit; answer the weights; open the sampled columns) against a random oracle, the
    challenges uniform and drawn after the root; the error is the field term + the column term + the extraction
    error (`opening_sound_extracted`).
  - The comparison with the count, what the model assumes and the findings are in Part 3 of
    `docs/zkmatrix-poc/ZK60_LEAN_L3_FINDINGS_20261104.md`.
- Proved so far (step L3, the openings as the code runs them; interactive challenges; same build and axiom checks):
  - `SoundGroups.lean`: one opening of `verify_zk_tagged` with SEVERAL claim groups and the `λ` batching (one
    independent draw per claim, as `zk_rhos` draws them). Claims are linear functionals of the committed MESSAGE,
    read through the inverse of the encoder (`decodeWord`, `closeTable`, `decodeRows`; `groupsGood_iff`: the decoded
    data is the extracted data). Some claim false of the decoded message, accepted: probability
    `≤ A/|E| + (1 − (e + 1)/N)^Q`, the one-group bound; the batching's `1/|E|` arises only in the close case and is
    absorbed (`groups_sound`; the additive form `groups_sound_add`; `groups_sound_rs_half`, `groups_sound_rs_third`).
    With the Merkle layer and the matrix extracted from the commit log: `groups_sound_extracted`.
  - `SoundMProduct.lean`: the mask commitment `M`'s product-form test as `mask_verify_tagged` runs it (`θ` powers,
    the sum check `m·(q'_0 + q'_m) = V`, the column check `b + Σ_s a_s·p_{W_s} = q'`). If `q'` is the decoded rows'
    product polynomial the sum check is a root of the residual `Σ_i (value_i − tru_i)·θ^i − off` (`mResidual_root`),
    where `off` is the decoded `b`'s sum over `G_m`, which the verifier never checks. So the test certifies the
    functionals only up to that constant on the FIRST functional (`mproduct_sound_code`; the attack
    `mproduct_offset_accepts`; finding F12); with powers from `θ^1` every false functional is caught
    (`mproduct_sound_shift`, `k/|E|`). `M`'s whole opening, the affine proximity test with the product test:
    `mopening_sound`, `mopening_sound_absorbed`; the decoded rows are unique (`mDecoded_unique`).
  - The comparison with the count, the model and the findings (F12: High, needs a code check) are in Part 4 of
    `docs/zkmatrix-poc/ZK60_LEAN_L3_FINDINGS_20261104.md`.

- Proved so far (step L3, Fiat–Shamir in the random-oracle model, with `Statements.lean`'s `OC` and `prH`; the
  challenges are hash outputs and the prover chooses the statement; same build and axiom checks):
  - `FSRbr.lean`: round-by-round soundness (`RbrSound`, Canetti et al.: a state function, at most `e` escaping
    challenges per round) and the Fiat–Shamir compilation with each challenge `chal (H (statement, transcript so far,
    message))`. A prover making at most `q` hash queries makes the verifier accept a false statement with probability
    at most `(q + n)·e·K/|D|` (`fs_sound_of_rbr`), `K` the digests per challenge value. Written as the interactive
    per-round error times the derivation's bias factor `K·|Ch|/|D|`: `(q + n)·e/|Ch|·bias` (`fs_sound_of_rbr_bias`,
    `fs_sound_uniform`). The step is `freshHitQ_prob_le`, `SoundRO.lean`'s fresh-hit lemma with the bad set named
    by the query.
  - `FSChallenge.lean`: the code's `challenge_fp2` (two 128-bit halves, each reduced mod `p`) has at most
    `(⌊2^128/p⌋ + 1)²` digests per `Fp2` value (`card_fp2Field_fiber_le`). Its bias factor is at most
    `(1 + p/2^128)²` (`biasFactor_fp2_le`), at most `(1 + 2^-64)²` for `p ≤ 2^64` (`bias_le_two_pow_64`).
    `challenge_indices` (a masked `u64`) is exactly uniform (`biasFactor_idx_eq_one`).
  - `FSSumcheck.lean`: the sumcheck verifier on a transcript list (`scAccept`; it is `SoundSumcheck.lean`'s `Accepts`,
    `scAccept_proverTr`) is RBR sound with `d` escapes per round and the state "every check passed and the current
    claim is true" (`sumcheck_rbr`). Under Fiat–Shamir the error is `(q + n)·d/|F|` with uniform challenges
    (`fs_sumcheck_sound_uniform`), against the interactive `n·d/|F|`, and `(q + n)·d/|F|·(1 + 2^-64)²` with the
    code's derivation (`fs_sumcheck_sound_goldilocks`).
  - `FSChain.lean`: the code's transcript is a hash CHAIN (each absorb or squeeze hashes the previous 32-byte state
    with one item), not a prefix hash. `ChainEnc` models it. A trace-back recovers the chain behind a digest from the
    log before a query (`traceBack_chain`), in order unless a guess occurs (`chain_ordered`). For any state function
    on chains with `k` escaping digests per item, the error is `T·k/|D| + collBound T + collBound (T + 1)`,
    `T = q + ℓ + 1` (`chain_sound`): the prefix bound plus about `T²/2^256`.
  - `FSChainRbr.lean`: an RBR-sound protocol run on the chain the code hashes (the statement, then per round the
    message and a counter squeeze): `fs_chain_sound_of_rbr`. The sumcheck as the code hashes it, with the code's
    `challenge_fp2`: `T·d/|F|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + 2n + 2`
    (`fs_sumcheck_chain_sound_code`).
  - `FSWide.lean`: VECTOR challenges (finding F19). The code draws `λ`, `ρ`, the index vector `J` and LogUp's
    `β, γ, α` as several squeezes with no absorb between. A step of `k` such squeezes is ONE fresh uniform `k`-tuple
    per attempt: rewriting `H` along the step's own queries is a bijection of `(Q → D) × D^k` (`wideSwap`,
    `wide_card_le`), so in an adaptive run of `T` queries a set of probability `ε` named by the log is hit with
    probability at most `T·ε` (`wideHit_prob_le`). `chain_sound_wide` is `chain_sound` with such steps, and its state
    may read the log (for knowledge soundness), provided the state is frozen once the chain's queries are logged.
  - `FSWideRbr.lean`: a protocol with per-round widths, rounds with or without a message, and the code's running
    squeeze counter, on the chain (`pSteps`, `pHeadsW`, the reader `rDecodeW`). Round-by-round soundness with vector
    challenges at the level of digests (`RbrWide`) gives `T·ε + collBound T + collBound (T + 1)`,
    `T = q + ℓW + 1` (`fs_chain_sound_of_rbr_wide`; the general form with a log-reading state, `fs_chain_wide_flip`).
    From the interactive bound to digests: `prob_vec_comap_le`; for `challenge_fp2_vec`, `(1 + p/2^128)^(2k)`
    (`prob_fp2_vec_le`).
  - `FSLogUp.lean`: LogUp under Fiat–Shamir as the code draws it. Two rounds with no message, `(β, γ)` then `α`,
    with the per-round errors `logup_block_bound` decomposes into: the fold `2M/|F|` (`logup_fold_round`) and the
    `α` step `(N + 2M − 1)/|F|` (`logup_alpha_round`); they add up to `(N + 4M − 1)/|F|` (`logup_rounds_add`).
    On the chain: `(q + 7)·(N + 2M − 1)/|F|·(1 + p/2^128)^4 + chain terms` (`fs_logup_chain_sound`).
  - `FSOpening.lean`: one opening under Fiat–Shamir with the matrix EXTRACTED from the prover's log cut at the
    root's absorption: round-by-round KNOWLEDGE soundness. The rounds (`opening_round0`: `(λ, ρ)`, `A/|E|`;
    `opening_round1`: `J`, the column term); the cut (`cutLog`, `proverLog` by replaying the prover,
    `cut_proverLog_stable`); the Merkle extraction failure in the whole run (`opening_extract_fail`,
    `collBound T' + 2T'²/|D|`); `fs_opening_knowledge`, and `fs_opening_knowledge_code` with the code's derivations
    (`challenge_fp2_vec`: `(1 + p/2^128)^(2·w0)`; `challenge_indices`: exactly uniform, `chunkEquiv`, `idxCode`).
  - `FSCompose.lean`: sub-protocols COMPOSED on one chain, round by round (finding F20). The combined state is "every
    sub-protocol alive" (`AllAlive`); a round revives only the sub-protocol it belongs to, unless a later one is already
    doomed (a reduction hands its claim forward) (`Composed`). Then the combined protocol is `RbrWide` with the MAXIMUM
    of the rounds' errors (`Composed.rbrWide`, `_sup`), and on the chain the per-query rate is that maximum
    (`fs_chain_sound_of_composed`; with log-reading states, `fs_chain_wide_flip_composed`). Schedules of sub-protocols
    one after the other, each with its own `RbrWide` and its claim fixed by earlier rounds (`SubProt`, `SOf`,
    `sched_composed`, `fs_chain_sound_sched`).
  - `FSComposeBlock.lean`: the block's sub-protocols on digests with the code's derivations (LogUp; the sumcheck,
    `rbrWide_of_rbrSound`; evaluation points, `mle_rbrWide`; batching, `batch_rbrWide`; free challenges such as the CFS
    `c`; the regular openings), at the 8B T128 W16R2 parameters (`Kind8B`), with `M`'s opening ASSUMED at error
    `≤ 2^-106` (its proof waits on F12). Each error is at most `135/2^110 ≈ 2^-102.92` (`Kind8B.eps_le`; LogUp's `α`
    is the largest). One block and a D12a run of blocks on one chain (`fs_block_sound_8B`, `fs_run_sound_8B`), and in
    the approved target's form `εsTarget (max q (ℓW + 1))` (`fs_run_sound_8B_target`). The hand-offs between the
    sub-protocols are premises.
  - `FSComposeZeroCheck.lean`: a worked instance with every premise proved: the zero-check's `τ` handing its claim to
    the sumcheck of `eq(τ, ·)·R` (`zc_handover`, `fs_zerocheck_chain_sound`); per query the maximum of the two errors,
    where the interactive `zerocheck_sound` adds them.
  - `FSTree.lean`: a TREE of chains (finding F26, the D55 fork-join: forks rebuilt from the common state `S0`, a join
    that absorbs their end states). A query's state digest traces back to ONE path, so each hash query attacks one
    round of one branch. Because D55's branches all start their squeeze counters at `S0`'s, one counter starts steps of
    different widths in different branches; the wide-digest lemma is restated with widths read off the log
    (`WideHitP`, `wideHitP_prob_le`). `flip_subset` and `tree_sound_wide`: for ANY family of chains that a verifier
    hashes (the family may depend on the oracle, as the join's head does), the probability that some chain of the
    family flips is at most `T·ε + collBound T + collBound (T + 1)`, `T = q + v`, `v` the verifier's query budget: one
    union over the queries, not one per chain. `chainsOC` hashes several chains in turn.
  - `FSTreeRbr.lean`: round-by-round protocols laid out on the tree: a trunk item, then per branch a head item and the
    branch's rounds (`Tree`, `liftT`, `liftT_round`, the verifier `Tree.verOC`, `Tree.Accepts`). `fs_tree_sound`: with
    every branch `RbrWide` at error `ε`, a false statement is accepted with probability at most
    `(q + ℓT)·ε + collBound (q + ℓT) + collBound (q + ℓT + 1)`, given that a false statement dooms some fork, that a
    fork ending doomed and accepted dooms the join's start, and that the join rejects when it ends doomed;
    `fs_tree_sound_sched` with each branch a schedule of `SubProt`s.
  - `FSTreeD55.lean`: the D55 instance (`D55Head`, `d55JoinOf`: the join's head carries each fork's index, end state,
    squeeze counter and claims, as `absorb_join` does). With every sub-protocol of every branch a `Kind8B` (`M` ASSUMED
    at `2^-106`): `fs_d55_sound_8B`, per hash query `135/2^110 ≈ 2^-102.92` for any number of forks (the union over 32
    forks was `2^-97.93`); `fs_d55_sound_8B_target`, `εsTarget (max q ℓT)`.
  - `FSPathWide.lean`: the SHARPER count (finding F25). The wide-digest lemma with a position-dependent bound
    (`wideHit_prob_le_pos`), and `chain_sound_wide_seq`: a prover's position is charged the largest error, each of the
    verifier's positions the error of its own step from its own chain (read back from its log after replaying the
    prover), so the bound is `q·εmax + B + collision terms`, `B` the verifier's charge.
  - `FSPathRbr.lean`: protocols whose rounds have their own errors, which may depend on the statement, the transcript
    and the round's message (`RbrWideT`), on the chain: `fs_chain_sound_of_rbrWideT`, the query-free part being the
    largest transcript sum of the round errors.
  - `FSPath.lean`: the PATH-WISE bound. The proof follows one doom inside a zone that a round's message may move
    (`ZComposed`, with each sub-protocol's state after the message, `pre`); a round is charged only when its owner is
    in the zone (`ZComposed.rbrWideT`). If along every transcript the charged rounds are those of one hand-off path,
    the query-free part is that path's round-error sum (`fs_chain_sound_of_zpath`). For `FSCompose.lean`'s
    compositions, the sharper count gives `q·εmax + Σ_i er_i` (`fs_chain_sound_of_composed_sum`,
    `fs_chain_sound_sched_sum`).
  - `FSPathSched.lean`: schedules of sub-protocols with per-round errors and message-aware states (`SubProtP`,
    `schedP_zcomposed`, `sumErOfP_zone`, `fs_chain_sound_schedP_path`).
  - `FSPathBlock.lean`: the 8B T128 W16R2 run. LogUp with its fold and `α` errors, its lookups read off its first
    message as a D12a stage absorbs them (`logupP`); the openings with their field and column terms (`openingP`); the
    slots' kinds; `M` ASSUMED at a total `≤ 2^-106`. A block zone (one LogUp, one `M`, four regular openings, small
    numerators `≤ 2^16`) totals at most `155/2^110 ≈ 2^-102.72` (`zone_budget_le`), and the run meets the approved
    `εsTarget q = q·2^-100 + 2^-100` for every `q ≤ 2^75` (`fs_path_run_8B_target`), given the zone premises. A worked
    instance of the sharper count with every premise proved: `fs_zerocheck_chain_sound_sum`.
  - The comparison with the interactive bounds and the target, the code's transcript order (what is absorbed before
    each challenge), the findings (F16–F19) and what remained are in Part 5 of
    `docs/zkmatrix-poc/ZK60_LEAN_L3_FINDINGS_20261104.md`; the vector challenges, LogUp, the opening, the whole-block
    figure per hash query and the findings F20–F23 are in its Part 6; the composition, the block and run figures, the
    code check and the findings F24–F27 are in its Part 7; the tree of chains, the D55 figure, its code check and the
    findings F28–F31 are in its Part 8; the query-free part path by path, the run's code check and the findings
    F40–F44 are in its Part 9.
- Proved so far (steps L1 and L2, the integer model and `CircuitIff` per slot family, W16R2; 2026-11-06; same build
  and axiom checks; findings and optimization candidates in `docs/zkmatrix-poc/ZK60_LEAN_L1L2_FINDINGS_20261106.md`):
  - `ModelInt.lean` (L1): the integer model in executable Lean, as `witness_accuracy.rs` computes it: `requant` /
    `requantIn` (the rounding and its class check), `residual`, `normRow` (isqrt witness and rounded division),
    `softmaxRow`, and the block's linear maps.
  - `CircuitField.lean`: Goldilocks `GF`, no wrap (`int_eq_of_cast_eq`), what a range lookup certifies (`InRange`,
    `word16_iff`), limbs certify exactly one direct range fact (`twoLimbs_iff`, `remW16_iff`, `limbs_iff`; the isqrt's
    three bytes, `threeBytes_iff`), and finding F4
    for the range families: LogUp's tuple conclusion gives a canonical representative (`rangeQuery_mem_iff`,
    `w16r2Fams_ok`).
  - `CircuitRequant.lean`: **requantization**, for any shift `1..24` and word class (`requant_iff`; the remainder is
    unique, `requant_witness`; the int16, symmetric int8, 24-bit and gate classes as the code looks them up; the 8B sites,
    `requant_iff_sites`); the **residual** (`residual_iff`); what the residual makes redundant (`residual_pins_word`,
    `requant_of_residual`, `ao_class_gap`); block boundaries (`run_inputs_bounded`).
  - `CircuitNorm.lean`: **RMSNorm**, the isqrt (`isqrt_iff`) and the rounded division (`normDiv_iff`); the `d ≠ 0`
    refusal is unreachable (`isqrt_pos`, `normDiv_d_zero`).
  - `CircuitSoftmax.lean`: **softmax**, the rounded division (`softmaxDiv_iff`, `softmax_sg_window`) and the row
    maximum WITHOUT the selector's booleanity (`rowmax_without_booleanity`).
  - `CircuitHelpers.lean`: the LogUp helper layout (`pair_helper_iff`, `helper_split_count`,
    `w16r2_helper_planes`), evidence for the largest optimization candidate.
  - `Goldilocks.lean`: **`2^64 − 2^32 + 1` is prime** (`gP_prime`, Lucas with witness 7, powers by `reduce_mod_char`),
    so every field-generic L3/L4 lemma applies to `ZMod gP`; `rowmax_gf`.
  - `L1Check.lean`: the value-for-value test against the Rust witness of a whole fixture block (both export stacks):
    `lake -d formal env lean --run formal/ZK60Formal/L1Check.lean <files>` (the file header has the command).
- Proved so far (steps L1 and L2, second and third lanes, 2026-11-06: **`CircuitIff` for a whole W16R2 block and a
  run, at the LOGICAL positions**; the whole `lake -d formal build` is green with no warning and no `sorry`, and
  `#print axioms` on all 64 theorems of the five new files shows only `propext`, `Classical.choice`, `Quot.sound`
  (`results/zk60_lean_l2b_20261106/axioms.log`); findings §8–§13 of
  `docs/zkmatrix-poc/ZK60_LEAN_L1L2_FINDINGS_20261106.md`):
  - `CircuitMatmul.lean`: the **matmul hand-off** (`matmul_requant_iff`, `bilinear_requant_iff`): given the hosted
    identity, the hosted value is the INTEGER matmul sum, and its no-wrap bound follows from the word classes and the
    code's geometry class (`noWrap_class_bounds`: below `2^58` at the down projection, the largest), so `requant_iff`'s
    `2^62` premise is discharged at every site; the norm's sum of squares (`ss_bounds`, `ss_cast`).
  - `CircuitRopeAct.lean`: **RoPE** (`rope_iff`, `rope_pair`), the **SiLU product** (`product_iff`), the **ACT** and exp
    tuples (`actQuery_iff`, `expQuery_iff`), the gate with its class from the ACT index (`gateAct_iff`), and L3's LogUp
    conclusion read on the block's table (`codeTable_range_iff`, `codeTable_exp_iff`, `codeTable_act_iff`,
    `w16r2Fams_FamsOK`).
  - `CircuitStage.lean`: stages over planes (`liftO`, `rqPlane_iff`, `rqPlaneBil_iff`), one **norm row**
    (`normTok_iff`) and one **softmax row** (`softmaxRow_iff`, the masked columns included).
  - `CircuitMasked.lean`: the masked columns are forced and the model reads only live scores (candidate C9).
  - `CircuitBlock.lean`: the integer block `blockSpec`, its constraint system `BlockSat` (every clause, file:line), the
    plane form `blockSat_iff`, and **`block_circuitIff : CircuitIff (blockModel S P) (blockArith S P)`**, the approved
    statement, for every shape and public data in the code's class (`BlockShape.Valid`, `BlockPublic.Valid`); the run
    through its boundary planes (`run_circuitIff`). The instance fixes the public data per model (`Weights := Unit`),
    sound under P1; P3 would need a statement change (findings §8).
  - `L1Check.lean`: now parametrized by the token count; the fixture still passes (101,956 checks, 0 failed) and the
    T = 128 rung adds 658,432 (760,388 in all, 0 failed; findings §11).
  - **Premises left as hypotheses** (findings §10): what `blockArith`'s `Satisfies` asserts is `BlockSat`, the
    constraint system pointwise; that an accepting transcript gives it is L3's part and not composed here (the
    zero-check clauses per position, the matmul and norm sumchecks' hosted identities, `SC_RS`'s two row sums, and the
    LogUp premise: every looked-up tuple lies in `CodeTable w16r2Fams exp act nG`, which `codeTable_*_iff` turn into
    `BlockSat`'s range, exp and ACT facts for every family in the list); the layout map from the committed cube to the
    logical positions (padding, head-slot order, support gating; W16R3's re-indexed F domain); the run's boundary link
    (block `k + 1`'s input plane is block `k`'s output plane); the code's checks on the shape and the public data,
    cited and not re-derived; the run's embedding and token stages and the DD variant are not modelled.
- Proved so far (steps L1 and L2, fourth lane, 2026-11-06: **`CircuitIff` for the WHOLE forward pass**, the prompt's
  token ids in, the next token or the classifier's verdict out; same build and axiom checks, 44 theorems audited in
  `results/zk60_lean_l2d_20261106/axioms.log`; findings §14–§19 of `docs/zkmatrix-poc/ZK60_LEAN_L1L2_FINDINGS_20261106.md`):
  - `ModelOut.lean` (L1): the token stages' integer model, executable: the final norm (`fnormElem`, `fnormRowL`),
    numpy's first argmax as the code's loop (`argmaxN`, `firstArgmax`), the raw logits, the margin and the verdict,
    the embedding with the classifier's template and control-id refusals.
  - `CircuitOut.lean`: stage OUT and OUT-C per row. `k` byte limbs certify exactly `InRange (8k)`
    (`byteLimbs_iff`); the keyed greedy argmax accepts exactly the FIRST maximum (`argmax_iff`, numpy's tie rule); the
    final norm with a uniform gain, an int8 word and 32-bit remainders (`fnormDiv_iff`, `fnormTok_iff`); stage OUT
    (`out_iff`); the verdict identity (`verdict_iff`) and stage OUT-C (`outC_iff`).
  - `CircuitTokenRun.lean`: stage IN / IN-C (`in_iff`: ids below `V`, BOS, the template ids and no control id at a
    content position); the run-to-output iff (`runOut_iff`); **`tokenRun_circuitIff : CircuitIff (tokenModel S R)
    (tokenArith S R)`** (stage IN, every W16R2 block, stage OUT) and **`classifyRun_circuitIff`** (stage IN-C, the
    blocks, stage OUT-C).
  - `CircuitBlock.lean` (changed): the SiLU product's word class is the shape's stack (`h24`; `productC_iff`), so
    `block_circuitIff` and `run_circuitIff` cover the Low stack's int16 product as well as LowH24's 24-bit one (at the
    level of the facts the lookups certify; the R13 profiles' own layouts, which use the Low stack, are not modelled).
  - `L1CheckOut.lean`: stage OUT and OUT-C against the Rust token-I/O code on the fixture's output rows
    (`lake -d formal env lean --run formal/ZK60Formal/L1CheckOut.lean <tsv> <fixture trace>`; not imported by the root,
    because it and `L1Check.lean` both define `main`).
  - **Premises left** (findings §16): L3's part for the stages (the head and margin sumchecks, the compressed
    embedding row, the selector sums, the byte LogUp); the stages' layout map; the boundary links at both ends; the
    doors' classes and window conditions; canonical endpoint words. Not modelled: DD and the sealed-selector variants.
    No W16R2 token-I/O run profile is registered in the code yet (findings §14).
- Proved so far (the ASSEMBLY, 2026-11-06: generic over any `IntModel`, `Arith` and `Protocol`; same build and axiom
  checks, 24 theorems audited in `results/zk60_lean_asm_20261106/axioms.log`; findings and the per-profile obligation
  list in `docs/zkmatrix-poc/ZK60_LEAN_ASSEMBLY_20261106.md`):
  - `Assembly.lean`: **T2 ⇒ T2′ as approved**, `semanticHiding_of_zeroKnowledge : ZeroKnowledge M P εzk →
    SemanticHiding M P (fun q => εzk q 1)` (the distinguisher `semDist` asks one proof request and is `Within q 1`;
    `realProb_semDist`, `idealProb_semDist`, `avg_le`). **Statement 1 from an IOP-level extraction**: the notion
    `IOPExtract` (an extractor of `(x, y, w)` with `Satisfies`, the commitments opening to `x` and `hiddenPart y`), and
    `knowledgeSound_of_extract : CircuitIff M A → IOPExtract M A P ε → KnowledgeSound M P ε`; the completeness analogue
    `ArithComplete` (`complete_of_arithComplete`, `arithComplete_iff_complete`). **The gate**: `productionReady_of`
    (`CircuitIff`, `IOPExtract`, `Complete`, `Binding`, `ZeroKnowledge` give `ProductionReady`), and
    `productionReady_mono` (the error terms are monotone). **`Binding` from Merkle binding**: `ColCommit`,
    `ColCommit.binding`, `binding_of_colCommit`.
  - No gap found in the approved statements for these steps (findings §3); `SemanticHiding` and `KnowledgeSound` need no
    per-profile work once `ZeroKnowledge` and `IOPExtract` are proved.
- Proved so far (GENERIC lemmas for `Complete` and `ZeroKnowledge`, 2026-11-06, second lane: over the existing
  sub-protocol models and any `IntModel` / `Protocol`; same build and axiom checks, 71 declarations audited in
  `results/zk60_lean_gen_20261106/axioms.log`; §6 of `docs/zkmatrix-poc/ZK60_LEAN_ASSEMBLY_20261106.md`):
  - `CompleteSub.lean`: **the honest prover of every sub-protocol model is accepted**.
    - The sumcheck at EVERY challenge (`sumcheck_complete`; on the list verifier, `sumcheck_complete_list`, so under
      Fiat–Shamir at every oracle), masked and extended (`sumcheck_complete_masked`, `_extended`), and the CFS chain
      in the code's coefficient form (`cfs_masked_honest`).
    - The zero-check (`zerocheck_complete`) and batching.
    - LogUp: honest multiplicities (`exists_tupleMass`) make the identity hold at every fold and point
      (`logup_identity_honest`), and the honest helpers pass (`helperRel_honest`). The refusal is `α` among the folded
      table values (`logupRefuses_iff`), so the honest LogUp is served and passes except with probability `M/|F|`
      (`logup_block_complete_prob`).
    - The opening (`opening_complete`), `M`'s product and proximity tests (`mopening_complete`), honest Merkle paths
      (`climb_treePath`, `opens_honest`) and column-commitment openings (`colCommit_opens_honest`).
    - **The composition into the approved form** (`complete_of_checks`, `arithComplete_of_checks`:
      `εc = Σ εᵢ`), with the Fiat–Shamir step (`fresh_point_prob_le`, `prHC_le_of_forall`).
  - `ZKHybrid.lean`: **the random-oracle programming lemma** and **the `R`-receipt hybrid**.
    - The programming lemma: programming `k` points derived from a fresh salt costs at most `k·q₁·K/|S|`
      (`program_coupling`, exact; `progBad_le`; `program_real_ideal`, `program_real_ideal_inj`).
    - Programming simulators (`ProgSim`) are `Simulator`s (`ProgSim.toSim`).
    - Hybrid `0` is exactly `realProb` (`hybProb_zero`) and hybrid `R` exactly `idealProb` (`hybProb_ge`).
    - Per-receipt bounds give `ZeroKnowledge` with their sum (`zeroKnowledge_of_hybrid`, `R·ε₁` when uniform).
    - The approved target from per-receipt bounds `εhv ≤ 2^-120`, `δ ≤ 2^-248` per query
      (`zeroKnowledge_target_of_hybrid`). Finding A5: the generic per-query terms are larger, so the target needs a
      sharper per-profile argument or a ruling.
- Proved and tested so far (step L5, the FOUNDATION of the executable verifier, 2026-11-06, third lane: the primitives
  every profile's verifier uses, which W16R3 does not change; same build and axiom checks, 74 declarations audited in
  `results/zk60_lean_l5_20261106/axioms.log`; §7 of `docs/zkmatrix-poc/ZK60_LEAN_ASSEMBLY_20261106.md`):
  - `ExecField.lean`: Goldilocks `Fp` and `Fp2 = Fp[u]/(u² − 7)` as `field.rs` computes them, line by line on `UInt64`.
    - **`reduce128` is the canonical residue for every `x < 2^128`** (`Fp.reduce128_toNat`).
    - Each operation is the `ZMod gP` operation under `toGF` (`Fp.toGF_add`, `_sub`, `_neg`, `_mul`, `_pow`, `_inv`);
      canonical words and `GF` are in bijection (`Fp.toGF_ofGF`, `Fp.ofGF_toGF`).
    - `7` is not a square (`seven_not_square`). `Fp2` is the field operation in any `K ⊇ GF` with `U² = 7`
      (`Fp2.toK_mul`, `Fp2.toK_inv`, `Fp2.norm_ne_zero`), a bijection onto `GF[u]/(u² − 7)` (`Fp2.toK_bijective`).
    - The byte encodings round-trip (`leNat_le64`, `Fp2.fromBytes_toBytes`).
  - `ExecBlake3.lean`: BLAKE3, executable, in its three modes with extended output. A test, not a theorem: it
    reproduces the 105 official vectors (`L5Vectors.lean`) and every Rust digest in the corpus.
  - `ExecTranscript.lean`: the transcript as `transcript.rs` runs it.
    - The code's chain inputs decode (`decodeLink_msg`), so the transcript is a `ChainEnc` of `FSChain.lean`
      (`chainEnc`, for a start string that decodes as no link: `decodeLink_none_of_long`, `startMsg_ok_rungG`).
    - **For every hash function, the executable state is that chain's last digest** (`runOps_chain`), and the
      challenges are `FSChallenge.lean`'s `fp2Chal` and `idxChal` (`challengeFp2Of_toGF`, `idx_eq_idxChal`).
  - `ExecMerkle.lean`: one opened column checked as `verify_zk_tagged` / `verify_path_keyed` do.
    - The code's encodings are a `MerkleEnc` (`merkleEnc`).
    - **For every hash function the executable check is `Opens`** (`verifyColumn_iff`).
    - On the finite oracle domain of inputs of at most `L` bytes, `merkle_binding` holds of the program
      (`exec_merkle_binding`).
  - `L5Check.lean`: the agreement check against the corpus of the TEST-ONLY Rust export
    `ops/zkp-mvp/gpu-metal/zkp-core/tests/lean_l5_export.rs`. It covers field operations, digests, transcript runs,
    Merkle trees and openings (honest and tampered), and three whole PCS openings accepted by `verify_zk_tagged`, whose
    verifier transcript it replays: **5,553 checks, 0 failed**. A negative control of six single changes gives exactly
    6 failures. Run: `lake -d formal env lean --run formal/ZK60Formal/L5Check.lean
    results/zk60_lean_l5_20261106/corpus.txt` (not imported by the root: it defines `main`).
  - Left for the per-profile verifier (§7.5 of that document): the `Protocol` instance (`Q := QB L`), the receipt
    decoder, the sumcheck, LogUp, opening and `M` verifier arithmetic and the run schedule on top of this foundation,
    each proved to be its L3 model, and a corpus of real W16R3 receipts.
- Proved and tested so far (step L6, the GENERIC SUMCHECK VERIFIER on that foundation, 2026-11-06, fourth lane: what
  every block slot calls, which W16R3's batching keeps; same build and axiom checks, 128 theorems audited in
  `results/zk60_lean_l6_20261106/axioms.log`; §8 of `docs/zkmatrix-poc/ZK60_LEAN_ASSEMBLY_20261106.md`):
  - `ExecMle.lean`: `mle.rs` executable.
    - **`interpolate_eval` is `interpEval`** (`toK_interpolateEval`), the value of the round polynomial.
    - **`eq_point` is `eqPoly`** (`toK_eqPointBody`); entry `idx` of `eq_table_msb(r)` is `eqPoly(r, b)` with variable
      `j` the bit `n − 1 − j` of `idx` (`toK_eqTableMsb`; `eq_table` with bit `i`, `toK_eqTable`).
    - **`eval_mle_ext` / `eval_mle_base` are `mleAt`** of the cube values in the code's index order (`toK_mleSumExt`,
      `toK_mleSumBase`; `msbIndex` a bijection, `msbBits_msbIndex`, `msbIndex_msbBits`).
  - `ExecSumcheck.lean`: `sumcheck::verify` executable, on L5's transcript.
    - **For every hash function, `verify` returns `Ok (fin, rs)` with the caller's terminal check `fin = f(rs)` EXACTLY
      WHEN every round has `d + 1` values, `rs` is the transcript's challenge sequence, and `FSSumcheck.lean`'s
      `scAccept` holds** (`scVerify_accept_iff`; `1 ≤ d < p`, canonical claim and round values).
    - The challenges are `challenge_fp2` of the squeeze digests of `FSChain.lean`'s chain of the run's items
      (`scChal_chain`, with `challengeFp2Of_toGF` each is `fp2Chal`); both together from `new` / `new_tagged`
      (`scVerify_fs`).
  - `ExecCfs.lean`: the CFS mask, the masked round, the extension round, the masked terminal.
    - **`total` is the mask's cube sum, `eval` is `g(ρ)`** (`toK_total`, `cubeSum_cfsEval`, `toK_evalDot`; `N < 64`).
    - **`round` is the model's mask round** (`toK_roundBody`), and the code's mask rounds pass the verifier's chain
      checks (`round_chain_zero`, `round_chain_succ`, `round_chain_terminal`).
    - `masked_terminal` and `extension_round` are `HidingSumcheckJoint.lean`'s (`toK_maskedTerminal`,
      `toK_extensionRound`) and the last round of `SoundSumcheck.lean`'s `fe` (`extension_fe_round`,
      `extension_fe_terminal`).
  - `L6Check.lean`: the agreement check against the corpus of the TEST-ONLY Rust export
    `ops/zkp-mvp/gpu-metal/zkp-core/tests/lean_l6_export.rs`: interpolations, eq tables, MLE evaluations, CFS weights,
    masks and rounds, masked terminals, extension rounds, and 171 whole sumcheck runs made by `prove` and checked by
    `verify` (plain, masked, masked with the extension; honest and tampered), each verdict with its message bytes and
    the transcript state: **1,206 checks, 0 failed**. A negative control of eight single changes gives exactly 8
    failures. Run: `lake -d formal env lean --run formal/ZK60Formal/L6Check.lean
    results/zk60_lean_l6_20261106/corpus.txt` (not imported by the root: it defines `main`).
  - Findings L6-1 to L6-5 (Info): a degree-0 round panics; the CFS weights need `N < 64`; casts and rayon's
    reduction; the chain's `u64` counter against `FSChainRbr.lean`'s `ℕ` one; a refusal leaves the transcript
    advanced.
  - Left for the per-profile verifier (§8.5 of that document): W16R3's slot items and terminal identities, the item
    map onto `FSChainRbr.lean`'s chain (done in step L7, below), `1 ≤ d` and `N < 64` per slot, and the rest of §7.5.
- Proved so far (step L7, FIAT–SHAMIR SOUNDNESS OF THE EXECUTABLE SUMCHECK VERIFIER, 2026-11-06, fifth lane; same build
  and axiom checks, 39 theorems audited in `results/zk60_lean_l7_20261106/axioms.log`, regressions L6Check 1,206 and
  L5Check 5,553 checks, 0 failed; §9 of `docs/zkmatrix-poc/ZK60_LEAN_ASSEMBLY_20261106.md`):
  - `ExecSumcheckFS.lean`: the protocol's state read directly off the CODE's transcript chain (`codeSt`; the squeeze
    counter is hashed but never read, so the wrapping `u64` counter needs no premise: finding L6-4 closed).
    - `codeSt_round`, `cDecode_rounds`, **`fs_code_chain_sound`**: an RBR-sound "absorb, then squeeze" protocol after
      any header of `s` items, on any code-item chain, gets `chain_sound`'s bound.
    - `chainEncB`, `chainFrom_liftH`, `opTrace_chainFrom`: the code's chain on the finite oracle domain `QB L`, and the
      header's trace as the executable transcript computes it.
    - **`exec_sumcheck_fs_sound`**: a `q`-query prover choosing any header of `s` operations, a false claim (a function
      of the header's trace) and the rounds gets the EXECUTABLE `scVerify` to accept, with the caller's terminal check,
      with probability at most `T·d/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + (s + 2n) + 1`.
      `exec_sumcheck_fs_sound_goldilocks`: the bias `(1 + 2^-64)²`; `exec_sumcheck_fs_sound_slot`: at `d ≤ 4` and
      `T ≤ 2^64 + 2^20`, at most `2^-61`.
  - Findings L7-1 to L7-5 (Info): no counter premise; `verify` does not absorb the claimed sum (the instance must show
    the claim is a function of the header); a fixed header length; concrete huge `Finset.univ`s and the literal `p`
    must be handled through abstract lemmas; no compiled checker target.
  - Left (§9.5): `FSCompose.lean` / `FSWideRbr.lean` re-stated with this reader for the whole receipt's chain, each
    slot's claim as a function of its header, the extractor for the committed polynomial, and the rest of §8.5.
- Proved so far (step L8, FIAT–SHAMIR COMPOSITION ON THE CODE'S OWN CHAIN, 2026-11-06, sixth lane; same build and axiom
  checks, 3,454 jobs, 64 theorems audited in `results/zk60_lean_l8_20261106/axioms.log`, regressions L6Check 1,206 and
  L5Check 5,553 checks, 0 failed; §10 of `docs/zkmatrix-poc/ZK60_LEAN_ASSEMBLY_20261106.md`):
  - `ExecComposeFS.lean`: a schedule of sub-protocols on the CODE's chain (`CSub`: a window at a fixed position whose
    header is everything before it, rounds with or without a message and with single or vector challenges, a state
    that is `RbrWide` with its error, a release), read by the scheduled reader (`cRdStep`, frozen after its rounds) and
    the step parse (`tRem`: a vector challenge is one step; widths `W` of the squeeze counter).
    - `allSt_rbr`: the combined state is round-by-round with the LARGEST error (`Composed.rbrWide`'s argument on
      chains); `everSt_rbr`: a doom starting at a LATER step (a slot's claim, fixed only at its window) costs nothing
      extra.
    - **`fs_code_chain_sound_sched`**: on any code-item chain, some sub-protocol entering its window with a false claim
      and every sub-protocol alive at the end has probability at most `T·ε + collBound T + collBound (T + 1)`,
      `T = q + ℓ + 1`, `ε` the largest error. `stepsB`, `stepsB_ok`: the code's own items with any widths are such
      steps; `W1`: single squeezes, no counter premise.
    - **`exec_sumchecks_fs_sound`**: a run of executable sumcheck slots on ONE transcript (each slot after any
      interstitial operations, its statement a function of the trace before its rounds; `slot_transcript_next`: each
      slot runs on the transcript the previous accepting `verify` leaves): a false claim in ANY slot passes every
      slot's `scVerify` with its terminal check with probability at most `T·dmax/|K|·(1 + p/2^128)² + collBound T +
      collBound (T + 1)`. `exec_sumchecks_fs_sound_goldilocks`; `exec_sumchecks_fs_sound_slot`: at `dmax ≤ 4` and
      `T ≤ 2^64 + 2^20`, at most `2^-61`, the bound of one slot.
  - Findings L8-1 to L8-7 (Info): a late doom costs nothing extra; `Composed` is round-indexed, so it is re-proved on
    chains; vector-challenge widths come from the counter (any `W`; the verifier's items must parse); handing a claim
    on needs a release and its frame; `FSComposeBlock.lean`'s sub-protocols are on `Dg` and need a transfer to `Dig`;
    the run's shape; two instance-search pitfalls.
  - Left (§10.5): the profile's schedule (windows, `CSub`s, `W`), each claim as a function of its trace and the
    batching/zero-check rounds with releases, the other sub-protocols transferred from `Dg`, the extractor.
- **Per-profile, at W16R2 (the weekend lanes, 2026-11-07).** Victor, away for the weekend, asked that the Lean proofs
  be completed. The W16R3 freeze needs his approval, so these lanes target W16R2, the profile the code and the media
  app run today. Each keeps W16R2's specifics in named definitions, so that W16R3 becomes an instance swap. Each lane
  has its own doc, `docs/zkmatrix-poc/ZK60_LEAN_L<n>_*_20261107.md`, and evidence dir,
  `results/zk60_lean_l<n>_20261107/`. All were checked on the merged tree.
  - **L9, the block verifier** (`ExecBlockWire.lean`, `ExecBlockVerify.lean`, `ExecBlockFS.lean`; checker
    `ExecBlockCheck.lean`, which defines `main` and is not imported by the root).
    - `decodeFork_spec` and `decodeFork_injective`: one canonical encoding per receipt.
    - `blockVerify`: `verify_core`'s exact order. Slot definitions, M and the openings are `BlockParams` fields.
    - `block_sumchecks_fs_sound`: one slot's bound for the block's 23 slots, at most 2^-61.
    - `ExecBlockCheck`: a real 14.3 MB W16R2 rung frame, 273 checks, 0 failed, every one of its 1,609 squeezes
      reproduced. 91 theorems.
    - Finding L9-5 (Low): W16R2 degrees reach 5, so quote `block_bound_le` (degree ≤ 7), not L7/L8's degree-4
      corollaries.
  - **L11, the slots and the layout map** (`SlotW16Ir.lean`, `SlotW16R2.lean`, `SlotW16Sound.lean`, `LayoutW16.lean`,
    `LayoutW16Handoff.lean`; checker `L11Check.lean`).
    - The slot IR and `run_slot`'s verify arm are executable and proved equal to their models.
    - The 23 W16R2 slots. F44 discharged.
    - `blockSat_of_slots`: the slots' relations plus LogUp's conclusion give `BlockSat` at the logical positions.
    - The hand-off lemmas.
    - `L11Check`: 404 checks, 0 failed. 82 theorems.
  - **L12, the token stages** (`StageExtractCore.lean`, `StageInExtract.lean`, `StageInExtractSlots.lean`,
    `StageOutCExtract.lean`, `StageOutCExtractSlots.lean`, `StageOutExtract.lean`, `StageRunExtract.lean`).
    - IN-C as one whole-stage theorem (`inc_stage_sound`).
    - OUT-C's byte LogUp and margin, and OUT's head and selector steps.
    - The run's boundary links, and `IOPExtract`'s inner predicate with the openings as hypotheses.
    - About 2^-111 per stage at the classifier's shape [ESTIMATE]. 83 theorems.
  - **L10, the openings, M and `Binding`** (`ExecOpeningCode.lean`, `ExecOpening.lean`, `ExecOpeningM.lean`,
    `ExecOpeningFS.lean`, `BindingW16.lean`, `ExecOpeningBlock.lean`; checker `ExecOpeningCheck.lean`).
    - `pcsVerify_ok_iff` and `maskVerify_ok_iff`.
    - M's Fiat–Shamir bound is proved on the code chain at ≤ 2^-106 (`mask_rbrWide_code`). It was assumed before.
    - The L8-5 transfer (`rbrWide_toCode`).
    - `binding_planes_target` and `binding_classifier_target`.
    - L9's `BlockParams` opening fields.
    - The checker: 48 checks, 0 failed, on a real 192 MB corpus kept outside the repo (sha256 committed). 148
      theorems.
    - Open: L10-6, the premise `fin = f(ρ)`.
  - **L13, the slot builders** (`SlotW16Build.lean`, `SlotW16BuildEval.lean`, `SlotW16BuildSlots.lean`,
    `SlotW16BuildLayout.lean`, `SlotW16Compose.lean`; checker `SlotW16BuildCheck.lean`).
    - `build_slot_ir` in Lean for all 23 slots.
    - `hostTerms_hostPoly`.
    - `host_claim_sound` / `standalone_claim_sound`, at ≤ 2^-120.
    - `stdLayout`, `w16Widths_of`.
    - 179 checks. 60 theorems.
  - **L14, zero knowledge for a block** (`ZKW16Prog.lean`, `ZKW16Step.lean`, `ZKW16View.lean`, `ZKW16Block.lean`,
    `ZKW16Hyb.lean`, `ZKW16Shape.lean`).
    - `aprog_real_ideal`, `fs_step`, `block_view_law_eq_slots_M`.
    - The stand-in simulator.
    - `zeroKnowledge_of_oneStep`.
    - `zk_within_target_of_shape`: within εzkTarget for R ≤ 2^96, generic in `ZKShape`.
    - 80 theorems.
  - **L15, the whole stages** (`StageOutCWhole.lean`, `StageOutWhole.lean`, `StageFS.lean`, `StageCheckDefs.lean`,
    `StageCheckValid.lean`; checker `StageCheckOutC.lean`).
    - `outc_stage_sound`, `out_stage_sound`, `stage_sumchecks_fs_sound`.
    - The Shieldstral policies' `Valid`.
    - 81 checks. Its corpus is a fresh receipt each export (OS-random salts), so it is not byte-stable.
    - 83 theorems.
  - Running: L16 (the block's knowledge extraction, L10-6), L17 (the block results at R13), L18 (the classify run's
    `Protocol` and assembly) and L19 (zero knowledge's links and the sharper count).
- The wording was approved by Victor on 2026-11-04, with the §6 choices.
- The work still to do: instances for a real profile (the integer model, the constraint system, the D55 protocol),
  and proofs of `ProductionReady` for them (plan L1–L5). Per `productionReady_of`, that is five per-profile theorems
  (`CircuitIff`, `IOPExtract`, `Complete`, `Binding`, `ZeroKnowledge`) and the `Protocol` instance itself; the list,
  mapped to the lemmas that exist, is §4 of `docs/zkmatrix-poc/ZK60_LEAN_ASSEMBLY_20261106.md`.
  - For `Complete`, what is left is per profile: the prover and verifier, the list of checks and their refusal terms.
  - For `ZeroKnowledge`, what is left is the per-receipt hybrid step under Fiat–Shamir, the composition over the run,
    and the profile's simulator (§4.3, §4.5 of that document).
  - For the `Protocol` instance and its `verify` (steps L5–L8), the foundation, the generic sumcheck verifier, its
    Fiat–Shamir bound on the code's chain and the composition of sub-protocols on that chain exist (§7–§10 of that
    document); the per-profile verifier and its schedule on top of them are left.

**Build** (Lean 4.34.1 and Mathlib v4.34.1, pinned in `lean-toolchain` and `lakefile.toml`):

```
lake -d formal update
lake -d formal exe cache get   # Mathlib's prebuilt files
lake -d formal build
```

Lean checks proofs, not what definitions mean. Read `Statements.lean` itself: it is short, and each definition
says in words what it states.
