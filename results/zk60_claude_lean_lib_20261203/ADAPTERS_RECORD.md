# D102 step 2, foundation adapters: lane record (Lean lane, 2026-12-03)

Rule (`ZK60_D102_LEAN_COMPONENTS.md` §4): an existing lemma becomes a component instance with its proof unchanged; the
old theorem keeps its name and statement as a one-line corollary of the instance. Each component has its error term as
a function of its parameters (D103) and a witness that applies its main theorem (Sol's rule).

## Sub-step 1: the plain sumcheck (branch `claude/lib-adapters-sumcheck` from `41d1c2709`)

- `Lib/Sumcheck.lean` (new). Moved here unchanged from `FSComposeBlock.lean` (same names, namespace `ZK60.Sound`):
  `chalTr`, `rbrWide_of_rbrSound`, `scStW`, and the proof of `sumcheck_rbrWide_code` (as
  `sumcheck_rbrWide_code_proof`).
- **`sumcheckIOP`**: `n` rounds of one `challenge_fp2` squeeze, the round polynomial as the message; the claim (`f`
  outside the degree promise, or `C = Σ f`); the state `scStW`; the verifier `scAccept` (the code's
  `zkp_core::sumcheck::verify` with its terminal check) read through `chalTr`; per-round error
  **`sumcheckErr |F| d p = d/|F|·(1 + p/2^128)²`** (D103); `sumcheckIOP_budget_total`: `n·sumcheckErr`.
- `FSComposeBlock.lean`'s **`sumcheck_rbrWide_code`** keeps its name and statement: `⟨(sumcheckIOP hd ι stmt d₀).rbr.round⟩`.
- Witness: `GF4 = GaloisField 2 2`, degree 1, one variable, `f = 0`, claim `0`. `gfSumcheck_accepts`: the honest
  one-round transcript is accepted at every challenge digest (`Sumcheck.nonVacuity`). `sumcheck_fs_sound_fixture`
  applies `IOPComponent.fs_sound` through `finCodec` (new in `FSCodecBytes.lean`: small finite types as one-byte
  absorbs) on `bitChainDg` (the code's chain `chainEncB` on `QB 64`, read with `Dg` digests through
  `ChainEnc.mapD`, new in `FSCodecBytes.lean`).
- Also: `card_Dig` moved unchanged from `FSPathCodec.lean` to `FSCodecBytes.lean`; two deprecated `dif_pos` uses in
  `FSCodecBytes.lean` replaced.
- Gates: `cargo zk lean` (D103 v4) PASS: source 820 modules; build `270362ce941e`; NONVACUITY OK `5a3a91d82a05` (8
  owned, typed witnesses); AXIOMS OK `17b2cac18ef9` (575 modules, 23,898 declarations, only the three allowed); J4
  `ab1b077c140f`, J5 `ef915a892212`. Name scan: 0 duplicates, 0 base-name hits.

## Sub-step 2: the CFS-masked and the extended sumcheck (`Lib/SumcheckVariants.lean`)

- **`IOPComponent.withLang`**: a component whose claim is replaced by a stronger one (a false new claim gives a false
  old one); every other field unchanged.
- `masked_claim_false`, `extended_claim_false`: the deterministic last steps of `SoundSumcheck.lean`'s
  `sumcheck_sound_masked` / `sumcheck_sound_extended` (those interactive theorems are unchanged).
- **`maskedSumcheckIOP`**: `sumcheckIOP` on `(f + c·g, S + c·Σg)`; claim: `f` or `g` outside the degree promise, or
  `S = Σf`; per-round error **`sumcheckErr |F| d p`**, `n` rounds (the mask costs nothing). The statement carries `c`
  and takes `G = Σg` as the true sum of the mask: that `G` and the terminal `g(ρ)` come from one binding commitment is
  the mask commitment's obligation, as in `sumcheck_sound_masked`'s docstring.
- **`extendedSumcheckIOP`**: `sumcheckIOP` on `(fe, C)` over `n + 1` variables; claim: `fe` outside the degree
  promise, or not an extension of `f` (`fe(·,0) = f`, `fe(·,1) = 0` on the cube), or `C = Σf`; **`n + 1` rounds at
  `sumcheckErr |F| d p`** (the extension costs one round).
- Witness (`GF(4)`, degree 1, zero polynomials, claims true by `0 = Σ 0`, not by the degree escape):
  `SumcheckVariants.nonVacuity`; `masked_fs_sound_fixture`, `extended_fs_sound_fixture` apply `IOPComponent.fs_sound`
  through `finCodec` on `bitChainDg`.
- Gates: `cargo zk lean` (v4) PASS: source 821 modules; build `8fed864418e9`; NONVACUITY OK `8dd40c5c7152` (9 owned,
  typed witnesses); AXIOMS OK `e25ee4d8b7ca` (576 modules, 23,919 declarations, only the three allowed); J4
  `6a69a004718f`, J5 `200f59fc0e5f`. Name scan: 18 new declarations, 0 duplicates, base-name hits only the
  conventional `nonVacuity`/`nonVacuitySpec`.

## Sub-step 3: the zero-check (`Lib/ZeroCheck.lean`), with false-claim fixtures retrofitted to 2.1 and 2.2

- **`mleIOP`**: the evaluation point as a component (one round of `ℓ` squeezes, no message; claim: the table vanishes
  on the cube; state and check `mleSt`); per-round error **`mleErr |F| ℓ p = ℓ/|F|·(1 + p/2^128)^(2ℓ)`**; proof
  `mle_rbrWide`, unchanged.
- **`zeroCheckIOP`**: `mleIOP` on `R`'s cube values, then `sumcheckIOP` of `eq(τ, ·)·R` on the claim `0` at degree
  `d + 1`, by `IOPComponent.seq` with the hand-off `zeroCheck_hand` (`zc_handover`'s argument); claim: `R` vanishes on
  the cube; budget (`zeroCheckIOP_err_sum`, `zeroCheckIOP_budget_total`): **`mleErr |F| n p + n·sumcheckErr |F|
  (d + 1) p`**. It supersedes `FSComposeZeroCheck.lean`'s `fs_zerocheck_chain_sound` (on a vacuous `ChainEnc (PItem ..)`).
- Witness (`GF(4)`, `n = 1`, `d = 0`, `R = 0`): `ZeroCheck.nonVacuity`; `zeroCheck_fs_sound_fixture` applies
  `IOPComponent.fs_sound`.
- **False-claim fixtures** (coordinator, 2026-12-03): over `GF16 = GaloisField 2 4`, `p = 4` (over `GF(4)` the
  two-round sums reach `1`):
  - zero-check: `R = 1` (`gfZeroCheckF_false`); the zero messages are accepted at `τ = 0`, `r = 1`
    (`gfZeroCheckF_cheat`); `zeroCheck_fs_sound_false` applies `fs_sound` with that prover;
    `zeroCheck_false_bound_lt_one`: errors `≤ 4/16`, whole bound `≤ 6/16 < 1`.
  - 2.1 sumcheck: `f = 0`, claim `1` (`gfSumcheckF_false`); the message `(0, 1)` is accepted at a challenge `0`
    (`gfSumcheckF_cheat`); `sumcheck_fs_sound_false`; `sumcheck_false_bound_lt_one` (errors `≤ 2/16`).
  - 2.2 masked (`S = 1`) and extended (`C = 1`): `gfMaskedF_false`, `gfExtendedF_false`, the same cheat accepted
    (`gfMaskedF_cheat`, `gfExtendedF_cheat`), `masked_fs_sound_false`, `extended_fs_sound_false`, bounds `< 1`.
  - Shared numbers in `Lib/Sumcheck.lean`: `fp2Field_surjective`, `frac_bias_le`, `nfrac_bias_le`,
    `collBound_Dg_le`, `fs_bound_lt_one`, `interpEval_zero_node`; `natCast_div_le_div`, `one_add_pow_le` and
    `fp2_bias_pow_le_two` moved unchanged (same names, namespace `ZK60.Sound`) from `FSComposeBlock.lean`.
  - The fixtures show the cheat is accepted by the component's verifier on the transcript; acceptance through the
    chain under a specific oracle is not proved (the bound is over all oracles).
- Gates: `cargo zk lean` (v4) PASS: source 822 modules; build `c8240590105a` (the compile itself ran in the
  interrupted run's build step `6c631cc2785d`, which passed before the session drop); NONVACUITY OK `59542504ecd1` (10
  owned, typed witnesses); AXIOMS OK `cd7aa4e67a19` (577 modules, 23,989 declarations, only the three allowed); J4
  `c0be4ddb0ac1`, J5 `125889467a0c`. Name scan: 100 declarations in the three changed Lib files, 0 duplicates,
  base-name hits only the conventional `nonVacuity`/`nonVacuitySpec`.

## Sub-step 4: batching (`Lib/Batch.lean`)

- **`batchIOP`**: the batching round as a component: one round of `k` squeezes, no message; claim: every relation
  `R y i` vanishes everywhere; state and check `batchSt` (the combination with the derived coefficients vanishes);
  per-round error **`batchErr |F| k p = 1/|F|·(1 + p/2^128)^(2k)`**; proof `batch_rbrWide`, unchanged.
- **`batchedZeroCheckIOP`**: `batchIOP` (the coefficients `μ`) on the cube values of `k` relations of individual
  degree `≤ d`, then `zeroCheckIOP` on `Σ μ_i·R_i` (`bzRel`, `bzRel_deg` from `IndDegLE.wsum`), by `IOPComponent.seq`
  with the hand-off `batchedZeroCheck_hand`; claim: every relation vanishes on the cube; budget
  (`batchedZeroCheckIOP_budget_total`): **`batchErr |F| k p + (mleErr |F| n p + n·sumcheckErr |F| (d + 1) p)`**.
- Witness (`GF(4)`, `k = 2`, `n = 1`, `d = 0`, relations `0`): `Batch.nonVacuity`; `batch_fs_sound_fixture`,
  `batchedZeroCheck_fs_sound_fixture` apply `IOPComponent.fs_sound`.
- False-claim fixtures (`GF(16)`, the relations `0` and `1`): `gfBatchF_false`, `gfBZF_false`; a coefficient digest
  deriving `μ₁ = 0` makes the zero messages accepted (`gfBatchF_cheat`, `gfBZF_cheat`); `batch_fs_sound_false`,
  `batchedZeroCheck_fs_sound_false` apply `fs_sound`; `batch_false_bound_lt_one` (errors `≤ 2/16`),
  `batchedZeroCheck_false_bound_lt_one` (errors `≤ 6/16`).
- Gates: `cargo zk lean` (v4, through `gate.sh`) PASS: source 823 modules; build `18bad15183ef`; NONVACUITY OK
  `ee2ad8578fb7` (11 owned, typed witnesses); AXIOMS OK `aa087668dd33` (578 modules, 24,039 declarations, only the
  three allowed); J4 `00952cdfa20c`, J5 `0ab5e53f46fc`. Name scan: 40 declarations, 0 duplicates, base-name hits only
  `nonVacuity`/`nonVacuitySpec`.

## Sub-step 5: LogUp (`Lib/LogUp.lean`)

- **`logupIOP`**: LogUp's two rounds as a component (`(β, γ)` then `α`, no message; messages of any type read through
  `luForget`, so it composes on one transcript); claim: no looked-up tuple outside the table (`¬ luFalse`); state
  `luSt`; verifier: some helpers pass every relation and the sum claim (`luAccept`, the helpers being the final
  message); per-round error **`logupErr |F| N M p = (N + 2M − 1)/|F|·(1 + p/2^128)^4`** (`logupErr_eq`: `luEps`);
  proof `logup_rbrWide`, unchanged; budget `2·logupErr`.
- **`logup_fs_sound`**: Fiat–Shamir on any code chain through any codec, the helpers read as the final message
  (`acceptsW_mono`); it replaces `FSLogUp.lean`'s `fs_logup_chain_sound`, whose chain hypothesis is vacuous (D103).
- Witness (`GF(4)`, one lookup of the zero tuple in the table `{0}`, multiplicity `1`): at an `α` digest deriving `1`
  the helpers `1, 1` pass (`LogUp.nonVacuity`); `logup_fs_sound_fixture` applies `logup_fs_sound`.
- False-claim fixture (`GF(16)`, `p = 4`; over `GF(4)` two rounds of `2/4·(1 + p/2^128)^4` exceed `1`): the lookup
  `(1, 0, 0, 0)` is not in `{0}` (`gfLogUpF_false`); with multiplicity `0`, an `α` digest deriving the table value `0`
  lets the helpers `1, 1` pass (`gfLogUpF_cheat`, the zero-multiplicity pole); `logup_fs_sound_false`;
  `logup_false_bound_lt_one` (errors `≤ 8/16`).
- Committed as `e62ccb70f` before its gate (HOLD for the history rewrite). Gate afterwards, unchanged source: `cargo zk
  lean` (v4, `gate.sh`) PASS: source 824 modules; build `38d809baa6bf`; NONVACUITY OK `5f3df03a5cd7` (12 owned, typed
  witnesses); AXIOMS OK `6af2013f9b0a` (579 modules, 24,083 declarations, only the three allowed); J4 `e9f663b75517`,
  J5 `52e80b17c82e`. Name scan: 33 declarations, 0 duplicates, base-name hits only `nonVacuity`/`nonVacuitySpec`.

## Sub-step 6: the regular opening and `M` (`Lib/Opening.lean`, `Lib/MaskOpening.lean`)

- **`openingIOP`**: the regular opening's two rounds (`(λ, ρ)` by `lrCode`, then the clear vectors and the indices by
  `idxCode`) for any injective linear code with minimum distance `d`, `2e < d` and a correlated-agreement count `A`;
  claim `GroupsGood`; state `opSt`; verifier: `verify_zk_tagged`'s checks on the named matrix at full length (the
  Merkle layer is the column commitment's); per-round error **`openErr |E| A w0 N e Q p = max(A/|E|·(1 + p/2^128)^(2·w0),
  ((N − (e + 1))/N)^Q)`** (`opening_rbrWide_code`, from `opening_rbrWide` unchanged).
- **`openingThirdIOP`** (δ/3): Reed–Solomon, `3e + K + 1 ≤ 2^h`, `A = e + 1` (`caOn_third`); **`openingHalfIOP`**
  (δ/2): `2e + K + 1 ≤ 2^h`, `A = 2^h` (`caOn_rsCode`).
- **`maskIOP`**: `M`'s three rounds (`θ`, then `q'` and `r`, then `prox` and `J`), messages decoded by any `g`; claim
  `MGood`; state `maskStCode`; verifier `MFinal`; per-round error **`maskErr |F| k e w1 N Q dd p = max(k/|F|·(1 +
  p/2^128)², (e + 1)/(|F| − 1)·(1 + p/2^128)^(2·w1), ((N − (e + 1))/N)^Q, ((e + dd)/N)^Q)`** (`mask_rbrWide_lib`, from
  `mask_rbrWide_code` unchanged).
- Witnesses: the constant code (Reed–Solomon of degree `0` on two points, `constEnc_range`), one zero row, one claim:
  `Opening.nonVacuity` (`GF(4)`), `opening_fs_sound_fixture`; `M` on zero data with value `0`:
  `MaskOpening.nonVacuity` (`GF(16)`, `m = 1`, `ω = 1`).
- False-claim fixtures (`GF(16)`, `p = 4`, four column queries): the zero row claimed to have value `1`
  (`gfOpenF_false`), accepted when both `(λ, ρ)` digests derive `0` (`gfOpenThirdF_cheat`); bounds `< 1` at δ/3
  (`4/16`) and δ/2 (`8/16`); `M` with value `1`: residual `X ≠ 0` (`gfMaskF_false`), accepted at `θ = 0`
  (`gfMaskF_cheat`), bound `< 1` (three rounds `≤ 3/16`).
- Gates: `cargo zk lean` (v4, `gate.sh op1`) PASS: source 826 modules; build `77040cf36a90`; NONVACUITY OK
  `85b1f9b8a80b` (14 owned, typed witnesses); AXIOMS OK `0bb147eeed67` (581 modules, 24,161 declarations, only the
  three allowed); J4 `1198ae6ff7e4`, J5 `ceaf1522b5b1`. Name scan: 68 declarations, 0 duplicates, base-name hits only
  `nonVacuity`/`nonVacuitySpec`.

## Sub-step 7: the salted Merkle column commitment (`Lib/MerkleCommit.lean`)

- **`merkleColCommit`**: a `CommitComponent` for `N` salted columns under any hash `H` (the code's `blake3H` or
  another): `commit` hashes the salted leaves up `h` levels (`colTreeRoot`); `verify` is the executable
  `verifyColumn`, `accepts` its model (`verifyColumn_iff`); the failure event is the binding break under the random
  oracle on `QB L` for any adversary of the parameter type `MBindAdv` (`mBindFail`), bounded by
  **`merkleErr q h = collBound (q + 2(h + 2)) Dig`** (`exec_merkle_binding`, unchanged); hiding: the opening's view
  (the opened columns and their salts) depends on the message only through the opened columns (the zero shift).
  **Not claimed:** that the root and the paths hide the unopened columns (a random-oracle statement, not a coin
  shift).
- Witness (two columns, `h = 1`, any hash, `blake3H` in the fixture): the honest opening passes the executable check
  (`merkle_honest_accepts`, `MerkleCommit.nonVacuity`); a wrong root is refused (`merkle_rejects`).
- Failure fixture: an adversary outputting two different columns (`colA_ne_colB`) at one position;
  `merkle_fail_fixture` applies `fail_le`; `merkle_fail_bound_lt_one`: `collBound 6 Dig = 15/2^256`.

## Sub-step 8: the transcript chain through the codec (`Lib/Transcript.lean`)

- **`FSChannel Stmt Msg Q D`**: the chain's item type, the codec's counter bound, the codec (`PCodec`) and the chain
  (`ChainEnc`); **`IOPComponent.fs_sound_ch`**: `fs_sound` on a channel.
- **`ChainEnc.card_lt`** (D103's size check, once for every chain): on a finite oracle domain `|D × It| < |Q|` (the
  start and the injective links); the code's channels are constructed terms (`chainEncB`), so they exist.
- Channels: `smallChannel X M` (`finCodec` on `bitChainDg`, `QB 64`) and `bytesChannel` (`jBytesCodec` on
  `jBytesChain`, `QB 2^20`, the code's statement and message sizes).
- Witness: the honest one-round run through `smallChannel Unit Unit` is accepted under the constant oracle (its chain
  reads back as one whole round): `Transcript.nonVacuity`.
- False-claim fixtures: `channel_fs_sound_false` (the false sumcheck claim through `smallChannel`, bound `< 1` by
  `sumcheck_false_bound_lt_one`); `bytes_fs_sound_false` (a non-empty `32`-byte statement claimed empty, through
  `bytesChannel`) with `bytes_false_bound_lt_one`.

## Sub-step 9: the refusal classes (`Lib/Refusal.lean`)

- **`RefusalClass Dt K Ch`**: a refusal predicate on data and challenges (`α`, then the rest), its `RefusalKind`, and
  its shape: "`α` in the public part or in the data's part", the data's part of at most `N` values (`0` for a
  challenge-only class, `dataPart_empty`).
- **`RefusalClass.law_eq`** (classes A, C, D, `HidingRefusal.lean`'s `attempt_law_eq`): a challenge-only refusal with
  views of one law at every challenge value gives attempts of one law for any two data.
- **`RefusalClass.prob_le`** (class E, `logup_attempt_prob_le`): two data move every event of the attempt by at most
  **`refusalErr N N |K| = (N + N)/|K|`** (D103).
- Witnesses over `GF(16)`: the zero-draw refusal (challenge-only, `zeroDraw_law_eq`); the dictionary refusal
  (data-dependent, `N = 1`): `dictRefusal_prob_le` applies `prob_le`, `dictRefusal_err_lt_one` (`2/16`), and the
  refusal happens and differs between the two data (`dictRefusal_happens`, `dictRefusal_differs`).
  `Refusal.nonVacuity`: an attempt at a challenge outside both classes is served.
- Gates for sub-steps 7 to 9, one run (coordinator, 2026-12-04): `cargo zk lean` (v4, `gate.sh mtr1`) PASS: source 829
  modules; build `2b2132ed29a6`; NONVACUITY OK `9a4f5784e3bf` (17 owned, typed witnesses); AXIOMS OK `1da3b39d2c67` (584
  modules, 24,269 declarations, only the three allowed); J4 `df3fd73d9b6d`, J5 `1ec7b579a9e7`. Name scan: 61
  declarations, 0 duplicates (two Merkle helpers renamed `colTreeRoot`, `colSaltedLeaves` to keep base names unique).
