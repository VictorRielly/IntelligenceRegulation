# Opening-site anchors at the salted deployed protocol

Base: `claude/seal-j8` at `0704157a03dce4f341509289ba7a9a8d731f040d`.
Branch: `astra/seal-open`. Check/gate prefix: `astra-open-`.

The assigned result is a `SiteAtJ.SiteOkS` model for all IN-C and OUT-C
opening sites: kind 0, IN-C kind 1 indices below 32772, and OUT-C kind 1
indices below 24002. Collision indices remain with the collision lane.
Its `siteOkPrefix_noncollision` transfer can consume these existing-family
models without changing the opening extractors.

Each model must run to `pairE` at the actual `dInstS`, `dT0R`, and
`dSampleS`; be disciplined from counter zero under `cfg.key`; preserve
that key; and ask fewer than `2^64` queries. The bad-set function must
depend only on the retained context and preceding drawn values. The
completeness bound remains unchanged.

## Helper checkpoint

The six-module helper checkpoint PASSED the full `astra-open-g2` gate.
The first gate stopped at an omitted explicit FreshBlkJ import in
AstOpenTrees; the second gate includes that correction. All six modules
build separately. Source, qualified names, non-vacuity, axioms and the
available corpus checks passed. Two raw W16 inputs were absent and their
corpus checks were reported skipped, not passed.
No final `SiteOkS` result is claimed by this checkpoint.

- `AstOpenClaims`: accepted slot/cursor claim-count chain, with IN-C A/H
  counts at most 8/9 and OUT-C counts at most 39/40 (including H LogUp).
  The concrete slot fixture accepts one private table and refuses a
  mismatched declared count.
- `AstOpenPrefix`: mask and PCS prover/check replay, run equations,
  key preservation, counter discipline and query bounds.
- `AstOpenTrees`: includes the actual salted Merkle trees in those
  prefixes; tree keys are distinct from the run key.
- `AstOpenPhase`: mask-only, mask/A and mask/A/H prefixes. `phaseOC_run`,
  `phaseOC_key`, `disc_phaseOC`, and `phaseOC_bounded` cover all three;
  the complete prefix costs at most 120,000 queries when `Data.fits`.
- `AstOpenData`: constructs IN-C/OUT-C phase data at their rule-lr
  records; `inData_fits`/`outData_fits` discharge the generic bounds from
  the honest sample and accepted cursor. Proximity counts are 39/74
  and 74/36, respectively.
- `AstOpenShared`: removes repeated pure state/cursor reads from all
  five opening extractors, preserving every preceding opening check.

Check evidence: c4 (66976a3256a2) checked claims and base prefixes;
c8 (119fb2653d52) checked the complete phase run/key/discipline/budget;
c9 checked all five shared-extractor lemmas; c10 checked endpoint
fits/proximity and the at-cursor draw bounds. c9/c10 were development
bundles and had errors in other, subsequently corrected or still
uninstalled declarations; they are not full PASS claims. Core inspected
axioms are only propext, Classical.choice and Quot.sound. The earlier
failed c1/c2/c3/c5/c6/c7 checks are superseded development attempts.

The independent B1DepFS review also completed: exact source hash
`a4514df64cb1eaab4e9c29e696172595350abf48d0a423d27181c7cc3046cebd`,
independent guard `f88f107203e8` exit 0. The adaptive dependency
foundation preserves the original conditional deployed conclusion and
error arithmetic. This does not construct the actual privacy witness.

## Remaining work

1. Commit the exact gated six-module helper checkpoint (root imports are deferred to the final site packet).
2. Compose the cursor, mask, A, and H prefixes at IN-C/OUT-C's actual
   deployed tables. Prove the run equations against the current opening
   extractors, including repeated-state/cursor reads in their definitions.
3. Construct all assigned `SiteOkS` instances through `siteS`, using the
   claim bounds for the eight variable draw-count formulas and preserving
   the existing constant/line bad sets.
4. Run the full gate, commit the exact sources and this record, then make
   the root-import commit separately. Report interfaces and gate hashes
   for the coordinator and completeness assembly.

No completed opening-site theorem or final seal is claimed by this record.

## Full helper gate

`astra-open-g2`: PASS. Output SHA-256 `8655bc3b600ae050c144ef78d4e9327f02bbd69f5ecfba261268473f5cebf1e5`.

Exact gated source hashes:

- `AstOpenClaims.lean`: `26d4a8ee08d275e9a409ef76ca22c1cc65da1b817a48b82074f6d19893fd6691`
- `AstOpenData.lean`: `e70e029952ccbd5e647ee76413c9a3d99e3ec29179a6c9189517d8a1eaa34b41`
- `AstOpenPhase.lean`: `839bfb838e395cd971bd7e94cc5726b9b9c9c5b9becd5220605904328915228e`
- `AstOpenPrefix.lean`: `8ec1465be21e8eb996ad899ff8587ad9942640e828a6745591948a4ebd7a44e7`
- `AstOpenShared.lean`: `165fce693102ef1b97fdbfd90115a7ae1d867b91b9d378f66c07bb2a4f77b94a`
- `AstOpenTrees.lean`: `67be9b7499d3f31cfde075bbf9bf02cd80d3d2b0d296cbfdc9d70c676ffb313e`

The uninstalled AstOpenAt, AstOpenAnchor, AstOpenS and AstOpenSelect drafts
remain outside this gated checkpoint. Their next combined check is c11.
No completed opening-site theorem or final seal is claimed.
