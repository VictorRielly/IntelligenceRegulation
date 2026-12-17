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

## Final opening-site packet

The seven additional modules implement the complete assigned opening-site
models. The combined c27 probe PASSED (guard `034a393b18bf`, child exit 0,
4 seconds, peak 4.30 GiB), with all four final declarations depending only
on `propext`, `Classical.choice`, and `Quot.sound`. All seven concrete
non-vacuity witnesses also checked. The full gate PASSED; its receipt is below.

`AstOpenSite.inC0SiteOk`, `outC0SiteOk`, `inC1SiteOk`, and `outC1SiteOk`
return an existential original `SiteAtJ.SiteOkS` model at the actual
`dInstS`, `dT0R`, and `dSampleS`. The kind-1 bounds are respectively
`idx.val < 32772` and `idx.val < 24002`; kind 0 covers every endpoint
index. The only additional public pins are
`(startMsg cfg.domain).length != 47` and `cfg.key.isSome = true`.
There is no claim-count, custody, freshness or opening-model premise.
These are exactly the opening families requested by `OpeningSitesS`
in the completeness assembly's reviewed checkpoint.

The opening anchor replays the accepted cursor and exact mask/A/H checks,
retaining the same early-refusal behavior as each extractor. A finite
budget guard yields a uniform 942,928-query anchor; honest deployed data
and the accepted cursor prove that this guard always passes on the
relevant run. The selector contributes at most 32,771 draws. `siteS`
composes these with the existing state/root models and supplies the
original four SiteOkS fields, including total queries below `2^64`.
Line and zero bad sets depend only on retained context and prior draws.

The native/shared extractor identities hold at general endpoint data.
Accepted-cursor bounds discharge all eight variable draw-count formulas
internally. The final module constructs `OpeningPremisesAt admRunS`,
checks the admitted token, and rejects the out-of-vocabulary token and
the forbidden 47-byte start-message domain as failure controls.

Development checks c11-c26 include failed intermediate drafts; none is
reported as a whole-file PASS. The expensive kernel comparisons were
removed by explicit endpoint-choice reductions and single-sided layout
lemmas. Only confirmed own Lean children were gracefully interrupted;
no guard or other lane's process was signalled. The final new modules
check at recursion limit 512 and heartbeat limit 200,000.

The full gate is complete. The exact sources are committed with this
record; root imports are committed separately. Coordinator review and
completeness integration remain with their assigned owners.
No final seal or production-readiness claim is made here.

## Full helper gate

`astra-open-g2`: PASS. Output SHA-256 `8655bc3b600ae050c144ef78d4e9327f02bbd69f5ecfba261268473f5cebf1e5`.

Exact gated source hashes:

- `AstOpenClaims.lean`: `26d4a8ee08d275e9a409ef76ca22c1cc65da1b817a48b82074f6d19893fd6691`
- `AstOpenData.lean`: `e70e029952ccbd5e647ee76413c9a3d99e3ec29179a6c9189517d8a1eaa34b41`
- `AstOpenPhase.lean`: `839bfb838e395cd971bd7e94cc5726b9b9c9c5b9becd5220605904328915228e`
- `AstOpenPrefix.lean`: `8ec1465be21e8eb996ad899ff8587ad9942640e828a6745591948a4ebd7a44e7`
- `AstOpenShared.lean`: `165fce693102ef1b97fdbfd90115a7ae1d867b91b9d378f66c07bb2a4f77b94a`
- `AstOpenTrees.lean`: `67be9b7499d3f31cfde075bbf9bf02cd80d3d2b0d296cbfdc9d70c676ffb313e`


## Final source hashes

- `AstOpenAt.lean`: `bcf6c03bc0a8bbb895f12a04d0f80496eca7eb219f9b5b2dabeb3bb58bfe7eac`
- `AstOpenAnchor.lean`: `6c1a6a2303334cc0e00da1e40a4d87138f7dfcde5f9ced18e6429370f2b515e6`
- `AstOpenS.lean`: `43d005878194ff897ed50e4c6f36a95804f4706016b5ffa18eb8a80756cfd181`
- `AstOpenSelect.lean`: `165db231437dae941cfefe72e6a02860ae798f8a49c2c610129a274daa79f26a`
- `AstOpenExtract.lean`: `c0cf078308ceae4880c1b53eb57d0600d0d80d9999e5bfda2c62ce9f1820335f`
- `AstOpenZero.lean`: `8e4ae1fac328e2d69d6ee844e1db871329e1d156ceaa351b568b092af8fa4634`
- `AstOpenSite.lean`: `c6700ac3c8dedc51c5ddab9d62e6e21a9648d0ab3f98d5ce7af1518d12bc2a36`

## Final full gate

`astra-open-g3`: PASS. Output SHA-256
`ccc8dc2f973b263ecb5d143816b5f2c49e394bef658afa1615e54ae461039f40`.

- 1,878 source modules; no Lean placeholders.
- All seven new modules built separately, followed by the root module.
- 1,061 owned typed non-vacuity witnesses passed.
- Main axiom audit: 1,794 modules, 59,003 declarations, only
  `propext`, `Classical.choice`, and `Quot.sound`.
- The separate J4/J5 corpus declaration audits passed (64 and 140 declarations).
- Two raw W16 inputs were absent; their data-dependent checks were
  explicitly skipped, not reported as passing.
- All thirteen owned Lean files and the root file match the pre-gate
  source manifest. No Lean source changed after the gate.

The final site statements require only the public pins already provided
by the reviewed completeness assembly. This delivery closes the assigned
opening-model proof work. It does not claim integration of the final
completeness theorem, soundness, privacy, or a production seal.
