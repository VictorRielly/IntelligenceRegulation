# Prefix collision sites for completeness

The completed-slot collision extractors wait for all slot checks, including extension challenges after the named collision round. A later refusal can remove an already reached prefix. The corrected family reads only through the named sumcheck round and retains the earlier collision value as the same singleton bad set.

This delivery implements the accepted prefix replacement for the 9 IN-C and 130 OUT-C sites. It does not assemble the final deployed completeness theorem; the J8 assembly consumes this family together with its other site models.

## Interfaces

- `SolCollCoreJ.inPrefixAtR` / `outPrefixAtR`: prefix pairs at the existing cursor, parameterized by the leaf rule.
- `inPrefixAtR_of_old` / `outPrefixAtR_of_old`: every old named pair remains the identical new pair.
- `prefixSiteCR`, `prefixSiteCR_fires`, `prefixSiteCR_bound`: every old firing remains at its original cursor, kind and index; the original `cursorSiteCounts` and per-kind costs are retained.
- `named_state_prepared`: the owner's prepared source equals the sample's source, derived from reachability, the keyed start and joint coins. No custody premise is added at S.
- `SolCollCoverJ.prefixCoverRC`: the refusal cover with the same reserved site, event counts and `j8SiteTerm` values.
- `prefixCtx_card` / `prefixCtx_hit`: the original cardinality and firing-to-hit arguments for the replacement context.
- `SolCollSiteJ.SiteOkPrefixS`: the four original model obligations at S's actual salted `dInstS`, `dT0R`, `dSampleS`: run equality, discipline from counter zero under `cfg.key`, transcript key, and fewer than `2^64` queries.
- `inDesignatedSiteOk` / `outDesignatedSiteOk`: those obligations for all designated indices, indexed by `Fin 9` / `Fin 130`, from the existing public domain/key pins.
- `siteOkPrefix_noncollision`: existing `SiteAtJ.SiteOkS` models transfer outside collision indices. The original `SiteOkS` is tied to the old family, so the final assembly must use the prefix family.
- `prefixSqueezeFresh_of_siteOk`: one proved model per site gives the unchanged `ReprogInvariant` with the empty exception event. No exception event is widened.

## Validation

The closed `prefixBeforeLaterRefusal_fixture` names the first-round prefix while the completed prover refuses a later extension challenge. The failure control asks for an out-of-range prefix. Every module exports the resulting nontrivial non-vacuity witness.

The combined focused check `ssc-c6` passed: guard `fda7287acee8`, child exit 0, 16 seconds, peak RSS 4.29 GiB. All 13 printed delivery interfaces use only `propext`, `Classical.choice`, `Quot.sound` (or a subset).

Full gate `ssc-g1`: **PASSED**. NONVACUITY: 1,051 owned typed witnesses. AXIOMS: 1,784 modules / 58,809 declarations, only `propext`, `Classical.choice`, `Quot.sound`. The separate corpus checks also passed (64 and 140 declarations). The standard lane wrapper skipped only its advisory stage.

Gate output SHA-256: `3a99a8276fd827f29da9f041e51c31b7812ecbe171d237964543fbbda9a77f8e`.

Gated source SHA-256 values:


The source and root import commits use this same full gate. No Lean source was edited between the gate and either commit. No push or integration into another lane was performed.

## Remaining integration

J8 must use `prefixCoverRC` / the prefix context in its completeness restatement, transfer its existing noncollision models, add the separately owned opening-site models, and instantiate `prefixSqueezeFresh_of_siteOk`. The total-count and per-kind bounds are preserved; this delivery does not introduce a new probability constant or change the `2^-40` completeness target.

- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCollCoreJ.lean`: `8d4d0332a31e1c193dea2c784c2b7e860a9174dc0615dd8e557d48e0d1877d28`

- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCollCoverJ.lean`: `b046f59bec5ad75cce9f0080d2c40dd3ac4f15994e378549e335096d54dc64f2`

- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCollSiteJ.lean`: `9675caaedd49e2e0927bdbd0cc4ccf039a54eb39c93e55401bedbd40593950da`

- `formal/ZK60Formal.lean`: `5f962830431a712c0f26e0e620b85c5a127e10feb79c2228cfba090de94081f0`
