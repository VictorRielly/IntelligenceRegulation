# SV completeness through the prefix family

The previous completeness statement required freshness of the completed-slot collision extractors. The corrected collision family names the transcript before the target challenge. This assembly uses its refusal cover and contexts, combines every available site model, and derives the same verdict-checked SV completeness conclusion.

## Exact final interface

`SolCompSVJ.jDeployedSV_completePrefixJ` concludes:

```lean
Complete (classifyModelP R)
  (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget
```

Here `εcTarget = (2⁻¹ : ℝ≥0∞)^40`, the unchanged D63 completeness error. The remaining premises are:

- PUBLIC: the run validity and shape (`hRValid`, `hR`, `hWeights`, `hIn`, `hOut`), query-domain bound `hL20`, configuration pins `JConfigPinsS R cfg`, and the domain-message pin `(startMsg cfg.domain).length ≠ 47`. The key pin is derived from `JConfigPinsS.keySome`.
- TEMPORARY OPENING DELIVERY: the explicitly authorized named `SolCompSitesJ.OpeningSitesS` parameter. It asks for the original four-obligation `SiteAtJ.SiteOkS` model only at active IN-C / OUT-C opening indices: kind 0, IN-C kind 1 below 32772, and OUT-C kind 1 below 24002, at every admissible token/verdict and S's actual objects. It excludes all collision and padding indices.

No completed-slot freshness premise, generic honest-sample assumption, widened collision exception, or changed error constant remains. The named opening input is not claimed constructed in this checkpoint; its owner is delivering the opening models separately.

## Proof route

`SolCompSitesJ.allSites` splits every cursor and every kind. Existing gated models provide the noncollision branches, transferred by `siteOkPrefix_noncollision`; padding and empty cursor/kind cases are handled without an opening assumption. The 9/130 collision branches use the approved prefix models. `allFresh` assembles the original `ReprogInvariant` with `Coll = False` at `prefixDeployedCtx`.

`SolCompBoundJ.refusal_hits_prefix` uses `prefixCoverRC`, the actual honest sample, the reachability invariants and the existing deterministic sample facts. The generic receipt independence argument transfers to the corrected cover. The cardinality/freshness union bound retains the original cursor counts, per-kind terms and `site_budget_le`. `nonrefusal_prefix_le_eps` gives refusal at most `εcTarget`.

The final theorem uses the existing SV honest-acceptance adapter. `jDeployedSV_complete_adm` specializes it to `DeployedV2Inst.jDeployedConfigS admRunS`, still with the explicitly named temporary opening input.

## Satisfiability and non-vacuity

`PublicPremisesAtS` lists every public run/configuration/domain premise. `publicPremises_adm` constructs all of them at the actual deployed configuration and `admRunS`; `deployedDomainPin` uses the proved 86-byte start-message length. The admitted token `admTokS` has verdict 0 and the out-of-vocabulary control is refused.

The bound module re-exports the generic hit fixture: its event has strictly positive probability and evaluated bound `1/2 < 1`. The final module combines those facts, the native `εcTarget < 1`, all concrete public premises, and the forbidden 35-byte domain control. The site-table fixture retains an actual opening index while excluding the first IN-C/OUT-C collision indices.

## Validation

The focused combined check `ssc-c9` accepted the all-sites, prefix-cover probability and final SV theorems. All eight printed core/final/witness declarations used only `propext`, `Classical.choice`, `Quot.sound`. Its only error was the table fixture's missing explicit unfolding, corrected before the full gate.

Full gate `ssc-g2`: **PASSED**. NONVACUITY: 1,054 owned typed witnesses. AXIOMS: 1,787 modules / 58,840 declarations, only `propext`, `Classical.choice`, `Quot.sound`. The separate corpus declaration checks passed (64 and 140 declarations); archived corpus data fixtures were absent in the isolated checkout and skipped by the standard wrapper. The wrapper also skipped its advisory stage.

Gate output SHA-256: `fa97d4f61116aa4358be2e3143b2ec5a17d4a7620b84a7aab37d8a11be7ba864`.

All seven new/previous collision sources and root hashes were unchanged after the gate. Source manifest:

- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCompSitesJ.lean`: `0ac9b51d272ef3a2a85b3e6b405b58521d257c0f8dfeb172bae2ef6e94f6fd53`
- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCompBoundJ.lean`: `45659b6123a847b6b655479e59695ab57b5cb5d13ce6ee20e9dc2e504362a471`
- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCompSVJ.lean`: `950a7d43a0eddbc5f67042d70a5791987d50518053a4196af8144f5c9205668e`
- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCollCoreJ.lean`: `8d4d0332a31e1c193dea2c784c2b7e860a9174dc0615dd8e557d48e0d1877d28`
- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCollCoverJ.lean`: `b046f59bec5ad75cce9f0080d2c40dd3ac4f15994e378549e335096d54dc64f2`
- `formal/ZK60Formal/Lib/SegmentRun/JHonest/SolCollSiteJ.lean`: `9675caaedd49e2e0927bdbd0cc4ccf039a54eb39c93e55401bedbd40593950da`
- `formal/ZK60Formal.lean`: `aa9ab5eff5a42bbaf2cb8c5773c2a943ee53eff6c7da55c8c67eb2eb7c908c64`

No Lean source was edited between the full gate and either the proof or separate root-import commit. No push or other-lane merge was performed.

## Remaining work

Replace the named opening input with the separately gated opening models when delivered, then expose completeness with public premises alone. Until then this is **COMPLETENESS AT SV DONE (modulo opening sites)**. It does not assert final production readiness or zero knowledge.

## Final opening integration and closed completeness

This supersedes the preceding remaining-work paragraph. The gated opening packet was merged from `astra/seal-open` (helper `d87182047`, proof `ac72f38fa`, root `071834823`), with the root-import conflict resolved by keeping both import sets. The isolated merge is `26ae2ee1d`; no producer file changed.

NEW `SolCompClosedJ.openingSites` constructs the entire named `OpeningSitesS` input for every token, accepted verdict, cursor, kind and active index. It selects the four original `SiteAtJ.SiteOkS` models, retaining IN kind-1 indices below 32772 and OUT kind-1 indices below 24002. The only inputs are the existing public domain and key pins.

`SolCompClosedJ.jDeployedSV_complete` proves:

```text
R.Valid -> JConfigPinsS R cfg -> (startMsg cfg.domain).length != 47 ->
Complete (classifyModelP R) (jDeployedShieldProtocolSV ... cfg dBase rJ tJ rB tB) epsilon_cTarget
```

There is no opening model, freshness, custody, honest-sample, arbitrary invariant or other conclusion-carrying premise. The target remains the existing `epsilon_cTarget = 2^-40`. `jDeployedSV_complete_adm` constructs all public premises at the actual deployed configuration and the admitted run, for every draw and rung choice, with no further hypothesis. Its module witness includes that complete conclusion, all public facts, a nonempty admissible token, the refused out-of-vocabulary token, a forbidden-domain control, positive hit mass, and a strict evaluated bound below one.

Validation: focused `ssc-c8` PASS (guard `9e12c9c0b6b8`, child 0, 3 seconds, 4.21 GiB). Full `ssc-g3` PASS: 1,068 typed non-vacuity witnesses; AXIOMS 1,801 modules / 59,130 declarations, only `propext`, `Classical.choice`, `Quot.sound`. Separate corpus declaration audits passed (64 / 140 declarations). Two archived raw corpus inputs were absent and explicitly skipped; the standard advisory opt-out applied.

Gate output SHA-256: `8b18f5cad5d403d4936366526d95091a7d2bfbf2222656c273d9df5045ed4953`.
Closure source SHA-256: `7d70d870ea924535d9bd6bfce36ae87582603f6c0952644d0fc181fff63fdc20`.
All 21 tracked producer/consumer Lean and root hashes remained unchanged through the gate and commits. No Lean edits occurred after the gate. Proof and root imports are committed separately. No push or downstream branch mutation.

Status: COMPLETENESS AT SV CLOSED with public premises only, and a premise-free concrete admitted specialization. Coordinator review and downstream integration remain. Soundness and privacy obligations remain with their assigned lanes; this does not assert production readiness.
