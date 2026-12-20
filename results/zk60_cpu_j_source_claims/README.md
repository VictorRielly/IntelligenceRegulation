# CPU J v2 source claim preparation

`ClaimSource.native_installed_source_refines` compares source preparation on the native slot accumulator with the source input read by `towerStepR`. Both split off the final H balance. The verified adapter preserves the A and H claim order, the dyadic term order within each claim, the coefficients and point suffixes, and the two point-free compact mask terms per evaluation site. The result includes 111 A claims and 45 H claims including the balance. The correspondence covers acceptance and refusal.

`ClaimSource.installed_prepared_source` relates the accepted output to the source consumed by `ClaimBind.native_installed_claim_bind`. It establishes both schedule audits and all fields of `InstalledClaimInputs`. The raw input reserve is `preparedTermBudget`. It charges the length of each original part list at the corresponding message width, two additional terms for each evaluation site, and the H message width per original balance part. For the installed 64-bit verifier, `ClaimSource.installed_source_budget_from_slots` derives the reserve from the accepted 23-slot loop. The symbolic definitions generate at most two slices per private table, and each site appends two mask parts. The exact A/H census and 88-part LogUp balance give a conservative upper bound of 27,468,497,206 entries. Its architecture premise is `System.Platform.numBits = 64`. `ClaimSource.native_source_from_installed_slots` uses this bound for the extracted source result. The enclosing verifier supplies the representation of the slot accumulator and its trailing balance.

The extracted Rust adapter takes the slot accumulator's owned claim representation. A native `ZPart` maps its slice offset and log to the adapter part's offset and log size, with the same coefficient and point. The installed layouts use legacy log 14, packed log 20, 2,280 A data rows, and 2,516 H data rows. The following source operations determine the adapter's observable behavior.

| Pinned production operation | Serial adapter operation |
| --- | --- |
| `SourceSchedule::eval_claims` | Select the final two parts, derive their site ordinal, and check the common data point and mask geometry. |
| `Layout::eval_claims` and its dyadic splitter | Mark each ordinal once, expand the data parts in order, and append the compact real and imaginary terms. |
| `SourceClaims::new` and `Layout::data_claim` | Check the zero-valued, point-free balance, preserve the ordered A/H values, and append the final H sum. |

The production fixture calls `SourceClaims::new` with the same installed inputs and observations as the adapter fixture. It covers a cube crossing a packed row, a nonzero extension-field mask, the consecutive compact terms, ordered values, the H balance, and the duplicate-site and pointed-balance refusals. The formal observation projects typed refusals to `none`.

## Replay

Run on Apple silicon with the pinned D102 tools, an already built formal tree, and Cargo's cached registry.

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL OFFLINE_CARGO_HOME
```

The replay stages its pinned inputs, runs four adapter fixtures and the matching production fixture, checks the generated Lean hashes, and checks the proof modules and axiom reports under the shared resource guard. It also re-extracts two changed adapter versions. Writing both mask terms to the same lane must fail the site-builder proof. Substituting the real coefficient for the imaginary coefficient must fail the mask-coefficient proof.
