# D113 (2): the header pin covers every production request header

Ruling: Victor's D113 (2) ("Cover all headers"), see `docs/zkmatrix-poc/ZK60_DECISIONS.md` rows D112 and D113.
Branch `claude/d113-hdr`, base `claude/seal-batch` @ `263f406ea`. Not pushed.

## 1. The change

The final seal `SolB1DSeal.jDeployedSUV_productionReadyL15` takes the premise `hp : JHdrPinS cfg.hw`
(`JRunSoundClosure/FarDepSJ.lean`). Only its body changed; its name, its type and every statement that mentions it
are unchanged.

Old (exact bytes: every request header is the ONE exported header, moderate-sexual, `n = 55`, one chunk):

```lean
def JHdrPinS (hw : Hdr → ClsHdrW) : Prop :=
  ∀ h, (hw h).shape = jHdrShapeBytes ∧ (hw h).params = jHdrParamsBytes ∧ (hw h).chunk = jHdrChunkBytes
```

New (upper bounds at the generated header-family maxima, `88`, `2,472`, `56`):

```lean
def JHdrPinS (hw : Hdr → ClsHdrW) : Prop :=
  ∀ h, (hw h).shape.length ≤ jHdrFamShapeLenMax ∧ (hw h).params.length ≤ jHdrFamParamsLenMax
    ∧ (hw h).chunk.length ≤ jHdrFamChunkLenMax
```

Why upper bounds only: every place that takes the pin apart uses it only to bound lengths (section 3). No consumer
needs the exact bytes, a lower bound or an exact length, so no parse-separation or injectivity argument rests on the
pin. The old pin implies the new one (`FarDepSJ.pinS_of_exported`), so the seal's premise is weaker and the theorem
stronger. A single bound on the sum of the three lengths would be weaker still; the per-word form was kept because
each bound is one generated family constant.

## 2. Files

| file | change | why |
|---|---|---|
| `JRunSoundClosure/FarDepSJ.lean` | `JHdrPinS` body and docstring; new `hdrFamMaxS`, `pinLensS`, `pinS_of_exported`; `hhf_of_pinS` proof (`pinLensS` + `omega`); open line gains the three `jHdrFam*Max` names; three docstrings | the definition; `hhf_of_pinS` took the old equalities apart |
| `JRunSoundClosure/NoTrP.lean` | `hhdrS` proof: `pinLensS` + `omega` in place of `rw [h, l]`; two docstrings | took the old equalities apart |
| `JPrivacy/ZkSAsm.lean` | `hfitS` proof: `pinLensS` + `omega`; docstring numbers (`2,764`) | took the old equalities apart |
| `JRunSoundClosure/SWSdP.lean` | `hpS_deployed` proof: `refine ⟨FarDepSJ.pinS_of_exported _ fun h => ?_, ..⟩` (statement unchanged) | proved the old body at the deployed configuration |
| `JRunSoundClosure/SolPosFinalS.lean` | `positionPremises_atS` proof: the same one-line `pinS_of_exported` step (statement unchanged) | proved the old body at the deployed configuration (its build broke; not a `SolB1D*` file) |
| `JRunSoundClosure/HdrFamS.lean` | NEW (263 lines) | the family theorem and its non-vacuity |
| `formal/ZK60Formal.lean` | root import of `HdrFamS` (separate commit) | |

No `SolB1D*` file was edited, and none broke. No statement other than `JHdrPinS`'s body changed.

## 3. The consumers and what they need

A grep of every use of `JHdrPinS`, of `hdrLensS`, of `hhf_of_pinS`, of the exported header byte constants and of
`hp` applied to a header found 84 binders `(hp : JHdrPinS ..)` in 71 files. Only three places take the pin apart; the
rest pass `hp` along by name or into `hhf_of_pinS`.

| consumer | needs |
|---|---|
| `FarDepSJ.hhf_of_pinS` | `64 + (shape + params + chunk lengths + 84) ≤ Lq` at `Lq ≥ 2^20`: upper bounds (`2,764 ≤ 2^20`) |
| `NoTrP.hhdrS` | each of the eight header absorbs meets `OpOK` (`48 + label length + word length ≤ Lq`): upper bounds |
| `ZkSAsm.hfitS` | the same fit at `cfg.hdr`: upper bounds |

Two proofs established the old body at the deployed configuration and were adapted without a statement change:
`SWSdP.hpS_deployed` (used by `RedFx.pubSatSUV`, `RedHk`, `SWVdF`, `FinSl10.pubSatAdm` and the seal's own
`nonVacuitySpec`, `SolB1DSeal.lean:166`) and `SolPosFinalS.positionPremises_atS`. `DeployedV2Inst.jDeployedConfigS_hdr`
(exact bytes at the deployed header) is unchanged; its other users (`SWTr`, `ZkSNVAcc`) do not touch `JHdrPinS`.

## 4. The family theorem (`JRunSoundClosure/HdrFamS.lean`)

- `HdrPol` (moderate-sexual, moderate-violence, moderate-hate) with `nMin`, `nMax`, `lenByN` (the exported
  parameter-line length at each `n`), `paramsLenMin`, `paramsLenMax`, all read from the generated `jHdrFam*` constants.
- `InHdrFamAt p n w`: `nMin ≤ n ≤ nMax`, shape and chunk lengths in the family ranges, parameter-line length the
  policy's exported length at `n`; `InHdrFam w := ∃ p n, InHdrFamAt p n w`.
- `lenByN_length`, `lenByN_range`, `polRange_sub` (each policy's range inside `2,465 .. 2,472`), `chunkForms` (the
  exported chunk facts: chunk size = `n_max`, every chunk holds `min(total, chunk size)` ids, a multi-chunk post's
  chunk has the `n_max` header, parameter substitution OK, one shape length and one chunk length), so the
  `(policy, n)` members cover every chunk form.
- `famParamsRange`, `pinW_of_famAt`, **`pinS_of_fam : (∀ h, InHdrFam (hw h)) → JHdrPinS hw`** (every policy, every
  `n`, every chunk).
- `exported_inFam : InHdrFamAt .sexual jHdrFamExportedN jDeployedHdrW` and `pinS_deployedFam R : JHdrPinS
  (jDeployedConfigS R).hw` (the deployed header through the family; `SWSdP.hpS_deployed` still gives it through the
  exported words).
- Non-vacuity: the fixture is a two-header map, the exported moderate-sexual `n = 55` header (`2,469`-byte parameter
  line) and a header with the moderate-hate `n = 1` lengths (`88`, `2,465`, `56`; zero bytes, since the pin and the
  family read lengths only). Each is a family member, the parameter lengths differ and the map satisfies `JHdrPinS`.
  Failure control: a header with a `2,473`-byte parameter line is outside the family (`overW_notFam`) and refused
  by the pin (`fx_params_over`, also in the spec's honest conjunction).

## 5. Statement check

A scratch file outside `formal/` (kept untracked under `drafts/`) ran `#check @jDeployedSUV_productionReadyL15` with
`pp.deepTerms true`, printed the hash of the seal's type expression and of `JHdrPinS`'s type, and `#print JHdrPinS`,
once on the base build (label `d113-hdr-stmt-before`) and once after the gate (`d113-hdr-stmt-after`).

| | before (`263f406ea`) | after (gated tree) |
|---|---|---|
| `#check` text (37 lines), SHA-256 | `2e8328b0ab86054bade15245331928aea9fc616cc07cf9aa4ecf1ea556a41626` | the same (byte-identical, `diff` empty) |
| seal type `Expr.hash` | `2603426869` | `2603426869` |
| `JHdrPinS` type `Expr.hash` | `4261453334` | `4261453334` |
| `#print JHdrPinS` body | exact bytes (`= jHdrShapeBytes` ...) | upper bounds (`≤ jHdrFamShapeLenMax` ...) |

The seal's statement text is unchanged; it names `JHdrPinS`, whose body is now weaker (implied by the old one,
`pinS_of_exported`), so the theorem is stronger: it now covers every production request header.

## 6. Gate, J10, axioms, names

- Targeted build `d113-hdr-b1` (the five edited modules and `DeployedV2Inst`): 5,358 jobs, no error.
- New file: single-file check `d113-hdr-c1` clean (no warning); build `d113-hdr-b2` clean.
- **Whole-tree gate `d113-hdr-g1`: PASSED.** 2,604 source modules, no placeholder; `lake build` 5,985 jobs, 370 s, peak
  RSS 32.35 GiB (335 modules rebuilt by the gate after the targeted build, `SolB1DSeal`, `ZkSSeal14`, `FinSl10` and
  `RedFx` among them); names OK; non-vacuity OK (1,787 owned, typed witnesses, `HdrFamS` included); axioms OK.
- **J10 audit** (`--base 263f406ea --allow-dirty`, on `869c01a01`): **PASS_WITH_SPOTLIGHTS**; 6 target modules, 139
  declarations, axioms OK; non-vacuity `HdrFamS=STRONG`, `SolPosFinalS=STRONG`; spotlights `NV_TOY_ONLY` on `ZkSAsm`,
  `FarDepSJ`, `NoTrP`, `SWSdP`, whose `nonVacuitySpec`s this lane did not change; Rust parity 1/1.
- `#print axioms` (`d113-hdr-ax1`) on every new and changed declaration: within `propext`, `Classical.choice`,
  `Quot.sound` (several use fewer or none).
- Name scan: each of the 26 new declaration names (`HdrFamS`: 23; `FarDepSJ`: `hdrFamMaxS`, `pinLensS`,
  `pinS_of_exported`) is declared exactly once under `formal/`.
- No `SolB1D*` file was edited; none broke.

## 7. Commits

- `a98ec7ac5` existing files (`FarDepSJ`, `NoTrP`, `ZkSAsm`, `SWSdP`, `SolPosFinalS`);
- `c3a44e755` new file `HdrFamS.lean`;
- `869c01a01` root import.

`git diff 869c01a01 -- formal` was empty: the commits hold exactly the gated files.

## 8. SHA-256 of the changed and new Lean files

| file | SHA-256 |
|---|---|
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/FarDepSJ.lean` | `e007c8d633e9fb8390d8a82d0995872336ef8f8cf1bbfed3555ea0241a68b3ca` |
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/NoTrP.lean` | `86a45340919065040dbd2b69dc5ecac089e0e26f5e78b20068878f53cdf2fa14` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSAsm.lean` | `a7ab09e6ff5a1d0ad522c37786d2f32f9f67064a9b1c67df3625b253fe3af981` |
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SWSdP.lean` | `eb00ef83807503bfb0c37c9a189ade05e0f6754627e0f59422b6c34f05df62f8` |
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosFinalS.lean` | `e7843c313e95c53be88ff90a5e7545cf3b665979381713b84508fa41959bb2f4` |
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/HdrFamS.lean` (new) | `36c3f744b78af9c504ec100e94e24d8f1d6e5d3249b181454d8863ecf6ca1a57` |
| `formal/ZK60Formal.lean` (root import) | `0763019a4eef1746239e6180a80681ebf0033de5d64e7f4808ab019ca17f2c85` |

## 9. For the coordinator

- D113 (2) asks for a cross-model review (D107) before merge.
- `SolPosFinalS.lean` (not a `SolB1D*` file; it came from the 2026-12-14 position lane) needed a one-line proof
  edit; its statement is unchanged.
- The pin is length-only by design: the seal does not use the header's bytes beyond their lengths. Binding the
  header's content (policy, `n`, digests) to the run is the statement's and the transcript's job, not this pin's.
- `FarDepSJ`'s, `ZkSAsm`'s and `NoTrP`'s non-vacuity specs still describe the exported header (`2,469` bytes); they
  stay true and were not changed (no statement change beyond `JHdrPinS`'s body).
