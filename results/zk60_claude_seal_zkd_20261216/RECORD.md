# ZK-D lane record (piece [D]: D1 tower fields and D2), session 1

Branch `claude/seal-zkd` (from `claude/seal-zk`, which already contains `astra/seal-params` through `f7705c1eb`).
Gate prefix `szkd`. Owned files: `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSD*.lean`, this record, untracked
`drafts/` beside it.

Target: `ZkSAWit.JDeployedB1WitnessSA` fields `D1 W v verdict : JNativeL1DataB (AdmissibleFor R verdict)
jInstalledEpSpec ks (rJv W v) (tJv W v) (rBv W v) (tBv W v)` (every field except `endpoints`) and
`D2 W v verdict s : ShdSegL2Data GF shdP_K (AdmissibleFor R verdict) (JNativeL1Coins ..) (JNativeL1View ..)
(D1 W v verdict).view (shdSegKind s) (shdSegHosts (hc W v) s) shdP_U 7 (shdP_L2Spec s) (qs s)`, at EVERY `v`.

## Gated pieces

| gate | file | lines | content |
|---|---|---|---|
| szkd-g1 | `JPrivacy/ZkSDTow.lean` | 376 | `JointCensus`, `BlkCensus`, `TowData` (all D1 fields but `endpoints`), `TowData.withEp` (join with any endpoint part), `withEp_view` (rfl), `TowData.ofAst` (coset shift 7, coset and honesty from the parameter library at any draws), idle censuses, `JointCensus.pick` / `BlkCensus.pick` (actual census on the good set, idle elsewhere), tower laws, non-vacuity with failure control |

## Interface (gated in szkd-g1)

```
structure ZkSDTow.TowData (Dt) (rJ restJ rB restB)        -- cosetHb .. hclaimB, grouped
def TowData.withEp (T : TowData Dt rJ restJ rB restB) (ep : JEndpointPcsData Dt E ks) :
    JNativeL1DataB Dt E ks rJ restJ rB restB
theorem TowData.withEp_view : (T.withEp ep).view d ω = (ep.view d ω.1, T.view d ω)   -- rfl
def TowData.ofAst (dJ : JointTowerDraws) (dB : Fin blocks → BlkTowerDraws)
    (J : JointCensus Dt (astJointRung dJ) (astJointTail dJ))
    (B : ∀ k, BlkCensus Dt (astBlkRung (dB k)) (astBlkTail (dB k))) :
    TowData Dt (astJointRung dJ) (astJointTail dJ) (astBlkRung ∘ dB) (astBlkTail ∘ dB)
def JointCensus.pick (good : Prop) (act : good → JointCensus Dt rJ restJ) : JointCensus Dt rJ restJ
def BlkCensus.pick  (good : Prop) (act : good → BlkCensus Dt rB restB) : BlkCensus Dt rB restB
```

So `D1 W v verdict := (TowData.ofAst (dJ v) (dB v) (JointCensus.pick (goodJ v) actJ) (fun k => BlkCensus.pick
(goodB v k) (actB k))).withEp (endpoints W v verdict)`, with `rJv W v := astJointRung (dJ v)` etc.

Refusal: the tower part exists at every `v`. Outside the named challenge condition `good` the census is the idle one
(zero weights, zero source). That is sound for `hdecomp_some` only if every `v` outside `good` is refused (output
constant in `x` and coins): a named obligation on the refusal split. `good` will consist ONLY of conditions the deployed
code checks (no challenge equal to `0` or `1` at a selected terminal, `takePreparedTerminal`; nonzero mask coefficient,
implied by the former).

## Plan for the rest (in order)

1. Draws from `v`: `dJ v`, `dB v k` (the `w` field is NOT a draw: it is the batch weight table, computed from the
   census records and `batW`; the actual census fixes it).
2. Joint census `actJ` (54 sites): `tsJ d i` the selected terminal of site `i` (challenges from `v`, evaluation the
   plane evaluation of input `d`), `buildJ d m fJ` the 27 planes and the filled mask row, `batWJ` from `v`,
   `hclaimJ` from `JointRecTrueJ.rec_true` per site plus linearity of `rowClaim` in the weight table.
3. Block census `actB k` (155 sites each): `cdB`/`cmB` from the terminal challenges, `evalB` the A / H claim
   evaluations, `buildB` the packed A / H source with pairs and fills, `hclaimB` from `BlkTowerTrueJ.sites_true` /
   `blk_hTrue_J` (the LogUp balance adds `0`) and the claim-weight tables.
4. D2 (28 segments): the J analogue of the W16R2 construction (`HonestShieldU1ZKProgView.shdU1_D2_*_raw`), with `T`
   read from the joint and block terminals in the tower view and the endpoint openings in the endpoint view.
