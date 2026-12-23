# Kernel replay of the J v2 production theorem (2026-12-23)

`leanchecker --fresh` (shipped with Lean 4.34.1) replayed `ZK60Formal.Lib.SegmentRun.JPrivacy.ProdSealS`, which imports `ZkDecSeal`
(`jDeployedSUV_productionReadyL15`), with its whole import closure, through Lean's kernel from a fresh environment: exit 0, 1,265 s, peak
20.04 GiB, under the resource guard. Formal tree identical to c17f33040. Details and limits: `leanchecker_report.json`. This is Lean's own
kernel, not a third-party checker; no independent kernel implementation has been run yet.
