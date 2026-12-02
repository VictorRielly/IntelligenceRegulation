# Optional independent per-module Lean replay

Adapted from the RLT external review at eee3eb57 (496 modules accepted after retries); historical results apply only to that pin. The current upstream source is much newer. This optional Linux tool does not modify formal statements or prove production readiness.

After building formal/ using its registered toolchain, run from the repository root:

    python3 scripts/rlt_replay_modules.py --out /tmp/lean-replay-new --max-rss-mb 14000

The root aggregate module is omitted by default; use --include-root explicitly. Use fresh output directories; resume is deliberately disabled because historical results are not bound to a fresh source identity. Resource sampling is approximate (Linux /proc), not a hard OS limit. One module at the reviewed pin required about 12 GB. Failed, missing or incomplete runs exit nonzero. Source and compiled artifact identity remain the operator's responsibility.

Fast tests (no Lean):

    python3 scripts/test_rlt_replay_modules.py

The proposed modifications have not been executed at the new upstream pin. This contribution is a draft for review, not a current full-library replay claim.
