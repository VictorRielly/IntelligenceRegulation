#!/bin/bash
set -euo pipefail
if [[ $# -ne 7 ]]; then
    printf 'usage: bash replay.sh D102_TOOLS BUILT_FORMAL PROVIDER ORDERED INSTANCES ROUTED TABLES\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
provider=$(cd "$3" && pwd -P)
ordered=$(cd "$4" && pwd -P)
instances=$(cd "$5" && pwd -P)
routed=$(cd "$6" && pwd -P)
tables=$(cd "$7" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-counter.XXXXXX")
printf 'J counter replay evidence: %s\n' "$scratch"
python3 "$here/prepare.py" "$here" "$scratch" "$model" "$provider" "$ordered" "$instances" "$routed" "$tables"
export LEAN_PATH="$scratch/lean:$provider/lean:$ordered/lean:$instances/lean:$routed/lean:$tables/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean_bin="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"
test -x "$lean_bin"
export PATH="$(dirname "$lean_bin"):$PATH"
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"
python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-counter-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 180 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/lean"
        while IFS= read -r module; do lean -o "$module.olean" "$module.lean"; done < "$here/proof-modules.txt"
        python3 "$here/negative.py" "$scratch"
    ' bash "$here" "$scratch"
python3 "$here/check_evidence.py" "$here" "$scratch/replay.log"
