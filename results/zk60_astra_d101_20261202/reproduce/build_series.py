"""Build each D100 executable on one pinned tree, resuming completed guarded builds."""
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
env = dict(os.environ,D100_REPO=str(Path.cwd()),ZK60_GUARD_HISTORY=str(root/'build-history.jsonl'))
for scope in ('reference','instrumented'):
    for kind in ('examples','tests'):
        successes=[path for path in root.glob(f'build-{scope}-{kind}-*/guard.json')
                   if json.loads(path.read_bytes())['exit']==0]
        if kind=='examples':
            outputs=[root/f'target-{scope}-{device}/release/examples/zk60_classify' for device in ('metal','cpu')]
        else:
            pointer=root/(scope+'-test-bin')
            outputs=[Path(pointer.read_text().strip())] if pointer.is_file() else [pointer]
        if successes and all(out.is_file() for out in outputs):
            continue
        subprocess.run([sys.executable,'-B',root/'build.py',scope,kind],env=env,check=True)
