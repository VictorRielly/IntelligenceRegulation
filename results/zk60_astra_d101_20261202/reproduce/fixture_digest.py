"""Read and hash existing D100 fixture files without generating model activations."""
import json
import os
from pathlib import Path
import sys
root=Path(sys.argv[1]).resolve()
os.environ['D100_REPO']=str(Path.cwd())
sys.path.insert(0,str(root))
from inputs import fixture_identity
info = fixture_identity(Path(os.environ['D100_CLASSIFIER_FIXTURE']).resolve(strict=True))
(root/'fixture-pin.json').write_text(json.dumps(info,indent=2)+'\n')
print(info)
