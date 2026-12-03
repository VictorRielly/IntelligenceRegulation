"""Check the merged candidate and its actual first parent against the measured crate trees."""
import argparse
import json
from pathlib import Path
import subprocess
from prepare import BASE, PIN
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("integration");ap.add_argument("pins",type=Path);ap.add_argument("out",type=Path);a=ap.parse_args()
    pins=json.loads(a.pins.read_bytes())
    git=lambda *args:subprocess.check_output(["git",*args],text=True).strip()
    m=git("rev-parse",a.integration+"^{commit}");p=git("rev-parse",m+"^1")
    result={}
    for label,head,source in (("parent",p,BASE),("candidate",m,PIN)):
        baseline=pins[source]["trees"];actual={k:git("rev-parse",head+":ops/zkp-mvp/gpu-metal/"+k) for k in baseline}
        assert baseline==actual
        result[label]=dict(integrated_revision=head,control_revision=source,trees=actual)
    assert git("rev-parse",m+"^2")==PIN
    diff=git("diff","--name-only",p,m,"--","ops/zkp-mvp/gpu-metal").splitlines()
    assert diff==list(pins[PIN]["files"])
    a.out.write_text(json.dumps(dict(integration=m,first_parent=p,changed_native_files=diff,profiles=result),indent=2)+"\n")
if __name__=="__main__":main()
