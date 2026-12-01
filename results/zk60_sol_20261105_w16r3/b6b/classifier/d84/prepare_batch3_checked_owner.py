"""Stage the prover-only checked A/H owner path on the exact D84-2 tree."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tarfile

from prepare_speed_batch import generate_patch
from rehearse_revision2_speed import CRATES, NATIVE_REL, git, inventory, record_hash, require

HERE = Path(__file__).resolve().parent
BASE = '806a0d64124d854cf018e0e58009fd701baf4ec3'
BASE_SHA = '9d58a9dd385384a485d4598ebd0b73865e91c88fdb71e2872344150feb93d12b'
FOLD = 'wide/row_fold.rs'
OWNER = 'wide/row_fold/native.rs'


def once(text, old, new):
    require(text.count(old)==1, f'exact edited anchor missing or duplicated: {old[:90]}')
    return text.replace(old,new)


def prepare_owner(root):
    fold = root / FOLD
    text = fold.read_text()
    text = once(text, 'pub struct Source<\'a> {', "#[derive(Clone, Copy)]\npub struct Source<'a> {")
    text = once(text, 'pub fn prove(\n', '''// The raw caller has no way to mark borrowed words as already admitted. The
// native capability's constructor lives with the A/H commitment owner.
enum SourceInput<'a> {
    Raw(Source<'a>),
    #[cfg(feature = "native")]
    Checked(native::CheckedFoldSource<'a>),
}

impl<'a> SourceInput<'a> {
    fn view(&self) -> Source<'a> {
        match self {
            Self::Raw(source) => *source,
            #[cfg(feature = "native")]
            Self::Checked(source) => source.view(),
        }
    }

    fn admit_words(&self) -> Result<(), FoldError> {
        match self {
            Self::Raw(source) => {
                let words = [source.a_message, source.h_message, source.a_pads, source.h_pads];
                if words.into_iter().flatten().any(|v| v.0 >= P) {
                    return Err(FoldError::NonCanonical);
                }
                Ok(())
            }
            #[cfg(feature = "native")]
            Self::Checked(_) => Ok(()),
        }
    }
}

pub fn prove(
''')
    text = once(text, '''    let (a, h) = (batch.union.a, batch.union.h);
    let pad = policy.words_per_row;
''', '''    prove_with_input(batch, policy, SourceInput::Raw(source), roots, mask, tr)
}

#[cfg(feature = "native")]
fn prove_checked(
    batch: &Batch<'_>,
    policy: PadPolicy,
    source: native::CheckedFoldSource<'_>,
    roots: Roots,
    mask: &[Fp2],
    tr: &mut impl Channel,
) -> Result<(FoldProof, Pending, FoldedSource), FoldError> {
    prove_with_input(batch, policy, SourceInput::Checked(source), roots, mask, tr)
}

fn prove_with_input(
    batch: &Batch<'_>,
    policy: PadPolicy,
    input: SourceInput<'_>,
    roots: Roots,
    mask: &[Fp2],
    tr: &mut impl Channel,
) -> Result<(FoldProof, Pending, FoldedSource), FoldError> {
    let source = input.view();
    let (a, h) = (batch.union.a, batch.union.h);
    let pad = policy.words_per_row;
''')
    text = once(text, '''    if [
        source.a_message,
        source.h_message,
        source.a_pads,
        source.h_pads,
    ]
    .into_iter()
    .flatten()
    .any(|v| v.0 >= P)
    {
        return Err(FoldError::NonCanonical);
    }
''', '''    input.admit_words()?;
''')
    fold.write_text(text)

    owner = root / OWNER
    text = once(owner.read_text(), '    prove, replay, switch, Batch, Channel, FoldError, FoldProof, PadPolicy, Pending, Roots, Source,',
                '    prove_checked, replay, switch, Batch, Channel, FoldError, FoldProof, PadPolicy, Pending, Roots, Source,')
    text = once(text, 'impl CommittedSource<\'_> {', '''/// A borrow of the exact message and pad words checked by the A/H commits.
/// The tuple field and constructor are private to this module. Outside it, a
/// raw `Source` cannot be used as this capability.
pub(super) struct CheckedFoldSource<'s>(Source<'s>);

impl<'s> CheckedFoldSource<'s> {
    fn from_committed(a: &'s CommittedSource<'_>, h: &'s CommittedSource<'_>) -> Self {
        // `source` constructs these immutable words only after `commit_with`.
        // Its `prepare_coeffs` admits every message and pad before calling any
        // CPU or device encoder. The encoder can only mutate a separate image.
        Self(Source {
            a_message: &a.message,
            h_message: &h.message,
            a_pads: &a.pads,
            h_pads: &h.pads,
        })
    }

    pub(super) fn view(&self) -> Source<'s> {
        self.0
    }
}

impl CommittedSource<'_> {''')
    text = once(text, '''        let start = Source {
            a_message: &a.message,
            h_message: &h.message,
            a_pads: &a.pads,
            h_pads: &h.pads,
        };
        let (fold, _, folded_source) = prove(
''', '''        let start = CheckedFoldSource::from_committed(a, h);
        let (fold, _, folded_source) = prove_checked(
''')
    owner.write_text(text)


def inputs(work):
    work.mkdir(mode=0o700)
    before_root = work / 'before'
    before_root.mkdir()
    path = work / 'base.tar'
    with path.open('xb') as out:
        git('archive', BASE, '--', *[(NATIVE_REL/c).as_posix() for c in CRATES],stdout=out)
    with tarfile.open(path) as archive:
        archive.extractall(before_root,filter='data')
    path.unlink()
    before = before_root / NATIVE_REL
    state = inventory(before)
    require(len(state)==349 and record_hash(state)==BASE_SHA,'exact reviewed D84-2 tree')
    return before


def stage(work, parent, change, patch_name, touched):
    source = work / 'native'
    shutil.copytree(parent,source)
    change(source)
    base, result = inventory(parent),inventory(source)
    changed = {k for k in base.keys()|result.keys() if base.get(k)!=result.get(k)}
    require(changed==touched and set(base)<=set(result),'expected additive work-only source delta')
    require(len([k for k in base if k.startswith('hashline/tests/') and base[k]==result[k]])==27,
            'the full original integration source census survives')
    patch = generate_patch(parent,source,changed)
    control = work / 'patch-check'
    shutil.copytree(parent,control/NATIVE_REL)
    for mode in (['--check'],[],['--reverse']):
        subprocess.run(['git','apply',*mode,'-'],input=patch,cwd=control,check=True)
        if not mode:
            require(inventory(control/NATIVE_REL)==result,'patch applies byte-exactly')
    require(inventory(control/NATIVE_REL)==base,'patch reverses byte-exactly')
    (work/patch_name).write_bytes(patch)
    return {'base_native_sha256':record_hash(base),'post_patch_native_sha256':record_hash(result),
            'patch_sha256':sha256(patch).hexdigest(),'changed_sources':{k:result[k] for k in sorted(changed)},
            'scope':'Source staging only. An independent fixed-seed byte gate must run after the matched stream.'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    args=p.parse_args()
    root=args.work.resolve()
    result=stage(root,inputs(root),prepare_owner,'D84_3_CHECKED_OWNER.patch',{FOLD,OWNER})
    result.update(base_commit=BASE,prover_only=True,raw_entry_checks_preserved=True,backend_hook_untouched=True)
    (root/'D84_3_CHECKED_OWNER_INPUTS.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
