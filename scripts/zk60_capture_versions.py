"""Caller-selected capture contracts; no suffix inference or version fallback.

The source pin and expected profile are supplied outside the capture. Legacy
contracts remain readable historical evidence and never imply F12 acceptance.
"""
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re


PROFILES = {
    "hashline-zk-mr1/private-attention-t32-poc/1": ("attention", 0),
    "hashline-zk-mr1/private-attention-t32-poc/2": ("attention", 1),
    "hashline-zk-mr1/private-block-t32-poc/1": ("block", 0),
    "hashline-zk-mr1/private-block-t32-poc/2": ("block", 1),
    "ffn-v3-mr1-fresh-poc/1": ("fresh", 0),
    "ffn-v3-mr1-fresh-poc/2": ("fresh", 1),
    "ffn-v3-mr1-fresh-io-poc/2": ("io", 0),
    "ffn-v3-mr1-fresh-io-poc/3": ("io", 1),
}


@dataclass(frozen=True)
class Contract:
    profile: str
    source_commit: str

    def __post_init__(self):
        if self.profile not in PROFILES:
            raise ValueError("unsupported capture profile")
        if not isinstance(self.source_commit, str) or not re.fullmatch('[0-9a-f]{40}', self.source_commit):
            raise ValueError("expected source pin must be 40 lowercase hex digits")

    @property
    def family(self):
        return PROFILES[self.profile][0]

    @property
    def theta_start(self):
        return PROFILES[self.profile][1]

    @property
    def historical(self):
        return self.theta_start == 0

    @property
    def transcript_domain(self):
        return self.profile if self.family in ('block','attention') else 'hashline-zk-mr1/'+self.profile

    @property
    def fresh_profile(self):
        return 'ffn-v3-mr1-fresh-poc/'+('1' if self.historical else '2')

    def check(self, capture):
        if (capture.get('profile'),capture.get('transcript_domain'),capture.get('source_commit')) != (
                self.profile,self.transcript_domain,self.source_commit):
            raise ValueError("capture differs from caller-selected profile/domain/source contract")

    def summary(self):
        return {'profile':self.profile,'source_commit':self.source_commit,
                'historical_pre_f12':self.historical,'M_theta_first_exponent':self.theta_start}


def from_source(repo, family):
    """Read an exact supported native profile and its M regime from one tree."""
    if family not in ('block','attention'):
        raise ValueError('source inventory family')
    repo = Path(repo)
    module = repo/'hashline/src'/('private_'+family+'.rs')
    zk = repo/'hashline/src/zk.rs'
    raw, mask = module.read_bytes(), zk.read_bytes()
    names = re.findall(rb'pub const PROFILE:\s*&\[u8\]\s*=\s*b"([^"\\]+)";', raw)
    if len(names) != 1:
        raise ValueError('native source must declare one literal PROFILE')
    name = names[0].decode('ascii')
    if name not in PROFILES or PROFILES[name][0] != family:
        raise ValueError('unsupported native source profile')
    body = mask.split(b'fn combined_weights(',1)[1].split(b'for f in functionals',1)[0]
    starts = re.findall(rb'let mut th\s*=\s*(Fp2::ONE|theta)\s*;', body)
    if len(starts) != 1 or (starts[0] == b'theta') != bool(PROFILES[name][1]):
        raise ValueError('native source profile and M combination regime disagree')
    return {'policy_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'name':name,'historical_pre_f12':PROFILES[name][1] == 0,
            'M_theta_first_exponent':PROFILES[name][1],
            'source_pins':{str(p.relative_to(repo)):hashlib.sha256(b).hexdigest()
                           for p,b in ((module,raw),(zk,mask))}}
