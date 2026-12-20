pub mod field;
use field::{Fp, Fp2};

pub type Digest = [u8; 32];

pub trait StepHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest;
}

pub struct Transcript {
    pub state: Digest,
    pub counter: u64,
    pub key: Option<Digest>,
}

impl Transcript {
    fn absorb<H: StepHash>(&mut self, hash: &H, label: &[u8], data: &[u8]) {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&self.state);
        bytes.extend_from_slice(&(label.len() as u64).to_le_bytes());
        bytes.extend_from_slice(label);
        bytes.extend_from_slice(&(data.len() as u64).to_le_bytes());
        bytes.extend_from_slice(data);
        self.state = hash.digest(self.key, &bytes);
    }

    fn absorb_fp2<H: StepHash>(&mut self, hash: &H, label: &[u8], values: &[Fp2]) {
        let mut bytes = Vec::new();
        let mut i = 0;
        while i < values.len() {
            bytes.extend_from_slice(&values[i].to_bytes());
            i += 1;
        }
        self.absorb(hash, label, &bytes);
    }

    fn challenge_fp2<H: StepHash>(&mut self, hash: &H) -> Fp2 {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&self.state);
        bytes.extend_from_slice(b"squeeze");
        bytes.extend_from_slice(&self.counter.to_le_bytes());
        self.counter += 1;
        self.state = hash.digest(self.key, &bytes);
        let mut low = [0; 16];
        let mut high = [0; 16];
        let mut i = 0;
        while i < 16 {
            low[i] = self.state[i];
            high[i] = self.state[i + 16];
            i += 1;
        }
        Fp2::new(
            Fp::from_u128(u128::from_le_bytes(low)),
            Fp::from_u128(u128::from_le_bytes(high)),
        )
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    RoundCount {
        expected: usize,
        got: usize,
    },
    RoundWidth {
        round: usize,
        degree: usize,
        got: usize,
    },
    RoundSum {
        round: usize,
    },
}

fn interpolate_term(values: &[Fp2], x: Fp2, i: usize) -> Fp2 {
    let mut num = Fp2::ONE;
    let mut den = Fp::ONE;
    let mut j = 0;
    while j < values.len() {
        if j != i {
            num = num.mul(x.sub_base(Fp::new(j as u64)));
            den = den.mul(Fp::from_i64(i as i64 - j as i64));
        }
        j += 1;
    }
    values[i].mul(num).mul_base(den.inv())
}

fn interpolate(values: &[Fp2], x: Fp2) -> Fp2 {
    let mut result = Fp2::ZERO;
    let mut i = 0;
    while i < values.len() {
        result = result.add(interpolate_term(values, x, i));
        i += 1;
    }
    result
}

fn check_round(values: &[Fp2], claim: Fp2, i: usize, degree: usize) -> Option<Refusal> {
    if values.len() != degree + 1 {
        return Some(Refusal::RoundWidth {
            round: i,
            degree,
            got: values.len(),
        });
    }
    if values[0].add(values[1]) != claim {
        return Some(Refusal::RoundSum { round: i });
    }
    None
}

pub fn sumcheck<H: StepHash>(
    hash: &H,
    tr: &mut Transcript,
    mut claim: Fp2,
    degree: usize,
    count: usize,
    rounds: &[Vec<Fp2>],
) -> Result<(Fp2, Vec<Fp2>), Refusal> {
    if rounds.len() != count {
        return Err(Refusal::RoundCount {
            expected: count,
            got: rounds.len(),
        });
    }
    let mut challenges = Vec::new();
    let mut refusal = None;
    let mut i = 0;
    while i < rounds.len() && refusal.is_none() {
        let values = &rounds[i];
        refusal = check_round(values, claim, i, degree);
        if refusal.is_none() {
            tr.absorb_fp2(hash, b"sc-round", values);
            let challenge = tr.challenge_fp2(hash);
            challenges.push(challenge);
            claim = interpolate(values, challenge);
        }
        i += 1;
    }
    match refusal {
        None => Ok((claim, challenges)),
        Some(reason) => Err(reason),
    }
}
