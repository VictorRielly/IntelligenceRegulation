use slot_ir_eval::{
    field::{Fp, Fp2, P},
    sumcheck, Digest, Refusal, StepHash, Transcript,
};

struct Blake3;

impl StepHash for Blake3 {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        match key {
            None => *blake3::hash(bytes).as_bytes(),
            Some(key) => *blake3::keyed_hash(&key, bytes).as_bytes(),
        }
    }
}

fn words(text: &str) -> Vec<Fp2> {
    let mut fields = text.split(',');
    let mut words = Vec::new();
    while let Some(lo) = fields.next() {
        let lo: u64 = lo.parse().unwrap();
        let hi: u64 = fields.next().unwrap().parse().unwrap();
        assert!(lo < P && hi < P);
        words.push(Fp2::new(Fp(lo), Fp(hi)));
    }
    words
}

fn digest(text: &str) -> Digest {
    assert_eq!(text.len(), 64);
    std::array::from_fn(|j| u8::from_str_radix(&text[2 * j..2 * j + 2], 16).unwrap())
}

fn absorb_reference(tr: &mut Transcript, label: &[u8], payload: &[u8]) {
    tr.state = Blake3.digest(
        tr.key,
        &[
            tr.state.as_slice(),
            &(label.len() as u64).to_le_bytes(),
            label,
            &(payload.len() as u64).to_le_bytes(),
            payload,
        ]
        .concat(),
    );
}

fn squeeze_reference(tr: &mut Transcript) {
    tr.state = Blake3.digest(
        tr.key,
        &[tr.state.as_slice(), b"squeeze", &tr.counter.to_le_bytes()].concat(),
    );
    tr.counter += 1;
}

fn payload(values: &[Fp2]) -> Vec<u8> {
    values.iter().flat_map(|v| v.to_bytes()).collect()
}

struct Fixture {
    tr: Transcript,
    claim: Fp2,
    degree: usize,
    rounds: Vec<Vec<Fp2>>,
    challenges: Vec<Fp2>,
    final_claim: Fp2,
    terminals: Vec<Fp2>,
    slot_end: Digest,
    slot_end_counter: u64,
}

fn fixture() -> Fixture {
    let corpus = include_str!("corpus.txt");
    let key = match corpus
        .lines()
        .next()
        .unwrap()
        .split_whitespace()
        .nth(2)
        .unwrap()
    {
        "-" => None,
        key => Some(digest(key)),
    };
    let mut lines = corpus
        .lines()
        .skip_while(|line| !line.starts_with("SLOT 5 "));
    let slot: Vec<_> = lines.next().unwrap().split_whitespace().collect();
    let ordinal: u64 = slot[1].parse().unwrap();
    let main: usize = slot[3].parse().unwrap();
    let ext: usize = slot[4].parse().unwrap();
    let degree: usize = slot[5].parse().unwrap();
    let before: Vec<_> = lines
        .find(|line| line.starts_with("TRB "))
        .unwrap()
        .split_whitespace()
        .collect();
    let mut tr = Transcript {
        state: digest(before[1]),
        counter: before[2].parse().unwrap(),
        key,
    };
    let scalar = words(lines.next().unwrap().strip_prefix("SCALAR ").unwrap())[0];
    assert_eq!(lines.next(), Some("HOSTED -"));
    let mut rounds = Vec::new();
    let terminals = loop {
        let line = lines.next().unwrap();
        if let Some(row) = line.strip_prefix("ROUND ") {
            let (index, data) = row.split_once(' ').unwrap();
            assert_eq!(index.parse::<usize>().unwrap(), rounds.len());
            let row = words(data);
            assert_eq!(row.len(), degree + 1);
            rounds.push(row);
        } else {
            break words(line.strip_prefix("TERMS ").unwrap());
        }
    };
    assert_eq!(rounds.len(), main + ext);
    assert!(degree > 0 && tr.counter <= u64::MAX - 1 - rounds.len() as u64);
    let result: Vec<_> = lines
        .find(|line| line.starts_with("RES "))
        .unwrap()
        .split_whitespace()
        .collect();
    let claim = words(result[2])[0];
    assert_eq!(claim, scalar);
    let final_claim = words(result[3])[0];
    let challenges = words(result[4]);
    let after: Vec<_> = lines.next().unwrap().split_whitespace().collect();
    assert_eq!(after[0], "TRA");
    absorb_reference(&mut tr, b"pb-slot", &ordinal.to_le_bytes());
    squeeze_reference(&mut tr);
    absorb_reference(&mut tr, b"pb-scalar", &scalar.to_bytes());
    Fixture {
        tr,
        claim,
        degree,
        rounds,
        challenges,
        final_claim,
        terminals,
        slot_end: digest(after[1]),
        slot_end_counter: after[2].parse().unwrap(),
    }
}

fn prefix(tr: &Transcript, rounds: &[Vec<Fp2>]) -> Transcript {
    let mut expected = Transcript {
        state: tr.state,
        counter: tr.counter,
        key: tr.key,
    };
    for round in rounds {
        absorb_reference(&mut expected, b"sc-round", &payload(round));
        squeeze_reference(&mut expected);
    }
    expected
}

#[test]
fn accepts_recorded_rounds_and_keeps_the_exact_transcript() {
    let mut f = fixture();
    let expected = prefix(&f.tr, &f.rounds);
    assert_eq!(
        sumcheck(
            &Blake3,
            &mut f.tr,
            f.claim,
            f.degree,
            f.rounds.len(),
            &f.rounds
        ),
        Ok((f.final_claim, f.challenges))
    );
    assert_eq!(
        (f.tr.state, f.tr.counter, f.tr.key),
        (expected.state, expected.counter, expected.key)
    );
    absorb_reference(&mut f.tr, b"pb-term", &payload(&f.terminals));
    assert_eq!((f.tr.state, f.tr.counter), (f.slot_end, f.slot_end_counter));
}

#[test]
fn wrong_round_count_refuses_before_absorbing() {
    let mut f = fixture();
    let expected = prefix(&f.tr, &[]);
    let count = f.rounds.len();
    f.rounds.pop();
    assert_eq!(
        sumcheck(&Blake3, &mut f.tr, f.claim, f.degree, count, &f.rounds),
        Err(Refusal::RoundCount {
            expected: count,
            got: count - 1
        })
    );
    assert_eq!(
        (f.tr.state, f.tr.counter),
        (expected.state, expected.counter)
    );
}

#[test]
fn first_wrong_width_wins_over_later_wrong_sum() {
    let mut f = fixture();
    let expected = prefix(&f.tr, &f.rounds[..1]);
    f.rounds[1].pop();
    f.rounds[2][0] = f.rounds[2][0].add(Fp2::ONE);
    assert_eq!(
        sumcheck(
            &Blake3,
            &mut f.tr,
            f.claim,
            f.degree,
            f.rounds.len(),
            &f.rounds
        ),
        Err(Refusal::RoundWidth {
            round: 1,
            degree: f.degree,
            got: f.degree
        })
    );
    assert_eq!(
        (f.tr.state, f.tr.counter),
        (expected.state, expected.counter)
    );
}

#[test]
fn wrong_sum_preserves_the_accepted_prefix() {
    let mut f = fixture();
    let expected = prefix(&f.tr, &f.rounds[..2]);
    f.rounds[2][0] = f.rounds[2][0].add(Fp2::ONE);
    assert_eq!(
        sumcheck(
            &Blake3,
            &mut f.tr,
            f.claim,
            f.degree,
            f.rounds.len(),
            &f.rounds
        ),
        Err(Refusal::RoundSum { round: 2 })
    );
    assert_eq!(
        (f.tr.state, f.tr.counter),
        (expected.state, expected.counter)
    );
}
