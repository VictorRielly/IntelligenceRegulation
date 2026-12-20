use slot_ir_eval::{
    field::{Fp, Fp2, P},
    verify, Digest, Factor, Proof, Refusal, Slot, SlotIr, SlotRefusal, SlotTerm, StepHash, Table,
    Transcript, Verified,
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

fn word(real: &str, imag: &str) -> Fp2 {
    let real: u64 = real.parse().unwrap();
    let imag: u64 = imag.parse().unwrap();
    assert!(real < P && imag < P);
    Fp2::new(Fp(real), Fp(imag))
}

fn words(text: &str) -> Vec<Fp2> {
    let mut coordinates = text.split(',');
    let mut result = Vec::new();
    while let Some(real) = coordinates.next() {
        result.push(word(real, coordinates.next().unwrap()));
    }
    result
}

fn one_word(text: &str) -> Fp2 {
    let (real, imag) = text.split_once(',').unwrap();
    word(real, imag)
}

fn as_digest(hex: &str) -> Digest {
    assert_eq!(hex.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

fn fixture() -> (Transcript, Slot, Proof, Verified, Digest, u64) {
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
        key => Some(as_digest(key)),
    };
    let mut lines = corpus
        .lines()
        .skip_while(|line| !line.starts_with("SLOT 5 "));
    let slot: Vec<_> = lines.next().unwrap().split(' ').collect();
    let ["SLOT", ordinal, "P", main, extension, degree, n_private, n_tabs] = slot.as_slice() else {
        panic!("unexpected captured slot header");
    };
    let main_rounds: usize = main.parse().unwrap();
    let extension_rounds: usize = extension.parse().unwrap();
    let degree: usize = degree.parse().unwrap();
    assert!(degree > 0 && main_rounds < usize::BITS as usize);
    let before: Vec<_> = lines
        .find(|line| line.starts_with("TRB "))
        .unwrap()
        .split(' ')
        .collect();
    let initial = Transcript {
        state: as_digest(before[1]),
        counter: before[2].parse().unwrap(),
        key,
    };
    let scalar = one_word(lines.next().unwrap().strip_prefix("SCALAR ").unwrap());
    assert_eq!(lines.next().unwrap(), "HOSTED -");
    let mut rounds = Vec::new();
    while let Some(line) = lines.next() {
        if let Some(rest) = line.strip_prefix("ROUND ") {
            let (j, message) = rest.split_once(' ').unwrap();
            assert_eq!(j.parse::<usize>().unwrap(), rounds.len());
            let values = words(message);
            assert_eq!(values.len(), degree + 1);
            rounds.push(values);
        } else {
            let terminals = words(line.strip_prefix("TERMS ").unwrap());
            assert_eq!(
                (rounds.len(), terminals.len()),
                (main_rounds + extension_rounds, n_private.parse().unwrap())
            );
            assert_eq!(lines.next().unwrap(), "TAB 0 priv 0");
            let (size, vector) = lines
                .next()
                .unwrap()
                .strip_prefix("TAB 1 pub ")
                .unwrap()
                .split_once(' ')
                .unwrap();
            let public = words(vector);
            assert_eq!(public.len(), size.parse::<usize>().unwrap());
            assert_eq!(public.len(), 1 << main_rounds);
            let table_values = words(lines.next().unwrap().strip_prefix("VALS ").unwrap());
            assert_eq!(lines.next().unwrap(), "IR 2 0 1");
            assert!(lines.next().unwrap().starts_with("IRTAB 0 A "));
            assert!(lines.next().unwrap().starts_with("IRTAB 1 pub "));
            let captured: Vec<_> = lines.next().unwrap().split(' ').collect();
            let ["TERM", coef, "-", factors] = captured.as_slice() else {
                panic!("unexpected IR term");
            };
            let coef: Vec<_> = coef.split(':').collect();
            let width: usize = n_tabs.parse().unwrap();
            let inner = factors
                .split('.')
                .map(|p| {
                    let index: u16 = p.strip_prefix('t').unwrap().parse().unwrap();
                    assert!((index as usize) < width);
                    Factor::Table(index)
                })
                .collect();
            let ir = SlotIr {
                nodes: vec![],
                terms: vec![SlotTerm {
                    coef: word(coef[0], coef[1]),
                    wrapper: vec![],
                    inner,
                }],
            };
            let tables = vec![Table::Private, Table::Public(public)];
            assert_eq!(tables.len(), width);
            let results: Vec<_> = lines.next().unwrap().split(' ').collect();
            assert_eq!(results[0], "RES");
            let expected = Verified {
                c: one_word(results[1]),
                claimed: one_word(results[2]),
                final_claim: one_word(results[3]),
                challenges: words(results[4]),
                table_values,
                polynomial: one_word(results[5]),
                mask_value: one_word(results[6]),
            };
            let after: Vec<_> = lines.next().unwrap().split(' ').collect();
            assert_eq!(after[0], "TRA");
            assert_eq!(lines.next().unwrap(), format!("END {ordinal}"));
            assert!(initial.counter <= u64::MAX - 1 - rounds.len() as u64);
            assert!(degree <= u32::MAX as usize);
            return (
                initial,
                Slot {
                    ordinal: ordinal.parse().unwrap(),
                    main_rounds,
                    extension_rounds,
                    degree,
                    tables,
                    hosted: vec![],
                    ir,
                },
                Proof {
                    scalar,
                    rounds,
                    terminals,
                },
                expected,
                as_digest(after[1]),
                after[2].parse().unwrap(),
            );
        }
    }
    panic!("incomplete recorded slot");
}

#[test]
fn accepts_recorded_slot_with_exact_output_and_transcript() {
    let (mut tr, slot, proof, expected, state, counter) = fixture();
    let key = tr.key;
    assert_eq!(verify(&Blake3, &mut tr, &slot, &[], &proof), Ok(expected));
    assert_eq!((tr.state, tr.counter, tr.key), (state, counter, key));
}

fn model_absorb(tr: &mut Transcript, label: &[u8], payload: &[u8]) {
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

fn model_squeeze(tr: &mut Transcript) {
    tr.state = Blake3.digest(
        tr.key,
        &[tr.state.as_slice(), b"squeeze", &tr.counter.to_le_bytes()].concat(),
    );
    tr.counter += 1;
}

fn model_prefix(tr: &mut Transcript, slot: &Slot, proof: &Proof, accepted_rounds: Option<usize>) {
    model_absorb(tr, b"pb-slot", &slot.ordinal.to_le_bytes());
    model_squeeze(tr);
    if let Some(count) = accepted_rounds {
        model_absorb(tr, b"pb-scalar", &proof.scalar.to_bytes());
        for message in &proof.rounds[..count] {
            let payload: Vec<_> = message.iter().flat_map(|value| value.to_bytes()).collect();
            model_absorb(tr, b"sc-round", &payload);
            model_squeeze(tr);
        }
    }
}

#[test]
fn terminal_count_stops_before_scalar() {
    let (mut tr, slot, mut proof, ..) = fixture();
    let (mut expected, ..) = fixture();
    // Also exercise the unkeyed branch of the hash adapter.
    tr.key = None;
    expected.key = tr.key;
    model_prefix(&mut expected, &slot, &proof, None);
    proof.terminals.clear();
    proof.rounds.clear();
    assert_eq!(
        verify(&Blake3, &mut tr, &slot, &[], &proof),
        Err(SlotRefusal::TerminalCount)
    );
    assert_eq!(
        (tr.state, tr.counter, tr.key),
        (expected.state, expected.counter, expected.key)
    );
}

#[test]
fn sumcheck_refusals_keep_only_the_accepted_prefix() {
    let (mut tr, slot, mut proof, ..) = fixture();
    let (mut expected, ..) = fixture();
    model_prefix(&mut expected, &slot, &proof, Some(0));
    proof.rounds.pop();
    let count = slot.main_rounds + slot.extension_rounds;
    assert_eq!(
        verify(&Blake3, &mut tr, &slot, &[], &proof),
        Err(SlotRefusal::Sumcheck(Refusal::RoundCount {
            expected: count,
            got: count - 1
        }))
    );
    assert_eq!((tr.state, tr.counter), (expected.state, expected.counter));

    let (mut tr, slot, mut proof, ..) = fixture();
    let (mut expected, ..) = fixture();
    model_prefix(&mut expected, &slot, &proof, Some(1));
    proof.rounds[1].pop();
    proof.rounds[2][0] = proof.rounds[2][0].add(Fp2::ONE);
    assert_eq!(
        verify(&Blake3, &mut tr, &slot, &[], &proof),
        Err(SlotRefusal::Sumcheck(Refusal::RoundWidth {
            round: 1,
            degree: slot.degree,
            got: slot.degree
        }))
    );
    assert_eq!((tr.state, tr.counter), (expected.state, expected.counter));

    let (mut tr, slot, mut proof, ..) = fixture();
    let (mut expected, ..) = fixture();
    model_prefix(&mut expected, &slot, &proof, Some(2));
    proof.rounds[2][0] = proof.rounds[2][0].add(Fp2::ONE);
    assert_eq!(
        verify(&Blake3, &mut tr, &slot, &[], &proof),
        Err(SlotRefusal::Sumcheck(Refusal::RoundSum { round: 2 }))
    );
    assert_eq!((tr.state, tr.counter), (expected.state, expected.counter));
}

struct ScriptedSqueeze {
    at: u64,
    output: Digest,
}

impl StepHash for ScriptedSqueeze {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        if bytes.len() == 47 && &bytes[32..39] == b"squeeze" && bytes[39..] == self.at.to_le_bytes()
        {
            self.output
        } else {
            Blake3.digest(key, bytes)
        }
    }
}

#[test]
fn zero_c_stops_before_terminal_count() {
    let (mut tr, slot, mut proof, ..) = fixture();
    let hash = ScriptedSqueeze {
        at: tr.counter,
        output: [0; 32],
    };
    proof.terminals.clear();
    assert_eq!(
        verify(&hash, &mut tr, &slot, &[], &proof),
        Err(SlotRefusal::ZeroC)
    );
    assert_eq!((tr.state, tr.counter), (hash.output, hash.at + 1));
}

#[test]
fn both_degenerate_extension_draws_stop_before_terminals() {
    for low in [0, 1] {
        let (mut tr, slot, proof, ..) = fixture();
        assert_eq!(slot.extension_rounds, 1);
        let mut output = [0; 32];
        output[0] = low;
        let hash = ScriptedSqueeze {
            at: tr.counter + proof.rounds.len() as u64,
            output,
        };
        assert_eq!(
            verify(&hash, &mut tr, &slot, &[], &proof),
            Err(SlotRefusal::DegenerateExtension)
        );
        assert_eq!((tr.state, tr.counter), (output, hash.at + 1));
    }
}
