//! **D63 lane J4 (Lean, 2026-12-02): J's census agreement corpus.**
//!
//! TEST ONLY, a child of `joint_boundary` (registered there by one
//! `#[cfg(test)]` line) so it drives the verifier's own private census
//! (`StageIo::verifier` -> `StageIo::record` -> `ClaimCensus::push`, then
//! `ClaimCensus::into_wide`) and the prover's pair custody
//! (`PairOwner::for_stage(..).take(..)`, `PairOwner::finish`) exactly as the
//! joint run calls them. No production path calls this module and nothing in
//! it is secret: every value is a deterministic pseudo-random public word.
//!
//! It writes a text corpus to `$J4_CORPUS_OUT` (default: the system temp
//! directory, `j4_census_corpus.txt`), one record per line, numbers decimal:
//! * `SCHED <stage> <k> <lane> <site or -1>`: `Stage::site` (`I` = IN-C,
//!   `B` = block `k`, `O` = OUT-C; lane `i` = In, `o` = Out);
//! * `CASE <id> <verdict>` then one `T` line per IO terminal in run order,
//!   then `END`; verdict `A` (accepted, `into_wide` included) or `R <i>`
//!   (refused at terminal `i`; `i` = the terminal count means `into_wide`);
//!   `T <stage> <k> <lane> <nslices> (<offset> <c0> <c1>)* <log> <npoint>
//!   (<c0> <c1>)* <cd c0> <cd c1> <cm c0> <cm c1> <value c0> <value c1>`,
//!   each `Fp2` as its two RAW limbs (non-canonical ones included);
//! * `PAIR <id> <verdict> <n> (<stage> <k> <lane>)*`: the prover's pair takes
//!   then `finish`, verdict as above.
//!
//! The Lean side is `formal/ZK60Formal/J4CorpusCheck.lean`.

use super::*;

const PAD: u64 = P;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn canon(&mut self) -> Fp2 { Fp2::new(Fp(self.below(PAD)), Fp(self.below(PAD))) }
    fn nonzero(&mut self) -> Fp2 {
        loop {
            let x = self.canon();
            if !x.is_zero() { return x; }
        }
    }
}

#[derive(Clone)]
struct Term {
    stage: Stage,
    lane: Lane,
    slices: Vec<(usize, Fp2)>,
    log: usize,
    point: Vec<Fp2>,
    cd: Fp2,
    cm: Fp2,
    value: Fp2,
}

fn schedule() -> Vec<(Stage, Lane)> {
    let mut out = vec![(Stage::InC, Lane::Out)];
    for k in 0..BLOCKS {
        out.push((Stage::Block(k), Lane::In));
        out.push((Stage::Block(k), Lane::Out));
    }
    out.push((Stage::OutC, Lane::In));
    out
}

/// One honest-looking terminal at `(stage, lane)` with cube log `log`.
fn term(rng: &mut Rng, stage: Stage, lane: Lane, log: usize) -> Term {
    let span = 1usize << log;
    let offset = (rng.below((WIDTH / span) as u64) as usize) * span;
    Term {
        stage,
        lane,
        slices: vec![(offset, rng.nonzero())],
        log,
        point: (0..log).map(|_| rng.canon()).collect(),
        cd: rng.nonzero(),
        cm: rng.nonzero(),
        value: rng.canon(),
    }
}

/// A valid census: every scheduled site once, in order. `mode` picks the cube logs.
fn valid(rng: &mut Rng, mode: u32) -> Vec<Term> {
    schedule()
        .into_iter()
        .enumerate()
        .map(|(i, (stage, lane))| {
            let log = match mode {
                0 => rng.below(4) as usize,
                1 => rng.below(WIDTH_LOG as u64 + 1) as usize,
                2 => if i % 2 == 0 { WIDTH_LOG as usize } else { 0 },
                _ => i % (WIDTH_LOG as usize + 1),
            };
            let mut t = term(rng, stage, lane, log);
            if mode == 2 && i % 4 == 1 {
                t.slices[0].0 = WIDTH - 1; // the last column of the plane, log 0
            }
            t
        })
        .collect()
}

/// The verifier's census, exactly as the joint run drives it.
fn census_verdict(terms: &[Term]) -> Option<usize> {
    let mut census = ClaimCensus::new();
    for (i, t) in terms.iter().enumerate() {
        let mut io = StageIo::verifier(t.stage, &mut census);
        if io.record(t.lane, &t.slices, t.log, t.point.clone(), t.cd, t.cm, t.value).is_err() {
            return Some(i);
        }
    }
    match census.into_wide() {
        Ok(_) => None,
        Err(_) => Some(terms.len()),
    }
}

/// The prover's pair custody, exactly as the joint prover drives it.
fn pair_verdict(takes: &[(Stage, Lane)]) -> Option<usize> {
    let mut owner = PairOwner {
        config: JointConfig::SHIELD_3B,
        pairs: (0..SITES).map(|i| [Fp(i as u64 + 1), Fp(i as u64 + 1001)]).collect(),
        next: 0,
    };
    for (i, &(stage, lane)) in takes.iter().enumerate() {
        let taken = owner.for_stage(stage).take(lane);
        match taken {
            Ok(v) => assert_eq!(v, Fp2::new(Fp(owner.next as u64), Fp(owner.next as u64 + 1000))),
            Err(_) => return Some(i),
        }
    }
    match owner.finish() {
        Ok(()) => None,
        Err(_) => Some(takes.len()),
    }
}

fn stage_words(stage: Stage) -> String {
    match stage {
        Stage::InC => "I 0".into(),
        Stage::Block(k) => format!("B {k}"),
        Stage::OutC => "O 0".into(),
    }
}

fn lane_word(lane: Lane) -> &'static str {
    match lane {
        Lane::In => "i",
        Lane::Out => "o",
    }
}

fn verdict_words(v: Option<usize>) -> String {
    match v {
        None => "A".into(),
        Some(i) => format!("R {i}"),
    }
}

fn fp2_words(x: Fp2) -> String { format!("{} {}", x.c0.0, x.c1.0) }

fn write_case(out: &mut String, id: &str, terms: &[Term]) -> Option<usize> {
    let v = census_verdict(terms);
    out.push_str(&format!("CASE {id} {}\n", verdict_words(v)));
    for t in terms {
        out.push_str(&format!("T {} {} {}", stage_words(t.stage), lane_word(t.lane), t.slices.len()));
        for (off, c) in &t.slices {
            out.push_str(&format!(" {off} {}", fp2_words(*c)));
        }
        out.push_str(&format!(" {} {}", t.log, t.point.len()));
        for x in &t.point {
            out.push_str(&format!(" {}", fp2_words(*x)));
        }
        out.push_str(&format!(" {} {} {}\n", fp2_words(t.cd), fp2_words(t.cm), fp2_words(t.value)));
    }
    out.push_str("END\n");
    v
}

fn write_pair(out: &mut String, id: &str, takes: &[(Stage, Lane)]) -> Option<usize> {
    let v = pair_verdict(takes);
    out.push_str(&format!("PAIR {id} {} {}", verdict_words(v), takes.len()));
    for &(s, l) in takes {
        out.push_str(&format!(" {} {}", stage_words(s), lane_word(l)));
    }
    out.push('\n');
    v
}

#[test]
fn j4_census_corpus_export() {
    let mut out = String::from("J4CORPUS 1\n");
    let mut counts = [0usize; 3]; // [accepted censuses, refused censuses, pair cases]

    // the site schedule over a grid of stages and both lanes
    let mut stages = vec![Stage::InC, Stage::OutC];
    stages.extend((0..=31).map(Stage::Block));
    stages.extend([Stage::Block(1000), Stage::Block(usize::MAX)]);
    for &s in &stages {
        for l in [Lane::In, Lane::Out] {
            let site = s.site(l).map(|x| x.ordinal() as i64).unwrap_or(-1);
            out.push_str(&format!("SCHED {} {} {site}\n", stage_words(s), lane_word(l)));
        }
    }

    let mut rng = Rng(0x4a34_2026_1202);
    let tally = |v: Option<usize>, counts: &mut [usize; 3]| if v.is_none() { counts[0] += 1 } else { counts[1] += 1 };

    // valid censuses: they must be accepted
    for (id, mode) in [(0u32, 0u32), (1, 0), (2, 1), (3, 1), (4, 2), (5, 3)] {
        let terms = valid(&mut rng, mode);
        let v = write_case(&mut out, &format!("valid{id}"), &terms);
        assert_eq!(v, None, "valid census {id} refused");
        tally(v, &mut counts);
    }
    // valid edge values: canonical maxima and a mask with one zero limb
    {
        let mut terms = valid(&mut rng, 0);
        let max = Fp2::new(Fp(P - 1), Fp(P - 1));
        terms[0].cm = Fp2::new(Fp(0), Fp(1));
        terms[1].cm = Fp2::new(Fp(5), Fp(0));
        terms[2].value = max;
        terms[3].point = vec![max; terms[3].log];
        terms[4].cd = Fp2::ONE;
        terms[5].slices[0].1 = max;
        terms[6].cm = max;
        let v = write_case(&mut out, "valid_edges", &terms);
        assert_eq!(v, None, "valid edge census refused");
        tally(v, &mut counts);
    }

    // refusal cases: mutate a valid base at a site
    let sites_at = [0usize, 1, 2, 27, 52, 53];
    let base = valid(&mut rng, 0);
    let case = |name: String, terms: Vec<Term>, counts: &mut [usize; 3], out: &mut String| {
        let v = write_case(out, &name, &terms);
        tally(v, counts);
    };
    // These forms differ only in cd; cm and the unit slice coefficient are both nonzero.
    let mut cd_positive = base.clone();
    cd_positive[0].slices[0].1 = Fp2::ONE;
    cd_positive[0].cd = Fp2::ONE;
    let mut cd_zero = cd_positive.clone();
    cd_zero[0].cd = Fp2::ZERO;
    assert_eq!(census_verdict(&cd_positive), None);
    assert_eq!(census_verdict(&cd_zero), Some(0));
    case("cd_one_positive".into(), cd_positive, &mut counts, &mut out);
    case("cd_zero_negative".into(), cd_zero, &mut counts, &mut out);
    let bad_fp = [(P, 0u64), (0, P), (P, P), (u64::MAX, 1), (P + 1, 0), (0, u64::MAX)];
    for &j in &sites_at {
        // off-schedule stage/lane
        for (si, (s, l)) in [(Stage::InC, Lane::In), (Stage::OutC, Lane::Out), (Stage::Block(26), Lane::In),
                             (Stage::Block(26), Lane::Out), (Stage::Block(1000), Lane::In)].into_iter().enumerate() {
            let mut t = base.clone();
            t[j].stage = s;
            t[j].lane = l;
            case(format!("offsched{si}_at{j}"), t, &mut counts, &mut out);
        }
        // the other lane of the same stage, and a neighbouring block (on schedule, wrong order)
        {
            let mut t = base.clone();
            t[j].lane = if t[j].lane == Lane::In { Lane::Out } else { Lane::In };
            case(format!("otherlane_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            t[j].stage = match t[j].stage { Stage::Block(k) => Stage::Block(k + 1), Stage::InC => Stage::Block(0), Stage::OutC => Stage::Block(25) };
            case(format!("otherstage_at{j}"), t, &mut counts, &mut out);
        }
        // swap, skip, duplicate, truncate
        if j + 1 < base.len() {
            let mut t = base.clone();
            t.swap(j, j + 1);
            case(format!("swap_at{j}"), t, &mut counts, &mut out);
        }
        {
            let mut t = base.clone();
            t.remove(j);
            case(format!("skip_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            let dup = t[j].clone();
            t.insert(j + 1, dup);
            case(format!("dup_at{j}"), t, &mut counts, &mut out);
            case(format!("trunc_at{j}"), base[..j].to_vec(), &mut counts, &mut out);
        }
        // record: slice count, cube log over u32
        {
            let mut t = base.clone();
            t[j].slices.clear();
            case(format!("slices0_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            let extra = t[j].slices[0];
            t[j].slices.push(extra);
            case(format!("slices2_at{j}"), t, &mut counts, &mut out);
            for (li, log) in [(1usize << 32), (1usize << 32) + 3].into_iter().enumerate() {
                let mut t = base.clone();
                t[j].log = log;
                t[j].point = vec![];
                case(format!("logu32_{li}_at{j}"), t, &mut counts, &mut out);
            }
        }
        // push: span, alignment, plane end, point length
        for (li, log) in [20usize, 63, 64, 128].into_iter().enumerate() {
            let mut t = base.clone();
            t[j].log = log;
            t[j].slices[0].0 = 0;
            t[j].point = vec![Fp2::ONE; log.min(20)];
            case(format!("span{li}_at{j}"), t, &mut counts, &mut out);
        }
        {
            let mut t = base.clone();
            t[j].log = 2;
            t[j].point = vec![Fp2::ONE; 2];
            t[j].slices[0].0 = 4 * 7 + 1;
            case(format!("unaligned_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            t[j].log = 0;
            t[j].point = vec![];
            t[j].slices[0].0 = WIDTH;
            case(format!("pastplane0_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            t[j].log = WIDTH_LOG as usize;
            t[j].point = vec![Fp2::ONE; WIDTH_LOG as usize];
            t[j].slices[0].0 = WIDTH;
            case(format!("pastplane19_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            t[j].log = 0;
            t[j].point = vec![];
            t[j].slices[0].0 = usize::MAX;
            case(format!("pastplanemax_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            let n = t[j].point.len();
            t[j].point.push(Fp2::ONE);
            case(format!("pointlong_at{j}"), t, &mut counts, &mut out);
            if n > 0 {
                let mut t = base.clone();
                t[j].point.pop();
                case(format!("pointshort_at{j}"), t, &mut counts, &mut out);
            }
        }
        // words: cm zero / non-canonical, value, point, coefficient and cd inputs
        {
            let mut t = base.clone();
            t[j].cm = Fp2::ZERO;
            case(format!("cmzero_at{j}"), t, &mut counts, &mut out);
        }
        for (bi, &(a, b)) in bad_fp.iter().enumerate() {
            let w = Fp2::new(Fp(a), Fp(b));
            let mut t = base.clone();
            t[j].cm = w;
            case(format!("cmbad{bi}_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            t[j].value = w;
            case(format!("valbad{bi}_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            t[j].log = 1;
            t[j].slices[0].0 = 0;
            t[j].point = vec![Fp2::ONE, w];
            t[j].log = 2;
            case(format!("ptbad{bi}_at{j}"), t, &mut counts, &mut out);
            // the coefficient and cd enter only through coefficient*cd (Fp2::mul): the verdict is the product's
            let mut t = base.clone();
            t[j].slices[0].1 = w;
            case(format!("coefin{bi}_at{j}"), t, &mut counts, &mut out);
            let mut t = base.clone();
            t[j].cd = w;
            case(format!("cdin{bi}_at{j}"), t, &mut counts, &mut out);
        }
    }
    // whole-run shapes
    case("empty".into(), vec![], &mut counts, &mut out);
    {
        let mut t = base.clone();
        let last = t[SITES - 1].clone();
        t.push(last);
        case("extra_after_54".into(), t, &mut counts, &mut out);
        let mut t = base.clone();
        t.reverse();
        case("reversed".into(), t, &mut counts, &mut out);
    }

    // pair custody
    let sched = schedule();
    let pair = |name: &str, takes: Vec<(Stage, Lane)>, counts: &mut [usize; 3], out: &mut String| {
        write_pair(out, name, &takes);
        counts[2] += 1;
    };
    assert_eq!(pair_verdict(&sched), None, "the schedule's takes must pass");
    pair("valid", sched.clone(), &mut counts, &mut out);
    pair("empty", vec![], &mut counts, &mut out);
    for &j in &sites_at {
        let mut t = sched.clone();
        t.remove(j);
        pair(&format!("skip_at{j}"), t, &mut counts, &mut out);
        let mut t = sched.clone();
        t.insert(j + 1, sched[j]);
        pair(&format!("dup_at{j}"), t, &mut counts, &mut out);
        pair(&format!("trunc_at{j}"), sched[..j].to_vec(), &mut counts, &mut out);
        if j + 1 < sched.len() {
            let mut t = sched.clone();
            t.swap(j, j + 1);
            pair(&format!("swap_at{j}"), t, &mut counts, &mut out);
        }
        let mut t = sched.clone();
        t[j] = (Stage::Block(26), Lane::In);
        pair(&format!("offsched_at{j}"), t, &mut counts, &mut out);
    }
    {
        let mut t = sched.clone();
        t.push((Stage::OutC, Lane::In));
        pair("extra_after_54", t, &mut counts, &mut out);
    }

    let path = std::env::var_os("J4_CORPUS_OUT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::env::temp_dir().join("j4_census_corpus.txt"));
    std::fs::write(&path, &out).expect("write the J4 corpus");
    println!("J4 corpus: {} bytes, {} accepted and {} refused censuses, {} pair cases, written to {}",
             out.len(), counts[0], counts[1], counts[2], path.display());
}
