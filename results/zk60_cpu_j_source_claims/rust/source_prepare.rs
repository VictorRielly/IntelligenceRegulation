// Source slice for the verifier's wide-row claim conversion.

use crate::accumulator::{Claim, Part};
use crate::batch_claims::{ClaimKind, ClaimLayout, ClaimTerm, SourceClaim};
use crate::field::{Fp2, P};

#[derive(Debug, Eq, PartialEq)]
pub enum SourceRefusal {
    Geometry,
    Bounds,
    Arity,
    NonCanonical,
    EmptyClaim,
    SiteSchedule,
}

fn canonical(x: Fp2) -> bool {
    x.c0.0 < P && x.c1.0 < P
}

fn coefficient_prefix(coordinates: &[Fp2], end: usize, index: usize) -> Fp2 {
    let mut product = Fp2::ONE;
    let mut i = 0;
    while i < end {
        let bit = (index >> (end - i - 1)) & 1;
        let x = coordinates[i];
        let weight = if bit == 0 { Fp2::ONE.sub(x) } else { x };
        product = product.mul(weight);
        i += 1;
    }
    product
}

fn suffix(coordinates: &[Fp2], start: usize) -> Vec<Fp2> {
    let mut tail = Vec::new();
    let mut i = start;
    while i < coordinates.len() {
        tail.push(coordinates[i]);
        i += 1;
    }
    tail
}

fn term(layout: ClaimLayout, physical: usize, log: u32, coefficient: Fp2,
        point: Option<Vec<Fp2>>) -> ClaimTerm {
    let width = 1usize << layout.width_log;
    ClaimTerm {
        row: physical / width,
        column: physical % width,
        log,
        coefficient,
        point,
    }
}

fn check_data_part(layout: ClaimLayout, part: &Part, evaluation: bool) -> Result<usize, SourceRefusal> {
    if part.log_size >= usize::BITS as usize {
        return Err(SourceRefusal::Geometry);
    }
    let length = 1usize << part.log_size;
    match part.offset.checked_add(length) {
        Some(end) if end <= layout.message_words => {}
        _ => return Err(SourceRefusal::Bounds),
    }
    let point_len = if evaluation { part.log_size } else { 0 };
    if part.point.len() != point_len {
        return Err(SourceRefusal::Arity);
    }
    if !canonical(part.coefficient) {
        return Err(SourceRefusal::NonCanonical);
    }
    let mut i = 0;
    while i < part.point.len() {
        if !canonical(part.point[i]) {
            return Err(SourceRefusal::NonCanonical);
        }
        i += 1;
    }
    Ok(length)
}

fn chunk_log(width_log: u32, remaining: usize, logical: usize, physical: usize) -> u32 {
    let remaining_log = usize::BITS - remaining.leading_zeros() - 1;
    width_log.min(remaining_log).min(logical.trailing_zeros()).min(physical.trailing_zeros())
}

fn chunk_payload(part: &Part, evaluation: bool, log: u32, logical: usize) -> (Fp2, Option<Vec<Fp2>>) {
    if evaluation {
        let prefix = part.log_size - log as usize;
        let weight = coefficient_prefix(&part.point, prefix, logical >> log);
        (part.coefficient.mul(weight), Some(suffix(&part.point, prefix)))
    } else {
        (part.coefficient, None)
    }
}

pub fn split_data_part(layout: ClaimLayout, part: &Part, evaluation: bool) -> Result<Vec<ClaimTerm>, SourceRefusal> {
    let length = check_data_part(layout, part, evaluation)?;
    let mut terms = Vec::new();
    let mut logical = 0;
    while logical < length {
        let physical = part.offset + logical;
        let chunk_log = chunk_log(layout.width_log, length - logical, logical, physical);
        let (coefficient, point) = chunk_payload(part, evaluation, chunk_log, logical);
        terms.push(term(layout, physical, chunk_log, coefficient, point));
        logical += 1usize << chunk_log;
    }
    Ok(terms)
}

struct Site {
    ordinal: usize,
    data_count: usize,
    mask_coefficient: Fp2,
}

fn point_has_tail(point: &[Fp2], start: usize, tail: &[Fp2]) -> bool {
    if tail.len() != point.len() - start {
        return false;
    }
    let mut i = 0;
    while i < tail.len() {
        if point[start + i] != tail[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn same_data_shape(claim: &Claim, count: usize) -> bool {
    let main = &claim.parts[0];
    let mut i = 0;
    let mut matches = true;
    while i < count && matches {
        let part = &claim.parts[i];
        matches = part.log_size == main.log_size && point_has_tail(&main.point, 0, &part.point);
        i += 1;
    }
    matches
}

fn site_ordinal(layout: ClaimLayout, legacy_width: usize, real_offset: usize) -> Result<usize, SourceRefusal> {
    let relative = real_offset.checked_sub(layout.message_words).ok_or(SourceRefusal::SiteSchedule)?;
    let row = relative / legacy_width;
    let ordinal = row / 2;
    if row % 2 != 0 || ordinal >= layout.eval_sites {
        return Err(SourceRefusal::SiteSchedule);
    }
    Ok(ordinal)
}

fn mask_parts_match(main: &Part, re: &Part, im: &Part, legacy_log: usize, legacy_width: usize) -> bool {
    let log = main.log_size;
    let tail_log = log.min(legacy_log);
    let subcolumn = if log < legacy_log { main.offset % legacy_width } else { 0 };
    let mask_span_fits = match subcolumn.checked_add(1usize << tail_log) {
        Some(end) => end <= legacy_width,
        None => false,
    };
    re.offset % legacy_width == subcolumn
        && re.offset.checked_add(legacy_width) == Some(im.offset)
        && re.log_size == tail_log
        && im.log_size == tail_log
        && main.point.len() == log
        && point_has_tail(&main.point, log - tail_log, &re.point)
        && point_has_tail(&re.point, 0, &im.point)
        && mask_span_fits
}

fn mask_coefficients_match(re: Fp2, im: Fp2) -> bool {
    canonical(re) && !re.is_zero() && im == re.mul(Fp2::U)
}

fn check_site(layout: ClaimLayout, legacy_log: usize, claim: &Claim) -> Result<Site, SourceRefusal> {
    if !canonical(claim.value) {
        return Err(SourceRefusal::NonCanonical);
    }
    if claim.parts.len() <= 2 {
        return Err(SourceRefusal::SiteSchedule);
    }
    let n = claim.parts.len() - 2;
    let main = &claim.parts[0];
    let re = &claim.parts[n];
    let im = &claim.parts[n + 1];
    let legacy_width = 1usize << legacy_log;
    let ordinal = site_ordinal(layout, legacy_width, re.offset)?;
    if !mask_parts_match(main, re, im, legacy_log, legacy_width)
        || !same_data_shape(claim, n)
        || !mask_coefficients_match(re.coefficient, im.coefficient)
    {
        return Err(SourceRefusal::SiteSchedule);
    }
    Ok(Site { ordinal, data_count: n, mask_coefficient: re.coefficient })
}

fn collect_terms(layout: ClaimLayout, parts: &[Part], count: usize, evaluation: bool)
    -> Result<Vec<ClaimTerm>, SourceRefusal>
{
    if count == 0 {
        return Err(SourceRefusal::EmptyClaim);
    }
    let mut terms = Vec::new();
    let mut i = 0;
    while i < count {
        let mut split = split_data_part(layout, &parts[i], evaluation)?;
        terms.append(&mut split);
        i += 1;
    }
    Ok(terms)
}

fn site_summaries(layout: ClaimLayout, legacy_log: usize, claims: &[Claim]) -> Result<Vec<Site>, SourceRefusal> {
    if claims.len() != layout.eval_sites {
        return Err(SourceRefusal::SiteSchedule);
    }
    let mut summaries = Vec::with_capacity(claims.len());
    let mut i = 0;
    while i < claims.len() {
        summaries.push(check_site(layout, legacy_log, &claims[i])?);
        i += 1;
    }
    Ok(summaries)
}

fn build_site(layout: ClaimLayout, claim: &Claim, site: &Site, used: &mut [bool])
    -> Result<SourceClaim, SourceRefusal>
{
    if used[site.ordinal] {
        return Err(SourceRefusal::SiteSchedule);
    }
    used[site.ordinal] = true;
    let mut terms = collect_terms(layout, &claim.parts, site.data_count, true)?;
    let re = layout.message_words + 2 * site.ordinal;
    terms.push(term(layout, re, 0, site.mask_coefficient, None));
    terms.push(term(layout, re + 1, 0, site.mask_coefficient.mul(Fp2::U), None));
    Ok(SourceClaim { layout, kind: ClaimKind::Site(site.ordinal), value: claim.value, terms })
}

fn collect_sites(layout: ClaimLayout, legacy_log: usize, claims: &[Claim]) -> Result<Vec<SourceClaim>, SourceRefusal> {
    let summaries = site_summaries(layout, legacy_log, claims)?;
    let mut used = vec![false; layout.eval_sites];
    let mut result = Vec::with_capacity(claims.len());
    let mut i = 0;
    while i < claims.len() {
        let claim = build_site(layout, &claims[i], &summaries[i], &mut used)?;
        result.push(claim);
        i += 1;
    }
    Ok(result)
}

fn point_free(parts: &[Part]) -> bool {
    let mut i = 0;
    let mut empty = true;
    while i < parts.len() && empty {
        empty = parts[i].point.is_empty();
        i += 1;
    }
    empty
}

fn make_sources(a: &[Claim], h: &[Claim], balance: &Claim,
                a_layout: ClaimLayout, h_layout: ClaimLayout, legacy_log: usize)
    -> Result<(Vec<SourceClaim>, Vec<SourceClaim>), SourceRefusal>
{
    if balance.value != Fp2::ZERO || !point_free(&balance.parts) {
        return Err(SourceRefusal::SiteSchedule);
    }
    if a_layout.width_log != h_layout.width_log || a_layout.rows.checked_add(h_layout.rows).is_none() {
        return Err(SourceRefusal::Geometry);
    }
    let a_prepared = collect_sites(a_layout, legacy_log, a)?;
    let mut h_prepared = collect_sites(h_layout, legacy_log, h)?;
    let terms = collect_terms(h_layout, &balance.parts, balance.parts.len(), false)?;
    h_prepared.push(SourceClaim { layout: h_layout, kind: ClaimKind::Sum, value: Fp2::ZERO, terms });
    Ok((a_prepared, h_prepared))
}

pub fn prepare_installed(a: &[Claim], h_with_balance: &[Claim])
    -> Result<(Vec<SourceClaim>, Vec<SourceClaim>), SourceRefusal>
{
    let Some((balance, h)) = h_with_balance.split_last() else {
        return Err(SourceRefusal::SiteSchedule);
    };
    let a_layout = ClaimLayout {
        width_log: 20, message_words: 37_355_520, eval_sites: 111, rows: 36, capacity_words: 37_748_736,
    };
    let h_layout = ClaimLayout {
        width_log: 20, message_words: 41_222_144, eval_sites: 44, rows: 40, capacity_words: 41_943_040,
    };
    make_sources(a, h, balance, a_layout, h_layout, 14)
}
