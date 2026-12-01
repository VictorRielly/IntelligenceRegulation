#!/usr/bin/env python3
"""Replace the unapplied JSON-dependent draft with a std-only D78 index."""
import datetime
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PB = Path('hashline/src/private_block')


def item(text, marker):
    a = text.index(marker)
    b = text.index('{', a)
    depth = 0
    for i in range(b, len(text)):
        depth += (text[i] == '{') - (text[i] == '}')
        if depth == 0:
            return text[a:i + 1]
    raise ValueError(marker)


def main():
    out = HERE / 'd78-capture-index146'
    out.mkdir()
    base = HERE / 'source-d78-142'
    prior = HERE / 'd78-capture-index138'
    pi = (prior / PB / 'plane_index.rs').read_text()
    before = (base / PB / 'plane_index.rs').read_text()
    assert pi.startswith(before)
    render = (HERE / 'd78_index_render146.rs.txt').read_text().rstrip()
    pi = pi.replace(item(pi, '    pub(super) fn render_d78('), render.lstrip(), 1)
    tests = (prior / PB / 'w16r3_tests.rs').read_text()
    old = item(tests, 'fn d78_plane_index_has_physical_slots_aliases_and_compact_piece_geometry(')
    tests = tests.replace(old, TEST, 1)
    patches = []
    for name, text in [('plane_index.rs', pi), ('w16r3_tests.rs', tests)]:
        assert 'serde_json' not in text
        path = out / PB / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        r = subprocess.run(['rustfmt', '--edition', '2021', '--config', 'skip_children=true',
                            '--emit', 'stdout', str(path)], stdout=subprocess.DEVNULL,
                           stderr=subprocess.PIPE, timeout=30)
        assert r.returncode == 0, r.stderr.decode()
        original = (base / PB / name).read_text()
        patches.append(''.join(difflib.unified_diff(original.splitlines(True), text.splitlines(True),
                       fromfile='a/' + str(PB / name), tofile='b/' + str(PB / name))))
    patch = HERE / 'D78_CAPTURE_INDEX_146.patch'
    with patch.open('x') as f:
        f.write(''.join(patches))
    files = [Path(__file__), HERE / 'd78_index_render146.rs.txt', patch,
             HERE / 'SOURCE-d78-142.json', prior / PB / 'plane_index.rs',
             out / PB / 'plane_index.rs', out / PB / 'w16r3_tests.rs']
    report = {'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'status': 'UNAPPLIED_STD_ONLY_D78_INDEX_PARSE_PASS',
              'base': 'SOURCE-d78-142.json', 'supersedes_unapplied': 'D78_CAPTURE_INDEX_138.json',
              'reason': 'The earlier draft used serde_json, which is absent from the fixed native dependency graph. Render directly with std::io::Write, preserving Cargo.toml/Cargo.lock and every legacy code byte.',
              'scope': 'Physical B2/logical slot references, paired helper aliases and explicit B3 piece row/offset geometry; not a complete capture adapter.',
              'applied': False, 'native_tests_passed': False, 'privacy_acceptance': False,
              'pins': {str(p.relative_to(HERE)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
    with (HERE / 'D78_CAPTURE_INDEX_146.json').open('x') as f:
        json.dump(report, f, indent=2)
        f.write('\n')
    print(json.dumps({'prepared_files': 2, 'rust_parse': 'PASS', 'new_dependencies': 0,
                      'native_build': False, 'legacy_prefix_exact': pi.startswith(before)}))


TEST = r'''fn d78_plane_index_has_physical_slots_aliases_and_compact_piece_geometry() {
    use super::plane_index;
    for spec in shape::W16R3_PROFILES.iter() {for gate in 17..=24 {
        let sh=built(spec.profile).with_accuracy_gate_shift(gate).unwrap();let lay=Layout::for_shape(&sh).unwrap();
        let index=plane_index::build_d78(&lay).unwrap();let bytes=index.render_d78(&lay).unwrap();
        let text=String::from_utf8(bytes).unwrap();
        assert!(text.contains("\"row_encoding\":\"Coefficients\""));
        assert!(text.contains("\"logical_slot_planes\":["));
        assert!(text.contains("\"slot_planes\":["));
        assert_eq!(index.slots.len(),sh.n_slots());
        assert_eq!(index.d78_physical_refs(&lay).unwrap().len(),lay.n_slots());
        for (p,refs) in lay.proof_plan().iter().zip(index.d78_physical_refs(&lay).unwrap()) {assert_eq!(p.terms,refs.len());}
        if let Some(pieces)=super::b3_features::pieces(&sh) {
            assert_eq!(pieces.iter().map(|p|p.words/lay.n()).collect::<Vec<_>>(),vec![64,32,16]);
            for plane in index.a.iter().filter(|p|p.dom==super::layout::Dom::F) {
                assert_eq!(pieces.iter().map(|p|p.words/lay.n()).sum::<usize>(),plane.rows);
            }
            assert_eq!(text.matches("\"coordinate_kind\":\"packed-three-feature-pieces\"").count(),
                index.a.iter().filter(|p|p.dom==super::layout::Dom::F).count()+index.h.iter().filter(|p|p.dom==super::layout::Dom::F).count());
        }
        assert_eq!(index.h.len(),sh.h_plane_doms().len());
        assert_eq!(index.a.len(),sh.a_plane_doms().len());
    }}
}'''


if __name__ == '__main__':
    main()
