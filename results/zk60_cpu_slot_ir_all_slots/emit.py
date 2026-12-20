"""Convert native captures into one Lean module using a shared slot schema."""
import json
import re
import sys
from pathlib import Path


def integer(text):
    if not re.fullmatch(r'[0-9]+', text):
        raise ValueError(f'expected a natural number, got {text!r}')
    return str(int(text))


def items(values):
    return '[' + ', '.join(values) + ']'


def word(real, imaginary):
    return f'(fp2 {integer(real)} {integer(imaginary)})'


def word_pairs(text):
    if text == '-':
        return '[]'
    words = text.split(',')
    return items(word(real, imaginary) for real, imaginary in zip(words[::2], words[1::2], strict=True))


def coef(text):
    real, imaginary, label = text.split(':', 2)
    if label == 'one':
        origin = '.one'
    elif label == 'neg-one':
        origin = '.negOne'
    elif label.startswith('kbase:'):
        origin = '.constant'
    elif match := re.fullmatch(r'chal:(mu|nu)\[([0-9]+)\]', label):
        origin = f'.slotDraw .{match[1]} {integer(match[2])}'
    elif match := re.fullmatch(r'chal:zeta\^([0-9]+)', label):
        origin = f'.zeta {integer(match[1])}'
    elif label.startswith('chal:'):
        origin = f'.named {json.dumps(label.removeprefix("chal:"))}'
    else:
        raise ValueError(f'unknown coefficient origin {label!r}')
    return f'⟨{word(real, imaginary)}, {origin}⟩'


def factor_list(text):
    if text == '-':
        return '[]'
    return items(f'.{ {"n": "node", "t": "tab"}[part[0]] } {integer(part[1:])}' for part in text.split('.'))


def node(row):
    if row[2] == 'A':
        const, terms = row[3:]
        affine = []
        if terms != '-':
            for term in terms.split(';'):
                coefficient, table = term.split('@')
                assert table.startswith('t')
                affine.append(f'({coef(coefficient)}, {integer(table[1:])})')
        return f'.affine {coef(const)} {items(affine)}'
    assert row[2] == 'S'
    subs = []
    if row[3] != '-':
        for term in row[3].split(';'):
            coefficient, factors = term.split('@')
            subs.append(f'⟨{coef(coefficient)}, {factor_list(factors)}⟩')
    return f'.sum {items(subs)}'


def coord(text):
    kind, payload = text[0], text[1:]
    if kind == 'f':
        return f'.fixed {word(*payload.split(":"))}'
    return f'.{ {"r": "rho", "b": "flip"}[kind] } {integer(payload)}'


def table(row):
    if row[1] == 'eq':
        return f'.eq {integer(row[2])} {word_pairs(row[3])}'
    if row[1] == 'pub':
        return '.pub'
    assert row[1] == 'priv'
    cm, log, mask, ext = map(integer, row[2:6])
    slices = []
    for component in row[6].split(';'):
        offset, real, imaginary = component.split(':')
        slices.append(f'({integer(offset)}, {word(real, imaginary)})')
    coords = items(map(coord, row[7].split(';')))
    return f'.priv {cm} {items(slices)} {log} {coords} {mask} {ext}'


def emit_calibrations(source):
    text = source.read_text()
    match = re.search(r'def shieldExportU1\s*:\s*List ShieldLayer\s*:=\s*\[([^\]]+)\]', text, re.S)
    if match is None:
        raise ValueError('shieldExportU1 calibration rows are missing')
    rows = [tuple(integer(part.strip()) for part in row.split(','))
            for row in re.findall(r'⟨([^⟩]+)⟩', match[1])]
    if len(rows) != 26 or any(len(row) != 8 for row in rows):
        raise ValueError('expected 26 installed calibration rows, with eight fields each')
    for row in rows:
        print(' '.join(row))


def instrument_builder(directory):
    pattern = r'\bnonzero\(\s*tr\.challenge_fp2_vec\(([0-9]+)\)\s*\)'
    for name in ('argument.rs', 'argument_accuracy.rs'):
        path = directory / name
        source, count = re.subn(pattern, r'capture_nonzero(tr, \1)', path.read_text())
        remaining = re.findall(r'\bnonzero\s*\(', source)
        if count == 0 or len(remaining) != int(name == 'argument.rs'):
            raise ValueError(f'{name}: unexpected nonzero call sites')
        if name == 'argument.rs':
            source += '\n' + Path(__file__).with_name('capture_nonzero.rs').read_text()
        path.write_text(source)


def read_capture(base):
    irs = json.loads(base.with_suffix('.json').read_text())['slots']
    slots = []
    definitions = []
    current = None
    for line in base.with_suffix('.txt').read_text().splitlines():
        row = line.split(' ')
        match row[0]:
            case 'CASE':
                layer, groups, cn_a, cn_m, io_in, io_out = map(integer, row[1:])
                assert base.name == f'layer-{int(layer):02}'
            case 'SHIFTS':
                sh_ao, sh_s, sh_h, sh_z, gate = map(integer, row[1:])
            case 'LOGUP':
                beta, gamma, alpha = (word(*x.split(':')) for x in row[1:])
            case 'SLOT':
                assert current is None and len(slots) == int(row[1])
                current = {'draws': None, 'nonzero': None, 'tables': [], 'hosts': [], 'nodes': [],
                           'terms': [], 'ir_tables': []}
            case 'DRAWS':
                current['draws'] = word_pairs(row[1])
            case 'NONZERO':
                current['nonzero'] = items(map(integer, row[1:]))
            case 'TAB':
                current['tables'].append(table(row))
            case 'HOST':
                current['hosts'].append(f'({integer(row[1])}, {word(*row[2].split(":"))})')
            case 'NODE':
                assert int(row[1]) == len(current['nodes'])
                current['nodes'].append(node(row))
            case 'TERM':
                wrapper = '[]' if row[2] == '-' else items(map(integer, row[2].split(',')))
                current['terms'].append(f'⟨{coef(row[1])}, {wrapper}, {factor_list(row[3])}⟩')
            case 'END':
                index = len(slots)
                assert index == int(row[1]) and current['draws'] is not None and current['nonzero'] is not None
                labels = irs[index]['tables']
                assert [t['id'] for t in labels] == list(range(len(current['tables'])))
                provenance = items(json.dumps(t['prov']) for t in labels)
                name = f'observedLayer{layer}_{index}'
                types = {'tables': 'Table', 'ir_tables': 'String', 'nodes': 'Body Coefficient'}
                lists = {}
                for key, item_type in types.items():
                    values = current[key]
                    hunks = [values[i:i + 16] for i in range(0, len(values), 16)]
                    chunks = []
                    for number, hunk in enumerate(hunks):
                        chunk = f'{name}_{key}_{number}'
                        definitions.append(f'private def {chunk} : List ({item_type}) := {items(hunk)}')
                        chunks.append(chunk)
                    lists[key] = f'({items(chunks)}.flatten)'
                record = '⟨' + ',\n    '.join((
                    current['draws'], current['nonzero'], lists['tables'], lists['ir_tables'], provenance,
                    items(current['hosts']),
                    '⟨' + lists['nodes'] + ', ' + items(current['terms']) + '⟩',
                )) + '⟩'
                definitions.append(f'private def {name} : CapturedSlot :=\n  {record}')
                slots.append(name)
                current = None
            case 'IRTAB':
                assert int(row[1]) == len(current['ir_tables'])
                current['ir_tables'].append(json.dumps(' '.join(row[2:])))
            case 'IR' | 'NLABEL':
                pass
            case _:
                raise ValueError(f'unknown record: {line}')
    assert current is None and len(slots) == len(irs) == 23
    name = f'observedLayer{layer}'
    definitions.append(f'''def {name} : Capture :=
  ⟨{layer}, {groups}, {cn_a}, {cn_m}, {sh_ao}, {sh_s}, {sh_h}, {sh_z}, {gate}, {io_in}, {io_out},
    {beta}, {gamma}, {alpha}, {items(slots)}⟩''')
    return name, '\n\n'.join(definitions)


if sys.argv[1:] == ['--proofs']:
    print('import SlotLayouts.Captured\n\nnamespace SlotLayouts')
    for groups, layer in ((3, 0), (4, 2)):
        print(f'\ntheorem layer_{groups} : observedLayer{layer}.layerMatches = true := by decide')
        print(f'#print axioms layer_{groups}')
        for slot in range(23):
            name = f'slot_{groups}_{slot}'
            print(f'theorem {name} : observedLayer{layer}.diffAt {slot} = none := by decide +kernel')
            print(f'#print axioms {name}')
    print('\nend SlotLayouts')
elif len(sys.argv) == 3 and sys.argv[1] == '--calibrations':
    emit_calibrations(Path(sys.argv[2]))
elif len(sys.argv) == 3 and sys.argv[1] == '--instrument':
    instrument_builder(Path(sys.argv[2]))
else:
    print('import SlotLayouts.Model\n\nnamespace SlotLayouts\n\nopen ZK60.Exec ZK60.Exec.Slot ZK60.Exec.Block')
    captures = []
    for arg in sys.argv[1:]:
        name, definitions = read_capture(Path(arg))
        captures.append(name)
        print(f'\n{definitions}')
    print(f'\ndef captures : List Capture := {items(captures)}\n\nend SlotLayouts')
