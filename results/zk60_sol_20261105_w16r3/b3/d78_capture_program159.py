"""Unapplied D78 public terminal-program checker.

The caller must authenticate the native profile, physical schedule, source
pins, transcript and PCS openings. This module is a component of that future
gate; it does not admit a capture or make a privacy claim on its own.
"""
import json

P = 0xFFFFFFFF00000001
ZERO = (0, 0)
ONE = (1, 0)


class InvalidProgram(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidProgram(message)


def integer(value, limit, label):
    require(type(value) is int and 0 <= value < limit, label)
    return value


def field(value):
    require(isinstance(value, (list, tuple)) and len(value) == 2, 'Fp2 pair')
    return tuple(integer(x, P, 'noncanonical field coordinate') for x in value)


def add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def mul(a, b):
    return ((a[0]*b[0] + 7*a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)


def complement(a):
    return ((1-a[0]) % P, -a[1] % P)


def product(values, initial=ONE):
    for value in values:
        initial = mul(initial, value)
    return initial


def strict_json(raw):
    def object_pairs(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, 'duplicate JSON key')
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=object_pairs)


def evaluate_polynomial(graph, values, *, logical_first, main, extension, degree):
    require(graph.get('schema') == 'D78-public-terminal-polynomial/1', 'polynomial schema')
    for name, want in [('logical_first', logical_first), ('main', main),
                       ('extension', extension), ('degree', degree), ('table_count', len(values))]:
        require(type(graph.get(name)) is int and graph[name] == want, 'polynomial ' + name)
    require(0 < len(values) < 65536 and len(graph['nodes']) < 65536, 'native graph index range')
    values = [field(v) for v in values]
    nodes, degrees = [], []

    def factor(f):
        require(type(f) is dict and len(f) == 1, 'factor grammar')
        if 'table' in f:
            return values[integer(f['table'], len(values), 'table reference')], 1
        require('node' in f, 'factor kind')
        index = integer(f['node'], len(nodes), 'forward or missing node')
        return nodes[index], degrees[index]

    def term_value(coefficient, factors):
        value, term_degree = field(coefficient), 0
        for f in factors:
            v, d = factor(f)
            value, term_degree = mul(value, v), term_degree + d
        return value, term_degree

    for index, node in enumerate(graph['nodes']):
        require(type(node.get('id')) is int and node['id'] == index, 'node ID')
        if node['body'] == 'affine':
            value = field(node['constant'])
            for term in node['terms']:
                table = integer(term['table'], len(values), 'affine table reference')
                value = add(value, mul(field(term['coefficient']), values[table]))
            node_degree = int(bool(node['terms']))
        else:
            require(node['body'] == 'sum', 'node body')
            value, node_degree = ZERO, 0
            for term in node['subterms']:
                part, d = term_value(term['coefficient'], term['factors'])
                value, node_degree = add(value, part), max(node_degree, d)
        require(type(node['degree']) is int and node['degree'] == node_degree, 'node degree')
        nodes.append(value)
        degrees.append(node_degree)
    result, attained = ZERO, 0
    for term in graph['terms']:
        part, d = term_value(term['coefficient'], term['inner'])
        for table in term['wrapper']:
            part = mul(part, values[integer(table, len(values), 'wrapper table reference')])
            d += 1
        result, attained = add(result, part), max(attained, d)
    require(attained <= degree, 'polynomial exceeds physical degree')
    return result


def eq_point(a, b):
    require(len(a) == len(b), 'equality dimension')
    return product(add(mul(x, y), mul(complement(x), complement(y))) for x, y in zip(a, b))


def mle(values, point):
    require(len(values) == 1 << len(point), 'local public table length')
    work = [field(v) for v in values]
    for r in point:
        half = len(work) // 2
        work = [add(mul(complement(r), a), mul(r, b)) for a, b in zip(work[:half], work[half:])]
    return work[0]


def table_values(tables, terminals, rho, *, main, extension, public_values):
    """Reconstruct the native polynomial inputs from published observations.

    public_values resolves the existing inline/side-store public table format
    and checks its length/digest. All other inputs here are public transcript
    values. Claim descriptors still need the enclosing PCS gate's checks.
    """
    require(type(main) is int and type(extension) is int and main >= 0 and extension > 0, 'slot geometry')
    require(len(rho) == main + extension, 'sumcheck point dimension')
    rho, terminals = [field(v) for v in rho], [field(v) for v in terminals]
    point, es = rho[:main], rho[main:]
    require(all(e not in [ZERO, ONE] for e in es), 'degenerate terminal challenge')
    selector = product(complement(e) for e in es)
    used, claims = set(), set()

    def terminal(part):
        require(part['kind'] == 'private', 'restricted part kind')
        index = integer(part['terminal'], len(terminals), 'terminal index')
        require(index not in used, 'reused private terminal')
        used.add(index)
        require(part['role'] in ['A', 'H', 'Input', 'Output'], 'private role')
        claim = (part['role'], integer(part['claim'], 1 << 32, 'PCS claim index'))
        require(claim not in claims, 'reused private PCS claim')
        claims.add(claim)
        integer(part['extension_round'], extension, 'private mask extension round')
        return terminals[index]

    def coordinate(c):
        require(type(c) is dict and len(c) == 1, 'coordinate grammar')
        if 'fixed' in c:
            return field(c['fixed'])
        if 'rho' in c:
            return point[integer(c['rho'], main, 'rho coordinate')]
        require('flip' in c, 'coordinate kind')
        return complement(point[integer(c['flip'], main, 'flipped rho coordinate')])

    result = []
    for table in tables:
        local = integer(table['local_main'], main + 1, 'local main dimension')
        kind = table['kind']
        if kind in ['eq', 'eq_scaled']:
            start = integer(table['start'], main + 1, 'equality start')
            eq = [field(v) for v in table['point']]
            require(start + len(eq) <= main, 'equality span')
            value = mul(selector, eq_point(eq, point[start:start + len(eq)]))
            if kind == 'eq_scaled':
                value = mul(field(table['scale']), value)
        elif kind == 'public':
            value = mul(selector, mle(public_values(table), point[main-local:]))
        elif kind == 'private':
            value = terminal(table)
        else:
            require(kind == 'private_fanout', 'table kind')
            require(len(table['parts']) == len(table['prefixes']) == 3, 'B3 restricted part count')
            require([(p['prefix'], p['prefix_len']) for p in table['prefixes']] == [(0, 1), (2, 2), (6, 3)], 'B3 feature prefix partition')
            coordinates = [coordinate(c) for c in table['coordinates']]
            first = integer(table['feature_start'], len(coordinates) + 1, 'feature start')
            feature_log = integer(table['feature_log'], len(coordinates) + 1, 'feature dimension')
            require(first + feature_log <= len(coordinates) and feature_log >= 3, 'feature coordinate span')
            feature = coordinates[first:first+feature_log]
            weights = []
            for piece in table['prefixes']:
                prefix, length = piece['prefix'], piece['prefix_len']
                require(type(prefix) is int and type(length) is int, 'feature prefix integers')
                weights.append(product(feature[i] if prefix >> (length-1-i) & 1 else complement(feature[i]) for i in range(length)))
            require([field(w) for w in table['weights']] == weights, 'virtual factor reconstruction weights')
            value = ZERO
            for part, weight in zip(table['parts'], weights):
                value = add(value, mul(weight, terminal(part)))
        result.append(value)
    require(used == set(range(len(terminals))), 'unconsumed private terminal')
    return result


def check_slot_polynomial(graph, tables, terminals, rho, *, logical_first, main, extension,
                          degree, public_values, terminal_polynomial, sumcheck_final, c, mask_eval):
    values = table_values(tables, terminals, rho, main=main, extension=extension, public_values=public_values)
    value = evaluate_polynomial(graph, values, logical_first=logical_first,
                                main=main, extension=extension, degree=degree)
    require(value == field(terminal_polynomial), 'native terminal polynomial')
    challenge = field(c)
    require(challenge != ZERO, 'zero CFS challenge')
    require(add(value, mul(challenge, field(mask_eval))) == field(sumcheck_final), 'masked terminal equation')
    return value
