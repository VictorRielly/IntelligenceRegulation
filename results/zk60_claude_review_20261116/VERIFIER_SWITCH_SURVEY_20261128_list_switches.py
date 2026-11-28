import os, re, sys, collections
BASE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))) + "/ops/zkp-mvp/gpu-metal/"
ROOTS = [BASE + "zkp-core/src", BASE + "hashline/src"]
pat = re.compile(r'"(HL_[A-Z0-9_]+)"')
TESTATTR = re.compile(r'^\s*#\[cfg\((test|all\(test[^)]*\))\)\]')

def code(l):
    l = re.sub(r'"(\\.|[^"\\])*"', '""', l)
    l = re.sub(r"'(\\.|[^'\\])'", "''", l)
    return l.split("//")[0]

files = {}
for root in ROOTS:
    for dp, dn, fn in os.walk(root):
        for f in fn:
            if f.endswith(".rs"):
                p = os.path.join(dp, f)
                files[p] = open(p, encoding="utf-8", errors="replace").read().split("\n")

# files compiled only under cfg(test): declared `#[cfg(test)] mod x;`
testfiles = set()
changed = True
while changed:
    changed = False
    for p, lines in files.items():
        d = os.path.dirname(p)
        stem = os.path.splitext(os.path.basename(p))[0]
        sub = d if stem in ("mod", "lib", "main") else os.path.join(d, stem)
        for i, l in enumerate(lines):
            m = re.match(r'^\s*(pub(\([^)]*\))?\s+)?mod\s+(\w+)\s*;', l)
            if not m:
                continue
            j = i - 1; is_test = p in testfiles
            while j >= 0 and lines[j].strip().startswith(("#[", "//")):
                if TESTATTR.match(lines[j]):
                    is_test = True
                j -= 1
            if is_test:
                for cand in (os.path.join(sub, m.group(3) + ".rs"), os.path.join(sub, m.group(3), "mod.rs")):
                    if cand in files and cand not in testfiles:
                        testfiles.add(cand); changed = True

occ = collections.defaultdict(list)
for p, lines in files.items():
    b = os.path.basename(p)
    tf = p in testfiles or b.endswith("_tests.rs") or b == "tests.rs" or "/tests/" in p
    intest = [tf] * len(lines)
    i = 0
    while i < len(lines):
        if TESTATTR.match(lines[i]):
            j = i + 1
            while j < len(lines) and lines[j].strip().startswith(("#[", "//")):
                j += 1
            depth = 0; started = False; k = j
            while k < len(lines):
                c = code(lines[k])
                intest[k] = True
                depth += c.count("{") - c.count("}")
                if "{" in c:
                    started = True
                if (started and depth <= 0) or (not started and c.rstrip().endswith(";")):
                    break
                k += 1
            for q in range(i, j):
                intest[q] = True
            i = k + 1
            continue
        i += 1
    for i, l in enumerate(lines):
        for m in pat.finditer(l):
            occ[m.group(1)].append((p.replace(BASE, ""), i + 1, intest[i]))

mode = sys.argv[1] if len(sys.argv) > 1 else "summary"
names = sorted(n for n, v in occ.items() if any(not t for _, _, t in v))
if mode == "summary":
    print("cfg(test) files:", len(testfiles))
    print("distinct names in non-test code:", len(names))
    print("all names:", len(occ))
elif mode == "list":
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for n in names[lo:hi]:
        locs = [f"{p}:{ln}" for p, ln, t in occ[n] if not t]
        print(n, len(locs), "; ".join(locs[:3])[:150])
elif mode == "names":
    print(" ".join(names))
