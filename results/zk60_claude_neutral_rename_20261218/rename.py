#!/usr/bin/env python3
"""Neutral rename of the agent-named Lean modules (D112, D114): names only.

  rename.py apply <worktree>              rewrite formal/**/*.lean in place and move the module files
  rename.py check <worktree> <base> [<c>] undo the map on the new tree (or on commit <c>) and compare it with
                                          commit <base>, byte for byte, apart from the declared text edits below
"""
import os, re, subprocess, sys

# (old, new, what must follow).  Every old name starts at an identifier boundary unless it is marked inner.
MAP = [
    ("SolB1D", "ZkDec", r"(?=[A-Z0-9])", False),
    ("SolPos", "OpnPos", r"(?=[A-Z])", False),
    ("SolColl", "HshColl", r"(?=[A-Z])", False),
    ("SolComp", "HonComp", r"(?=[A-Z])", False),
    ("SolLat", "Lat", r"(?=(?:CoverG|HeadsS)\b)", False),
    ("SolSealB1J", "CmbSealB1J", r"\b", False),
    ("AstOpen", "SltOpen", r"(?=[A-Z])", False),
    ("AstAdmJoint", "PrvAdmJoint", r"\b", False),
    ("AstParams", "PrvParams", r"\b", False),
    ("AstBindS", "PrvBindS", r"\b", False),
    ("ast", "prv", r"(?=(?:Joint|Blk|Qs\b|Ks\b|HostCoeffs))", False),
    ("ofAst", "ofPrv", r"(?=\b|_)", False),
    ("zkdxw_ast_", "zkdxw_prv_", r"", False),
]
# Declared text edits: (file, old, new), comments only, applied after the map.
EDITS = [
    ("formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JConstsLinkJ.lean",
     "/-- **The longest input is Lean's absorb message** of the `pcs-prox` label",
     "/-- **The longest listed candidate is Lean's absorb message** of the `pcs-prox` label"),
]
FWD = [(re.compile(r"(?<![\w'])" + re.escape(o) + t), n) for o, n, t, _ in MAP]
INV = [(re.compile(r"(?<![\w'])" + re.escape(n) + t), o) for o, n, t, _ in MAP]
LEFT = re.compile(r"(?:Sol|Ast)(?=[A-Z0-9_])|(?<![\w'])(?:sol|ast)(?=[A-Z0-9_])|_(?:sol|ast)_")


def sub(rules, s):
    n = 0
    for rx, r in rules:
        s, k = rx.subn(r, s)
        n += k
    return s, n


def git(wt, *a):
    return subprocess.run(["git", "-C", wt, *a], check=True, capture_output=True).stdout


def tree(wt, commit):
    """{path: bytes} for every tracked file under formal/ at a commit."""
    ents = [e.split("\t", 1) for e in git(wt, "ls-tree", "-r", "-z", commit, "formal").decode().split("\0") if e]
    ids = [e[0].split()[2] for e in ents]
    out = subprocess.run(["git", "-C", wt, "cat-file", "--batch"], input="\n".join(ids).encode(),
                         check=True, capture_output=True).stdout
    res, p = {}, 0
    for (meta, path) in ents:
        e = out.index(b"\n", p)
        size = int(out[p:e].split()[2])
        res[path] = out[e + 1:e + 1 + size]
        p = e + 1 + size + 1
    return res


def worktree(wt):
    names = git(wt, "ls-files", "-z", "-c", "-o", "--exclude-standard", "formal").decode().split("\0")
    return {f: open(os.path.join(wt, f), "rb").read() for f in names if f and os.path.isfile(os.path.join(wt, f))}


def apply(wt):
    old = worktree(wt)
    for rx, _ in INV:                       # a new name already in use would make the map ambiguous
        for f, b in old.items():
            assert f[-5:] != ".lean" or not rx.search(b.decode()), f"new name already used: {rx.pattern} in {f}"
            assert not rx.search(os.path.basename(f)), f"new file name already used: {f}"
    plan = {}
    for f, b in old.items():
        if f.endswith(".lean"):
            d, base = os.path.split(f)
            s, n = sub(FWD, b.decode())
            for g, a, c in EDITS:
                if g == f:
                    assert s.count(a) == 1, f"declared edit not found once in {f}"
                    s = s.replace(a, c)
            plan[f] = (os.path.join(d, sub(FWD, base)[0]), s.encode(), n)
    low = [p[0].lower() for p in plan.values()]
    assert len(low) == len(set(low)), "two files differ only in case"
    moved = total = touched = 0
    for f, (g, s, n) in plan.items():
        if g != f:
            assert not os.path.lexists(os.path.join(wt, g)), g
            git(wt, "mv", f, g)
            moved += 1
        if s != old[f]:
            open(os.path.join(wt, g), "wb").write(s)
            touched += 1
        total += n
    print(f"moved {moved} files; {total} names replaced; {touched} files with changed text")


def check(wt, base, commit=None):
    old, new = tree(wt, base), tree(wt, commit) if commit else worktree(wt)
    bad, back, renamed = [], {}, 0
    for g, b in new.items():
        f = g
        if g.endswith(".lean"):
            s = b.decode()
            for h, a, c in EDITS:
                if h == g:
                    if s.count(c) != 1:
                        bad.append(f"declared edit missing in {g}")
                    s = s.replace(c, a)
            b = sub(INV, s)[0].encode()
            d, name = os.path.split(g)
            f = os.path.join(d, sub(INV, name)[0])
            for m in LEFT.finditer(s):
                bad.append(f"agent name left in {g}: {s[max(0, m.start() - 10):m.end() + 20]!r}")
            if LEFT.search(name):
                bad.append(f"agent file name left: {g}")
        if f in back:
            bad.append(f"two files map back to {f}")
        back[f] = b
        renamed += f != g
    bad += [f"missing after the rename: {f}" for f in old.keys() - back.keys()]
    bad += [f"not in the base: {f}" for f in back.keys() - old.keys()]
    bad += [f"differs beyond the name map: {f}" for f in old.keys() & back.keys() if old[f] != back[f]]
    print(f"{len(old)} files at {base}; {len(new)} now; {renamed} renamed; declared text edits {len(EDITS)}")
    for x in bad[:40]:
        print("  " + x)
    print("RESULT: " + ("PASS" if not bad else f"FAIL ({len(bad)})"))
    return bool(bad)


if __name__ == "__main__":
    if sys.argv[1] == "apply":
        apply(sys.argv[2])
    else:
        sys.exit(check(*sys.argv[2:]))
