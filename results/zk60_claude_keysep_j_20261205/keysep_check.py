"""KeySep deployed-constant check for profile J (w16b6j-dev-v1).

Pure-Python BLAKE3 (hash, keyed_hash, derive_key), validated against the
repository's pinned key vectors and the official empty-input vectors, then
the Ks / Merkle-tag key sets of J's installed instance are derived and
compared.  Run:  python3 -I keysep_check.py
"""
import struct
import sys

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
KEYED_HASH, DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL = 16, 32, 64
M32 = 0xFFFFFFFF


def _rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M32


def _g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & M32
    s[d] = _rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32
    s[b] = _rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M32
    s[d] = _rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32
    s[b] = _rotr(s[b] ^ s[c], 7)


def _round(s, m):
    _g(s, 0, 4, 8, 12, m[0], m[1])
    _g(s, 1, 5, 9, 13, m[2], m[3])
    _g(s, 2, 6, 10, 14, m[4], m[5])
    _g(s, 3, 7, 11, 15, m[6], m[7])
    _g(s, 0, 5, 10, 15, m[8], m[9])
    _g(s, 1, 6, 11, 12, m[10], m[11])
    _g(s, 2, 7, 8, 13, m[12], m[13])
    _g(s, 3, 4, 9, 14, m[14], m[15])


def _compress(cv, block_words, counter, block_len, flags):
    s = list(cv) + IV[:4] + [counter & M32, (counter >> 32) & M32, block_len, flags]
    m = list(block_words)
    for r in range(7):
        _round(s, m)
        if r < 6:
            m = [m[i] for i in PERM]
    return [s[i] ^ s[i + 8] for i in range(8)] + [s[i + 8] ^ cv[i] for i in range(8)]


def _words(b):
    b = b + b"\0" * (64 - len(b))
    return list(struct.unpack("<16I", b))


def _chunk_output(key_words, chunk, counter, base_flags):
    """Return (cv_in, block_words, counter, block_len, flags) of the chunk's last block, plus its CV."""
    cv = list(key_words)
    blocks = [chunk[i:i + 64] for i in range(0, max(len(chunk), 1), 64)] or [b""]
    for i, blk in enumerate(blocks):
        fl = base_flags
        if i == 0:
            fl |= CHUNK_START
        if i == len(blocks) - 1:
            return (cv, _words(blk), counter, len(blk), fl | CHUNK_END)
        cv = _compress(cv, _words(blk), counter, 64, fl)[:8]


def _output_cv(o):
    return _compress(o[0], o[1], o[2], o[3], o[4])[:8]


def _parent_output(key_words, left, right, base_flags):
    return (list(key_words), left + right, 0, 64, base_flags | PARENT)


def _hash_core(key_words, data, base_flags):
    chunks = [data[i:i + 1024] for i in range(0, max(len(data), 1), 1024)] or [b""]
    stack = []
    out = None
    n = len(chunks)
    for i, ch in enumerate(chunks):
        out = _chunk_output(key_words, ch, i, base_flags)
        if i < n - 1:
            cv = _output_cv(out)
            total = i + 1
            while total & 1 == 0:
                cv = _output_cv(_parent_output(key_words, stack.pop(), cv, base_flags))
                total >>= 1
            stack.append(cv)
    while stack:
        out = _parent_output(key_words, stack.pop(), _output_cv(out), base_flags)
    cv, bw, ctr, bl, fl = out
    return _compress(cv, bw, 0, bl, fl | ROOT)  # first 32 bytes of root block


def _digest(words16):
    return struct.pack("<8I", *words16[:8])


def blake3_hash(data):
    return _digest(_hash_core(IV, data, 0))


def blake3_keyed(key, data):
    assert len(key) == 32
    return _digest(_hash_core(list(struct.unpack("<8I", key)), data, KEYED_HASH))


def blake3_derive_key(context, material):
    ck = _hash_core(IV, context.encode(), DERIVE_KEY_CONTEXT)[:8]
    return _digest(_hash_core(ck, material, DERIVE_KEY_MATERIAL))


# ---- constants (source citations are in README.md) ------------------------
CTX = {
    "transcript": "hashline-zk-mr1 2026-09-20 fiat-shamir transcript",
    "column": "hashline-zk-mr1 2026-09-20 pcs column digest",
    "leaf": "hashline-zk-mr1 2026-09-20 pcs salted merkle leaf",
    "node": "hashline-zk-mr1 2026-09-20 pcs merkle inner node",
}
ROLES = ["transcript", "column", "leaf", "node"]


def for_profile(profile):
    return {r: blake3_derive_key(CTX[r], profile.encode()) for r in ROLES}


PIN_RUNG_G = ("hashline-zk-mr1/private-block-rung-g-t24-dev/1", {
    "transcript": "51b7d0b0171d54b5bb45fd42c3f9369cad87894b625e0569b89fac0036d20dbe",
    "column": "2295498fd6fd5e41320da717e9da89462e5c90a5b3b2d72ac496bcc157c2cd2c",
    "leaf": "fe211417895c73c4a70430cb9bfb7081289ec7532f2716d2a86f609b0de54032",
    "node": "8c4d2cfe7b8528d350f20dece1250c8d81596eb25d26bffda1247238f0f71fcc"})
PIN_M125 = ("hashline-zk-mr1/private-block-m125/1", {
    "transcript": "125f9b4d44ac3c46712a35419cdeda6c1428db443ccaf58da67f35b15b37291c",
    "column": "d5fc391cc58eed85631b4c3dabc7d377477eb1a0a725aeccaec0f4d10061b135",
    "leaf": "1dc6f7146ad501ede6d90b3071da2f3251d38137303ffcc0a6a48b7f89effe83",
    "node": "798eb64ff187f6f3e8e889ac4c4742607ac71a71fa09e2944a0ecc5e8a42026b"})

# Official BLAKE3 test_vectors.json, empty input (first 32 bytes of the output)
OFFICIAL_EMPTY_HASH = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
OFFICIAL_KEY = b"whats the Elvish word for friend"
OFFICIAL_EMPTY_KEYED = "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26"
OFFICIAL_CONTEXT = "BLAKE3 2019-12-27 16:29:52 test vectors context"
OFFICIAL_EMPTY_DERIVE = "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"

OPENING_PROFILE = "hashline-zk-mr1/b6b-wide-opening-dev-only/1"
JOINT_OPENING = "hashline-zk-mr1/b6b-joint-classifier-boundary-opening-dev-only/1"
WIDE_ROLES = ["source-a", "source-h", "source-joint-classifier-boundary",
              "switch-w2", "switch-w3", "switch-w4", "switch-base-mask"]
BLOCK_SHIELD = "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/2"
BLOCK_8B = "hashline-zk-mr1/private-block-llama-3-8b-t128-lh24-w16b6b-dev/2"
RUN_SHIELD = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1"
RUN_8B = "hashline-zk-mr1/private-run-llama-3-8b-t128-lh24-w16b6j-dev01/2"
RUN_8B_D55 = ("hashline-zk-mr1/d55-commit-fork-join-run/dev-opt-in-d90-j31-01/v1/"
              "private-run-llama-3-8b-t128-lh24-w16b6j-dev01/2")


def validate():
    ok = True

    def chk(name, got, want):
        nonlocal ok
        good = got == want
        ok &= good
        print(("PASS " if good else "FAIL ") + name)

    chk("official hash(empty)", blake3_hash(b"").hex(), OFFICIAL_EMPTY_HASH)
    chk("official keyed_hash(empty)", blake3_keyed(OFFICIAL_KEY, b"").hex(), OFFICIAL_EMPTY_KEYED)
    chk("official derive_key(empty)", blake3_derive_key(OFFICIAL_CONTEXT, b"").hex(), OFFICIAL_EMPTY_DERIVE)
    for prof, want in (PIN_RUNG_G, PIN_M125):
        got = {r: v.hex() for r, v in for_profile(prof).items()}
        for r in ROLES:
            chk(f"repo pin {prof.split('/')[-2] if prof.endswith('/1') else prof} {r}", got[r], want[r])
    return ok


def main():
    print("== validation ==")
    if not validate():
        print("VALIDATION FAILED: stopping")
        return 2
    print("== derivation ==")
    inst = {}
    for label, block in (("shield", BLOCK_SHIELD), ("8b", BLOCK_8B)):
        blockk = for_profile(block)
        openk = for_profile(OPENING_PROFILE)
        jointk = for_profile(JOINT_OPENING)
        ks = {  # the transcript keys of the instance
            "run (block shape transcript)": blockk["transcript"],
            "kOpen": openk["transcript"],
            "kJoint": jointk["transcript"],
        }
        tags = {}  # Merkle col/leaf/node keys
        for r in ("column", "leaf", "node"):
            tags[f"block/{r}"] = blockk[r]
            tags[f"opening-profile/{r}"] = openk[r]
            tags[f"joint-opening/{r}"] = jointk[r]
        for role in WIDE_ROLES:
            rk = for_profile(f"{OPENING_PROFILE}/{role}")
            for r in ("column", "leaf", "node"):
                tags[f"wide-role {role}/{r}"] = rk[r]
        # extras: role transcript keys and the keys the run strings WOULD derive (never used)
        extras = {}
        for role in WIDE_ROLES:
            extras[f"wide-role {role}/transcript (unused)"] = for_profile(f"{OPENING_PROFILE}/{role}")["transcript"]
        for rp in ((RUN_SHIELD,) if label == "shield" else (RUN_8B, RUN_8B_D55)):
            for r, v in for_profile(rp).items():
                extras[f"would-be {rp[-40:]}/{r} (unused)"] = v
        inst[label] = (block, ks, tags, extras)

    all_ok = True
    for label, (block, ks, tags, extras) in inst.items():
        print(f"-- instance {label}: block profile {block}")
        everything = {}
        everything.update({"Ks:" + k: v for k, v in ks.items()})
        everything.update({"tag:" + k: v for k, v in tags.items()})
        everything.update({"extra:" + k: v for k, v in extras.items()})
        for k, v in everything.items():
            print(f"   {v.hex()}  {k}")
        vals = list(everything.values())
        distinct = len(set(vals)) == len(vals)
        ks_set = set(ks.values())
        overlap = [k for k, v in tags.items() if v in ks_set]
        # structural: context strings pairwise distinct
        ctx_distinct = len(set(CTX.values())) == 4
        print(f"   keys total {len(vals)} (Ks {len(ks)}, Merkle tags {len(tags)}, extras {len(extras)})")
        print(f"   all pairwise distinct: {distinct}")
        print(f"   Merkle/tower/stage tag key in Ks: {overlap or 'none'}")
        print(f"   structural: 4 context strings pairwise distinct: {ctx_distinct}")
        all_ok &= distinct and not overlap and ctx_distinct
    # cross-instance
    a = {v for k, v in inst["shield"][1].items()} | set(inst["shield"][2].values())
    b = {v for k, v in inst["8b"][1].items()} | set(inst["8b"][2].values())
    shared = a & b
    print(f"cross-instance shared keys (expected: the profile-independent opening/joint/wide keys only): {len(shared)}")
    sk = set(inst["shield"][1].values())
    bk = set(inst["8b"][1].values())
    print(f"   Shieldstral Ks vs 8B tags overlap: {bool(sk & set(inst['8b'][2].values()))}; "
          f"8B Ks vs Shieldstral tags overlap: {bool(bk & set(inst['shield'][2].values()))}")
    all_ok &= not (sk & set(inst["8b"][2].values())) and not (bk & set(inst["shield"][2].values()))
    print("VERDICT: KeySep " + ("HOLDS" if all_ok else "FAILS") + " at the checked constants")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
