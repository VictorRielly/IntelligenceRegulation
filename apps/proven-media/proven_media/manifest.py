"""Build unsigned proof manifests and verify their public evidence (D104).
Legacy version 1 manifests retain read-only Ed25519 verification.
"""
from __future__ import annotations

import base64
import hashlib
import re

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

from . import config, records
from .publisher import PublishError

SCHEMA = "zk60.manifest/2"
LEGACY_SCHEMA = "zk60.manifest/1"


def key_id(pub_hex: str) -> str:
    return hashlib.sha256(bytes.fromhex(pub_hex)).hexdigest()[:16]


def _body(m: dict) -> bytes:
    return records.canonical({k: v for k, v in m.items() if k != "signature"})


# ---------------------------------------------------------------- build

def build_manifest(post: dict, item: dict, anchors: dict, pubs: dict, content_commitment: str | None,
                   failure: str | None = None) -> dict:
    """The unsigned manifest once the item's labels are complete (D41: every chunk's proofs done or failed).
    `item`: {labels (aggregated per category), chunks: [{index, start, end, record, error}], content_length,
    proved_at}; `anchors` / `pubs`: "c<chunk>.<category>" -> AnchorRef / PublicationRecord of each
    published proof. One entry per (chunk, category): exactly what was published."""
    th = records.threshold()
    entries = []
    prover = {}
    for ch in item.get("chunks", []):
        rec = ch.get("record") or {}
        prover = prover or rec.get("prover", {})
        eff = records.effective_labels(rec if rec else None)
        for c in config.registered_categories():
            if ch.get('category', c['id']) != c['id']:
                continue
            key = f"c{ch['index']}.{c['id']}"
            a, pb = anchors.get(key), pubs.get(key)
            accepted = eff[c["id"]] != records.UNPROVED
            pr = rec.get("prover", {})
            entries.append({
                "chunk": ch["index"], "token_range": [ch["start"], ch["end"]],
                **({'category_chunk_index': ch['category_chunk_index']} if 'category' in ch else {}),
                "category": c["id"], "category_name": c["name"],
                "classifier": f"{config.CLASSIFIER_NAME} (demo stub: {pr.get('model', 'no proof')})" if pr.get("kind") == "stub-next-token"
                              else config.CLASSIFIER_NAME,
                "model_id": pb.model_id if pb else pr.get("model_digest"),
                "profile_id": pb.profile_id if pb else pr.get("token_profile_digest"),
                "verifier_id": config.STUB_BIN_SHA256 if pr.get("kind") == "stub-next-token" else pr.get("binary_sha256"),
                "policy_id": c["policy_id"], "policy_sha256": c["sha256"],
                "threshold": {"tau": th["tau"], "c": th["c"]},
                "verdict": eff[c["id"]],
                "proof_status": "accepted" if accepted else "none",
                "error": None if accepted else (ch.get("error") or "no accepted proof"),
                "verdict_bound_by_proof": bool((rec.get("labels") or {}).get(c["id"], {}).get("bound_by_proof")) if accepted else False,
                "statement_sha256": (pb.statement_sha256 if pb else rec.get("statement_sha256")) if accepted else None,
                "bundle": {"manifest_sha256": a.manifest_sha256, "manifest_uri": a.manifest_uri,
                           "receipt_uris": len(a.receipt_uris)} if (a and accepted) else None,
                "anchor": {"chain": a.chain, "contract": a.contract, "leaf_hash": a.leaf_hash,
                           "resolve": f"post {post['id']} chunk {ch['index']} category {c['id']}"} if (a and accepted) else None,
                "content_commitment": content_commitment,
            })
    labels = {c: {"value": v["value"], "proof": v["proof"]} for c, v in (item.get("labels") or {}).items()}
    m = {"schema": SCHEMA, "item": {"post_id": post["id"], "kind": post["kind"], "created_at": post["created_at"],
                                    "content_commitment": content_commitment,
                                    "content_commitment_rule": "SHA-256(\"zk60/proven-media/content/v1\" || salt_32 || u64-be len || UTF-8 content)",
                                    "content_length_tokens": item.get("content_length")},
         "category_set": {"id": config.category_set_id(), "digest": records.category_set_digest()},
         "chunking": item.get("chunking"),
         "labels": labels,
         "label_rule": "per category: yes if any chunk is proved yes; not proved if any chunk lacks an accepted proof (fail closed); else no",
         "proved_once_at_creation": item.get("proved_at"),
         "entries": entries, "issued_at": records.now_iso(),
         "notes": (["DEMO STUB: one next-token proof per chunk stands in for that chunk's three category proofs; labels come "
                    "from a placeholder and are not bound by the proof."] if prover.get("kind") == "stub-next-token" else [])
                  + (["Privacy statement pending; moderate policies selected for this testnet demo."]
                     if prover.get("kind") == "shieldstral" else [])
                  + (["Public content only; privacy not claimed. W16R2 development candidate; not production."]
                     if prover.get("kind") == "shieldstral-fast-w16r2" else [])
                  + ([f"{failure}"] if failure else [])}
    return m


# ---------------------------------------------------------------- verify

def verify_signature(m: dict, expected_public_key: str | None = None) -> dict:
    """Check the publisher signature over the canonical manifest without accessing a store."""
    checks = {"schema": isinstance(m, dict) and m.get("schema") == LEGACY_SCHEMA}
    issuer = m.get("issuer") if isinstance(m, dict) else None
    signature = m.get("signature") if isinstance(m, dict) else None
    public = issuer.get("public_key") if isinstance(issuer, dict) else None
    if expected_public_key is not None:
        checks["issuer_key"] = (isinstance(public, str) and isinstance(expected_public_key, str)
                               and len(expected_public_key) == 64 and public.lower() == expected_public_key.lower())
    checks["signature"] = False
    if isinstance(public, str) and isinstance(signature, dict):
        try:
            key = Ed25519PublicKey.from_public_bytes(bytes.fromhex(public))
            key.verify(base64.b64decode(signature["value"], validate=True), _body(m))
            checks["signature"] = (signature.get("alg") == issuer.get("alg") == "Ed25519"
                                   and signature.get("key_id") == issuer.get("key_id") == key_id(public))
        except (InvalidSignature, KeyError, TypeError, ValueError):
            pass
    failures = {"schema": "unsupported manifest schema", "issuer_key": "publisher key differs from the supplied key",
                "signature": "the Ed25519 signature does not verify for this manifest and key"}
    reasons = [f"{name}: {failures[name]}" for name, ok in checks.items() if not ok]
    return {"accepted": not reasons, "checks": checks, "reasons": reasons}


def _check_unsigned_claims(m: dict) -> None:
    """Bind the item-level claims to the registered categories and the individual entries."""
    from . import shieldstral_runtime

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    item = m["item"]
    category_set = m.get("category_set")
    require(isinstance(category_set, dict), "missing category set")
    set_id = category_set.get("id")
    if set_id == config.CATEGORY_SET_ID:
        policies = config.CATEGORIES
    elif set_id in ("shieldstral-moderate-testnet-v1", "shieldstral-moderate-fast-dev-v1", config.W16R2_CATEGORY_SET_ID):
        policies = shieldstral_runtime.categories()
    else:
        raise ValueError("unknown category set")
    digest = hashlib.sha256(records.canonical([[c["id"], c["sha256"]] for c in policies])).hexdigest()
    require(category_set.get("digest") == digest, "category set digest differs")
    categories = {c["id"]: c for c in policies}
    values = {c: [] for c in categories}
    ranges = {c: [] for c in categories}
    seen = set()
    threshold = {k: records.threshold()[k] for k in ("tau", "c")}
    total = item.get("content_length_tokens")
    commitment = item.get("content_commitment")
    for entry in m["entries"]:
        category, chunk = entry.get("category"), entry.get("chunk")
        require(isinstance(category, str) and category in categories and type(chunk) is int and chunk >= 0
                and (category, chunk) not in seen, "invalid or duplicate entry")
        seen.add((category, chunk))
        policy = categories[category]
        require(entry.get("policy_id") == policy["policy_id"] and entry.get("policy_sha256") == policy["sha256"]
                and records.canonical(entry.get("threshold")) == records.canonical(threshold), "policy or threshold differs")
        verdict = entry.get("verdict")
        require(verdict in ("yes", "no", records.UNPROVED), "invalid verdict")
        proved = verdict != records.UNPROVED
        require(entry.get("proof_status") == ("accepted" if proved else "none")
                and entry.get("verdict_bound_by_proof") is (proved and set_id != config.CATEGORY_SET_ID),
                "verdict and proof status disagree")
        require(entry.get("content_commitment") == commitment, "item and entry content commitments differ")
        if proved:
            require(isinstance(commitment, str) and re.fullmatch(r"[0-9a-f]{64}", commitment),
                    "proved item lacks a salted content commitment")
            require(isinstance(entry.get("anchor"), dict) and isinstance(entry.get("bundle"), dict),
                    "proved entry lacks an anchor or bundle")
        else:
            require(all(entry.get(k) is None for k in ("anchor", "bundle", "statement_sha256")),
                    "unproved entry names proof evidence")
        bounds = entry.get("token_range")
        require(type(total) is int and isinstance(bounds, list) and len(bounds) == 2
                and all(type(n) is int for n in bounds) and 0 <= bounds[0] < bounds[1] <= total, "invalid token range")
        values[category].append(verdict)
        ranges[category].append(bounds)
    expected = {k: records.aggregate_verdicts(v) for k, v in values.items()}
    require(m.get("labels") == expected, "whole-post labels differ from chunk verdicts")
    for c, bounds in ranges.items():
        if expected[c]["proof"] == "accepted":
            end = 0
            for a, b in sorted(bounds):
                require(a <= end < b, "chunk ranges overlap inconsistently or leave a gap")
                end = b
            require(end == total, "chunk ranges do not cover the post")


def verify_manifest(m: dict, publisher, expected_public_key: str | None = None, rehash_segments: bool = False) -> dict:
    """Verify the manifest, published commitments, receipt inventory and ledger inclusion."""
    legacy = isinstance(m, dict) and m.get("schema") == LEGACY_SCHEMA
    if legacy:
        header = verify_signature(m, expected_public_key)
        signature_status = "legacy_verified" if header["checks"]["signature"] else "legacy_invalid"
        checks, reasons = header["checks"], header["reasons"]
    else:
        checks = {"schema": isinstance(m, dict) and m.get("schema") == SCHEMA,
                  "unsigned": isinstance(m, dict) and "signature" not in m and "issuer" not in m}
        signature_status = "unsigned_expected" if all(checks.values()) else "unsupported_or_malformed"
        reasons = [] if checks["schema"] else ["unsupported manifest schema"]
        if not checks["unsigned"]:
            reasons.append("version 2 must omit issuer and signature")
        if expected_public_key is not None:
            reasons.append("a pinned publisher key requires a signed version 1 manifest")
    result = {"accepted": False, "signature_status": signature_status, "checks": checks,
              "reasons": reasons, "pending_anchor": []}
    if reasons:
        return result

    def chk(name, ok, why=""):
        checks[name] = bool(ok)
        if not ok:
            reasons.append(f"{name}: {why}" if why else name)

    from . import w16r2_runtime
    from .provers import ProverError
    entries = m.get('entries')
    if not isinstance(entries, list) or not all(isinstance(e, dict) for e in entries):
        reasons.append('malformed manifest entries')
        return result
    item = m.get("item")
    pid = item.get("post_id") if isinstance(item, dict) else None
    if not isinstance(pid, str) or not re.fullmatch(r"[A-Za-z0-9_-]{1,80}", pid):
        reasons.append("invalid post id")
        return result
    if not legacy:
        try:
            _check_unsigned_claims(m)
        except ValueError as exc:
            reasons.append(str(exc))
            return result
    declared_set = m.get('category_set')
    w16r2 = ((isinstance(declared_set, dict) and declared_set.get('id') == config.W16R2_CATEGORY_SET_ID)
             or any(e.get('profile_id') == w16r2_runtime.PROFILE_SHA for e in entries))
    coverage = None
    if w16r2:
        from .w16r2_public_verifier import post_coverage
        try:
            coverage = post_coverage(m)
        except (OSError, ValueError, ProverError) as exc:
            chk('w16r2_signed_post_coverage' if legacy else 'w16r2_post_coverage', False, str(exc))
            return result
        if coverage is not None:
            chk('w16r2_signed_post_coverage' if legacy else 'w16r2_post_coverage', True)
    if not legacy and any(label["proof"] == "accepted" for label in m["labels"].values()):
        # A manifest claiming a complete category must account for every anchored chunk of it.
        try:
            anchored = publisher.anchors_of(pid)
        except (OSError, ValueError, KeyError, TypeError, PublishError) as exc:
            chk("ledger_inventory", False, str(exc))
            return result
        proved = {(e["category"], e["chunk"]) for e in entries if e["proof_status"] == "accepted"}
        complete = {c for c, label in m["labels"].items() if label["proof"] == "accepted"}
        chk("ledger_inventory", all((a.category, a.chunk) in proved for a in anchored.values()
                                    if a.category in complete), "complete category omits a ledger entry")
    pending = result["pending_anchor"]
    for e in entries:
        c = e.get("category")
        tag = f"c{e.get('chunk', 0)}.{c}"
        if e.get("verdict") == records.UNPROVED:
            chk(f"{tag}.unproved_has_no_anchor", e.get("anchor") is None, "an unproved entry names an anchor")
            continue
        if not isinstance(c, str) or not re.fullmatch(r"[A-Za-z0-9_-]+", c) or type(e.get("chunk", 0)) is not int:
            chk("entry_identity", False, "invalid category or chunk")
            continue
        try:
            a = publisher.anchor_of(pid, c, e.get("chunk", 0))
        except (OSError, KeyError, ValueError, TypeError, PublishError) as exc:
            chk(f"{tag}.anchor", False, str(exc))
            continue
        if a is None:
            chk(f"{tag}.anchor", False, "no anchor for this entry in the ledger")
            continue
        if not legacy or coverage is not None:
            bundle = e.get('bundle')
            chk(f'{tag}.bundle', isinstance(bundle, dict) and bundle.get('manifest_sha256') == a.manifest_sha256
                and bundle.get('manifest_uri') == a.manifest_uri
                and type(bundle.get('receipt_uris')) is int and bundle['receipt_uris'] == len(a.receipt_uris),
                'receipt inventory differs from the publication anchor')
        ref = e.get("anchor")
        if not legacy:
            chk(f"{tag}.anchor_target", isinstance(ref, dict) and ref.get("chain") == a.chain
                and ref.get("contract") == a.contract, "chain or contract differs from the ledger")
        chk(f"{tag}.anchor_leaf", isinstance(ref, dict) and ref.get("leaf_hash") == a.leaf_hash,
            "the leaf differs from the ledger")
        try:
            r = publisher.verify_publication(a, rehash_segments=rehash_segments)
        except (OSError, KeyError, ValueError, TypeError, IndexError, PublishError) as exc:
            chk(f"{tag}.publication", False, str(exc))
            continue
        man = r.get("manifest") or {}
        same = (man.get("verdict") == e.get("verdict") and man.get("statement_sha256") == e.get("statement_sha256")
                and man.get("policy_id") == e.get("policy_sha256") and man.get("model_id") == e.get("model_id")
                and man.get("profile_id") == e.get("profile_id")
                and (man.get("verifier_id") == e.get("verifier_id")
                     or (man.get("verifier_id") == "00" * 32 and e.get("verifier_id") is None))
                and man.get("content_commitment") == e.get("content_commitment")
                and man.get("token_range") == e.get("token_range"))
        chk(f"{tag}.publication_matches", same, "the published label, statement, policy, model, profile, verifier or commitment differs")
        if r.get("pending"):
            for name, ok in r.get("checks", {}).items():
                if name != "anchored" and not ok:
                    chk(f"{tag}.{name}", False, "pending publication failed its integrity check")
            pending.append(tag)
            checks[f"{tag}.anchored"] = False
        else:
            chk(f"{tag}.anchored", r.get("accepted"), "; ".join(r.get("reasons", [])))
    result["accepted"] = not reasons
    if coverage is not None:
        result['signed_post_coverage' if legacy else 'post_coverage'] = coverage
    return result
