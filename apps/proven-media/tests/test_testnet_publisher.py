"""Unsigned wallet requests and ABI checks against a controlled RPC; no network or testnet spending."""
import copy
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proven_media.base_sepolia import (BaseSepoliaRPC, CHAIN_ID,  keccak, anchor_data, EVENT_SIGNATURE)
from proven_media.publisher import PublicationRecord, PublishError, make_publisher
from proven_media.testnet_publisher import BaseSepoliaPublisher


class RPC(BaseSepoliaRPC):
    def __init__(self):
        self.code = b"test contract runtime"
        super().__init__("https://sepolia.invalid", "0x" + "11" * 20,
                         keccak(self.code).hex())
        self.chain_id = CHAIN_ID
        self.tx = self.receipt = None
        self.height = 102
        self.block_hash = "0x" + "22" * 32
        self.sends = 0
        self.calls = []
        self.fail_after_send = False
        self.nonce = 0

    def call(self, method, params):
        self.calls.append(method)
        if method == "eth_chainId": return hex(self.chain_id)
        if method == "eth_getCode": return "0x" + self.code.hex()
        if method == "eth_call": return "0x" + "00" * 12 + self.publisher_address[2:]
        if method == "eth_getTransactionCount": return hex(self.nonce)
        if method == "eth_getBlockByNumber": return {"baseFeePerGas": "0x64", "hash": self.block_hash}
        if method == "eth_maxPriorityFeePerGas": return "0xa"
        if method == "eth_estimateGas": return hex(30_000)
        if method == "eth_getTransactionByHash": return self.tx
        if method == "eth_getTransactionReceipt": return self.receipt
        if method == "eth_blockNumber": return hex(self.height)
        raise AssertionError((method, params))

    def observe_wallet(self, request):
        self.tx = {"hash": "0x" + "ab"*32, "from": "0x" + "33"*20, "to": request["to"],
                   "chainId": request["chainId"], "value": request["value"], "input": request["data"],
                   "blockHash": self.block_hash}
        return self.tx["hash"]

    def mine(self):
        data = self.tx["input"][10:]
        root, count, batch_hash = data[:64], data[64:128], data[128:192]
        self.receipt = {"transactionHash": self.tx["hash"], "blockNumber": "0x64", "status": "0x1",
                        "blockHash": self.block_hash, "logs": [{"address": self.contract,
                        "topics": ["0x" + keccak(EVENT_SIGNATURE.encode()).hex(), "0x" + root],
                        "data": "0x" + count + batch_hash, "transactionHash": self.tx["hash"],
                        "blockHash": self.block_hash}]}


class TestBaseSepolia(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.rpc = RPC()
        self.pub = BaseSepoliaPublisher(self.rpc, self.root, batch_secs=0)

    def record(self, index=1):
        segment = self.root / f"segment{index}.bin"
        segment.write_bytes(b"synthetic test receipt")
        segments = [{"file": segment.name, "bytes": segment.stat().st_size,
                     "sha256": hashlib.sha256(segment.read_bytes()).hexdigest()}]
        return PublicationRecord(post_id=f"{index:032x}", category="sexual", statement=b'{"test":true}',
            receipt_segments=[segment], verdict="no", model_id="01" * 32, policy_id="02" * 32,
            profile_id="03" * 32, verifier_id="04" * 32, content_commitment="05" * 32,
            segments_json=json.dumps(segments).encode(), token_range=(0, 20),
            proof_verified=True, verdict_bound=True)

    def wallet(self):
        request = self.pub.wallet_request()
        tx = request["transaction"]
        self.assertEqual(tx, {"chainId":hex(CHAIN_ID),"to":self.rpc.contract,"value":"0x0",
            "data":anchor_data(request["root"],request["count"],request["batch_file_hash"])})
        self.assertEqual(self.pub.wallet_request(), request)
        return request["batch_id"], self.rpc.observe_wallet(tx)

    def finish(self):
        row = self.record()
        self.pub.publish(row)
        batch, tx_hash = self.wallet()
        self.assertFalse(self.pub.confirm_wallet_transaction(batch, tx_hash))
        self.rpc.mine()
        self.assertTrue(self.pub.confirm_wallet_transaction(batch, tx_hash))
        self.assertTrue(self.pub.confirm_wallet_transaction(batch, tx_hash))
        return self.pub.anchor_of(row.post_id, row.category)

    def test_roundtrip_external_wallet_and_read_only_verification(self):
        a = self.finish()
        result = self.pub.verify_publication(a)
        self.assertTrue(result["accepted"], result)
        self.assertEqual(a.block_number, 100)
        self.assertEqual(self.pub.pending_list(), [])
        self.assertNotIn("eth_sendRawTransaction", self.rpc.calls)

    def test_awaiting_wallet_survives_restart(self):
        self.pub.publish(self.record())
        request = self.pub.wallet_request()
        resumed = BaseSepoliaPublisher(self.rpc, self.root)
        self.assertEqual(resumed.wallet_request(), request)
        self.assertIsNone(resumed.tick())
        self.assertNotIn("raw_transaction", resumed.inflight.read_text())

    def test_finalization_crash_replays_without_duplicate_block(self):
        self.pub.publish(self.record())
        batch, tx_hash = self.wallet()
        self.rpc.mine()
        with patch.object(self.pub, "_write_anchor", side_effect=OSError("simulated disk failure")):
            with self.assertRaises(OSError):
                self.pub.confirm_wallet_transaction(batch, tx_hash)
        self.assertEqual(self.pub.tick(), batch)
        self.assertEqual(len(self.pub.blocks_list()), 1)

    def test_new_pending_publication_survives_inflight_batch(self):
        self.pub.publish(self.record())
        batch, tx_hash = self.wallet()
        self.pub.publish(self.record(2))
        self.rpc.mine()
        self.pub.confirm_wallet_transaction(batch, tx_hash)
        self.assertEqual([p["post_id"] for p in self.pub.pending_list()], [f"{2:032x}"])

    def test_refuses_placeholder_unverified_or_changed_receipt(self):
        for field in ("proof_verified", "verdict_bound"):
            r = self.record()
            setattr(r, field, False)
            with self.assertRaises(PublishError): self.pub.publish(r)
        r = self.record()
        r.development_only = True
        with self.assertRaises(PublishError): self.pub.publish(r)
        r = self.record()
        Path(r.receipt_segments[0]).write_bytes(b"altered")
        with self.assertRaises(PublishError): self.pub.publish(r)
        self.assertEqual(self.pub.pending_list(), [])

    def test_receipt_snapshot_survives_later_prover_file_edits(self):
        record = self.record(); source = Path(record.receipt_segments[0]); original = source.read_bytes()
        anchor = self.pub.publish(record)
        manifest = self.pub.resolve(anchor)["manifest"]
        digest = manifest["segments"][0]["sha256"]
        source.write_bytes(b"changed after publication")
        self.assertEqual(self.pub.get_bytes(digest), original)
        self.assertNotEqual(source.stat().st_ino, self.pub._obj(digest).stat().st_ino)

    def test_source_change_between_precheck_and_copy_refuses_publication(self):
        record = self.record(); original = self.pub.put_file
        def race(path, expected=None):
            Path(path).write_bytes(b"changed between check and copy")
            return original(path, expected)
        with patch.object(self.pub, "put_file", side_effect=race):
            with self.assertRaises(PublishError): self.pub.publish(record)
        self.assertEqual(self.pub.pending_list(), [])
        self.assertEqual(self.rpc.sends, 0)

    def test_app_inventory_does_not_invent_native_segments_json(self):
        record = self.record(); record.receipt_inventory = json.loads(record.segments_json)
        record.segments_json = None
        anchor = self.pub.publish(record); manifest = self.pub.resolve(anchor)["manifest"]
        self.assertIsNone(manifest["segments_json_sha256"])
        self.assertEqual(manifest["segments"], record.receipt_inventory)

    def test_mainnet_wrong_contract_wrong_key_never_sign(self):
        self.rpc.chain_id = 8453
        with self.assertRaises(PublishError): self.rpc.prepare("11" * 32, 1, "22" * 32)
        self.rpc.chain_id = CHAIN_ID
        self.rpc.code = b"changed"
        with self.assertRaises(PublishError): self.rpc.prepare("11" * 32, 1, "22" * 32)
        self.assertNotIn("eth_sendRawTransaction", self.rpc.calls)

    def test_invalid_wallet_hash_or_calldata_does_not_claim_a_batch(self):
        self.pub.publish(self.record())
        batch, tx_hash = self.wallet()
        self.rpc.tx["input"] = "0xde"
        self.rpc.mine()
        with self.assertRaises(PublishError):
            self.pub.confirm_wallet_transaction(batch, tx_hash)
        self.assertIsNone(self.pub.wallet_request()["tx_hash"])

    def test_confirmations_and_reorg_fail_closed(self):
        a = self.finish()
        self.rpc.height = 100
        self.assertFalse(self.pub.verify_publication(a)["accepted"])
        self.rpc.height = 102
        self.rpc.block_hash = "0x" + "ff" * 32
        self.assertFalse(self.pub.verify_publication(a)["accepted"])

    def test_tampered_transaction_or_event_is_rejected(self):
        a = self.finish()
        tx, receipt = copy.deepcopy(self.rpc.tx), copy.deepcopy(self.rpc.receipt)
        mutations = [("tx", "value", "0x1"), ("tx", "input", "0x00"),
                     ("tx", "chainId", hex(8453)), ("tx", "hash", "0x" + "ff" * 32),
                     ("receipt", "status", "0x0"), ("receipt", "logs", [])]
        for target, key, value in mutations:
            with self.subTest(target=target, key=key):
                self.rpc.tx, self.rpc.receipt = copy.deepcopy(tx), copy.deepcopy(receipt)
                getattr(self.rpc, target)[key] = value
                self.assertFalse(self.pub.verify_publication(a)["accepted"])

    def test_batch_and_anchor_tampering_is_rejected(self):
        a = self.finish()
        for field, value in [("chain", "base-mainnet"), ("leaf_index", 99), ("merkle_proof", ["ff" * 32]),
                             ("batch_id", "../../outside"), ("status", "made-up")]:
            b = copy.deepcopy(a)
            setattr(b, field, value)
            self.assertFalse(self.pub.verify_publication(b)["accepted"], field)
        batchfile = self.pub.batches / (a.batch_id + ".json")
        batch = json.loads(batchfile.read_text())
        batch["count"] += 1
        batchfile.write_text(json.dumps(batch))
        self.assertFalse(self.pub.verify_publication(a)["accepted"])

    def test_legacy_contract_still_checks_its_registered_publisher(self):
        a = self.finish()
        self.rpc.publisher_address = '0x' + '88'*20
        self.assertFalse(self.pub.verify_publication(a)['accepted'])

    def test_readonly_factory_does_not_need_key_file(self):
        cfg = self.root / "sepolia.json"
        cfg.write_text(json.dumps({"schema": "proven-media/base-sepolia/1", "chain_id": CHAIN_ID,
            "rpc_url": self.rpc.rpc_url, "contract": self.rpc.contract,
            "runtime_code_hash": self.rpc.runtime_code_hash, "publisher_address": "0x"+"66"*20}))
        p = make_publisher(self.root, mode="base-sepolia", config_path=cfg, read_only=True)
        self.assertFalse(hasattr(p.transport, "key_path"))
        self.assertEqual(p.name, "base-sepolia")

    def test_abi_matches_independent_encoder(self):
        # Independently calculated Solidity selector and three static ABI words.
        expected = "0x" + "4dc409c2" + "13"*32 + "00"*31 + "11" + "29"*32
        self.assertEqual(anchor_data("13"*32, 17, "29"*32), expected)


if __name__ == "__main__": unittest.main()
