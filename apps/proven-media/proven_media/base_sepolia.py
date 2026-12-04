"""Read Base Sepolia evidence and prepare unsigned wallet transactions."""
from __future__ import annotations

import json
import time
import urllib.error
import urllib.request
from urllib.parse import urlsplit

from .publisher import PublishError

CHAIN_ID = 84532
CHAIN_NAME = "base-sepolia"
ANCHOR_SIGNATURE = "anchor(bytes32,uint256,bytes32)"
EVENT_SIGNATURE = "Anchored(bytes32,uint256,bytes32)"


def keccak(data: bytes) -> bytes:
    try:
        from eth_hash.auto import keccak as impl
    except ImportError as e:
        raise PublishError("install requirements-testnet.txt for Base Sepolia support") from e
    return bytes(impl(data))


def hex_bytes(value: str, n: int) -> bytes:
    if not isinstance(value, str):
        raise PublishError("expected hex text")
    try:
        raw = bytes.fromhex(value.removeprefix("0x"))
    except ValueError as e:
        raise PublishError("invalid hex") from e
    if len(raw) != n:
        raise PublishError(f"expected {n} bytes")
    return raw


def anchor_data(root: str, count: int, batch_hash: str) -> str:
    if type(count) is not int or not 1 <= count <= 1000:
        raise PublishError("batch count outside 1..1000")
    r, b = hex_bytes(root, 32), hex_bytes(batch_hash, 32)
    if not any(r) or not any(b):
        raise PublishError("empty batch digest")
    return "0x" + (keccak(ANCHOR_SIGNATURE.encode())[:4] + r + count.to_bytes(32, "big") + b).hex()


class BaseSepoliaRPC:
    def __init__(self, rpc_url: str, contract: str, runtime_code_hash: str,
                 publisher_address: str | None = None, confirmations: int = 3):
        url = urlsplit(rpc_url)
        if url.scheme != "https" or not url.hostname or url.username or url.password:
            raise PublishError("Base Sepolia RPC requires an HTTPS URL without embedded credentials")
        self.rpc_url = rpc_url
        self.contract = "0x" + hex_bytes(contract, 20).hex()
        self.runtime_code_hash = hex_bytes(runtime_code_hash, 32).hex()
        # Version 1 contracts only accept transactions from their original deployer.
        self.publisher_address = "0x" + hex_bytes(publisher_address, 20).hex() if publisher_address else None
        if type(confirmations) is not int or confirmations < 1:
            raise PublishError("at least one confirmation is required")
        self.confirmations = confirmations

    def call(self, method: str, params: list):
        request = urllib.request.Request(self.rpc_url, data=json.dumps(
            {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(),
            headers={"Content-Type": "application/json"})
        for attempt in range(4):
            try:
                with urllib.request.urlopen(request, timeout=15) as response:
                    data = response.read(4 * 1024 * 1024 + 1)
                if len(data) > 4 * 1024 * 1024:
                    raise ValueError("oversized RPC response")
                result = json.loads(data)
                if result.get("id") != 1 or "error" in result or "result" not in result:
                    raise ValueError("RPC refused or malformed response")
                return result["result"]
            except urllib.error.HTTPError as e:
                # Retry reads only on explicitly transient HTTP responses.
                if e.code not in (429, 502, 503, 504) or attempt == 3:
                    raise PublishError(f"Base Sepolia RPC failed for {method}") from e
                delay = 2 ** (attempt + 1)
                retry_after = (e.headers or {}).get('Retry-After', '')
                if retry_after.isdigit():
                    if int(retry_after) > 30:
                        raise PublishError(f"Base Sepolia RPC retry deferred for {method}") from e
                    delay = max(delay, int(retry_after))
                e.close()
                time.sleep(delay)
            except (OSError, ValueError) as e:
                raise PublishError(f"Base Sepolia RPC failed for {method}") from e

    def check_chain(self):
        if int(self.call("eth_chainId", []), 16) != CHAIN_ID:
            raise PublishError("refusing non-Base-Sepolia chain")

    def check_contract(self):
        self.check_chain()
        code = bytes.fromhex(self.call("eth_getCode", [self.contract, "latest"]).removeprefix("0x"))
        if not code or keccak(code).hex() != self.runtime_code_hash:
            raise PublishError("anchor contract runtime code does not match its pin")
        if self.publisher_address is None:
            return
        owner = self.call("eth_call", [{"to": self.contract,
            "data": "0x" + keccak(b"publisher()")[:4].hex()}, "latest"])
        if hex_bytes(owner, 32) != bytes(12) + hex_bytes(self.publisher_address, 20):
            raise PublishError("anchor contract names another publisher")

    def prepare(self, root: str, count: int, batch_hash: str) -> dict:
        self.check_contract()
        return {"chainId": hex(CHAIN_ID), "to": self.contract, "value": "0x0",
                "data": anchor_data(root, count, batch_hash)}

    def confirmed(self, tx_hash: str, root: str, count: int, batch_hash: str) -> dict | None:
        self.check_contract()
        tx_hash = "0x" + hex_bytes(tx_hash, 32).hex()
        receipt = self.call("eth_getTransactionReceipt", [tx_hash])
        if receipt is None:
            return None
        if int(receipt["status"], 16) != 1:
            raise PublishError("anchor transaction reverted")
        tx = self.call("eth_getTransactionByHash", [tx_hash])
        if not tx or (tx.get("to") or "").lower() != self.contract:
            raise PublishError("anchor transaction sender or destination mismatch")
        if self.publisher_address and tx["from"].lower() != self.publisher_address:
            raise PublishError("legacy anchor sender differs from contract publisher")
        if tx.get("hash", "").lower() != tx_hash:
            raise PublishError("RPC returned a different transaction")
        if int(tx.get("chainId", "0x0"), 16) != CHAIN_ID or int(tx["value"], 16) != 0:
            raise PublishError("anchor transaction chain or value mismatch")
        if tx["input"].lower() != anchor_data(root, count, batch_hash):
            raise PublishError("anchor transaction does not bind this batch")
        height = int(receipt["blockNumber"], 16)
        block = self.call("eth_getBlockByNumber", [hex(height), False])
        if not block or block["hash"].lower() != receipt["blockHash"].lower():
            return None  # reorg: never publish an orphaned receipt as confirmed
        if (tx.get("blockHash") or "").lower() != block["hash"].lower():
            raise PublishError("transaction and receipt blocks differ")
        if receipt.get("transactionHash", "").lower() != tx_hash:
            raise PublishError("receipt names another transaction")
        event = "0x" + keccak(EVENT_SIGNATURE.encode()).hex()
        topics = [event, "0x" + hex_bytes(root, 32).hex()]
        data = "0x" + (count.to_bytes(32, "big") + hex_bytes(batch_hash, 32)).hex()
        matches = [log for log in receipt.get("logs", []) if not log.get("removed", False)
                   and log.get("address", "").lower() == self.contract
                   and [t.lower() for t in log.get("topics", [])] == topics
                   and log.get("data", "").lower() == data
                   and log.get("transactionHash", "").lower() == tx_hash
                   and log.get("blockHash", "").lower() == block["hash"].lower()]
        if len(matches) != 1:
            raise PublishError("missing or ambiguous Anchored event")
        current = int(self.call("eth_blockNumber", []), 16)
        if current - height + 1 < self.confirmations:
            return None
        return {"tx_hash": tx_hash, "block_number": height, "block_hash": block["hash"],
                "confirmations": current - height + 1, "chain_id": CHAIN_ID,
                "root": root, "count": count, "batch_file_hash": batch_hash}
