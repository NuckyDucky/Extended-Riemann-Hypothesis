#!/usr/bin/env python3
"""Repackage one authenticated foundation ZIP for size-limited downloads.

This performs no compilation and issues no proof acceptance. The parts reconstruct
the exact original ZIP, whose producing run and digest remain authoritative.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import time
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
ARTIFACT_ID = 16026049284
ARCHIVE_BYTES = 2738954134
ARCHIVE_SHA256 = "ee87a06361cfc38c4652ae4e4f22cec3cc082ebe2aa876eb6d89a3bc895187e6"
PRODUCER_RUN_ID = 47726225013
PRODUCER_SHA = "f32927e264e4940077d84cfdc23ae96e457d32c5"
PART_BYTES = 256 * 1024**2
CHUNK_BYTES = 4 * 1024**2


class StripCrossOriginAuthorization(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, url):
        redirected = super().redirect_request(request, fp, code, message, headers, url)
        if redirected is not None:
            old = urllib.parse.urlsplit(request.full_url)
            new = urllib.parse.urlsplit(url)
            if (old.scheme, old.netloc) != (new.scheme, new.netloc):
                redirected.remove_header("Authorization")
        return redirected


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def split_archive(source: Path, destination: Path, part_bytes: int = PART_BYTES) -> list[dict]:
    if part_bytes <= 0:
        raise ValueError("part_bytes must be positive")
    destination.mkdir(parents=True, exist_ok=False)
    parts = []
    with source.open("rb") as stream:
        offset = 0
        while block := stream.read(min(CHUNK_BYTES, part_bytes)):
            index = len(parts)
            target = destination / f"foundation.part-{index:02d}"
            digest = hashlib.sha256()
            size = 0
            with target.open("xb") as output:
                while block:
                    output.write(block)
                    digest.update(block)
                    size += len(block)
                    remaining = part_bytes - size
                    if remaining == 0:
                        break
                    block = stream.read(min(CHUNK_BYTES, remaining))
            parts.append({"index": index, "name": target.name, "offset": offset,
                          "size": size, "sha256": digest.hexdigest()})
            offset += size
    return parts


def checked_metadata(metadata: dict) -> None:
    expected = {"id": ARTIFACT_ID, "name": "full-rebuild-foundation-47726225013-1",
                "size_in_bytes": ARCHIVE_BYTES, "digest": "sha256:" + ARCHIVE_SHA256,
                "expired": False}
    for key, value in expected.items():
        if metadata.get(key) != value:
            raise ValueError(f"provider artifact metadata mismatch: {key}")
    run = metadata.get("workflow_run", {})
    if run.get("id") != PRODUCER_RUN_ID or run.get("head_sha") != PRODUCER_SHA:
        raise ValueError("provider workflow identity mismatch")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if shutil.disk_usage(out).free < 2 * ARCHIVE_BYTES + 2 * 1024**3:
        raise RuntimeError("insufficient disk for the archive, parts and operating reserve")
    token = os.environ.get("GH_TOKEN")
    if not token:
        raise RuntimeError("GH_TOKEN is required for authenticated artifact retrieval")
    opener = urllib.request.build_opener(StripCrossOriginAuthorization())
    api = f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{ARTIFACT_ID}"
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "erh-foundation-export"}
    with opener.open(urllib.request.Request(api, headers=headers), timeout=90) as response:
        metadata = json.load(response)
    checked_metadata(metadata)
    archive = out / "foundation.zip"
    digest = hashlib.sha256()
    size = 0
    started = time.monotonic()
    last_report = started
    with opener.open(urllib.request.Request(api + "/zip", headers=headers), timeout=90) as response, archive.open("xb") as target:
        while block := response.read(CHUNK_BYTES):
            size += len(block)
            if size > ARCHIVE_BYTES:
                raise ValueError("provider download exceeds the authenticated size")
            digest.update(block)
            target.write(block)
            now = time.monotonic()
            if now - last_report >= 20:
                print(f"Downloaded {size} / {ARCHIVE_BYTES} provider bytes", flush=True)
                last_report = now
    if size != ARCHIVE_BYTES or digest.hexdigest() != ARCHIVE_SHA256:
        raise ValueError("provider ZIP digest/size mismatch")
    print("Verified the original provider ZIP digest", flush=True)
    index = []
    with zipfile.ZipFile(archive) as bundle:
        seen = set()
        for entry in bundle.infolist():
            if entry.filename in seen:
                raise ValueError("duplicate provider ZIP entry")
            seen.add(entry.filename)
            index.append({"name": entry.filename, "size": entry.file_size,
                          "compressedSize": entry.compress_size,
                          "directory": entry.is_dir()})
    metadata_dir = out / "metadata"
    metadata_dir.mkdir()
    index_path = metadata_dir / "foundation-zip-index.json"
    index_path.write_text(json.dumps(index, separators=(",", ":")) + "\n")
    parts = split_archive(archive, out / "parts")
    if len(parts) != 11 or sum(item["size"] for item in parts) != ARCHIVE_BYTES:
        raise ValueError("unexpected split result")
    manifest = {
        "schema": "erh-foundation-byte-parts-v1",
        "repository": REPOSITORY,
        "provider": {"artifactId": ARTIFACT_ID, "runId": PRODUCER_RUN_ID, "runAttempt": 1,
                     "workflowSha": PRODUCER_SHA, "size": ARCHIVE_BYTES, "sha256": ARCHIVE_SHA256},
        "exporter": {"runId": os.environ.get("GITHUB_RUN_ID"),
                     "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                     "workflowSha": os.environ.get("GITHUB_SHA"),
                     "scriptSha256": sha256(Path(__file__))},
        "partSizeLimit": PART_BYTES,
        "parts": parts,
        "zipIndexSha256": sha256(index_path),
        "zipEntryCount": len(index),
        "zipUncompressedBytes": sum(entry["size"] for entry in index),
        "foundationRebuilt": False,
        "projectCompilationPerformed": False,
        "proofAcceptanceIssued": False,
    }
    (metadata_dir / "export-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (metadata_dir / "provider-artifact-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    archive.unlink()
    print(json.dumps({"parts": len(parts), "bytes": size,
                      "zipEntries": len(index), "uncompressedBytes": manifest["zipUncompressedBytes"],
                      "elapsedSeconds": round(time.monotonic() - started, 2)}), flush=True)


if __name__ == "__main__":
    main()
