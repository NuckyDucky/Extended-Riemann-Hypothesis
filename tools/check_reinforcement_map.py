"""Check the reinforcement map's structure, pinned links, and new local sources.

This is a navigation check. It does not prove any mathematical edge or promote
the verification status recorded by a source review or a separate Lean job.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import sys


RELATIONSHIPS = {"proved_connection", "proposed_adapter", "required_bound", "independent_tool"}
STATUSES = {"source_reviewed", "recorded_replay_available", "prepared_acceptance_pending",
            "proposed", "required_not_supplied"}
COMMIT = re.compile(r"[0-9a-f]{40}\Z")
REPOSITORY = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z")


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Repeated JSON key: {key}")
        result[key] = value
    return result


def inspect_map(repo: Path, map_path: Path) -> dict:
    errors = []

    def require(condition, message):
        if not condition:
            errors.append(message)
        return bool(condition)

    def text(value):
        return isinstance(value, str) and bool(value.strip())

    def words(value):
        return text(value) or (isinstance(value, list) and bool(value) and all(map(text, value)))

    data = json.loads(map_path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    if not isinstance(data, dict):
        raise ValueError("The map must be a JSON object.")
    require(data.get("schema_version") == 1, "Unsupported schema_version.")
    snapshot = data.get("snapshot", {})
    if not isinstance(snapshot, dict):
        raise ValueError("snapshot must be an object.")
    allowed_source_pins = set()
    for prefix in ("project", "upstream"):
        repository = snapshot.get(prefix + "_repository", "")
        commit = snapshot.get(prefix + "_commit", "")
        valid_repository = require(bool(REPOSITORY.fullmatch(str(repository))),
                                   f"Invalid {prefix} repository.")
        valid_commit = require(bool(COMMIT.fullmatch(str(commit))),
                               f"The {prefix} snapshot must use a full immutable commit.")
        if valid_repository and valid_commit:
            allowed_source_pins.add((repository, commit))
    additional_pins = data.get("additional_source_pins", [])
    if require(isinstance(additional_pins, list), "additional_source_pins must be an array."):
        for index, pin in enumerate(additional_pins):
            label = f"additional_source_pins[{index}]"
            if not require(isinstance(pin, dict), f"{label} must be an object."):
                continue
            repository, commit = pin.get("repository"), pin.get("commit")
            valid_repository = require(bool(REPOSITORY.fullmatch(str(repository))),
                                       f"Invalid repository in {label}.")
            valid_commit = require(bool(COMMIT.fullmatch(str(commit))),
                                   f"{label} needs a full immutable commit.")
            require(text(pin.get("reason")), f"{label} needs an explicit provenance reason.")
            if valid_repository and valid_commit:
                require((repository, commit) not in allowed_source_pins,
                        f"Repeated snapshot or additional source pin in {label}.")
                allowed_source_pins.add((repository, commit))
    for field, allowed in (("status_definitions", STATUSES),
                           ("relationship_definitions", RELATIONSHIPS)):
        definitions = data.get(field, {})
        require(isinstance(definitions, dict) and set(definitions) == allowed
                and all(text(value) for value in definitions.values()),
                f"{field} must describe exactly the supported values.")

    sources = data.get("sources", {})
    if not isinstance(sources, dict) or not sources:
        raise ValueError("sources must be a nonempty object.")
    source_checks = {}
    for source_id, source in sources.items():
        if not require(text(source_id) and isinstance(source, dict), f"Invalid source {source_id}."):
            continue
        repository, commit = source.get("repository"), source.get("commit")
        raw_path, url = source.get("path"), source.get("url")
        if not require(text(raw_path), f"Source {source_id} has no path."):
            continue
        relative = PurePosixPath(raw_path)
        if not require(not relative.is_absolute() and ".." not in relative.parts
                       and "\\" not in raw_path, f"Unsafe source path: {source_id}."):
            continue
        require(bool(REPOSITORY.fullmatch(str(repository))), f"Invalid repository: {source_id}.")
        record = {"repository": repository, "commit": commit, "path": raw_path, "url": url}
        if commit == "checkout":
            require(repository == snapshot.get("project_repository"),
                    f"Only local project sources may use checkout: {source_id}.")
            path = (repo / raw_path).resolve()
            require(path.is_relative_to(repo), f"Source escapes the checkout: {source_id}.")
            if require(path.is_file(), f"Missing current source: {source_id}: {raw_path}"):
                record["sha256"] = digest(path)
            require(text(url) and not re.match(r"[A-Za-z][A-Za-z0-9+.-]*:", str(url)),
                    f"Checkout source needs a relative link: {source_id}.")
            if text(url):
                require((map_path.parent / url.split("#", 1)[0]).resolve() == path,
                        f"Checkout link does not resolve to its source path: {source_id}.")
            record["checked"] = "current source exists and relative link resolves; bytes hashed"
        else:
            require(bool(COMMIT.fullmatch(str(commit))), f"Unpinned source: {source_id}.")
            require(isinstance(repository, str) and isinstance(commit, str)
                    and (repository, commit) in allowed_source_pins,
                    f"Source uses an undeclared repository/commit pin: {source_id}.")
            expected = f"https://github.com/{repository}/blob/{commit}/{raw_path}"
            require(url == expected or (text(url) and url.startswith(expected + "#")),
                    f"Pinned URL disagrees with its source fields: {source_id}.")
            record["checked"] = "declared immutable source pin and matching link syntax; remote contents not fetched by this check"
        source_checks[source_id] = record

    def common(item, label):
        require(text(item.get("id")), f"{label} has no id.")
        require(words(item.get("field_scope")), f"{label} has no field scope.")
        require(words(item.get("quantifiers")), f"{label} has no quantifiers or scope statement.")
        require(item.get("verification_status") in STATUSES, f"Invalid status on {label}.")
        refs = item.get("source_refs")
        if require(isinstance(refs, list) and bool(refs) and all(text(x) for x in refs),
                   f"{label} needs nonempty source_refs."):
            require(len(refs) == len(set(refs)), f"Repeated source reference on {label}.")
            require(all(ref in sources for ref in refs), f"Unknown source reference on {label}.")

    nodes, edges = data.get("nodes"), data.get("edges")
    if not isinstance(nodes, list) or not nodes or not isinstance(edges, list) or not edges:
        raise ValueError("nodes and edges must be nonempty arrays.")
    node_ids, edge_ids = set(), set()
    for node in nodes:
        if not require(isinstance(node, dict), "A node is not an object."):
            continue
        label = f"node {node.get('id', '?')}"
        common(node, label)
        require(text(node.get("label")), f"{label} has no readable label.")
        require(isinstance(node.get("declarations"), list)
                and all(text(x) for x in node["declarations"]), f"Invalid declarations on {label}.")
        require(node.get("id") not in node_ids, f"Duplicate {label}.")
        if text(node.get("id")):
            node_ids.add(node["id"])
    for edge in edges:
        if not require(isinstance(edge, dict), "An edge is not an object."):
            continue
        label = f"edge {edge.get('id', '?')}"
        common(edge, label)
        require(edge.get("id") not in edge_ids, f"Duplicate {label}.")
        if text(edge.get("id")):
            edge_ids.add(edge["id"])
        require(edge.get("from") in node_ids and edge.get("to") in node_ids,
                f"Unknown endpoint on {label}.")
        require(edge.get("relationship") in RELATIONSHIPS, f"Invalid relationship on {label}.")
        require(text(edge.get("statement")), f"{label} needs a statement of the connection.")

    gate = data.get("next_gate", {})
    if require(isinstance(gate, dict), "next_gate must be an object."):
        require(text(gate.get("id")) and text(gate.get("statement")),
                "next_gate needs an id and a statement.")
        require(isinstance(gate.get("checks"), list) and bool(gate["checks"])
                and all(text(x) for x in gate["checks"]), "next_gate needs explicit checks.")
        require(gate.get("verification_status") in STATUSES, "Invalid next_gate status.")
        refs = gate.get("source_refs", [])
        require(isinstance(refs, list) and bool(refs) and all(x in sources for x in refs),
                "next_gate needs known source references.")

    return {
        "schema_version": 1, "map_structure_accepted": not errors,
        "kernel_verification_performed": False,
        "scope": "navigation structure, immutable link syntax, and current local source bytes only",
        "mathematical_statuses_promoted": False,
        "map_sha256": digest(map_path), "validator_sha256": digest(Path(__file__)),
        "snapshot": snapshot,
        "allowed_source_pins": [{"repository": repository, "commit": commit}
                                for repository, commit in sorted(allowed_source_pins)],
        "additional_source_pins": additional_pins,
        "node_count": len(nodes), "edge_count": len(edges),
        "source_count": len(sources), "sources": source_checks, "errors": errors,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--map", type=Path, required=True)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    path = (repo / args.map).resolve(strict=True)
    if not path.is_relative_to(repo):
        raise ValueError("The map must be inside the specified checkout.")
    try:
        result = inspect_map(repo, path)
    except (ValueError, TypeError, KeyError, OSError) as error:
        result = {"schema_version": 1, "map_structure_accepted": False,
                  "kernel_verification_performed": False, "errors": [str(error)]}
    rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.out.with_suffix(args.out.suffix + ".tmp")
        temporary.write_text(rendered, encoding="utf-8")
        temporary.replace(args.out)
    print(json.dumps({key: result[key] for key in result if key != "sources"}, ensure_ascii=False))
    return 0 if result["map_structure_accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
