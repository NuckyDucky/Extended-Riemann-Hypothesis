"""Authenticate the original gates and the narrow repaired-source boundary."""

from pathlib import Path
import checkpoint_inputs as inputs
from checkpoint import digest

HERE = Path(__file__).resolve().parent


def verify(changes):
    inputs.verify_sources(changes)
    original = (changes / "verification/spectral-provenance/SpectralDependencyAudit.lean").read_text()
    repaired = (HERE / "SpectralDependencyAudit.lean").read_text()
    # This covers all targets, hypotheses/policies, names, ConstantInfo cases,
    # type/value/constructor/recursor edges, and refusal of unchecked names.
    inputs.require(original.split("partial def buildGraph", 1)[0]
                   == repaired.split("def phase", 1)[0],
                   "The audit target/edge/policy prelude changed.")
    # Reachability, shortest paths, complete axiom traversal/cache comparison,
    # exact target output and both positive/negative policies stay byte exact.
    def middle(source):
        return source.split("structure Reachability", 1)[1].split("def run (", 1)[0]
    inputs.require(middle(original) == middle(repaired),
                   "A reachability, target, private proof or axiom gate changed.")
    inputs.require(original.split('elab "#spectral_dependency_audit"', 1)[1]
                   == repaired.split('elab "#spectral_dependency_audit"', 1)[1],
                   "The audit entry command or its scope changed.")
    inputs.require(digest(HERE / "checkpoint.py")
                   == digest(changes / "verification/spectral-provenance-continuation/checkpoint.py"),
                   "The original per-object dependency checkpoint verifier changed.")
    return {"protectedOriginalSources": inputs.PROTECTED,
            "repairedAuditorSha256": digest(HERE / "SpectralDependencyAudit.lean"),
            "originalCheckpointVerifierUnchanged": True,
            "targetAndEdgePolicyUnchanged": True,
            "reachabilityAndAcceptancePolicyUnchanged": True}


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--changes", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.changes.resolve()), indent=2))
