# Ordered-mass Windows checkpoint

Research source: `19a6da8bfcd3ded00e8125563fcf0b2f73de5874` on `research/ordered-mass-linked-20261208`.

## Recorded validation status (2026-12-08)

The research session received successful module-level LeanChecker replay reports for 13 modules (64 named axiom queries). The four generic modules had also passed GitHub CI. This index records the reported results; it is not a substitute for the original local logs and proof-object hashes. The companion packer checks the actual local sources, logs, replay receipts, effective provider objects and pinned environment before creating a release.

| Module | Named axiom queries | Reported replay |
| --- | ---: | --- |
| OrderedMassCore | 4 | Successful |
| OrderedMassCapacity | 4 | Successful |
| OrderedMassRectangle | 2 | Successful |
| OrderedMassWeighted | 3 | Successful |
| CylinderAllocationBridge | 2 | Successful |
| DirectDottieBridge | 2 | Successful |
| CylinderShiftedMass | 8 | Successful |
| CylinderPaintedMass | 3 | Successful |
| CylinderMassPulse | 7 | Successful |
| CylinderMassResidual | 7 | Successful |
| CylinderMatchingLoss | 12 | Successful |
| CylinderCrossingBand | 9 | Successful |
| CylinderExcursionBridge | 1 | Successful |

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. No additional axioms reported. No new cofinal arithmetic estimate or unconditional sextic RH theorem is claimed.

The archive is a Windows proof-object overlay, not a standalone Lean or Mathlib installation. It preserves the completed historical provider layers separately, the new objects, original source bytes, normalized and home-path-redacted logs, provider order, dependency revisions and direct dependency fingerprints. The base checkout and package caches are referenced, not duplicated. Original logs remain untouched on the local PC. Diagnostic and unsuccessful objects are excluded. Packaging checks the existing evidence; it does not re-run LeanChecker.

The packer uses SHA-256 for file integrity, 7-Zip test mode, and authenticated GitHub CLI release publication followed by verification of returned asset digests. These are integrity checks, not a cryptographic signature or fresh kernel verification. No running historical probe is modified, stopped or restarted.
