# Lean work on the continuous edition of The Prime Orb

This research checkpoint accompanies [the continuous edition](../../docs/preprints/2026-12-30-integrated/README.md) at `8c0a563b1111f17ba8d343f4310eec0736c9bdf8`. The published paper and its verification files are unchanged. This snapshot preserves work in progress, including earlier versions of proofs and failed attempts.

## Check the download

Run `python -B Check.py` from this directory. It verifies SHA-256 digests, matches the archived receipts with sources and logs, and checks the reported axiom lists. It works without Lean. A fresh Lean replay requires the pinned 4.37.0 environment and the ordered libraries recorded in the receipts. Shared build outputs and caches are excluded.

## Evidence

- [Paper statements](orb-lean30/Statements.tsv) locate the numbered results in the TeX files. The individual section ledgers describe proof scope and assumptions. A single complete paper-wide audit remains outstanding.
- [Checked sources](orb-lean30/Evidence/Sources.tsv) lists 112 files with successful local checks. The [2,116 axiom reports](orb-lean30/Evidence/Axioms.tsv) cover 1,494 distinct names, including supporting lemmas, imported results and repeated proofs. Several files are alternative versions of the same development.
- [Direct imports](orb-lean30/Evidence/DirectImports.tsv) records 919 import occurrences and 273 distinct module objects. The original local paths identify inputs on the checking machine. The full transitive dependency audit and an independent replay of the new batch remain outstanding.
- [Unclassified files](Unclassified.txt) lists 21 additional Lean sources outside this checked inventory. These include intermediate versions, experiments and failed drafts. The list gives no verdict about any underlying mathematical statement.
- The [ordinary volume proof](orb-lean30/Baker/VolumeComplete30.lean) applies Alan Baker's theorem through the [credited development](orb-lean30/Baker/README.md). The [combined log](orb-lean30/Baker/VolumeComplete30A.log) includes `Orb30.volume_identification` and `Orb30.ordinary_iff`. The [interval proof](orb-lean30/Intervals/OrbContinuous30.lean) and [log](orb-lean30/Intervals/OrbContinuous30B.log) include `PrimeOrb.Continuous.persistence` and `PrimeOrb.Continuous.fixed_exponent`.

## Resume

Keep the archived files unchanged. Copy `orb-lean30` into a fresh working directory alongside the original manuscript workspace when resuming. The historical scripts and work notes refer to the original Windows workspace. Use the original ordered imports for each file. Some independent checks reuse module or declaration names, so compiling every file together is inappropriate.

The [Landau crossing lemma](orb-lean30/Intervals/OrbLandau30.lean) passed. The [signed Laplace draft](orb-lean30/Intervals/OrbLandauSigned30.lean) still has errors at lines 352 and 398 in [run B](orb-lean30/Intervals/OrbLandauSigned30B.log). Resume there for the analytic step shared by §§26 and 54. Check the section ledgers against the actual hypotheses before making any paper-wide verification claim.

## Source revision

Nick Scott · [8beae6a4b4](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/8beae6a4b401e4ddd62824971f07809ce9f9b623/archive/2026-12-30-prime-orb-lean). The versioned deposit preserves all proof files, data, scripts and receipts byte for byte. I updated this page and its checksum for the repository links and added the snapshot manifest.
