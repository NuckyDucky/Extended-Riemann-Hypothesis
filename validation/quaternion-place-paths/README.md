# Quaternion place swaps at 73

The four Lean files prove a reversible matrix representation for the split Gaussian plane, lift its two places through all powers of $73$, compute their ordered contributions for the archived quartic, and check the relation to the reciprocal Dottie map.

## Reproducibility

From the repository root, with Git, [Elan](https://github.com/leanprover/elan) and Python 3 installed, run

```sh
cd validation/quaternion-place-paths
lake exe cache get
lake env python replay.py
```

Use `python3` in the last command if that is the name of your Python executable. The toolchain file pins Lean 4.35.0-rc3 and the Lake files pin Mathlib. The replay compiles the sources in a temporary directory and prints the axiom dependencies for each audited theorem. It adjusts one derivative proof for the pinned toolchain in a temporary copy of `lean/SuperZeta/Reciprocal.lean`. The definitions of the Dottie step and return come from that file.

[Build output and axiom reports](replay-and-axioms.txt)
