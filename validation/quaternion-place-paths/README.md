# Quaternion place swaps at 73

The four quaternion modules prove a reversible matrix representation for the split Gaussian plane, lift its two places through all powers of $73$, compute their ordered contributions for the archived quartic, and check the relation to the reciprocal Dottie map.

The ordered word modules give the normalized second derivatives of the centered turns and verify both the unweighted and weighted words on the two labeled places. The polynomial construction also gives one two-turn reading for a selected place over each of 73 and 89. [Word construction and proofs](ordered-turn-words.md)

## Reproducibility

From the repository root, with Git, [Elan](https://github.com/leanprover/elan) and Python 3 installed, run

```sh
cd validation/quaternion-place-paths
lake exe cache get
lake env python replay.py
```

Use `python3` in the last command if that is the name of your Python executable. The toolchain file pins Lean 4.35.0-rc3 and the Lake files pin Mathlib. The replay compiles `lean/SuperZeta/Reciprocal.lean` and the ten validation modules directly, writes the build products to a temporary directory, and prints the axiom dependencies for each audited theorem.

[Original quaternion replay](replay-and-axioms.txt) · [Replay with the ordered words](ordered-turn-words-replay.txt) · [Replay at 73 and 89](weighted-word-product-replay.txt)
