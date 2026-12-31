# The logarithm theorem used in the volume proof

I use **A. Baker's theorem on linear forms in logarithms** in §14 of the continuous edition. See A. Baker, [Mathematika 13 (1966), 204–216](https://doi.org/10.1112/S0025579300003971) and [Mathematika 14 (1967), 102–107](https://doi.org/10.1112/S0025579300008068). For the positive real primes, the logarithms are real and \(2\pi i\) is imaginary. Rational independence of the logarithms therefore also gives the independence condition including \(2\pi i\) in the earlier formulation.

**I. N. Baker and P. J. Rippon** appear in the later part of the paper on iterated exponentials. The boundary used there is from [Towers of exponents and other composite maps](https://doi.org/10.1080/17476938908814364), Theorem 8.1. That result does not enter the calculation of a cylinder volume.

## The arithmetic step

For a finite set of distinct primes, unique factorization proves the rational linear independence of the real numbers \(\log p\). A. Baker's theorem gives their linear independence over the field of algebraic numbers. If the ordinary volumes agree, a disagreement at an active prime gives a finite relation
\[
  \sum_p c_p \log p=0,\qquad c_p\in\overline{\mathbb Q}\cap\mathbb R
\]
with a nonzero coefficient. The theorem rules this out. The arithmetic argument for the weighted volumes uses rational coefficients and needs only the first independence assertion.

The active primes in this statement satisfy \(p\ne23,\ a<2p,\ p<d\). These are precisely the positive-length intersections in this convention. In particular a partial intersection at one end suffices. This is uniqueness for an exact integral. There is no precision guarantee here for a measured volume.

## Formal proof and credits

Javier Cobos del Álamo and the lean-matveev-theorem contributors formalized A. Baker's theorem. The exact source of the theorem is [Matveev/Baker/Theorem21.lean](https://github.com/jcobosmeta/lean-matveev-theorem/blob/e1f0405f50f71fe1b4ae419440ca6bba956c4dd1/Matveev/Baker/Theorem21.lean). The original license and citation metadata are in [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

I took the 24 source files needed for that theorem at commit `e1f0405f50f71fe1b4ae419440ca6bba956c4dd1`. The upstream project lists Lean 4.37.1. I combined the source modules in dependency order, used local sections in place of their separate module headers, retained the proofs and checked the result with the workspace's pinned Lean 4.37.0 and Mathlib. The 19 external imports are all Mathlib modules. [CheckSource.py](CheckSource.py) verifies the upstream Git object IDs, SHA-256 digests, transformation, proof bodies and the passing compiler log against [Sources.json](Sources.json) and [Upstream.json](Upstream.json). The log is [PrimeBaker30A.log](PrimeBaker30A.log).

[Join.py](Join.py) combines that source with the three checked volume files and applies the theorem to the two volume integrals. It verifies the join without recompiling. Only a successful check of the combined file certifies the final application.

The three upstream volume inputs in this workspace are [Weighted](../Volume/Weighted.lean), [Supplement](../Volume/Supplement.lean) and [BakerTransfer30](../Volume/BakerTransfer30.lean). The latter states the general transfer with an explicit hypothesis for the logarithm theorem. Its individual axiom report alone cannot certify application of that theorem.
