# Finite complex filters and the short-window theorem

Lin Tao, [2612.13378v1](https://hexagonmath.org/pdf/2612.13378v1), Theorem 1, pp. 3–4, with the matching constructions on pp. 4–6. [Original PDF](Tao.pdf) · [p. 3](P3.png) · [p. 4](P4.png). The theorem and constants were read against the rendered pages. Equation (9) contains a stray typeset “qquad” between two inequalities.

## Scope and verification of the original theorem

Each real record has at most L damped sine/cosine pairs. L is positive. Both decay and frequency bands have strictly positive lower endpoints and nonempty interiors. The bounded amplitudes admit a full cube of radius a about zero in the L slots. Drift can move a fixed distance from zero on at least one side. The two records have independent admissible parameters. Exact DC calibration and predetermined scalar samples are essential to this statement. A two-record difference therefore has at most d = 4L complex exponentials. No minimum separation of the unknown sampled poles is assumed.

* On every positive horizon, grid spacing h = T/d gives sampled poles of radius at most exp(−g₋h) < 1. The grid with indices 0 through d determines the DC value. A repeated sampled root still kills a geometric sequence. Recovering pole locations is a separate problem.
* For small T and small gap s the necessity proof works uniformly over every predetermined menu with at most d distinct tags. Take 2L distinct interior frequencies at one interior decay. The d real columns of their order 0 through d−1 jets are obtained from a nonsingular complex Vandermonde by conjugate pairing. Write M for the maximum absolute row sum of the inverse real matrix V and R for max(1,√(g₊²+w₊²)). Factorially normalized Newton differences of the evaluation rows change the constant column to e₀. By Rolle's theorem each transformed entry is within T R^d of its corresponding jet. Thus the perturbation after multiplication by V⁻¹ has norm at most M d T R^d. For T ≤ min(1,d/g₋,1/(2MdR^d)) the inverse bound is 2M, with no inverse spacing cost. Solving for the coefficients costs at most 2Ms. Pad a smaller menu, split pairs into two sets of L and reverse one sign. This gives a legal alias for s ≤ min(r*,a/(2M)).
* A single fixed hard pair follows by solving Vv = −e₀. The difference divided by s vanishes through derivative d−1 at zero. Applying the product of differential factors gives the d-th derivative there as the positive product of γ²+ω² over the 2L pairs. Taylor's inequality gives the whole-window upper bound s d M R^d T^d/d!. The same pair works for all menus. Together with the grid lower bound this proves order sT^d and exact predetermined count d+1 in that simultaneous range. This argument does not establish all-horizon necessity, adaptive noiseless necessity, or an optimal asymptotic coefficient.

## Checked finite extension

[Tao31.lean](Tao31.lean) · [successful Lean log](Check2.log). The namespace is E31.Tao. For a list Z of m complex numbers, write P(w) = ∏(w−z), K = ∏(1+|z|), with multiplicity. The forward shift is E. The operator run is P(E), computed by successive first differences. For

    F(k) = r w^k + ∑ bᵢ zᵢ^k,    zᵢ ∈ Z,

isolate proves P(E)F(n) = r w^n P(w). run_bound and certificate give

    |r| |P(w)| ≤ K max_{0≤k≤m} |F(k)|.

The finset indexes amplitudes independently of the root list. One occurrence of each distinct nuisance root suffices for pure geometric terms. The result allows complex targets and roots of any size. Division needs w outside Z. The estimate is pairwise and uses only the indicated samples. If w=1, |z|≤ρ≤1, |Y(k)|≤M and |F(k)−Y(k)|≤ε over the grid, noisy_disk gives

    |r| ((1−ρ)/(1+ρ))^m ≤ M+ε.

The useful DC regime has ρ<1. The exact ratio improves Tao's factor (1−ρ)/2. For a damped sample z=exp((−γ+iω)h), the squared factor is

    |1−z|²/(1+|z|)² = 1−cos²(ωh/2)/cosh²(γh/2).

Consequently for w₊h≤π the worst factor for the band occurs at γ=g₋ and ω=w₋. The short-window lower coefficient can use any fixed value strictly below (√(g₋²+w₋²)/(2d))^d after shrinking the window, by the small-h expansion and m≤d. This is a written consequence. No claim of sharp constants for Tao's bounded-amplitude band priors follows from the disk example.

## Optimality in discrete models

The binomial jet Jⱼ(k)=binom(k,j) z^(k−j) is set to zero when j>k. It is defined at z=0 as well. jet_lower, jet_zero and jet_many verify (E−z)Jⱼ₊₁=Jⱼ and annihilation by any multiplicity above j. For a linear combination of jets of orders below m, linearity and run_bound therefore give the same product bound for m repeated roots. The combination argument here is written. The checked alternating theorem gives, for k=0,…,m,

    r + ∑_{j<m} ((−1−z)^j − r(1−z)^j) Jⱼ(k) = (−1)^k,
    r = (−1−z)^m/(1−z)^m.

This attains the disk factor for z=ρ in [0,1), including the zero root. It uses genuine confluent sequences. Repeating a pure exponential alone cannot generate polynomial factors.

For pure modes with unrestricted amplitudes, choose m distinct positive nodes zᵢ≤ρ with 0<ρ<1. Interpolation of x^k at x=1 using these nodes gives exact aliasing on k=0,…,m−1. Add 1 to the interpolation nodes and evaluate at −1 to obtain the alternating sequence on k=0,…,m. The coefficient of the node 1 has magnitude ∏(1+zᵢ)/(1−zᵢ). Thus the node-dependent bound is achieved on these real nodes, and taking the distinct nodes toward ρ proves the disk infimum. The amplitudes may diverge. At ρ=0 ordinary geometric modes collapse to one node. For arbitrary fixed complex nodes the exact finite operator norm can improve further to the absolute coefficient sum of P by applying the triangle inequality only after collecting equal shifts. For distinct nodes away from the target this collected bound is attained by interpolation of samples with phases conjugate to those coefficients.

## Verification and limitations

[Tests.py](Tests.py) uses exact fractions for orders 1–12, disk radii 0, 1/4, 2/3, 99/100, and four cluster widths for positive radii. [Counts](Tests.json) record 1248 annihilations, 936 alias equalities, 144 grids, 144 optimality checks and 48 confluent witnesses. These are finite diagnostics. The Lean file imports Mathlib only. Seven axiom prints are standard under Lean 4.37.0 commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d and mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. [Hashes](Hashes.json) identify the files. Check1 was superseded by Check2. No full dependency audit of Tao31 or award is asserted.

Night prior searches for “annihilator exponential” and “annihilating polynomial” found algebraic integrality and eigenvector statements, which do not furnish sample bounds. [Discovery](search.json), [history](history.json) and [equivalents](equivalents.json) used the loaded DirichletCharacter.annihilator. The first cross-project bridge was a use of mul_one in a Hecke restriction theorem. The monoid identity supplies a simplification, while the caller concludes a restriction identity and never estimates finite shift filters. [That audit](audit.json) found the required path but truncated at 4999. No novelty inference follows.

An application to arithmetic requires an actual finite expansion or independently bounded errors on each of these samples. Without those inputs this mechanism neither bounds an infinite tail nor proves arithmetic cancellation or a zero exclusion.
