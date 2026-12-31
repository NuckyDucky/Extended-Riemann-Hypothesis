# Which Crofton amplitudes can respect a common winding cycle?

31 December 2026. Written result with exact finite checks. No new Lean build.

## What Ju proves

I checked [An Ju, Theorem 1.2 and Corollary 1.3, pp. 1–2](https://hexagonmath.org/pdf/2612.13376v1), including the page images [1](0.png) and [2](1.png). Local PDF SHA-256 is E13E105FADF6C91DC7B1749DF0BEB358E78DC7B594E5928AAE91D99A708259E3. Ju constructs a family for each finite simple graph with distinct nonadjacent terminals, at least one other vertex and at least one edge. The pure weight-two geometric systems have common connected abstract monodromy. For a nonempty sum with nonnegative multiplicities, a simultaneous represented model at all finite places exists over E precisely if its degree is even or the odd-multiplicity edges fail to connect the terminals. The construction persists under finite ground-field extension. A path of length n gives the corollary for n ≥ 2, since deleting any edge disconnects the terminals. This verifies the statements and the path deduction. I have not reproduced the geometric construction.

Ju's quantifier is existential in the systems. There is no identification of our operators with those edge systems. The [winding matrices](../../p2m/phase23/classwalk/README.md) already share a rational model for every finite list by direct sum of rational permutation spaces with integral operators I + (p⁴−1)(I+T+T²)/3. This says nothing about an ℓ-adic compatible system. For instance, indexing the turn shells 29 and 31 by a two-edge path does not obstruct their simultaneous rational realization. Imposing the same cyclic symmetry on the actual quaternion amplitudes gives a different, testable condition.

## A local and global criterion

Use [FrameQuat29.pack](../../phase-frame-orb29/FrameQuat29.lean#L9) and [CroftonState, equations (1)–(2)](../../orb-three29/CroftonState.md). Identify a winding triple ordered along the completed cycle with three component slots. This identification is an explicit symmetry test. There is no assumption that cycling the three Crofton readings is induced by a permutation of all geometric sample points.

In Hamilton quaternions let a=(1+i)/2, r=(−1+i+j+k)/2. Conjugation by r has order three and cycles imaginary coordinates (x,y,z) to (y,z,x). Thus on the actual packed reading B a the transported cycle is

    U(X)=r X u⁻¹,     u=a⁻¹ r a=(−1+i+j−k)/2.

Reversing the cycle leaves its commutant unchanged. Right multiplication by a quaternion q respects this cycle iff q commutes with u. Indeed U(Xq)=U(X)q even at just one nonzero X forces commutation by cancellation. The rational centralizer is Q+Q(i+j−k), since the imaginary-vector commutator is twice the cross product.

Let S be a finite ordered list of distinct turn primes p>23. Use exactly the coefficients β_p=(2p−1+v_p)/(2p²), pure imaginary rational v_p of squared norm 4p−1, and γ_p=1−β_p. At a nonzero-amplitude sample of order d the multiplier after the packed frame is the ordered product A_d of β_p for p dividing d and γ_p otherwise. Such samples exist at d=1 and at every d=p by the two isotropic directions at p. The following are equivalent for the chosen axes.

1. Every product A_d respects the cycle.
2. A_1 and all A_p respect the cycle.
3. Every v_p is a multiple of i+j−k.

For (2) to (3) take the ratio A_p A_1⁻¹=G_p β_p γ_p⁻¹ G_p⁻¹ with G_p the ordered product of preceding γ's, as in [CroftonOrder](../../orb-three29/CroftonOrder.md). For the first p the prefix is empty. Inductively G_p commutes with u, hence so does q=β_p γ_p⁻¹. Recover β_p=q(1+q)⁻¹ since 1+q=γ_p⁻¹. All inverses exist by the displayed norms in CroftonState. This proves (3), which gives (1) by multiplication. The empty list is vacuous. This uses r+1 readings for r primes, without checking 2^r subsets or assuming commutativity in advance.

Consequently there exist such rational choices iff **4p−1=3d_p² with integral d_p for every p**. A rational d in lowest terms has denominator squared dividing 3, hence is integral. For real axes one may always take d_p=√((4p−1)/3). For a coefficient number field embedded in the reals, precisely the square roots √(3(4p−1)) must belong to the field. At 29,31,41 these radicands are 345,369,489. Their square classes are independent by the prime factors 5,41,163 respectively. The minimal common field has degree eight by successive quadratic adjunctions. Even degree alone is insufficient.

More generally a collection of rational β_p can have commuting choices iff all 4p−1 have the same squarefree part D. Necessity follows from rational collinearity. For sufficiency rescale one available rational vector by the ratios of the integral square parts. Existence of the initial vector uses the three-squares input of CroftonState, since 4p−1 is 3 modulo 8. The least number of commuting subfamilies after optimizing rational choices equals the number of distinct D. These tests apply to coherent amplitudes. The mass formula in CroftonState multiplies norms, and permits arbitrary axes.

## Quantitative consequence for actual prime weights

Let L≥24. Even if the family is chosen after observing the primes, the total PhaseSigned29.wt over all p≥L covered by at most R rational commuting subfamilies is

    O(√R log(2L)/√L).

Indeed in [Y,2Y) a single D allows at most √(8Y/D) positive integers d, since 4p−1=Dd². Distinct squarefree parts in increasing order have D_j≥j and the sum of their inverse square roots is at most 2√R. Multiply by log(2Y)/(2(Y−1)), then sum Y=2^k L. This proof even drops primality and representation in the counting step. For the fixed winding cycle take R=1.

On the actual [PhaseSigned29 box](../../phase-signed29/PhaseSigned29.lean#L34), L=e^(−c)m²b^98 with m=b^J suffices. Removing any such subfamily changes the integral of positive excess by at most

    O_{J,c}(√R log²(b)/(m b^49))

by the 1-Lipschitz property of the positive part and box length 4 log b. In particular R≤b^96 costs o(1/m). For a fixed list removed throughout the box, integrate each prime indicator over length at most c to save one log b. Thus any obstruction at the 1/m scale survives deleting even this many optimally chosen commuting families. This gives a restriction on which prime populations can matter. It does not bound the remaining noncommuting population.

## Checks and limits

[Check.py](Check.py) enumerates Q₁=2x²+xy+3y² up to 100000 in a sufficient box since Q₁≥x²+y², sieves primes, and tests the packed axis and cycle over integers. [Result.json](Result.json) gives 3198 turn primes in 3005 classes, 20 compatible with the fixed cycle, first 127. The three example primes 29,31,41 have squarefree parts 115,123,163. Enumeration is ancillary to the rational impossibility proof.

Night prior for winding quaternion yielded no matching preview, with the index ending December 29. Engine history for WindingEnergy.orbit_gram and its normalized equivalents was checked. Discovery on WindingEnergy.equivalent first connected [quat_frame](../../phase-frame-orb29/FrameQuat29.lean) to [geometric_band](../../phase-probe-orb29/ProbePoint.lean#L74). Exact isotropic points and the turn hypotheses supply unit packed frames with the divisor signs, giving a tapped reading and its precision bound. Neither requires the new commutation condition. [Matrix.json](Matrix.json) records that lead and the existing orbit_gram full graph audit, 11955 declarations, zero missing and standard axioms. The three queried exclusions were unreachable. This graph evidence applies only to that determinant lemma. No fresh replay or new formal certification of this note is claimed.
A further 48 tests cover all permutations and the aligned or sign-flipped axes for each of 127, 331 and 397. They compare all subset multipliers to the four readings and the predicted axis condition. Common scalar denominators do not affect commutation.
