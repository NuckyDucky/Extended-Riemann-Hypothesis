# Liu's alternative ERH argument: section map and repository connections

This document maps every numbered section and all 81 numbered subsections of Baiying Liu's *An alternative proof of the extended Riemann hypothesis for Dedekind zeta functions* to the relevant arithmetic, analytic and finite comparison interfaces in this repository. The paper's version is dated **14 December 2026** and contains **171 pages**. Page numbers below are the printed page numbers.

**Paper source:** [author's PDF at the inspected commit][liu-pdf], repository commit dfbaab576ab84a5f713e9fa6475eaa2b8973e659, PDF blob 7b4d38fb0ff46b619ebd565415c9a2655e5004fa, SHA-256 afc10089f36537f943be9ac3e07c5c07666c71cdfb247497d59495c952bd41c8. The attachment was checked against this text-readable author copy. The author's acknowledgment on p. 7 states that Lean formalization of the paper is in progress.

**Repository source:** the mathematical source was inspected at 346c1f3fe0caaf773dfe3cdd23cf9c622580cb53. The incorporation base is 37f8dc30c15919a95589996e34dc565fd44c08f9. The intervening changes add the preprint source index and the [Rubinstein/Dwork cylinder package](../../verification/dwork-cylinder/README.md); the earlier mathematical source cited here is unchanged. Repository links below are relative so that they follow this document's commit.

Statements attributed to numbered theorems or lemmas below are the paper's results. Repository theorem names identify existing Lean declarations and their stated hypotheses. A connection between two constructions is identified as a shared mechanism unless an actual source identity or implication is supplied.

## Formal analytic interface added with this comparison

The isolated [Liu Mellin package](../../verification/liu-direct-comparison/README.md) supplies the new Lean declarations for the explicit multiplier in §21.5. It proves its analyticity away from zero, nonvanishing when $\Re z\ne0$, and transport of a nonzero simple principal part in both directions under multiplication by an analytic factor that is nonzero at the point. The definitions also record the coordinate changes $z=s-1$ and $s=2w$; the right half of the standard critical strip becomes $1/4<\Re w<1/2$ in the doubled coordinate.

The [source](../../verification/liu-direct-comparison/LiuMellinKernel.lean) and [verification record](../../verification/liu-direct-comparison/evidence/result.json) identify exactly what is formalized. The paper's prime-discrepancy estimate and Mellin integral identity remain attributed paper results in this guide. The finite comparison below is stated against the repository's existing interfaces.

## Current integration point

The repository already has the assembled all-field declaration [FieldTarget.FiniteGrid.supplied_erh][finite-grid]. The current finite replacement target is [BalancedCounts][balanced]: against every allowed list of local four-site products, construct two bounded, disjoint collections with equal sizes, equal three-site marginals and equal product totals, but different cylinder match counts. Its constants must be fixed while the widths become arbitrarily large.

The exact existing interfaces are:

- [balanced_iff][balanced] identifies BalancedCounts with RootedPrice.Obstruction.
- [erh_of_balanced][balanced-bridge] takes BalancedCounts to ExtendedRiemannHypothesis.Statement.
- [balanced_from_compression][balanced-calibration] supplies BalancedCounts using the existing compression argument.

Liu's most relevant contribution to this replacement question is the insistence on comparing **the same integral data** at all places and in both characteristics. His common-component theorem, exact additive replacement identities and carry construction specify how local information must survive a global comparison. The paper does not identify its tensor increment with the cylinder match count or prove BalancedCounts. That identification would be a separate mathematical statement with the uniform quantifiers of the existing interface.

The two main comparison chains are:

$$
\text{Liu: Frobenius weights}
\longrightarrow
\text{congruence index}
\longrightarrow
\text{common tensor and coefficient ideal}
\longrightarrow
\text{smoothed prime discrepancy}
\longrightarrow
\text{Mellin poles}.
$$

$$
\text{Repository: common cylinder and field data}
\longrightarrow
\text{common-grid recovery}
\longrightarrow
\text{relative prime comparison}
\longrightarrow
\text{field zero conclusion}.
$$

The later analytic and finite routes remain relevant together. [FourRoutes][four-routes] explicitly returns to the pair, one-sided and square-block estimates with one common width and starting scale. The [finite-grid guide][grid-guide] identifies the reconstructed functions with the same entire field model and controls both readings from a common array.

## 1. Introduction — pp. 4–7

Theorem 1.1 states ERH for every number field, and Corollary 21.8 supplies the finite-order Hecke consequence. The principal change from the earlier excess-driven comparison is to retain the first family of prime sums in the local inequalities, derive a direct upper estimate and then obtain a two-sided smoothed estimate.

For a normal closure $K/\mathbb Q$, $G=\mathrm{Gal}(K/\mathbb Q)$ and $H_B=\mathrm{Gal}(K/B)$, the degree-one prime count is

$$
a_B(p)=[B:\mathbb Q]\sum_{\theta\in H_B}W_p(\theta).
$$

The paper connects these weights to a normalized lattice index, then applies the product formula to one integral tensor. It distinguishes this index identity from the Hermitian Gram-volume identity in earlier papers and gives all number fields as its scope, including fields outside the totally real and CM cases.

**Repository connection.** The shared arithmetic interface is Frobenius information followed by a field-level zero argument. The current repository has both the all-field result and a separate finite replacement target; the older Gaussian, sextic and area receivers remain useful source-level statements with their own hypotheses. Liu's all-field scope makes his final subgroup summation directly relevant to our field descent and finite-order class-character work.

## 2. Notation and preliminaries — pp. 7–9

This section fixes the weights and normalizations that must be preserved through every comparison.

### 2.1. Places and Frobenius elements — p. 7

Uses arithmetic Frobenius, $\mathrm{Frob}_v(a)\equiv a^p\pmod v$, in a finite Galois extension. A fixed prime $q\ge1000$ splits completely in the normal closure of the Hilbert class field, ensuring that the selected place $\mathfrak q=(\alpha)$ is principal; $K$ and $q$ stay fixed as $X$ grows.

### 2.2. Prime sums and multiplicities — p. 8

Defines a dilation-dependent prime window and the exact weight

$$
d_p=\frac{p-1}{p^2},\qquad
W_p(\theta)=\sum_{v\mid p}\frac{[K_v:\mathbb Q_p]}{d}
                 \mathbf1_{\mathrm{Frob}_v=\theta}
=\frac{\mathbf1_{\mathrm{Frob}_p=[\theta]}}{|[\theta]|}.
$$

Thus $\sum_{\theta\in G}W_p(\theta)=1$, and $S_s(\theta)=\sum_{p\in P_s}d_p\log p\,W_p(\theta)$. The multiplicity $m$ is a power of $q$ of size approximately $X^{1/2-\delta}$; the conjugacy-class normalization is part of the definition.

### 2.3. Covolumes and tensor functionals — pp. 8–9

Fixes the same Minkowski metric on the ambient lattice and its sublattice, so that

$$
\mu(\Lambda)=\frac{\log[L_0:\Lambda]}{dR}.
$$

It also fixes local absolute values and local weights compatible with ideal norms. The geometric functional $H$ is invariant under scalar multiplication, while the finite-place functional has the scalar term needed by the product formula.

**Repository connection.** The [twelve-class cylinder][cylinder-twelve] also retains the distinction between a class indicator and its normalization. A comparison with Liu must preserve $d_p$, the class-size factor and the field-degree factor; replacing these by an unweighted count would change the quantity being bounded. The newer [Dwork weight module](../../verification/dwork-cylinder/CylinderDworkWeights.lean) uses the same scalar $(p-1)/p^2$ and compares it with the CM weight on a common sample. This gives an exact normalization contact with Liu's prime sums; its prefix estimates retain their stated hypotheses.

## 3. Outline of the proofs — pp. 9–12

The five subsections describe the full route from residue congruences to zeros and identify the objects that remain common across its stages.

### 3.1. The index of the congruence lattice — pp. 9–10

One congruence detects the specified Frobenius element; two additional residue conditions contribute the factor $md_p$. Averaging these conditions over one common set of integral representatives gives

$$
\mu_s=mS_s(\theta)+O_{K,q,\delta}(X^{-1/2}),
\qquad t_m=\frac{m\log q}{d}.
$$

### 3.2. One homogeneous component at all finite places — p. 10

The local inequalities must hold for one coefficient tensor, with a common degree and common weights. A stopped random walk has zero mean displacement in the affine intercepts but positive expected drift in the comparison potential if the simultaneous inequalities fail; Theorem 9.3 uses that incompatibility to select the component.

### 3.3. The comparison in two characteristics — pp. 10–11

The characteristic-zero functional $H$ and residue-field functional $J$ are applied to the same integral construction. The digit argument produces a growing lower bound for $J(T^+)-H(T)-B$; the higher-digit correction uses one denominator-cleared Hermite polynomial at all prescribed integer nodes.

### 3.4. The ideal and the determinant — p. 11

The chosen component's local deficits define one coefficient ideal, and its norm bounds a weighted mean of the original lattice indices. The full-rank integral matrix with prescribed congruence is a further consequence; the prime-sum argument can use the local orders and scalar indices directly.

### 3.5. From a one-sided estimate to the zeros — p. 12

A factorial identity controls the sum over the Galois group, and averaging upgrades the individual upper estimates to two-sided smoothed decay. Mellin transformation then introduces two explicit factors,

$$
\frac{e^{bz}-1}{z},
\qquad
\left(\frac{\sinh(z/2)}{z/2}\right)^2,
$$

which are nonzero for $-1/2<\Re z<0$ and therefore preserve a pole arising from an off-line zero.

**Repository connection.** Common witnesses and exact transport are the relevant points for BalancedCounts, [joint recovery][recovery-joint] and the [common sample packet][recovery-packet]. The analytic comparison is with the repository's explicit nonvanishing multipliers and pole receivers, rather than an identification of Liu's tensor variables with a zeta coordinate.

# Part I. Frobenius classes and congruence lattices

## 4. Frobenius in regular coordinates — pp. 12–13

Proposition 4.1 counts the residue classes on which a prescribed group element acts as Frobenius. With

$$
N_{\eta,\theta}
=\langle \eta^j(\theta\eta^{-1})\eta^{-j}:j\in\mathbb Z\rangle,
$$

the exact probability is

$$
R_p(\eta,\theta)=p^{[G:N_{\eta,\theta}]-d}.
$$

It equals one when $\eta=\theta$ and is at most $p^{-d/2}$ otherwise. The proof uses the regular coordinates of the residue embeddings and counts their Frobenius orbits.

**Repository connection.** This is a finite arithmetic decoder for a Frobenius condition. The repository's twelve-class matrix and prime-power inversion also retain the complete class data; the formulas provide different decoders, so an equivalence would have to identify their group actions and weights.

## 5. The Frobenius congruence lattice — pp. 13–15

Lemma 5.1 chooses balanced integral representatives with controlled archimedean size and a total-variation estimate for reduction modulo an integer. The same triples of representatives are used at all places to form a direct sum of coordinate ideals.

Theorem 5.2 gives the counting identity

$$
\frac1{dR}\log\frac{\mathrm{covol}(\Lambda_s)}
                       {\mathrm{covol}(L_0)}
=\mathbb E_e Z(e)
=mS_s(\theta)+O_{K,q,\delta}(X^{-1/2}),
\qquad R=q^{3m}.
$$

The lattice is unchanged at places above $q$. Distinct triples stay distinct modulo $\mathfrak q^m$ even if they agree modulo $\mathfrak q$, preserving the full coefficient rank after reduction.

**Repository connection.** This is an explicit bridge from a weighted arithmetic observation to a finite algebraic object. Its common-data requirement is closely relevant to the cylinder replacement problem, but the lattice index is not already the cylinder's match score.

# Part II. Local polynomial estimates and simultaneous comparison

## 6. Powers of an ideal and local polynomial decompositions — pp. 15–32

This section constructs finite decompositions with a fixed positive gap and turns polynomial depth into ideal-power multiplicity.

### 6.1. Affine forms and the fixed gap — pp. 15–19

Defines affine occurrences, allowed finite calculation rules, the integral cost and the fixed-gap ideals. The filtration combines the gap ideal, the residue characteristic and powers of the Frobenius-error ideal; its multiplication law adds orders up to the prescribed multiplicity.

### 6.2. Decomposition of the Frobenius error along dilated lines — pp. 19–22

Lemmas 6.3–6.4 decompose the integral Frobenius error and prove that the relevant ideal-power conditions survive the half-plane and cell projections. These projections are linear operations; their use does not assume that they preserve multiplication.

### 6.3. Finite decompositions and the local condition — pp. 22–27

Theorem 6.5 turns an auxiliary-algebra order condition on a compact set into a finite polynomial decomposition. Products carry the required number of Frobenius factors, while the remaining error has depth strictly above the common gap; compactness supplies one finite calculation for the whole set.

### 6.4. A common point for the mixed coefficients — pp. 27–29

Places the factors in a colored matching product at one common point, allowing their gap contributions to add. Corollary 6.6 supplies a single calculation across the whole prescribed strip, including mixed coefficients, without an independence assumption on the colors.

### 6.5. A finite calculation with polyhedra — pp. 29–32

Theorem 6.7 replaces the limiting-algebra description by finite rules on polyhedral bounds: unions, intersections, cuts and Minkowski sums. This gives the ordinary-plane verification later used in §19.5 and a remainder whose depth is uniform over the strip.

**Repository connection.** The transferable requirement is that a local calculation use one compatible set of data, with a uniform gap. It does not by itself produce the bounded integer witness required by BalancedCounts.

## 7. Polynomial powers and an integral bound for decompositions — pp. 32–46

Liu's Section 7 develops polynomial and tensor comparison tools. The repository's historical reference to a “Section 7 zero criterion” refers to a different source and numbering.

### 7.1. Convexity and reduction of the local functionals — pp. 32–36

Theorem 7.2 invokes the adelic comparison theorem. Lemma 7.3 proves joint convexity and relates a reduced tensor to its integral lift through the local and geometric functionals, providing the comparison between characteristics used later.

### 7.2. Homogeneous components of polynomial powers — pp. 36–38

Defines normalized suprema over tensor powers and components with fixed degree totals. The elementary calculation rules preserve these suprema, and Lemma 7.5 transfers a strict estimate from the linear model while preserving the component data.

### 7.3. The integral for an identity tensor and the radial measure — pp. 38–40

Computes the identity-tensor value and the measure governing the decomposition cost. The exact identity and limiting radial measure are

$$
L(x,-a)=-|x|\log(1-e^{-a/|x|}),
\qquad
d\Lambda=\frac12\,d\theta\,\frac{dr}{r^2}.
$$

The finite-$t$ measure satisfies $\nu_t\le\Lambda$; its horizontal marginal is expressed through $1/(4t^2\sinh^2(y/(2t)))$.

### 7.4. Signed approximations for one indeterminate — pp. 40–41

Uses signed hinge-function approximations and Fourier inversion to identify the normalized functional with an integral against $\nu_1$. This justifies the signed integral calculation rather than replacing it by an estimate of absolute values.

### 7.5. Elimination of indeterminates in lists with a common sum — pp. 41–46

Eliminates lists of indeterminates while retaining their common sum and subtracting the reference contributions. Theorem 7.7 gives

$$
0\le p_1-p_0-p_d\le\int(f-g)_+\,d\nu_t.
$$

The comparison for independent lists has different hypotheses from the sequential applications needed when new polynomials involve earlier auxiliary variables.

**Repository connection.** The positive-part integral and subtraction of a reference contribution resemble the organization of the older signed-area arguments. Here the integrand measures polynomial depth in a tensor comparison; its identification with a prime-area integrand would require an additional theorem.

## 8. Valuations from colored matchings — pp. 46–52

This section converts the finite polynomial decompositions into quantitative local valuation bounds.

### 8.1. An integral matching polynomial — pp. 46–47

Constructs a colored matching polynomial whose integral coefficients encode disjoint $p$-element selections. Its $p$-adic valuation is bounded below by

$$
\left\lfloor\frac hp\right\rfloor
-\left\lfloor\frac h{p^2}\right\rfloor
\ge d_ph-e_p,
\qquad
d_p=\frac{p-1}{p^2},\quad e_p=\frac{(p-1)^2}{p^2}.
$$

### 8.2. Moving a single order index — pp. 47–50

Moves one order index through the polynomial decomposition and tracks the resulting change in affine intercept. Proposition 8.3 turns this into a comparison of local and geometric normalized suprema with an error tending to zero as the tensor scale grows.

### 8.3. Local bounds for individual affine pieces — pp. 50–52

Proposition 8.4 assigns local lower bounds to each originally active affine piece and keeps them valid under a small perturbation of its intercepts. The intervals and primes are fixed first, followed by a sufficiently small local scale and then a sufficiently large tensor parameter.

**Repository connection.** Liu's colored matchings count combinatorial selections inside a polynomial. The repository's prime-pair matching subtracts arithmetic mass on overlapping windows; the common word “matching” does not identify the two constructions.

## 9. Simultaneous comparison on one homogeneous component — pp. 52–61

The main result ensures that separately obtained local estimates concern the same nonzero homogeneous component.

### 9.1. Geometric functionals on a field tower — pp. 52–54

Lemma 9.1 fixes the characteristic-zero and residue-field functionals consistently along the field tower before further optimization. It gives the simultaneous adelic inequality relating the finite-place deficits of one array to its archimedean norms.

### 9.2. Weights and degree bounds — pp. 54–57

Controls corrected homogeneous components by their degrees, heights and weights. The archimedean bound contains the weighted heights and entropy-like degree term

$$
\sum_j\left(k_jh_j+k_j\log\frac{eD_j}{k_j}\right),
$$

together with an error vanishing at the fixed data as the tensor parameter grows.

### 9.3. Simultaneous inequalities by a stopped random walk — pp. 57–60

Theorem 9.3 produces one positive-degree component with the required inequalities at all selected finite places, using the same nonnegative weights. If no such component existed, a separating probability vector would define a stopped walk with zero mean displacement and positive potential drift, contradicting the global bound.

### 9.4. Omitting systems under a strict lower bound — pp. 60–61

Lemma 9.4 bounds the effect of omitting systems when their local surplus is strictly larger than their height contribution. Corollary 9.5 applies the estimate to geometrically spaced centers, allowing the later two families of intervals to contribute only a small error.

**Repository connection.** The requirement of one witness for all constraints is directly relevant to BalancedCounts: separate witnesses for different counters would not satisfy its quantifiers. The current [joint recovery][recovery-joint] and [finite packet][recovery-packet] also encode several readings in common data, but their objects and estimates differ from this stopped-walk theorem.

## 10. The arithmetic upper bound for mixed residue fields — pp. 61–72

Theorem 10.1 gives an upper bound under a prime-sum excess hypothesis. The final direct argument in §§20–21 reuses the interpolation and auxiliary-system lemmas from this section **without assuming that excess hypothesis (30)**.

### 10.1. Hypotheses and the upper bound — pp. 61–63

Specifies the integral graph tensor, auxiliary functions, residue data and local hypotheses. Under the additional excess assumption, Theorem 10.1 obtains

$$
J(T^+)-H(T)\le B+o(n),
\qquad
B=\sum_i(\log q_i)\bigl(W(K_i\cup\{v_iD\})-W(K_i)\bigr).
$$

This conditional theorem is distinguished from the later use of its component lemmas.

### 10.2. The angular integral for the auxiliary functions — pp. 63–65

Expresses the auxiliary contribution through angular support functions and the radial measure. The discretized net controls the total normalized contribution by $B+o(n)$ and supplies an archimedean coefficient bound uniform in the additional systems.

### 10.3. Active affine pieces for the conjugate functions — pp. 65–66

Builds systems at depths $1/2$, $1/5$ and $1/16$ and fixes their active strips before perturbation. The specified Frobenius class receives multiplicity $m$, while the later split-prime conditions receive multiplicity one.

### 10.4. Three groups of intervals — pp. 66–69

Organizes three successive families of centers, with the later two chosen using the prime asymptotic after the previous data are fixed. Lemma 10.4 does not require hypothesis (30); it supplies a common interval with sufficient depth and quantitative coverage for the interpolation step.

### 10.5. Interpolation in characteristic zero at fixed totals — pp. 69–71

Uses an extra tensor copy to interpolate the required integral values without changing the fixed degree totals. The normalized cost satisfies

$$
\limsup_{t\to\infty}(p_t^+-p_t)\le\frac{2Vn}{m^2},
\qquad V=\frac1{100}.
$$

### 10.6. Interpolation over the residue field for disconnected sets — pp. 71–72

Uses Frobenius powers and Vandermonde inversion on multiplicatively covering sets to recover residue values even when the sets are disconnected. It reduces the original integral components, and the remaining finite interpolation loss vanishes after division by the tensor parameter.

**Repository connection.** Both the paper and the repository use interpolation to recover exact data from common arrays. The paper's final direct estimate must be compared with the actual §20–21 use of these lemmas, rather than treating the excess hypothesis of Theorem 10.1 as a hypothesis of its final ERH claim.

# Part III. Tensor geometry and additive decompositions over finite fields

## 11. Reflection of a distinguished tensor index — pp. 72–83

This section supplies a positive increment from permuting one tensor index.

### 11.1. Spectral points and diagonal tensors — pp. 72–75

Defines spectral points as monotone, multiplicative and direct-sum additive functions on tensors. Their logarithms supply spectral spaces, CAT(0) geometry and convexity; in the plane, a diagonal tensor has value $W(A)\log D$. These spectral points are tensor functionals, rather than zeros or spectral parameters of an $L$-function.

### 11.2. Permutations in a tensor power — pp. 75–77

Sums over permutations of one distinguished index while recording the permutation itself. Subtracting the factorial diagonal contribution gives a superadditive, linearly bounded sequence, hence the finite limit

$$
t(U)=\lim_{n\to\infty}
\frac{J(T_n(U))-W(S)\log(n!)}{n}.
$$

### 11.3. The full direct sum identity — pp. 77–78

Determines the normalization for which the exponential of this limit is additive under full direct sums. The proof groups tensor-power terms by their block counts while retaining both the original and permuted sequences as indices.

### 11.4. A common spectral extension — pp. 78–82

Constructs a single extension valid for all tensors with the distinguished index. Theorem 11.5 uses diagonal increments and CAT(0) geometry to obtain

$$
t(U)\ge J(U\text{ with the distinguished index at }V'),
\qquad V=(-1,1),\quad V'=(-1,-1).
$$

### 11.5. The diagonal tensor for the digits — pp. 82–83

Applies the reflection theorem to independent vector and permutation indices and then adjoins the permuted vector. Proposition 11.6 gives a positive limiting increment with

$$
\lim_{n\to\infty}\frac{C_n}{n\log q}
\ge\frac12\left(\sqrt2-\frac{T+1}{\sqrt{T^2+1}}\right),
\qquad c_*=\frac{\sqrt2-1}{2}.
$$

The same constant is expressed as an angular integral for §15.

**Repository connection.** This reflection concerns the placement of a tensor index. It is distinct from the quaternion rotor and reflection identities in [CylinderTertiary][tertiary]; an application to the cylinder would have to identify the tensor restriction and the relevant functional.

## 12. Finite additive decompositions and successive residue digits — pp. 83–90

For polytopes $K_i$, $f=\min_i h_{K_i}$ and a centered tensor $A$, the normalized increment subtracts the zero-sum baseline:

$$
B_G(K)=(\log|G|)\int\left(\sum_i h_{K_i}-f\right)d\mu,
\qquad
R_A(x;K)=J(A[x;K])-J(A)-B_G(K).
$$

### 12.1. The normalized increment of an additive decomposition — pp. 83–85

Evaluates the zero-sum tensor by the Gaussian cut formula and proves that the increment depends only on $f$. Lemma 12.1 gives $0\le R_A(x;f)\le(\log|G|)\int f\,d\mu$, a variation bound and convexity under dilation; the arbitrary tensor $A$ is not assumed to be a subgroup tensor.

### 12.2. Comparison of linear forms over the prime field — pp. 86–87

Shows that adjoining linear-form values to a constrained tuple costs no more than adjoining them to a free tuple. Scalar extension, interpolation and Vandermonde inversion give the comparison required at each residue digit.

### 12.3. Completing a matrix one digit at a time — pp. 87–89

Combines two decompositions of the same element by filling a matrix with their prescribed row and column sums, successively modulo powers of $q$. Theorem 12.3 proves

$$
R_A(x;\max(f,g))
=R_A(x;f)+R_{A[x;K]}(x;g).
$$

### 12.4. Operations on finite additive decompositions — pp. 89–90

Gives rules for addition, products and replacement by a determined correction. Products use infimal convolution, with $h_K*h_L=h_{K\cap L}$, and a correction determined on $f$ satisfies $R_A(x+e;f)=R_A(x;f)$; Lemma 12.4 transfers a large increment from an independent factor to a difference involving the preceding carry.

**Repository connection.** The exact replacement identity is a useful comparison with signed subtraction in the repository. Here determination is defined by zero normalized increment in every preserving extension, so it cannot be substituted for a prime-weight identity without a proven bridge.

## 13. From polynomial depths to finite additive decompositions — pp. 91–97

This section connects polynomial depth with finite-group increments.

### 13.1. Polynomial depth and finite calculations — pp. 91–92

Establishes stable rules for minima, maxima, infimal convolution and Frobenius rescaling of depth. Small perturbations resolve ties, and the identity $x^q=x$ is used for residue-valued functions only, not for auxiliary indeterminates.

### 13.2. The normalized increment for prescribed depths — pp. 93–95

Defines a presentation-independent normalized increment $C_t(\mathcal P)$ after reference subtraction. Lemma 13.2 proves continuity, convexity under interpolation of the depths and domination by the corresponding joint finite additive increment.

### 13.3. One shell for each function — pp. 95–97

Bounds the cost of adjoining function values by one radial shell for each function:

$$
J(A^+)-J(A)
\le\limsup_{t\to\infty}C_t(\mathcal P)
+\sum_i\int_{1\le\rho_i(P)\le q}(V_i\cdot P-G_i(P))_+\,d\Lambda(P).
$$

Frobenius propagates the bound across scales, and one extra copy permits exact Vandermonde recovery. Tail control is taken at fixed $t$ before the subsequent limits.

**Repository connection.** This has the same general purpose as separating retained data from controlled tails. The paper's polynomial-depth measure is distinct from the Gaussian Mellin measure in [GaussianFiniteWindow][gaussian-window].

## 14. An integral construction with one interval for each product — pp. 97–104

The construction keeps exact integer identities while localizing each selected product angularly.

### 14.1. An integral decomposition and its error — pp. 97–98

Splits $X=u+(X-u)$ using an independent integer box variable. The functional increment lies in a controlled interval whose length is bounded by a positive-part angular integral and an exponentially small box error; the same interval compares both characteristics and both orders of adjoining auxiliary data.

### 14.2. Decomposition into angular intervals — pp. 98–99

Writes $X=\sum_I X_I$ exactly, with each summand's support function large outside its assigned open sector, including its boundaries. The total error is $O(R^{-16})$, uniformly in the spacing of angular endpoints, and intermediate indices are retained.

### 14.3. Two sums of products at each degree — pp. 100–101

Uses the pairs $(Y,\pi^{-1}v_{i-1})$ and $(a_-,v_{i-1})$ and selects one angular component from each product. The recurrence is

$$
R_i=\pi\sum_{\text{first pair}}w-\sum_{\text{second pair}}w,
$$

with shared first-factor decompositions at every degree.

### 14.4. A restriction on closed angular sectors — pp. 101–102

Shows that small support at a selected product forces its factors into the prescribed sectors. Lemma 14.1 controls their horizontal proportions by $|s_x/s-1/i|\le65\chi/64$, treating closed boundaries and the compactified addition relation.

### 14.5. A second coordinate and the geometric bounds — pp. 103–104

Extends the construction to $(X,L)$ with $Z=L+\alpha^iX$, preserving the exact product identities. Proposition 14.2 compares the two characteristics with error $O(nR^{-13})$ and retains a positive increment for adjoining the permuted vector.

**Repository connection.** This is a precise example of preserving one signed expression through several representations. The common-array principle is relevant to [RecoveryPacket][recovery-packet], while Liu's angular polytopes require an additional identification before they can represent our cylinder windows.

## 15. The residue of the selected sum on an angular interval — pp. 104–112

Theorem 15.1 gives an almost maximal increment for the selected output on a prescribed angular region, for $k=q^\ell\le R^{1/100}$ and $R^{-1/2}\le\tau\le1$:

$$
\frac1nR_{T^*}(o\bmod q;\tau F)
\ge\tau(\log q)I_F-O(\tau R^{-1/2}),
\qquad I_F=\int F\,d\mu,
$$

where $0\le F\le s_+$ and $F>0$ implies $s>0$ and $1.9\le r/s\le3.1$.

### 15.1. A polynomial decomposition of each retained first component — pp. 105–107

Splits each first factor into a controlled part and an error with auxiliary variables shared across degrees. A convex piecewise linear approximation to a quadratic provides a strict depth margin when horizontal coordinates move away from their mean.

### 15.2. Grouping the second components — pp. 107–110

Groups the second factors by their selected angular intervals and compares the signed recurrence with a power by induction on degree. Two expressions for each grouped sum produce one depth bound before convolution; Frobenius is applied to residue-valued functions, with the auxiliary-polynomial distinction retained.

### 15.3. Cancellation in the radial integrals — pp. 110–112

Interpolates two depth systems and cancels the same radial term from both estimates. The reflection constant matches the unrestricted angular integral, leaving the claimed residue-increment lower bound after the prescribed perturbation, tail and tensor limits.

**Repository connection.** This is a concrete parallel to cancellation before estimating a remainder. The cancelled quantity here is a polynomial-depth integral; it becomes a statement about our signed prime area only if the arithmetic integrands and their normalizations are identified.

# Part IV. Integral interpolation and the successive digits

## 16. An integral norm correction for the higher positions — pp. 112–115

This section produces a locally divisible correction with globally integral coefficients.

### 16.1. An optimal homogeneous correction — pp. 112–113

A product of conjugate linear forms and a truncated reciprocal series give

$$
B^k=U(B,Z)+C(B,Z),\qquad k=mg_E+l-1.
$$

The polynomial $U$ has the required $m$-fold linear factor and every monomial of $C$ has auxiliary degree at least $l$. Proposition 16.1 bounds the coefficients and proves minimality of the degree when the auxiliary dimension is at least two; the application uses $l=m$.

### 16.2. Hermite interpolation at the integer values — pp. 114–115

Lemma 16.2 constructs a polynomial of degree at most $kB_\circ-1$ satisfying $P_0(b+Y)\equiv b\pmod{Y^k}$ for all $0\le b<B_\circ$. One denominator,

$$
D_{\mathrm{int}}=((B_\circ-1)!)^{2k},
$$

makes the polynomial and its prescribed integer translates integral before the decomposition is formed.

**Repository connection.** This is Hermite interpolation with multiplicities for an arithmetic correction. It has a different definition and purpose from a Hermite positive-area estimate in the earlier research notes.

## 17. A common choice of data and the lower digit positions — pp. 115–121

This section fixes compatible field, interval and geometric data for all digit positions.

### 17.1. Fields and intervals — pp. 115–117

Chooses generators $\beta_j$ of $\mathfrak q^j$ with balanced conjugate sizes and identifies $\mathcal O_K/\mathfrak q^N$ with $\mathbb Z/q^N\mathbb Z$. A cyclotomic extension supplies a residue field with $m^4\le Q<m^8$, while the interval conditions retain tiling and endpoint separation without a minimum individual component length.

### 17.2. A common additive decomposition — pp. 117–118

Chooses three segments and $F=\min_i h_{[O,D_i]}$ with

$$
\int F\,d\mu=\Delta+O(m^{-10}),
\qquad
\Delta=\frac12\left(\frac3{\sqrt{10}}-\frac2{\sqrt5}\right)>0.
$$

Each digit must simultaneously satisfy the characteristic comparison, the residue increment, local order $m$ on $s=1$ and determination of its correction on $F$.

### 17.3. One auxiliary function at each lower position — pp. 118–121

Proposition 17.1 supplies all four requirements for the lower positions. The paired construction gives an integral adjusted digit

$$
z_j=\frac{\beta_j}{\alpha^m}Z_{\mathrm{out}}
=\beta_j o_j+\frac{\beta_j}{\alpha^m}L_{\mathrm{out}},
$$

with small errors and controlled conjugate heights.

**Repository connection.** This is the stage where the arithmetic interpretation and the geometric estimate must hold for the same object. The repository's prime-power and class-character identifications play an analogous compatibility role, with their own explicit source identities.

## 18. The higher digit positions and degree-dependent hyperplanes — pp. 121–136

Proposition 18.1 extends the digit requirements uniformly through the higher positions, including those near the final endpoint.

### 18.1. The last multiplication and the residue coordinates — pp. 122–123

Expresses a retained first factor using a fixed number of bounded residues and a quotient. Auxiliary functions $L_h=\gamma b_h+T_{\mathrm{pad}}\sum_iA_i\zeta^i$ clear the necessary denominators while retaining freely encoded auxiliary residues at the chosen place.

### 18.2. Linear forms for a selected product — p. 124

Defines degree-dependent hyperplanes

$$
F_t(P)=s-\left(1+\frac1{4q}-tv\right)\ell(P),
\qquad F_t-F_{t-1}=v\ell.
$$

Their separation controls the two factors, the selected product and the displacement caused by successive translations.

### 18.3. An integral recurrence for the correction — p. 125

Decomposes the norm-correction monomials by multi-index degree and constructs integral recurrences. The lower bound on auxiliary degree makes the final multipliers integral, producing the corrected selected term from the original product and retained correction sums.

### 18.4. Translation of the integral coefficients — pp. 126–127

Packages the recurrences into the exact identity $X=P-(\Theta_a-1)N$. It uses no division, and each coefficient keeps the support information from the relevant closed half-plane at its degree.

### 18.5. Translation in the auxiliary algebra — pp. 127–129

Inverts the translation identity by a finite series because the translation difference lowers degree. Lower, middle and upper ranges are treated separately: upper entries miss the selected strip, and $m$ middle entries provide order $m$.

### 18.6. Elimination of translation variables — pp. 129–131

Eliminates variables using the same translation identity in the local algebra and the finite residue group. Descending in degree excludes the unwanted local support and proves finite determination of the correction by combining two expressions for each coefficient.

### 18.7. Comparison with the integral coefficients — p. 132

Compares the formal inverse with the actual integral recurrence and confines their difference outside the selected region. This proves both local order $m$ on $s=1$ and determination of $z_j-\beta_j o_j$ on $s_+\ge F$, including after pullback to a larger index set.

### 18.8. Number of decompositions, heights and angular bounds — pp. 133–136

Bounds all operation counts, coefficient heights and angular errors. The very small individual errors dominate the growing number of decompositions, giving a total additional error at most $m^{-200}$ and estimates uniform over the higher positions.

**Repository connection.** This is compatibility machinery for one correction through local algebra, global integrality and geometric comparison. The degree-dependent cuts are not identified in the paper with the cylinder's four-site products or quaternion relations.

## 19. Exact additive decomposition and successive carries — pp. 136–143

The digits are assembled into one exact integral tensor, with the complete carry retained.

### 19.1. The integral graph tensor — pp. 136–137

Forms the exact identity

$$
U_1=y-\sum_{j=m}^{N-1}z_j-U_2-U_3
$$

in $\mathcal O_K^n$, keeping the independent inputs and intermediate indices. The established orders of the adjusted digits then give the required local condition for $y$.

### 19.2. The bound for the exact difference — pp. 137–138

Controls the number of values of the full integral difference using the digit height estimates. Copying inequalities yield

$$
H(T)\le\sum_jH(T_j)+P_y+nNbS_D+O(n).
$$

### 19.3. Reduction and successive digit decompositions — pp. 138–139

Reduces the integral identity first and then replaces $z_j$ by $\beta_j o_j$ using the determination already proved in the finite group. Successive integral carries give a bijection between all the digit decompositions and the final residue equation.

### 19.4. Comparison of the bounds — pp. 139–140

Sums the independent-factor increments and cancels the common terms $P_y$ and $nNbS_D$. Lemma 19.1 obtains

$$
\frac{J(T^+)-H(T)-B}{n}
\ge\frac{b\Delta}{100}\lfloor\sqrt{\log m}\rfloor-O(1),
$$

with all normalized digit errors summing to $O(1)$.

### 19.5. Verification by finite polyhedral calculations — pp. 140–142

Recasts the support arguments as a finite ordinary-plane calculation with products, cuts, permutations and translations. Lemma 19.2 verifies that the final forbidden set misses $s=1$, supplying the local condition used in §10; this is a mathematical finite verification in the paper, rather than a reported Lean execution.

### 19.6. The estimate at a variable digit order — pp. 142–143

Proposition 19.3 packages the construction uniformly over allowed digit orders and interval pairs. It bounds the original height and auxiliary contribution and retains the growing lower bound above; one common number of coordinates is chosen after the finite data at the given scale are fixed.

**Repository connection.** Retaining exact carries is a concrete instance of preserving arithmetic information before an estimate. The analogous requirement in the repository is to keep the actual prime-power coefficients and signed mass identities, rather than infer their values from a coarser geometric reading.

# Part V. Covolumes, prime sums and zeros

## 20. The tensor bound for the normalized logarithmic index — pp. 144–155

This section converts the growing tensor increment into a coefficient ideal and a bound for the original prime-weighted index. It uses two multiplicities: $m$ for the original lattice and a larger $M$ for the digit construction, with $u=M/m$.

### 20.1. A lower bound for the total degree — pp. 144–147

Applies the digit lower bound at order $M$ and bounds the later two interval families. A positive increment remains in the first family, so Theorem 9.3 selects a common component of positive total degree; the first-family prime contributions are retained instead of assuming the excess condition (30).

### 20.2. The fractional ideal of the coefficient line — pp. 147–150

The local scalar conditions define a fractional coefficient ideal and its integral inverse $I_t$. The product formula bounds the norm, and the simultaneous local estimates admit one set of rounded integer weights at every place:

$$
\frac{\log N_F I_t}{dgk_t}
\le H^*+\log\frac{eD^*}{\kappa}
+\frac{U_{\mathrm{low}}}{\kappa}+o_t(1).
$$

### 20.3. From the local orders to the logarithmic index — pp. 150–151

Lemma 20.4 compares ideal orders with the exact congruence counts from §5 and sums them with the local degree weights. It gives a weighted mean bound

$$
\min_i\mu_{s_i}
\le\sum_i\frac{r_{it}}{k_t}\mu_{s_i}
\le\frac{\log N_F I_t}{dgu k_t}+O(X^{-1/2}),
$$

which proves Theorem 20.1 outside the stated exceptional family of components.

### 20.4. An integral map into the original lattice — pp. 151–154

Constructs a full-rank integral matrix $B$ with $BL_0\subseteq\Lambda_s$ and $B\equiv I\pmod{q^m\mathcal O_K}$, together with a determinant bound. It also constructs such an image directly from the same local orders; these integral-image consequences are separate from the prime-sum deduction.

### 20.5. The exact minimum at a prescribed modulus — pp. 154–155

Proposition 20.7 identifies the minimum determinant norm through the least ideal norm in a ray class. At the fixed prime modulus it supplies a sparse minimizing matrix with controlled entries; this refines the lattice construction and is not needed for the final zero argument.

**Repository connection.** The scalar index estimate is the essential arithmetic output, while §§20.4–20.5 are additional matrix results. A map into BalancedCounts must preserve this distinction: a determinant or covolume estimate alone does not assert equality of every local loop total or inequality of the cylinder match totals.

## 21. The exceptional set and the factorial average — pp. 155–168

This section produces the analytic estimate that leads to the paper's ERH and finite-order Hecke conclusions.

### 21.1. The measure of the exceptional dilations — pp. 155–162

Refines the comparison to intervals of shrinking length, trims their endpoints and uses the common-component ideal bound directly. Proposition 21.2 obtains, outside a set of logarithmic dilations of measure $O(\sqrt Y)$,

$$
P_\theta(E,Y+r)\le\frac bd+O(Y/M),
\qquad Y=\log X,
$$

uniformly over the permitted sets; its determinant consequence is recorded separately in Corollary 21.3.

### 21.2. Averages with arbitrary positive weights — pp. 162–163

Lemma 21.4 extends the one-sided bound to every probability measure supported in the prescribed interval. Independent choices of interval lifts and a variance estimate keep the exceptional-measure bound uniform in the averaging measure, although the exceptional set itself may depend on that measure.

### 21.3. A factorial identity for the sum over the Galois group — pp. 163–164

Uses $\sum_\theta W_p(\theta)=1$ and the exact identity $\sum_{n\le v}\Lambda(n)\lfloor v/n\rfloor=\log(\lfloor v\rfloor!)$. A nonnegative parity kernel then controls the total discrepancy by $O((1+x)^2e^{-x/2})$; the omitted higher prime powers and the $p^{-2}$ correction are bounded explicitly.

### 21.4. A two-sided estimate at every scale — pp. 164–166

Combines the total estimate with the uniform bound for all positive averaging measures. Random dyadic perturbations of an averaging density would force too many exceptional shifts if an individual discrepancy were large, so Theorem 21.6 gives

$$
(\varphi*D_\theta)(Y)
=O_\delta\!\left(e^{-(1/2-\delta)Y}\right),
\qquad
\varphi(x)=(1-|x|)_+.
$$

This is the smoothed, logarithmic-coordinate form of the square-root-scale estimate; it is not presented as an unsmoothed counting estimate without an additional conversion.

### 21.5. Mellin continuation for every subfield — pp. 166–167

Sums the class estimates over $H_B=\mathrm{Gal}(K/B)$ to recover the degree-one prime coefficients of an arbitrary subfield. The transformed discrepancy is holomorphic for $\Re z>-1/2$, and equation (103) is

$$
\widehat F_B(z)+\frac bz
=
\frac{e^{bz}-1}{z}
\left(\frac{\sinh(z/2)}{z/2}\right)^2
\left(-\frac{\zeta'_B(1+z)}{\zeta_B(1+z)}+E_B(z)\right).
$$

The error $E_B$ is holomorphic there, including the higher-prime-power correction; both explicit transform factors are nonzero for $-1/2<\Re z<0$, so a zero to the right of the critical line would produce a pole, and the functional equation treats the other half of the strip.

### 21.6. Finite-order Hecke characters — p. 168

Uses class field theory to place a finite-order character in a finite abelian extension and verifies the local factorization, including ramified primes. From

$$
\zeta_F(s)=\prod_{\psi\in\widehat{\mathrm{Gal}(F/B)}}L_B(s,\psi),
$$

holomorphy of every factor in the open strip transfers the Dedekind conclusion to each finite-order Hecke factor; omitted Euler factors for imprimitive characters have their zeros on $\Re s=0$.

**Repository connection.** This is the strongest direct analytic comparison. [GaussianMultiplier][gaussian-multiplier] and [GaussianPoleReceiver][gaussian-receiver] likewise preserve a relevant principal part through an explicit nonvanishing multiplier, while [GaussianSharpMangoldt][gaussian-majorant] controls the full prime-power coefficients for arbitrary fields. The finite-order character conclusion is relevant to the discriminant-23 class character, whose [non-norm-twist distinction][norm-twist] and [completed product][class-product] are already explicit in the repository.

# Conclusions for incorporation

## Arithmetic information retained by both developments

The paper's exact class-weight identity, the congruence-index formula, the residue corrections and the final prime-power error all retain arithmetic information through a change of representation. The repository's [CylinderPrimePowerInversion][prime-power] supplies its own explicit formulas, including siftedPowerMark_eq and moebius_siftedPowerMark. These are the appropriate source interfaces for a comparison of prime-power bookkeeping.

The degree-one coefficient in Liu's final Mellin argument is related to the full logarithmic derivative through a holomorphic error. His bound for the coefficient at $p^{-js}$, $j\ge2$, is at most $[B:\mathbb Q]\log p$. The repository's numberFieldMangoldt_rational_majorant and relative_mangoldt_signed_bounds provide the corresponding full-coefficient controls in its own notation.

## The analytic connection

The common mechanism is explicit: a sufficiently strong smoothed signed estimate gives a holomorphic transform in a larger half-plane, while a nonvanishing multiplier preserves the pole that an off-line zero would force. Liu's two factors are displayed in §21.5. The repository's gaussian_multiplier_formula, gaussian_preserves_principal_part and nonzero_right_of_cofinal_gaussian_area state the Gaussian version, with the receiver's area hypothesis explicit.

The pole-removal theorem [exists_entire_dedekind_regularization][regularization] and the [common-grid construction][grid-guide] retain their distinct roles. The grid reconstructs

$$
H_K(s)=A(s)^{[K:\mathbb Q]}f_K(2s),
\qquad
A(s)=2\pi^{-2s}(2^{2s}-1),
$$

where $f_K$ is the entire continuation of $(w-1)\zeta_K(w)$. Consequently the critical line in the grid coordinate is $\Re s=1/4$, corresponding to $\Re w=1/2$ under $w=2s$.

## The finite replacement connection

The relevant target remains the exact [BalancedCounts interface][crossing-guide]. A finite construction must give one bounded signed witness against the whole list, with fixed constants along arbitrarily large widths. The positive and negative parts then yield disjoint collections with matching local totals and different cylinder totals.

Liu's §§9, 12, 18 and 19 provide carefully specified common-data selection, replacement and cancellation mechanisms. They motivate a source-level comparison with that target; none of their displayed conclusions is already an equality of the repository's four-site loop totals. The existing implication erh_of_balanced and the supplied balanced_from_compression make the replacement boundary concrete without changing the assembled field theorem.

## Distinct meanings of the shared terminology

| Term | Liu's construction | Repository comparison |
|---|---|---|
| Spectral | Monotone tensor-semiring functions and their geometric values | The repository also uses tensor-spectral comparison infrastructure; its Super Zeta spectrum, Dottie samples and reconstructed field functions are separate objects |
| Gaussian | A Gaussian cut formula evaluating certain tensor values | Gaussian smoothing, Mellin multipliers and analytic pole transport |
| Matching | Colored combinatorial selections in a polynomial | Prime-pair overlap subtraction, or four-site cylinder match counts |
| Digits | Residues and carries at a fixed split prime $q$ | Prime-power terms must be identified separately through their arithmetic formulas |
| Reflection | Placement of one tensor index in a spectral space | Quaternion and analytic reflection statements with different definitions |
| Hermite | Interpolation at integer nodes with prescribed multiplicity | Earlier positive-area estimates and separate interpolation infrastructure |

These distinctions preserve the usable mathematical content: common objects, exact identities, stated uniformity, controlled remainders and the final analytic multiplier. They also keep a paper comparison separate from the proof status of any new Lean module added alongside it.

## Source links

[liu-pdf]: https://github.com/liubaiying101/An-alternative-proof-of-the-extended-Riemann-hypothesis-for-Dedekind-zeta-functions/blob/dfbaab576ab84a5f713e9fa6475eaa2b8973e659/arXiv_An%20alternative%20proof%20of%20the%20extended%20Riemann%20hypothesis%20for%20Dedekind%20zeta%20functions.pdf
[finite-grid]: ../../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean
[grid-guide]: ../../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/README.md
[balanced]: ../../verification/cylinder-crossing/CylinderBalanced.lean
[balanced-bridge]: ../../verification/cylinder-crossing/CylinderBridge.lean
[balanced-calibration]: ../../verification/cylinder-crossing/CylinderCalibration.lean
[crossing-guide]: ../../verification/cylinder-crossing/README.md
[four-routes]: ../../verification/cylinder-channels/comparison/source/FourRoutes.lean
[recovery-joint]: ../../verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryJoint.lean
[recovery-packet]: ../../verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPacket.lean
[cylinder-twelve]: ../../verification/cylinder-channels/source/CylinderTwelve.lean
[prime-power]: ../../verification/cylinder-channels/source/CylinderPrimePowerInversion.lean
[tertiary]: ../../verification/cylinder-channels/tertiary/CylinderTertiary.lean
[gaussian-window]: ../../verification/heat-landau-application/GaussianFiniteWindow.lean
[gaussian-majorant]: ../../verification/heat-landau-application/GaussianSharpMangoldt.lean
[gaussian-multiplier]: ../../verification/heat-landau-application/GaussianMultiplier.lean
[gaussian-receiver]: ../../verification/heat-landau-application/GaussianPoleReceiver.lean
[regularization]: ../../validation/dottie-score/dedekind-mixed-theta/DedekindZetaRegularization.lean
[norm-twist]: ../../validation/dottie-score/dedekind-mixed-theta/Discriminant23NormTwist.lean
[class-product]: ../../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23CompletedProduct.lean
