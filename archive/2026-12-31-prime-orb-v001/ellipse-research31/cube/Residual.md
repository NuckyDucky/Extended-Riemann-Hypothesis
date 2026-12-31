# Exact residual, optimal mixtures and the leading harmonic constant

This is a written proof. It uses the local ellipse table in [Review §2](../../digest31-review/Review.md) and the unweighted prefix estimate in §1, which enter separately. The latter can be replaced by any explicit square-root estimate and a matching finite positivity check. The arithmetic statements do not require identifying ideals or continuing any L-function.

## The residual is a positive convolution factor

Use * for Dirichlet convolution, powers in this note for convolution powers, F = m²*a, u = |b|. Let r be multiplicative with the following local series. The final column is the ratio of the two preceding series, computed by multiplying polynomials.

| Type | F_p | (u³)_p | r_p |
|---|---|---|---|
| Identity | (1−z)^−6 | (1+z)^6 | (1−z²)^−6 |
| Turn | (1−z)^−3 (1−z³)^−1 | (1+z+z²)^3 | (1−z³)^−4 |
| Swap | (1−z²)^−3 | (1+z²)^3 | (1−z⁴)^−3 |
| 23 | (1−z)^−3 | (1+z)^3 | (1−z²)^−3 |

Consequently F = u³*r exactly, with r(1)=1 and r≥0. In particular F≥u³ coefficientwise. At turns the further identity (m*a)(p^j)=1+⌊j/3⌋ follows from (1−z)^−1(1−z³)^−1. The finite Lean argument instead uses the inverse relation to obtain the sum of three successive coefficients and subtracts two such relations.

For integers k≥1 and 0≤v≤k the comparison

    u^k ≤ m^v * a^(k−v)

holds **if and only if** 3v≥2k. Indeed, the coefficient at p=2, a turn prime, forces k≤2v−(k−v). Conversely write the right side as F^(k−v) * m^(3v−2k), both factors nonnegative. Use F≥u³ and m≥u, the latter immediate locally. This proves sufficiency without multiplying an inequality by a signed coefficient. For a convex mixture of these expressions the same necessary constraint holds on the average v, hence at least one term must have v≥⌈2k/3⌉. This is optimality within this particular family. It does not constrain other arithmetic majorants.

**Optimal convex mixtures also exist.** In all degrees the minimum average v equals 2k/3. Two base inequalities suffice.

    3u ≤ 2m+a,       3u² ≤ m²+2m*a.

At every non-turn prime the signed and mass series agree and m dominates u. At a turn prime one has m_j=j+1 and a_j cycling through 1,−1,0. Thus 2m+a dominates 3u at j=0,1,2, and is positive later. The coefficients of m² start 1,4,10,20,35, and m*a has coefficients 1+⌊j/3⌋. Their specified combination dominates three times 1,2,3,2,1, the coefficients of u². Beyond degree four the inequality is immediate. To pass each inequality to coprime products, let x,y denote the pair m,a or m²,m*a. In each case x≥|y| locally, hence globally. For any weight t in [0,1] and coprime n,n′, the value of tx+(1−t)y at nn′ minus the product of the two corresponding values is

    t(1−t)(x(n)−y(n))(x(n′)−y(n′)) ≥ 0.

The local mixtures dominate nonnegative terms, so induction applies. Multiply whichever base inequality is needed by F^⌊k/3⌋ and use the cube inequality for the remaining triples. This gives precisely the two neighboring powers of m bracketing 2k/3 with mean 2k/3. The mean barrier is attained for every degree. The denominator three reflects the turn trace gap 2−(−1)=3. For integer monomials the cube is the first exact attainment.

There is also a formal multiplicative majorant f with f³=F and f≥u. Its local factor is m except at a turn, where it is (1−z)^−1(1−z³)^−1/3. The latter has coefficients at least 1 at every nonnegative exponent by the formal binomial series. More generally the local fractional interpolation m_p^t a_p^(1−t) dominates u_p for precisely 2/3≤t≤1 among t∈[0,1] when required simultaneously at all primes. Necessity follows at the first turn coefficient. For sufficiency the turn expression is (1−z)^−(3t−1)(1−z³)^−(1−t), which dominates (1−z)^−1. These series have constant term 1 and formal rational or real powers are interpreted by the binomial expansion.

## General finite orthogonal images

This section is purely local and applies simultaneously to every finite group with a real orthogonal two-dimensional representation. Compare the representation ρ with 1⊕det ρ. Let h be the order of the rotation subgroup of its image. At a group element g take

    a(z) = 1/det(I−zρ(g)),    m(z) = 1/((1−z)(1−det(ρ(g)) z)),
    u(z) = coefficientwise absolute value of 1/a(z).

For 0≤t≤1 the inequality m(z)^t a(z)^(1−t) ≥ u(z) coefficientwise holds for **every** element exactly in these cases.

| Rotation order h | Admissible t |
|---|---|
| 1 | [0,1] |
| even | {1} |
| odd h≥3 | [2r/(1+r),1], r=cos(π/h) |

Reflections have eigenvalues 1,−1 and m=a=(1−z²)^−1, which dominates 1+z². The same argument handles the identity with (1−z)^−2 and (1+z)². A finite rotation group consists of all hth roots on the unit circle, by taking the least positive angle. For a rotation by θ put x=cos θ. The first coefficient of the interpolant is 2(t+(1−t)x). To dominate 2|x| the strongest constraint comes from the least x, equal to −1 when h is even and −r when h is odd. This proves necessity, and sufficiency is immediate for t=1 because |x|≤1.

For odd h≥3 the threshold is at least 2/3. The logarithm of the interpolant has coefficients

    [z^j] log(m^t a^(1−t)) = (2/j)(t+(1−t)cos(jθ)),  j≥1,

by factoring into conjugate linear factors. They are nonnegative, so all coefficients of its exponential are nonnegative. Only the second coefficient still needs comparison with the polynomial 1+2|x|z+z². It is

    2t−1 + 2(1−t)x² + 2(t+(1−t)x)²
    = (5t−2)/(2−t) + 2(1−t)(2−t)(x+t/(2−t))² ≥ 1.

This proves the table. Scalar ramified terms with a=m=(1−z)^−1 and u=1+z can be included unchanged. Other ramification types need a separate check. For a multiplicative family of such Euler factors, v mass copies out of k total suffice for the k-fold convolution comparison precisely at v/k above or equal to the stated threshold, provided an element attaining the least cosine occurs among the primes. Sufficiency follows by taking powers of nonnegative series and multiplying the coefficient inequalities at coprime indices. Necessity uses the degree-one comparison at that prime. No distribution theorem is presumed.

For odd h≥3 the smallest integer k allowing at least one signed copy is ⌈(1+r)/(1−r)⌉ = ⌈cot²(π/(2h))⌉. Thus the first eligible degrees for h=3,5,7 are 3,10,20 respectively. This identifies the exact order-three origin of the cube within this type of majorant. Arbitrary finite abelian character groups fit by using a character and its conjugate, with h the order of the character. The claim makes no assumption that an arbitrary arithmetic sequence realizes every class.

Write H_f(T)=Σ_{1≤n≤T} f(n)/n. For D≥1, V≥1 the entire box of indices i,j,k≤D and r-index d≤V lies below D³V. The positivity above and [Review §3.3](../../digest31-review/Review.md) imply the finite refinement

    H_u(D)^3 ≤ C² (1 + 2 log(D³V) + ½ log²(D³V)) / H_r(V).

One may minimize over any finite list of V, including V=1. The partial residual has H_r(10000)≈1.9903, checked directly in [Residual.py](Residual.py) along with the exact identity on all positive n≤10000. V increasing subpolynomially gives asymptotic saving H_r(∞)^(−1/3) in the resulting upper bound. The following statement further removes the geometric box loss.

## Exact leading constant for the absolute sum

Let ε be the quadratic character from Review. Put

    A = Σ a(n)/n,  E = Σ ε(n)/n,  R = Σ r(n)/n.
    K = (E² A/R)^(1/3).

Then, as D→∞,

    H_u(D) ∼ K (log D)^(2/3) / Γ(5/3).

In particular the exponent in this absolute harmonic sum cannot be improved. Cancellation between different square divisors could still improve the q estimate.

**Existence and positivity.** For R use r_p(z)≤(1−z²)^−6 on 0≤z<1. Thus 1≤R≤ζ(2)^6. The ordinary prefixes of ε lie in [0,5] and the first prefix is 1. Partial summation gives E≥1/2. The prefixes S of a satisfy |S(t)|≤√t. Partial summation gives

    A ≥ H_a(T) − S(T)/T − 2/√T.

At T=225 the right side exceeds 0.234, with S(225)=4. [Residual.json](Residual.json) gives the exact rational values from enumerating both original ellipses. The square of radius ⌊√(2T)⌋ suffices because each form is ≥(x²+y²)/2. This proves strict positivity. The same prefix bounds imply that the series defining A and E at exponent 1+t tend to those constants as t↓0, by uniformly converging tails.

**Numerical enclosures.** The [finite certificates](Residual.json) give

    0.3484 ≤ A ≤ 0.3885,    1.9649 ≤ E ≤ 1.9655,
    2.0158 ≤ R ≤ 2.1399,    0.8566 ≤ K ≤ 0.9063.

The arithmetic at N=10000 rounds individual harmonic summands downward to multiples of 10^−12 and adds N times that unit for the upper bound. The signed tail lies between −S(N)/N ± 2/√N, and the character tail between −Sε(N)/N and (5−Sε(N))/N. The residual product through p≤100 is a lower bound. Its tail is at most the telescoping ∏_{n>100}(1−n^−2)^−6=(101/100)^6. All four intervals have rational endpoint checks.

**Independent geometric route to the asymptotic.** Neither the sharp discrepancy nor the character identification m=1*ε is needed for the leading equivalent. Both matrices have determinant 23/4. Each ball √Q≤r therefore has area Br² with B=2π/√23. A vector in a centered unit square has √Q≤√2 for either form by the triangle bound on the monomials. Covering the plane by unit squares centered on the lattice, the union of squares with centers in the ball contains the ball of radius max(0,r−√2) and is contained in the ball of radius r+√2 by the norm triangle inequality. Thus for r≥1 each count including the origin differs from Br² by at most B(2√2 r+2)≤7r. On subtracting, |S(x)|≤7√x. The same N=10000 computation above, replacing the error 2/√N by 14/√N, gives A≥0.2284. On adding with mass weights one gets M(x)=Σ_{n≤x}m(n)=3πx/√23+O(√x). The origins contribute only a constant. Partial summation gives t D_m(1+t)→3π/√23, by integrating (1+t)M(x)x^(−2−t) from 1 to infinity. In the formula for K replace E by 3π/√23. The two values agree when m=1*ε. This alternative still uses the local table and does not grant the sharp constant in the q estimate.

**Real-axis limit.** Denote the series of f at s>1 by D_f(s). All needed products converge absolutely since |a| and u are bounded by m and m≤τ by the table. Hence

    D_u(1+t)^3 D_r(1+t) = ζ(1+t)^2 D_ε(1+t)^2 D_a(1+t).

The integral comparison 1/t ≤ ζ(1+t) ≤ 1+1/t gives t^(2/3) D_u(1+t)→K. This uses neither a zero-free region nor an estimate for primes.

**Recovering the cutoff.** Set α=2/3. For L>0 put a finite positive measure on [0,1] with masses L^(−α) u(n)n^(−1−1/L) at y=n^(−1/L). Its jth moment tends to K(j+1)^(−α) for every integer j≥0 by the previous limit at t=(j+1)/L. These are the moments of

    K (−log y)^(α−1) dy / Γ(α),    0<y<1,

by substitution and the defining gamma integral. Convergence follows first on polynomials, then continuous functions by uniform polynomial approximation and bounded total masses. The bounded function g(y)=1/y for y≥e^−1 and zero otherwise is squeezed between continuous functions agreeing with g outside an arbitrarily short interval about e^−1, with bounded difference there. The limiting measure is atomless, so convergence holds for g. Its integral at finite L is L^(−α)H_u(exp L), and its limit equals K/Γ(1+α) by direct integration and integration by parts for Γ. This proves the claim.

**Fixed period gain.** For any fixed integer c≥1 the summand u(d)/gcd(c,d²) is multiplicative. At primes p|c replace the local U_p(z)=1+|a(p)|z+|ε(p)|z² by

    U_{p,c}(z)=1+|a(p)|z/p^min(v_p(c),2)+|ε(p)|z²/p^min(v_p(c),4).

At s=1 the finite positive ratio J(c)=∏_{p|c} U_{p,c}(1/p)/U_p(1/p) multiplies K in the limit above. Applying the sharp periodic estimate to the inner square-divisor sum at D=⌊√X⌋ therefore gives, for all bounded-by-one c-periodic h,

    |Σ_{n≤X} q(n)h(n)| ≤ (J(c) K/Γ(5/3) + o_c(1)) c√X (½log X)^(2/3).

## Varying periods

In fact the error above can be made **relative to J(c)** whenever log log(3c)=o(log D). This covers all polynomial moduli and many larger ones.

For s≥1 set J_s(c)=∏_{p|c} U_{p,c}(p^−s)/U_p(p^−s). Each local logarithm lies in [−3/p,0] and its derivative in s has modulus ≤8(log p)/p by the coefficient bounds and denominators ≥1. For fixed λ>0 and L=log D let Y=max(2,L,log²(3c)). For primes p≤Y, the total change from s=1 to 1+λ/L is O_λ(log(2Y)/L). Indeed Σ_{p≤Y}(log p)/p ≪ log(2Y) by dyadic subdivision, since all primes in (n,2n] divide the binomial coefficient (2n choose n)≤4^n. For primes p>Y dividing c the total absolute change is ≤6(log c)/(Y log Y) by counting them. Both bounds tend to zero under the condition stated, giving J_{1+λ/L}(c)/J(c)→1. Repeat the moment proof with each atom weighted by 1/(J(c) gcd(c,n²)). All fixed moments still have the same limits, which proves the relative statement along every such sequence.

For arbitrary c select any y=y(D)≥2 with log y=o(log D), and write c₀ for the part of c on primes ≤y with exponents capped at 4. Since u is supported on cube-free integers, H_{u/gcd(c,·²)}(D)≤H_{u/gcd(c₀,·²)}(D). The same argument gives the upper bound

    H_{u/gcd(c,·²)}(D) ≤ (1+o(1)) J(c₀) K (log D)^(2/3)/Γ(5/3)

uniformly for every c. Here log c₀ ≤4y log y suffices. An unrestricted asymptotic with J(c) itself fails even with additive o((log D)^(2/3)) error. Take c to be a product of primes exceeding D. The truncated sum is unchanged, while J(c) can be made arbitrarily small. Indeed Σ_p u(p)/p diverges, since otherwise ∏ U_p(1/p) would converge and bound all H_u(D), contradicting the positive leading constant. On the other hand the modified local factors for p|c have uniformly bounded product at s=1 since they are 1+O(p^−2). Thus only the small-prime information can be retained in this uniform upper bound without extra restrictions.

## Matrix evidence and scope

The [first discovery bridge](discovery.json) at erh437, EllipseInverse, revision d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb runs via EllipsePrimeLaw.exists_rule. Its nonprincipal odd split case takes a representation by B, p prime with p∤2 and p∤23. EllipseForms.other_balance supplies Balance and from_other produces the turn rule. The other cases use two_balance, the inert rule and principal_balance. The rule supplies first_regular in the new proof. It supplies neither positivity nor a harmonic estimate. The loaded source signature, [history](history.json), [equivalent candidates](equivalents.json), [missing-claim search](missing.json) and Night prior on Ellipse.Product.inverse led to inv_power, inverse, recurrence, multiplicative and eval_pow. These are all direct users of existing source in the new proof. No negative search result is a claim of novelty. [Imports](Imports.json) is an exploratory source map, with three ambiguous SuperZeta source paths omitted. The trace via CylinderPlanimeter includes full Mathlib. It is not a declaration graph audit.





