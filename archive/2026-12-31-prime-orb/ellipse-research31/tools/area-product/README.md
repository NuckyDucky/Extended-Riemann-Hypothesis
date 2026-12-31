# Second logarithmic moment

For every natural number n, SecondProduct31.lean proves

    M 1 n 2 = log(n) Δ(n) + (Δ ∗ (Λ₀+Λ₁))(n) ≥ 0,
    Δ = Λ₀−Λ₁.

All symbols are the paired arithmetic rows in E31.PairedArea. In Lean the two ArithmeticFunction representatives are logRow false and logRow true. Theorem logRow_apply identifies them with the actual inverse convolutions Λ. Multiplication denotes Dirichlet convolution. Theorem second_tilt gives the all-real extension

    M θ n 2 = log(n)(Λ₀(n)−θΛ₁(n)) + (Λ₀ ∗ Λ₀)(n) − θ(Λ₁ ∗ Λ₁)(n).

To see the mechanism, write Df(n) = f(n)log(n), let u be the convolution inverse of f and put V = u ∗ Df. Differentiate f ∗ V = Df by logDer_product and multiply by u. This gives u ∗ D²f = DV + V². Applying the formula to both rows and factoring the difference of squares yields second_product. Each factor of the convolution is nonnegative by the tilted first moment bounds at 1 and −1. This proves second_nonneg even at 0 and 1 with Lean's total logarithm convention.

Theorem second_cube_away_all states M 1 (n³) 2 = 0 whenever n is not a prime power. The first term vanishes by cube_delta. A nonzero convolution term would require d and r to be prime powers with dr=n³. Equal prime bases would make n a prime power. With distinct bases the valuation of d at its prime is three times that of n, so d is a cube. The first factor Δ(d) vanishes again. The independent prime-power computation in AreaCube31 is outside this module.

## Checks and scope

The Lean 4.37.0 shared checker passed Check1.log with thirteen standard axiom reports. The log includes deprecated spelling warnings on arithmetic function and Finsupp evaluation lemmas. Verify.py verified the manifest, library order, source, object and receipt hashes and hardlinks in Verified.json. Receipt pin ffdc5fcdcf882462ea1a19b800a48e20676072f59eeb5699dec02211c3636a7e belongs to area-product-b7305e367b. Graph publication was pending at the workflow check. No independent replay of the transitive dependencies is claimed. SecondProduct31-Libs.json lists consumer inputs. JointLibs.json combines these with the AreaCube31 inputs after checking the identical common suffix. No joint build was performed here.

The prior query pointed to an archived complex Gaussian Mangoldt identity. The first discovery link from weighted_power used prime_178481 to supply one prime for two_turn_divisors in E31.Double.two_fixed. The full supplier audit in Bridge.json verified those paths. That fixed-divisor result does not provide the real second moment at all integers. The present proof uses the original inverse identities and a direct finite-sum Leibniz rule instead.
