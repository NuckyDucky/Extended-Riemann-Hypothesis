# Recovering the two coefficient recursions

This is a reading guide to the implementation in Bridge.lean. The compiler evidence and the limits of coverage are in Coverage.md. All degrees refer to formal series. The coefficient variable in ℚ[s] is s, distinct from the formal series variables.

## From the exponential fold to the direct definition

In the paper's notation set a=1+s. The recurrence Tau is the exponential-coefficient equation for T in Quantization-tau. Its ordinary value at a=2 has τ₀=τ₁=0 and τₙ=2^(n−1) for n≥2, corresponding to (exp(2z)−1−2z)/2. The ordinary sequence is specified independently by this formula.

Write T₀(z)=−log(1−az²)/a and K=(T(2y)−T₀(2y))/(4y²). In degree 2m−1 only the first series contributes. In degree 2m−2 the reference term is 2^(2m−2) a^(m−1)/m. Clearing denominators gives exactly Difference. In particular the degree-zero difference vanishes. Degree two is 4(a²/3−a).

The formal algebra explaining DirectFold is

    1−exp(−aT(2y)) = 1−(1−4ay²) exp(−4ay²K)
                    = 4ay² + (1−4ay²) [1−exp(−4ay²K)].
    V = φ−1 = (1−4ay²) ∑_{j≥0} (−4ay²)^j K^(j+1)/(j+1)!.

The formal series equality above is the mathematical explanation for using the coefficient recursion. In Lean DirectFold is a definition given by its cleared coefficient equations. At degree n there are only terms with 2j≤n. There is no division by the polynomial indeterminate. The working localization is the image in ℚ[s] of the graph of reduction modulo 2, hence the polynomials admitting an odd common denominator.

## Traces and the quotient

Traces uses S for the branch sum, T for the second power sum (called R₂ in the paper) and P for the product. The notation T is local here and has a different meaning from the earlier exponential fold. After expanding the negative integral powers by the binomial theorem, the two Lagrange formulas in 117.1 read

    m S_m = [y^(2m−1)] (1+V)^(-m)                    (m≥1),
    m T_m = 2 [y^(2m−2)] (1+V)^(-m)                 (m≥2),
    T₁ = 2,  S₀ = P₀ = 0,  2P = S²−T.

Traces is the cleared coefficient definition of these equations. It does not appeal to a theorem about series reversion. Put Y=−P/u, D=S/(2u). Then the paper's ratio is C=Y²/(Y+uD²), since Y+uD²=−P/u+S²/(4u). Its denominator has constant coefficient one. Scale says C_(i+1)=(−4)^(i+1)Q_i with Q_i=c_(i+1). Thus 1+XQ=H(X)^(−2). The normalized root is the clock B=H, whose positive-degree coefficients are doubled to obtain γ. In particular, polynomial and ordinary clocks use the same rules from the fold coefficients onward.

The conclusion about these algebraically specified series is distinct from a proof that the local analytic branches of the two dynamical systems are described by those rules. The latter still needs the interpretation via analytic coordinates, the exponential transformation and Lagrange reversion.

