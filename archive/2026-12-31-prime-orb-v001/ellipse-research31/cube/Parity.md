# The absolute cost of a rational parity flip

Written consequence of [the positive-series moment argument](Residual.md). This concerns the signed channel. Use a, b, u, ε as there, z≥23 and g_z(n)=(−1)^k b(n), counting primes above z at exponent one. Define B_z=b*g_z, with Dirichlet convolution. The identity g_z=a*B_z follows by associativity and a*b=1. Only the inner a sum will use the sharp periodic estimate.

## Exact large-prime cost

At p≤z the local polynomial of B_z is b_p(T)². Its coefficientwise absolute value is U_p(T)², where U_p is the series of u. This follows because b_p has coefficients of alternating sign at identity primes and at 23, all nonnegative at turns, and 1−T² at inert primes. For p>z the local product is b_p(T)b_p(−T). Its absolute coefficients are V_p(T²) where

    V_p(w)=(1+w)² for identity and inert,
    V_p(w)=1+w+w² for turn.

For the auxiliary multiplicative v set V_23=1. This convention removes 23 from the large row. Put

    P = (11/12) ∏_{p inert} (1−p^−2)/(1+p^−2),   G=K P/E,
    J_z = ∏_{p≤z} 1/V_p(1/p).

The product for P converges to a positive constant by comparison with Σ n^−2. The claim is

    Σ_{d≤D, p|d ⇒ p>z} v(d)/d  ∼  J_z G (log D)^(5/3)/Γ(8/3)

whenever D→∞ and log z=o(log D). The exponent 5/3 is for the unrestricted sequence and is multiplied by the displayed z-dependent factor.

Indeed for s>1 one has

    D_v(s) = D_u(s) ζ(s)/D_ε(s) · (1−23^−s)/(1+23^−s)
               · ∏_{p inert} (1−p^−2s)/(1+p^−2s).

At inert primes this follows from ((1+w)²/(1+w²))((1−w)/(1+w))=(1−w²)/(1+w²), w=p^−s. The split terms have quotient one and the exceptional term has the stated ratio. Thus t^(5/3)D_v(1+t)→G. Dividing by ∏_{p≤z} V_p(p^−s) removes the small primes. At s=1+λ/log D with any fixed λ>0 the removing factor divided by J_z tends to one, since its logarithmic change has absolute value O_λ(Σ_{p≤z}(log p)/p / log D)=o(1) by dyadic Chebyshev. The moment argument in Residual.md with α=5/3 and normalization by J_z proves the equivalent. The equality m=1*ε and the prime classification are used here.

## Small-prime cutoff, including z of logarithmic square size

Let L=log X, and define the finite product and explicit mean

    W_z = ∏_{p≤z} U_p(p^−1/2)²,
    μ_z = 2 Σ_{p≤z} (log p) [t U'_p(t)/U_p(t)]_{t=p^−1/2}.

Then uniformly for 23≤z≤C L² with fixed C>0,

    Σ_{n≤X} |B_z(n)|/√n =
       W_z J_z G (L/2)^(5/3)/Γ(8/3)
         · [ (1−μ_z/L)_+^(5/3) + o_C(1) ].

The error is additive inside the brackets. In particular if μ_z≥L this gives a little-oh of the prefactor, with no claim of a relative equivalent to zero. For z=o(L²) the bracket tends to one. No prime-distribution asymptotic enters the transition formula.

To prove it, let s be a random integer supported on the primes ≤z with probability proportional to |B_z(s)|/√s. Its normalization is W_z. Prime valuations are independent by the finite product, with mean log s equal to μ_z. Each valuation lies between 0 and 4 and the probability of a nonzero value is O(p^−1/2) by the local polynomials. Thus

    μ_z ≪ √z,     Var(log s) ≪ √z log(2z).

For example Σ_{p≤z}(log p)/√p≪√z by the dyadic Chebyshev estimate already used. Hence E|log s−μ_z|/L=o_C(1) by Cauchy–Schwarz. Here E on random variables denotes expectation.

Writing n=s d² uniquely, with d supported on primes above z, the target sum divided by W_z is the expectation of the large-prime harmonic sum with cutoff D=exp((L−log s)/2). Normalize that sum by J_z G (L/2)^(5/3)/Γ(8/3). As a function of y=1−log s/L≤1 it converges uniformly on [0,1] to y^(5/3). At every fixed positive y this follows from the previous equivalent since log z=O_C(log L). Use a finite grid, monotonicity and continuity of the limit to get uniform convergence, bounding the interval near zero by its right endpoint. For y<0 both quantities vanish. The limit function y_+^(5/3) is Lipschitz for y≤1. Replacing log s by μ_z therefore costs o_C(1) in the expectation. This proves the claim.

For any fixed c and bounded-by-one c-periodic h the sharp estimate gives

    |Σ_{n≤X} g_z(n)h(n)| ≤ c√X Σ_{d≤X} |B_z(d)|/(√d gcd(c,d)).

Dropping the gcd gives exactly the cost evaluated here. In particular W_z=exp(O(√z/log(2z))) by the dyadic Chebyshev bound for Σ_{p≤z}p^−1/2 (or by splitting at z^1/2), and J_z≤1. This gives subpower loss at the endpoint. The result quantifies one absolute-value method. It does not bound the original unflipped inverse sum, cancel the positive even population, or price the mass fluctuation.
