# Part VII · cofactor and lattice extension

The statement numbers come from ../Statements.tsv for continuous edition 8c0a563b. The original records in Coverage.md remain intact. Ledger.tsv supersedes the initial classification for 95.1–109.1. For the current combined evidence use CombinedDeclarations.tsv and CombinedReceipts.json.

## What the proof establishes

All names below use OrbCofactor30 in Cofactor30.lean, importing Arithmetic30 and Mathlib.NumberTheory.Chebyshev. The original Arithmetic30 capture is used with its two dependencies. Composite.tex refers to ../../orb-integrated30/source/Composite.tex.

**99.2, Composite.tex:200–223.** The theorem existence shows that for any T on real arguments, an estimate |T(y)−T(x)|≤C/x^(13/4) for 1≤x≤y≤2x implies a finite limit L and the rate with constant C/(1−2^(−13/4)). It uses a dyadic Cauchy sequence and traps each larger scale between two adjacent dyadic points. The theorem lattice handles the last step using only the dyadic increments and the limit. The estimate on the increments of the specific box profile is still needed. Existence alone does not identify the limit with the paper's ℓ_F.

**99.1, Composite.tex:225–256.** The theorem cofactor proves the full uniform estimate at X≥2 under the inputs below. The target uses OrbExact30.read with the principal count, half weight, OrbExact30.cofactorSum with the exact Uε and strict cutoffs, and OrbCharacter30.actual_kappa with Mathlib ζ and the handoff in Coverage.md. The separate support and eventual order results are OrbComposite30.support and large_product.

1. Theorems cheb, block, major_sum and log_saving group primes by floor(log p). Chebyshev bounds the total log in each block by log 4 times exp(n+1), leaving the summable majorant log 4 times exp 1 over (n+1)^a. The estimate holds for every finite subset of primes and every real a>1. exact_loss gives the precise exponent 1+ε/4.
2. Given the lattice decay, truncation, prime_error and replace_prime bound the entire uncapped versus capped difference by 4C times the sum of this majorant. The constants are independent of X.
3. square_factor and square_error require no dyadic decomposition. For p≤√X the decay loss (p²/X)^(13/4) is bounded by p/√X. Chebyshev then gives 2C log 4 for the total error. small_zero handles the remaining primes. replace_square extracts L m log X/2 with total error at most 2C log 4 + |L| M. square_range verifies that the outer prime support cuts out no prime up to √X at R=(16/15)^8.
4. global_bound and powers_error bound all remaining powers against the summable envelope of Arithmetic30. Index (p,j) in this part represents the divisor p^(j+3). field_error combines the three estimates.
5. second_exact identifies all integer pairs counted by the second form. form_split recovers the discount from the two counts. exceptions proves a uniform bound for every discrepancy that vanishes at coprime arguments. A nonzero term necessarily has p k bounded independently of X, so the entire exception set fits in one fixed finite square. arithmetic_cost applies this to the actual forms under coprime multiplicativity. unfold_capped and collapse collect the three weighted fields before the final estimate.

## Remaining assumptions

The theorem cofactor uses 0<R<2, ε>0, δ≥0 and a globally bounded real Φ. Input is instantiated for the constant-one function, total=(r₀+2r₁)/2 and char=(r₀−r₁)/2 with square means 1,2,1 and the three central limits. It requires the stated lattice rate, prime coefficients F(p) log p, bounds |Λ_F(p^j)|≤2 log p, and the square Mertens estimates with error M. The shared constants C and M can be chosen uniformly for the finite triple. Coprime multiplicativity is required for total and char at a prime times an integer.

The remaining input hp bounds the residual of the original reading plus the full weighted proper-divisor sum before any cap, square extraction or removal of higher powers. It is the point at which equations (360) and (363) and the uniform correction estimates are needed. H(X) is a finite list without duplicates of the relevant prime and exponent pairs. The proof works for any such list with prime first entries and this residual bound. No bound on the capped residual is assumed.

Prior checks used the live437 engine snapshot in Coverage.md, the local Night prior index, the field and theta handoffs and the installed Mathlib Chebyshev and geometric-limit lemmas. The ThetaFull pole criterion is a different analytic conclusion and is not an import. No independence or historical replay claim is made.


## Compiler evidence

Cofactor30-3.log, exit 0, Lean 4.37.0, 27 standard axiom reports and no warnings or errors. Source SHA-256 7655d1e6bcaaccd52b4116859a9a8ad8a47460da79057610c677470f4227b784. Runs 1 and 2 are superseded. ValidateCombined.ps1 preserves the earlier validator with word boundaries on the diagnostic search so that theorem names such as field_error are not treated as compiler diagnostics. The seven accepted logs and corresponding receipt pins are in CombinedReceipts.json. The ledger matches all 19 assigned paper numbers and all listed declaration names in their accepted files. CombinedDeclarations.tsv gives source lines for all 143 reports.
