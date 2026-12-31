# Forecasts recorded blind on 31 December

The ordered draws are 5, 9, 5 (reroll), 6. The only information about the target so far is the project name and the request to test all seven sections.

## 5. Compress repeated factors only where the detector allows it

[Differently weighted divisor tests](../../../dots-sieve29/SieveRadical29.md) separate the radical of an integer from its multiplicity. For the finite squarefree range d ≤ Q one has H(Q) ≤ G(Q) = Σ 1/φ(d) by partitioning harmonic mass according to the radical. The divisor detector f_d(k)=Σ_{r|d,r|k} μ(r)r has complete-period covariance δ_de φ(d). The optimal weights for fixed response Σa_d=1 in this diagonal metric are a_d=1/(Gφ(d)). The primality restriction k>Q supplies f_d(k)=1. The endpoint loss for the squared test is up to Q² after normalization. See the source [DotsRadicalCost29.lean](../../../dots-sieve29/DotsRadicalCost29.lean) and [older regression](../../../dots-sieve29/SieveChecks29.md), which uses 1/d and a different normalizer.

Prediction. A positive one-sided count can often be saved by keeping a diagonal variance or an endpoint floor explicit. Substitution of a radical for the full index risks losing a repeated-power distinction. Try swapping a prime for its square and changing the window endpoints by one. If the target is geometric, seek an orthogonal family of centered indicator tests and solve its minimum-variance problem exactly. Check whether all test values really agree on the selected set.

## 9. Adaptive versus fixed choice

[Bit divergences](../../../orb-librarian-current29/UncrossSmall29.md) at a crossed pair of two k-bit diagonals have parity-constrained currents p,q. The two side currents (p−q)/2 and (p+q)/2 have absolute sum max(|p|,|q|)≤k. Taking v=|(p+q)/2| and u=k−v permits an adaptive solution. Every fixed saturated child loses capacity 2u or 2v on one of two cuts. The union contains the parent strictly. The [checker](../../../orb-librarian-current29/UncrossSmall29.py) directly constructs these finite sets and cut inequalities.

Prediction. A small covering family may preserve every input while a fixed member fails on a pair of incompatible witnesses. Test first on a square with both diagonals and alternating signs. Try exchanging the order of the two universal/existential quantifiers, checking parity, positivity, total mass, and whether the replacement adds unattainable outputs. Look for a sharper bound by identifying which extremal directions must be attained simultaneously.

## 6. Sparse measurements versus exact reconstruction

[Binomial trits](../../../orb-access27/Sparse36.md) split 81 signs over F₃ into three length-27 pieces. The degree triples j,j+27,j+54 yield an invertible triangular transform on the three local j moments by (1+t)²⁷=1+t²⁷. The [saved count](../../../orb-access27/sparse36.log) gives largest fiber 454³ (<2²⁷) for 36 chosen readings while the kernel dimension 45 obstructs recovery of another linear report with kernel dimension 27. This obstruction on signs uses the fact that every ternary vector is the difference of two sign words.

Prediction. If a proposed small measurement distinguishes configurations, test whether its kernel lies inside the kernel of the desired report on actual differences. Try the three-block triangular split, with and without the fixed origin and with a signed lift. Test sparse frequency aliasing and whether identifying a value also identifies a visit. If the base field is different, determine exactly which identities survive in that field.
