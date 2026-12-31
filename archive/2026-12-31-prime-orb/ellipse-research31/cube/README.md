# Cube, residual and cutoff handoff

## Lean

[CubeBase31](CubeBase31.lean) defines E31.CubeData. It accepts arithmetic functions m and a on positive integers and inverse functions in both channels with their multiplicativity, inverse, degree-two local relations and four possible first-coefficient pairs. Its namespace contains the following theorems.

- coeff_unit, inv_at_power, eval_pow, u_apply, u_nonneg, u_mul and compare_powers provide the normalization, absolute inverse and transfer to products.
- split_mass, mass_power_nonneg, equal_powers, u_mass_power, u_mass and mass_nonneg compare the two series by the local recurrence.
- turn_triple and turn_floor prove that at a turn prime (m*a)(p^j)=1+⌊j/3⌋. This uses b*(m*a)=m, with the three-term relation followed by subtraction.
- u_cube_support, u_cube_turn, u_square_nonneg, u_cube_nonneg, cube_power and cube establish the actual coefficientwise comparison for an input record.

[Cube31](Cube31.lean) constructs E31.ellipseCube using the existing EllipseInverse module, including at_ramified at 23 and regular and first_regular elsewhere. E31.prime_types and E31.turn_two give the local alternatives and the witness at 2. E31.u_apply, u_nonneg, u_mass, mass_nonneg and cube specialize the record. In particular E31.cube n is

    (u*u*u) n ≤ (coeff false * coeff false * coeff true) n

with u n definitionally equal to |invCoeff true n| for every n, including the arithmetic function convention at zero.

[Mixture31](Mixture31.lean) adds E31.CubeData.Dom.mul, Dom.pow, at_prime_mul, at_prime_pow, admissible and optimal. With a turn witness the comparison u^(v+w) ≤ m^v*a^w holds coefficientwise iff 2w≤v. [Actual.txt](Actual.txt) is a short proposed application for the integration module. The record, the turn witness and the generic optimality theorem are checked separately. The rotation_first and rotation_second theorems verify the algebraic inequalities used in the written orthogonal generalization.

[Base2.log](Base2.log), [Full2.log](Full2.log) and [Mix1.log](Mix1.log) report 10, 6 and 7 standard-only axiom lists respectively under Lean 4.37.0. Base1 and Full1 are superseded failed development attempts. [Evidence.json](Evidence.json) records SHA-256 values for all three successful logs, all Lean sources, receipts and objects, with exact ordered libraries. [Verify.py](Verify.py) checks those receipts, the frozen manifest and object-pool file identity. The project is cube-6695fc77ca. The receipt pin is 577c574abac61953b13a5803ba9a900ae2e68f151ae54e59755e73409ea6aacd. The Workflow snapshots at capture were pending. The lead owns subsequent graph verification. Check E31.cube through ellipseCube and CubeData.cube and the actual Ellipse.Product.inverse and first_regular suppliers, including the exceptional branch. Check E31.CubeData.optimal through admissible and at_prime_pow. Exclude sorryAx, target no-pole claims, WindowBound, AggregateNoExcess, StrictSigned, ArithmeticBound and tensor pricing. The record is conditional, and the consumer is a separate checked declaration.

## Written results

- [Residual](Residual.md) proves the exact positive residual F=u³*r, sharp convex and integer mixtures, general finite orthogonal comparison and the precise leading harmonic constant by positive moments, including its varying-period refinement. [Residual.py](Residual.py) recomputes the integer coefficients and [certificates](Residual.json) through 10000, including four rational parity thresholds.
- [Parity](Parity.md) gives the exact large-prime absolute harmonic exponent 5/3, the small-prime transition and its relation to g_z.
- [Endpoint](Endpoint.md) proves a prime mean by a positive logarithmic derivative, boundary nonvanishing and a contour argument, then derives the exact absolute cutoff law by exponential tilting. It includes revised admissible parameters for the two discarded rows.
- [Critical](Critical.md) gives quantitative estimates at the critical constant. This proof uses the half-plane coming from elementary area bounds. Its zero-free region is confined to a neighborhood of Re s=1. No argument here establishes power cancellation for the retained positive even population.

All written results above have different verification status from the three checked Lean sources. The statuses of the matrix and of any bounties are recorded by the lead.

[Discrete](Discrete.md) goes further by using the finite prime data instead of the continuous surrogate. It gives a multiplicatively sharp truncated positive cost and the corresponding two-sided mass envelope including the e>X contribution. [Saddle.py](Saddle.py) and [Saddle.json](Saddle.json) compare small finite cases and exhibit slow approach to the two-sided formula.
