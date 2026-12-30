# Finite checks for Δ and the discriminant −23 cubic

Run from this directory with Python 3.12 and assertions enabled. The quick check uses only the standard library. The second command rebuilds all inputs and checks ten JSON receipts in a fresh temporary directory. It does not rewrite the saved receipts.

~~~sh
python -B Verify.py
python -B Verify.py --replay
~~~

For the full replay install NumPy 2.3.5 and mpmath 1.3.0 in the Python environment first. The reference run used CPython 3.12.14. Allow about 1 GiB of RAM and 150 MiB of temporary storage. No network access or precomputed tables are needed for the calculation. The runner invokes each script with its own directory first on the module path. The local attributes file preserves source and receipt byte hashes.

The quick check compares the published totals, bounds and embedded hashes. The full run checks JSON integers, strings and structure exactly, including the NumPy version and the high-precision decimal strings. It compares JSON floats with relative tolerance 1e-9 and absolute tolerance 1e-10, in addition to the individual scripts' assertions. After comparing the regenerated EnergyTest result it uses the saved bytes for ProbeTest's historical input hash. The original ten receipts were reproduced byte for byte on the reference platform. The runner covers this directory only.

## What the computations establish

Each script except coefficients.py has a matching JSON receipt. All prime ranges below end at 2²⁰ unless specified.

| Script | Evidence |
| --- | --- |
| coefficients.py | Computes τ(1) through τ(2²⁰) from the eighth power of Jacobi's triangular series for Δ/q using integer modular transforms and Chinese remaindering. The coefficient bound from Deligne and Hecke, with d(n) ≤ 2√n, makes signed reconstruction unique. An independent divisor-sum recurrence checks the first 1,024 terms. |
| audit.py | Generates primes.csv and powers.csv, checks composite recurrences and 82,267 prime powers, and computes the cubic trace by polynomial reduction and quadratic reciprocity. Direct root counts check the 669 primes through 5,000. The ramified prime 23 has its own local convention. |
| paired.py | Checks the two reciprocal Perrin determinants modulo p² at 82,024 unramified primes. Extra divisibility occurs at 3 and 67,531. A positive test guarantees divisibility by p² without fixing the valuation. |
| ordered.py | Generates words.csv by integer determinants and recovers τ(p) at all 82,025 primes. Its 1,230 Hamilton product controls and cross-prime examples use floating point. |
| Transport.py | Checks the ordered Perrin recurrence and Δ labels on the unramified range, testing 9 modulo p before zero. The cubic weight is 1 minus the root count. |
| Dip.py | Integer enclosure of 3 E₉ for the paired first and third symmetric powers, including the frozen terminal prefix. The interval lies inside (0.98752379356, 0.98752379375). |
| TowerTest.py | Integer enclosure of the entire positive-degree tower at N = 9, giving 0.42810816 < T₉ < 0.42810833. The pair-kernel comparisons at N = 2 through 6 are numerical. |
| NestedTest.py | Integer enclosures for the five nested cutoffs 2, 4, 16, 256 and 65,536 and their weighted partial sum. Small direct controls use floating point. |
| CompareShort.py | Numerical comparison of three split Mellin readings with 75,066 prime powers at U = 6 and pilot radius 0.48. The maximum difference was below 1.19 × 10⁻¹². |
| EnergyTest.py | Numerical prefix and tail checks at N = 2 through 9. The reference constant near 1.0281784 uses two Mellin meshes. Mesh agreement gives no certified truncation bound. |
| ProbeTest.py | Numerical costs for preserving one complex probe at selected prime addresses. In twelve equal-spend comparisons on complete blocks M = 2 and 4 across two families, cumulative allocation won twice, tied once and lost nine times. |

## How the finite enclosures handle tails

Dip uses scale S = 10¹⁸. Each logarithm reduces to log 2 and twice the inverse hyperbolic tangent at an argument at most 1/3. The 18 odd Taylor terms through exponent 35 each lose less than four scaled units from rounding, and the geometric remainder costs less than one. The upper allowance is 100 units per series. The signed spline terms and square endpoints are rounded outwards. Both N = 9 enclosures cover 58,718 primes ending at 729,413.

The tower uses the character recurrence through J = 80, with degree weights 2⁻ʲ. On [−2,2] the degree-j character has modulus at most j+1 and derivative bounded by (j+1)j² by pairing conjugate powers. The degree recurrence propagates each rounding error by the same character bounds. With C the sum of the lower amplitudes divided by their primes and A the corresponding sum of widths, the norm allowance is 4(A + (3J²+J)C/S). The tail energy is bounded by (A+C)²(J²+6J+11)/2ᴶ, summing the squared character majorant. NestedTest uses the same estimate with the prefix stopped at each cutoff.

These are finite calculations. They establish no zero-free region, asymptotic bound, or cofinal threshold. They do not formalize the analytic arguments in Lean.
