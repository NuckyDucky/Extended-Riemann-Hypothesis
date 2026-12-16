# Two critical points in the Hamilton extension

[Rotate the painted Dottie family](dottie-spire.html) · [Fold view](dottie-spire.png) · [Full family](dottie-spire-full.png) · [Lean results and derivation](../Spire.md)

Download the HTML and open it locally. The surface uses Y vertically and
the two signed transverse coordinates horizontally. Compare opposite paint
angles with the w·j checkbox off, then on. The table reports the recovered
pair. The input angle still controls the surface when the mark is absent.
A zero radius has no angle. The two unwrapped log-length marks recover
the signed direction on every positive-radius circle.

At **Y = 0.5085262687390233**, the original cap reached the residual tolerance
after 356 updates at (Re P, Imᵢ P, ρ) ≈ **(1.395323, 1.198250, 0)**.
At that same Y the explicit fixed circle gave **(1.538939, 1.538939, 0.216513)**.
Here ρ = √(Pⱼ² + Pₖ²). The cap starts in the invariant complex plane, so a
transverse component cannot arise from this seed in exact arithmetic.

![Full and enlarged Y scans plus planar and transverse two-step gains](spire.svg)

Open [the SVG](spire.svg) directly to inspect markers. Run `node spire.mjs`
in this directory to regenerate the figure and CSVs and execute the assertions.
The recorded run used Node.js 24.19.0, binary64 arithmetic and no packages.
Last digits and long unresolved orbits can vary by platform. Y is the local
coupling in F(P,Q) = (exp(iYQ), exp(−iYP)), with **left** Hamilton multiplication.

## Cap and fixed circles

- [marked.csv](marked.csv) records 507 fresh starts at (1,1) over [0, π/2],
  sampled more densely near the opening and fold. The pair residual `err` is
  the larger Euclidean norm of the two changes from update n to n+1.
  263 passed at ≤ 10⁻¹². The blue curves connect passing samples.
  146 reached the 20,000-update budget. Another 98 stopped for numerical range
  when the next norm fell outside [10⁻¹⁰⁰, 10⁶] or the exponent's real part
  exceeded 700 in absolute value (blank residual in the latter case).
  Gray ticks show both unresolved groups. Their CSV coordinates are the last
  retained states. Neither stop implies divergence. Even 10⁻⁸ below the fold,
  the cap still had residual 5.61 × 10⁻⁹ at the budget.
- [circles.csv](circles.csv) samples 441 values of r from π/4 to π/2.
  With a = r cot r, Y = (r/sin r) exp(−a), take B = √(r²−a²)(j cos θ + k sin θ)
  and seed P = (a + ia + B)/Y, Q = (a − ia − iB)/Y. Each row records the
  maximum one-step residual across eight equally spaced angles. The largest
  was 9.49 × 10⁻¹⁶. This tests fixedness only. At the opening B vanishes,
  and P has both real and i coordinates ≈ 1.550883. At this Y the cap instead
  passed at (1.365335, 1.130154, 0) after 228 updates.

## Square-zero test on the planar curve

For P = exp(u tan u + iu), Q = conjugate(P), Y = (u / cos u) exp(−u tan u),
the phase u distinguishes the two sides of the fold.

| Phase u | Y | Planar gain | Transverse gain |
|---|---:|---:|---:|
| d = cos d ≈ 0.7390851332 | 0.5098636055 | 1.000000 | 0.830674 |
| π/4 ≈ 0.7853981634 | 0.5064199322 | 1.233701 | 1.000000 |

[tags.csv](tags.csv) covers 203 phases in [0,1]. For each basis direction
v = 1, i, j, k the code inserts P + εv, with ε central and ε² = 0, and
follows P → Q′ → P″. For an input X + εH, each exponential uses 32 Taylor
terms beyond the constant. The update (A,B) → (AX, BX + AH)/m retains
the order of every insertion of H. The plot shows representative norms
for 1 and j. The tests compare **full vectors** against (u/cos u)² v or
tan²(u) v on all four directions. The largest discrepancy was 7.73 × 10⁻¹⁵
or less. A central difference using the closed Hamilton exponential and
step 10⁻⁵ agreed within 1.61 × 10⁻¹⁰. These are sampled checks of the local
derivative. [The transverse gain proof](../DottieGain.lean) independently
establishes the limiting scalar. Attraction of the circles and basin
boundaries remain separate questions.
