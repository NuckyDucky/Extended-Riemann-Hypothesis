# Wolfram Language companion

Download [PrimeCylinder.nb](Notebooks/PrimeCylinder.nb) with GitHub's **Download raw file** button and open it in a Wolfram 15 notebook front end. The notebook includes the computational definitions. It needs no local copy of Lean or external data files. The optional [Windows launcher](Notebooks/Open%20Prime%20Cylinder.cmd) goes beside the notebook.

## Cylinder research

[Explore the directed eta rule and the held-out forecast](CylinderLab/README.md). The [interactive chart](CylinderLab/Cylinder.html) shows all twelve held-out doublings through the cutoff $2^{38}$. The [full TypeTheory check](Verification/closure/README.md) passed all 34 batches from an empty environment. The [kernel result](Verification/closure/result.json) records 166,475 declarations, zero holes and the three expected axioms.

## Watch a prime enter the sum

Choose **829**, then **830**. Both buttons pause the animation. The green triangle at 829 marks a prime at which the cubic splits completely. Its contribution enters the sum only after the cutoff passes 829.

| Cutoff | Box score | Signed area | Positive volume | Negative volume | Slots |
|---|---:|---:|---:|---:|---|
| [829](Documentation/figures/Cutoff-829.png) | +11.6017630 | +0.4029459 | 0.00334719 | 0 | CAB → CAB |
| [830](Documentation/figures/Cutoff-830.png) | −1.8386773 | −0.0638214 | 0.00334719 | 0.00007696 | CAB → CAB |

![Native Wolfram rendering at cutoff 830 with the negative area below the axis](Documentation/figures/Cutoff-830.png)

For $X^3-X-1$ of discriminant $-23$, count the roots modulo each prime. The coefficient is $-2$ for three roots, $0$ for one root, and $+1$ for no roots. The ramified prime 23 has coefficient zero. With $x/2 \le p < x$, the score $S(x)=\sum c_p\log p$ drops by $2\log 829$ in this example. A split prime fixes all three corners, so this change leaves the pose alone.

## Read the instrument

- **Rail** selects one of the four reference intervals. The signed display uses $u=\log x$. Its area is $S(x)/\sqrt{x}$ and each constant-score cell contributes $2S(a^{-1/2}-b^{-1/2})$ from $a$ to $b$. Volumes use the original coordinate before display scaling. Green cuts separate cancellation within blocks from cancellation when blocks join.
- **Surface** selects signed volume or a horn with radius equal to the transverse distance of corner A, B or C from the rail. A horn integrates $\pi r^2$ against $dx$.
- **Motion** changes how much of each prime rotation has occurred at the current cutoff. Weighted motion integrates the positive shifted score within a prime's midpoint interval. Gap-only motion uses uniform speed there. Both reach the same endpoint permutation. Rotors act on the left and include the prefix before the visible interval.
- **Stabilized normal** shows the transported normal in the integral tag basis. [Complex phase](Documentation/figures/Complex.png) evaluates $C+i(A-B)/\sqrt{3}$ on the across and along projections. [Spatial trace](Documentation/figures/Spatial.png) adds position along the rail.
- **Pause** stops time and camera rotation. Dragging a view disengages its orbit. **Lock** holds its orientation. The circular arrow restores that camera. **Reset** restores both and pauses at 829. Pause before comparing all numerical displays because their updates can land on different frames.

## From a measurement to the code

| Measurement | [Wolfram implementation](Kernel/PrimeCylinder.wl) | Lean source |
|---|---|---|
| Signed logarithmic cell | `boxVolumes` | [signed_volume_exp_cell](../validation/dottie-score/dedekind-mixed-theta/PrimeHornVolume.lean) |
| Off-axis swap | `cornerVolume` | [off_axis_swap_cell_volume](../validation/dottie-score/dedekind-mixed-theta/PrimeHorn.lean) |
| Complex reading | `phase`, `phases` | [scalarPhase](../validation/dottie-score/dedekind-mixed-theta/PrimeHornCoordinates.lean) |
| Sign reversal | `active`, `score` | [exact_reading_flips_at_829](../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean) |

The [exact computation package](Kernel/ERH.wl) covers root and ideal prefixes, the cylinder matrix, reciprocal grids, crossing traces and finite certificates. In a kernel with this directory as the working directory, try the following.

~~~wolfram
Get["Kernel/ERH.wl"]
ERHWolfram`CylinderMatrix[]
ERHWolfram`ExactTests[]
ERHWolfram`ProofMap[]
Get["Kernel/PrimeCylinder.wl"]
PrimeCylinder15`instrument[]
~~~

## Reproduce the checks

Run the commands from this directory. Use a fresh kernel for each script. The build regenerates the notebook. Tests and rendering use the ignored `results/` directory.

~~~sh
wolframscript -file Scripts/Build.wls
wolframscript -file Tests/Regression.wls
wolframscript -file Tests/ControlTests.wls
wolframscript -file Tests/Exact.wls
wolframscript -file Scripts/Render.wls
python3 -I -B Tests/check.py --lean /path/to/lean
~~~

The [portable check](Tests/check.py) requires Python 3.10+, Node.js and stock Lean 4.35.0. Omit `--lean` to check the HTML reference, evidence metadata and [frozen forecast](CylinderLab/README.md) without running Lean. The [Actions workflow](../.github/workflows/wolfram.yml) runs the portable check with Lean. Wolfram is optional for all existing repository checks.

The Wolfram 15 Windows run passed 28 arithmetic and geometry checks, 34 initialization and control checks, and 13 exact algebra predicates. It regenerated the 198 Lean statements. The [December 2 reference](../docs/figures/sextic-cylinder-2026-12-02.html) supplied 270 comparisons. The largest absolute error was below $6\times10^{-14}$ and the largest quaternion norm error was below $2.3\times10^{-16}$. The front end opened the notebook and rendered five paused states without message cells. The callback tests inject mouse coordinates. They do not measure sustained playback speed or physical mouse behavior on every display.

See [verification scope and provenance](Verification/README.md) for the distinction between these checks, LeanLink, the graph traversal and independent TypeTheory verification.
