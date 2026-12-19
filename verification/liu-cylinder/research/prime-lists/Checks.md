# How to reproduce the finite checks

## Lean 4.37

The four modules import only ``Std``. The [scope](../../../lean437/scopes/prime-lists.json) runs them through the [shared checker](../../../lean437/check.py). From the repository root, with the pinned 4.37 toolchain on the path and the [shared packages](../../../lean437/README.md) already available, run

```sh
python verification/lean437/check.py prime-lists --package-root "$PACKAGES" --out "$OUT"
```

Use a fresh output directory. The four sources also run individually with ``lean FILE.lean``. The combined check found 46 public theorems and replayed 168 declarations in the kernel. It covers the following finite statements.

| Module | Scope |
| --- | --- |
| [S3](S3.lean) | Six permutations, conjugacy counts, square roots and row sums |
| [ThreeReadings](ThreeReadings.lean) | Algebraic reconstruction from the three field readings |
| [EqualHeights](EqualHeights.lean) | Transfer of a signed off-diagonal bound from sublists or dyadic corners, given bracketing data |
| [FirstContact](FirstContact.lean) | The six-height upper bound and equality witness under the displayed algebraic conditions |

The connection with the original integrals, analytic estimates, passage to arbitrary cutoffs and the proofs in the notes are separate written arguments.

## Short windows and integer products

Run the separate group from the repository root with an empty output directory.

```sh
python verification/lean437/check.py short-windows --plan
python verification/lean437/check.py short-windows --package-root "$PACKAGES" --out "$SHORT_OUT"
```

The four modules import Mathlib. The local 4.37 check replayed 32 declarations including 17 public theorems.

| Module | What Lean checks |
| --- | --- |
| [ShortWindowCore](ShortWindowCore.lean) | The probe lower bound on the smaller of the two integrated signs, given domination and integrability |
| [JoinRate](JoinRate.lean) | Transfer of two rate limits to their minimum, cofinality and simultaneous eventual bounds |
| [FourthGaps](FourthGaps.lean) | Convex hinge inequality, quadratic height bound and the height times log-width budget |
| [IntegerProduct](IntegerProduct.lean) | The exact logarithmic comparison for a supplied finite set of positive integers, and its two triangle implications |

The [kernel construction and rates](ShortWindows.md), [four twists](RelativeJoins.md) and [long-run theorem](IntegerRuns.md) include written analytic steps outside those modules. Run the following scripts from this directory. The last two require NumPy.

```sh
python check_short_windows.py
python check_long_runs.py
python check_norms.py
```

The first combines rational checks of the three nontrivial twists with a floating-point check of area signs and clipping. The second and third use integer arithmetic for every inequality decision. They separately establish the continuous triangle comparison through $32{,}000^2$, covering 8,000 integer products. The second tests the cubic and the third uses an independent sieve and norm form before checking equality of the two sets of primes. Decimal output is for display.

## Integer and rational certificates

From this directory run Python 3 with assertions enabled. Neither of these two scripts needs third-party packages.

```sh
python check_onset.py
python split_certificate.py
```

* [The onset check](check_onset.py) verifies that 29 and 31 are turns and encloses the first sign change between 3.40684450457314 and 3.40684450457315. Bounds for the exponential and logarithm use rational series with explicit tails.
* [The triangular certificate](split_certificate.py) examines 428,816 primes, of which 71,438 split completely. It proves the required margins at 2,497 square nodes. The [convexity argument](Triangle.md#finite-verification) extends them to every real $4<X\le 6\,250\,000$. The same script certifies an upper bound of 1.325590461077687312 on the completed logarithmic derivative at $3/2$ using primes through 1,000.

## Numerical checks

```sh
python check_lists.py
python check_filter.py
python paint_data.py
```

[The list check](check_lists.py) uses the standard library. It compares the interval and pair formulas on 24 lists and checks all sublists and dyadic corners of 180 signed graphs. [The filter check](check_filter.py) and [the plot calculation](paint_data.py) use NumPy. I ran them with Python 3.12 and NumPy 2.3.5. To record the plot data add ``--output paint-data.json`` with a new path. The default run writes no data file.

At width $0.1$ the all-prime turn reading changes as follows. The first column of values is zero by [the written identity](PositiveAverage.md#the-cancellation-before-estimating-anything).

| Separation | Original average, computed | Half-step paint, computed |
| ---: | ---: | ---: |
| 0 | within $10^{-11}$ of zero | $+0.000340475$ |
| 1 | within $10^{-11}$ of zero | $-0.000339414$ |
| 2 | within $10^{-11}$ of zero | $+0.000319491$ |

The larger run uses prime powers through two million and a grid of 32,768 points. Grid comparisons are floating-point diagnostics. They provide no rigorous tail estimate and locate no zeros.
