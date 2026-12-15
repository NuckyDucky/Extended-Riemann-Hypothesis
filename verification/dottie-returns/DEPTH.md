# What a black dot can hide

[Inspect the fan](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/#fan) · [Period 27,690](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/#long) · [Counts](../../site/widgets/dottie-spire/depth.json)

In the earlier hybrid image, an arithmetic limit could hide an attracting loop on the other path. The new pass follows each direction independently. No point borrows a value from a neighbor.

| Where the pixel started | Deep result | Full grid | Fan |
|---|---|---:|---:|
| Black | Paired period | 13,593 | 3,060 |
| Black | One loop away from zero | 279,854 | 45,022 |
| Black | One return near zero | 20,566 | 4,817 |
| Black | Still black | 104,216 | 24,272 |
| One return near zero | Paired period | 252,684 | 40,525 |
| Precision limit | One path | 6 | 1 |

The fan covers columns 1869 through 2709 and rows 813 through 1791, inclusive. The counts include reflection. The table has 283,364 distinct locations on the computed half. They account for 566,703 changed pixels on the full grid. **Pairs** changes only the 266,277 locations with newly resolved paired periods. **Deep** also displays a single known loop in blue or a single cap return in teal. The probe distinguishes the two. The old hybrid map remains available under **Period**.

## Why separating the paths works

Write the lifted update as $f(K,z)=(-K,K e^z)$, with initial points $(L,0)$ and $(-L,0)$. One paired update applies $f$ to both points and exchanges them. A cap is the small square about zero with each coordinate of magnitude at most $2^{12-p}$. The sign of $K$ tells us which path we are following.

* **Returning to the cap.** A candidate must exclude all earlier visits, map the starting square strictly inside the target square, and give a uniform derivative bound below one. [The search](longarc.py) increases precision only when a later phase calls for it, up to 24,576 bits. When both directions use this test we replay both on the same square. For $z=a+ib$ the sign of $\Re K\cos b-\Im K\sin b$ can settle the next large step without expanding the tower. The exact inequalities are in [Dottie.shortcut](Bounds.lean) and [arc](interval_replay.py).
* **Settling away from the cap.** A machine-precision orbit proposes a burn-in $n$ and an even length $r$. [The disk test](slowclock.py) restarts at zero with radius $2^{-120}$, enclosing every cap square used here. It propagates a disk through the even burn-in, then tests a larger disk centered on the resulting midpoint. Its radius is one of $2^{-22}, 2^{-30}, 2^{-38}$. Every phase must miss the starting cap. Each earlier even phase must miss the test disk. Odd phases already have the opposite sign. The image after $r$ steps must be strictly inside the disk, and the product of derivative bounds must be below one. These tests give a primitive attracting loop in the lifted space.
* **One disk step.** If $|z-v|\le d\le 1/2$, then $|K e^z|\le |K e^v|(1+2d)$ by [Dottie.disk_gain](Bounds.lean). The same expression bounds the derivative everywhere in the disk. Multiply the old radius by this bound and add the enclosure radius of the computed new center. The test uses 160-bit ball arithmetic throughout, including the burn-in.
* **Combining.** For two even clocks, an odd swap is impossible if one loop stays outside the cap and the other visits it. A clock divisible by four also forbids an odd swap, since doubling the swap time must give a multiple of that clock. [Dottie.detached](Detached.lean) gives the least common multiple in either case. At the single computed location with two regular loops both clocks are eight. An odd cap return joins the opposite loop at an offset. [Dottie.onLoop](ReturnClocks.lean) checks when that offset halves the period. Two cap returns use the original [clock rules](Spire.lean). The same convergence follows by taking common strides after the transient. Projection preserves the period of a periodic lifted pair.
* **Example.** At column 2086, row 1105, the positive path enters a disk after 902 steps and its primitive loop has length 390. The negative path returns to the cap after 142 steps. Both keep their signs. The first simultaneous repeat of the limiting pair is $\operatorname{lcm}(390,142)=27{,}690$. At column 2305, row 1251 only the negative loop of length 90 was established. Its paired period remains unknown.

Lean proves the analytic bounds and period rules with their stated hypotheses. FLINT checks the enclosures at the exact binary64 grid inputs. The interval program, its connection to the hypotheses and the rendered pixels are outside the Lean kernel. The periods describe limiting orbits. An unresolved direction gives no escape diagnosis.

## Replay or regenerate

From the repository root, replay the stored enclosures with Python 3.12. The check needs neither the GPU nor a previous search.

~~~sh
python -m pip install numpy==2.5.5 python-flint==0.9.0
python verification/dottie-returns/depth_replay.py --workers 6
~~~

Use the Lean [build instructions](README.md) for the symbolic checks. To render from scratch, install the existing renderer requirements and run

~~~sh
python verification/dottie-returns/renderer/render_spire.py Spire4K --width 4097 --depth
~~~

To start from a saved GPU grid or resume an interrupted depth search, keep period.png beside right-half.npz and run

~~~sh
python verification/dottie-returns/deep_spire.py Spire4K/right-half.npz
~~~

The driver saves completed search batches under Spire4K/depth in a folder keyed by the input and search code. The first three stages resume from these batches. Merging, replay and rendering run again. They produce depth.js, depth.json, depth.png, pairs.png and a side-by-side fan.png in that folder. A hardware-dependent change in the underlying GPU grid can change the records selected for the depth pass. The renderer checks that the baseline matches period.png and every changed pixel matches a record.

## Table layout

The [published table](../../site/widgets/dottie-spire/depth.js) holds base64-encoded little-endian records of 22 bytes in increasing row and column-offset order. The layout is eight signed 16-bit integers, one unsigned 32-bit period, and a signed 16-bit previous code. The fields are row, offset from the center, type, first length, burn-in, radius exponent, companion, precision, paired period and previous code.

For type $+1$ or $-1$, the first length is the loop at that sign, and the companion is the opposite cap length. Type zero stores the two cap lengths in sign order. A missing length is zero. Type two stores equal regular loops, with the second burn-in and radius exponent in the companion and precision slots. A zero paired period always means unknown. Reflection reverses the signs. The earlier codes are −1 for arithmetic limits, −4 for precision limits and −7 for a single cap return.
