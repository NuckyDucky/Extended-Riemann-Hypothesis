# Further finite checks

I separate the numerical claims here from the analytic arguments they illustrate. The integer scripts compare rational numbers and the ball scripts check inequalities with enclosures. Bounds supplied to the programs, such as analytic estimates of omitted tails, remain mathematical inputs. These calculations give no asymptotic prime bound.

## Replaying the calculations

From this directory, run the first command for everything. The second command runs the four standard-library checks alone. Individual script stems work too.

~~~sh
python -B Replay.py
python -B Replay.py Axis Strip AltStrip EllipseCheck
python -B Replay.py PhaseTest HighTie
~~~

I used CPython 3.12.14, NumPy 2.3.5 and python-flint 0.8.0 with assertions enabled. Keep the adjacent [delta directory](../delta/README.md) for the two checks that reconstruct Δ coefficients. Allow about 1 GiB of memory and 200 MiB of temporary space. No network connection or precomputed input tables are needed.

[Replay.py](Replay.py) runs each requested calculation in its own process, sharing a temporary directory. It reconstructs dependencies there and compares each regenerated JSON object with its saved counterpart, including hashes and interval strings. There is no tolerance for different rounded results or output formats. For the two scripts that hash the DottiePair receipt, the runner uses its original CRLF representation. Keep the source bytes unchanged. A different arithmetic library or floating-point implementation may change a receipt. The runner leaves the published files alone. Invoking the individual scripts directly can overwrite output files.

## Integer and rational checks

| Program and results | What I checked |
| --- | --- |
| [Axis](Axis.py) · [summary](Axis.json) | The three bounds in the real-axis calculation for the completed third symmetric power at 2. With cutoff 1,024 the total rounded upward is 1.305742. |
| [Strip](Strip.py) · [summary](Strip.json) | At the 106 centers $k/5$ from 0 through 21, the largest computed upper bounds for degrees 2 and 4 are 1.325202 and 1.757405. The input cutoff is 65,536. The receipt records the digest of the table generated during replay. |
| [AltStrip](AltStrip.py) · [summary](AltStrip.json) | An independent calculation at cutoff 4,096 on the same mesh gives upper bounds 1.382883 and 1.873168. Each total is rounded after addition. |
| [EllipseCheck](EllipseCheck.py) · [summary](EllipseCheck.json) | At cutoff 162,754 the mesh is $k/20$ through 78. The program compares finite sums and the supplied error bounds against pair lower bounds at four stages. The receipt gives the smallest gaps and a hash of the generated table. |

The last three checks concern Δ and its third symmetric power. [Window readings, §8](../../notes/WindowReadings.md) gives the algebraic exclusion criteria. To turn the numbers into a height or ellipse theorem one must also justify the explicit-formula comparison, the quadrature and all tail and rounding allowances. I make no such theorem claim here.

## Translated windows and cubic matching

| Program and results | What I checked |
| --- | --- |
| [StitchTest](StitchTest.py) · [readings](StitchTest.json) | At frequency 14 and $N=3,\ldots,9$ I use shifts $0,1/2,1$ for zeta and its translate by $1/4$. After subtracting the right pole, the first two windows predict the third. The first zeta zero is a reference for the errors. |
| [FilterTest](FilterTest.py) · [readings](FilterTest.json) | At $N=9$ the program uses 58,942 prime powers, 601 window positions and up to 50 filter steps. It records selected depths for zeta, the translate and Δ, with a separate two-mode calculation for Δ. Reference brackets and measured errors concern these samples only. |
| [PrimeWords](PrimeWords.py) · [costs](PrimeWords.json) | I recompute the unramified cubic labels through one million and compare matching rules on 15 intervals $(B,B^3)$. Costs use integer square roots at scale $10^{26}$ and intervals for the rounding error. Frequencies, entropy estimates and decimal cost displays are descriptive. The large pair and dictionary tables are regenerated and hashed. |

StitchTest and FilterTest use python-flint. FilterTest and PrimeWords use NumPy for the common coefficient generator and share one run of [coefficients](../delta/coefficients.py) and [audit](../delta/audit.py). PrimeWords uses [Transport](../delta/Transport.py) for the cubic labels. The separate [sign catalogue](../../notes/SignClasses.md) covers word orbits and basis counts.

## Dottie spectral examples

These are local spectral experiments. Here the determinant is $\cos^2\sqrt\lambda-q\lambda$. With $d$ the first positive solution of $\cos d=\sqrt q\,d$, the complex modes use $B_n=2\mathop{\mathrm{Log}}\nolimits(u_n/d)$ for roots $u_n$ in the first quadrant with $(n-1/2)\pi<\Re u_n<n\pi$. The sample model sums $\exp(-s B_n)$ and its partner $\exp(-s\overline{B_n})$ over the modes. The analytic identification of the spectrum and estimates beyond the retained modes are separate from replay. All four programs use python-flint.

| Program and results | What I checked |
| --- | --- |
| [DottiePair](DottiePair.py) · [samples](DottiePair.json) | Four horizontal readings fit two modes, with a fifth reading held out. The table has six indices and five offsets. It uses 32 retained pairs. The script also checks a closer example chosen after inspecting the fit. |
| [RouteTest](RouteTest.py) · [comparisons](RouteTest.json) | Six sample inputs compare supplied and fitted modes. Five additional indices test rounding near a crossing. The predictions alone do not establish continuation. |
| [PhaseTest](PhaseTest.py) · [decoding](PhaseTest.json) | At indices 20, 50 and 100 and five offsets per index, the phase decoder returned the sampled local index on all 15 inputs at each search bound, 10,000 and 1,000,000. The test also records where division by the imaginary part of the mode ratio is unavailable. |
| [HighTie](HighTie.py) · [disk data](HighTie.json) | For indices 140084 and 140085 the two chains have 400 and 513 segments. Replay generates the knots, checks the disk inequalities again with the program's verification option and compares the complete data. The endpoint labels in these coordinates are 01 at 74277 and 12 at 65807 respectively. |

RouteTest and PhaseTest automatically regenerate DottiePair first. A local index identifies a strip in the chosen coordinates. These examples give no identification with an incoming Riemann zero or with a global family of zeros.
