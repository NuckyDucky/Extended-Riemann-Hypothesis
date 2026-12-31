# Estimating after recombination

31 December 2026. Private written research for the fixed compact Gevrey test in [Long](../../ellipse30/Long.md). The common original product fold is in [Fold](../obstruction/Fold.md). The following results concern what happens when the folded logarithmic derivatives are then shortened by [Stationary](Stationary.md) or [Words](Words.md). This is a second product grouping, now on the short tables. A prime in the original reading does not map to the same integer in the short reading.

Let \(L=\log Z,\ H\asymp L^{2q}\), \(h=\log H\), q fixed greater than one. Use \(m=1\) for the simple inert correction at 5 and \(m=2\) for the original dyadic square. In each case gather **every length and both rows at one short product n** to obtain \(\Delta(n)\) before estimating.

| Quantity | Result | Proof |
|---|---|---|
| Absolute ordered words, correction at 5 | \(Z^{\beta+o(1)}\), \((1+5^{1-\beta})F_0(\beta)=2\). The root using slots only through 524,288 is about 2.37473. | [JointWords](JointWords.md), [independent leading constant](../review/JointWords.md) |
| Positive and negative sums of the gathered coefficients separately | Each has size \(Z\exp((c_Z L/h)\log h)\) with \(m-o(1)\le c_Z\le m+1+o(1)\). | [Joint](Joint.md), [independent review](../review/JointWords.md) |
| Same sums with the cutoff averaged before inversion over a log width \(w\to\infty,\ w\le h\) | Each has size \(Z\exp(\Theta((L/h)(1+\log(h/w))))\). If \(h/w\to\infty\), the same interval for \(c_Z\) holds with \(\log(h/w)\) replacing \(\log h\). | [Transfer](JointTaper.md), [sharper upper estimate](JointSplit.md), [inert lower estimate](JointWidth.md), [dyadic extension](JointDyadic.md) |
| Worst changes from identical nonnegative unit errors on both stationary rows | The same orders and bounds on \(c_Z\), even restricting the errors to \(1<x<e^c\) with fixed \(c>0\). | [JointStability](JointStability.md), [extension](JointDyadic.md) |
| Signed sum after removing Z | \(O(Z\exp(-cL/h))\), and an explicit residual sum over zeros of only the short polynomials up to \(O(\sqrt Z)\) error. | [JointModes](JointModes.md) |

The cutoff \(w=h/\log h\) still uses only \(L^{2q+o(1)}\) inputs and has strictly smaller absolute cost than the fixed taper. Width \(w=\delta h\) for fixed \(0<\delta\le1\) uses \(O(H^{1+\delta})\) inputs. Neither leads to the required uniform one-sided power bound. The residual zero sum in JointModes is the unresolved signed quantity. Pairing removes the compulsory zeros to arbitrary inverse-power accuracy. No pairing of all other zeros is assumed.

## Evidence

These papers are written mathematics, with no new kernel build or registry changes. The loaded prior check and its trust limits are in Joint. The fixed-cutoff comparison and the ordered-word growth have a separate independent review. No equivalent independent review is claimed for the taper extension or zero census.

* [JointCheck.py](JointCheck.py) and [output](JointCheck.json) contain 13,365 exact rational restricted coefficient comparisons with an additive formal logarithm, and separate binary64 experiments. At \(Z=524288,H=2048\), inert absolute ordered words, absolute gathered products and signed gathered products, each divided by Z, gave approximately \(28\,195\,355,\ 48.776,\ 0.98769\).
* [JointExtra.py](JointExtra.py) and [output](JointExtra.json) contain 20,000 exact commutator checks with the actual two form tables, 2,892 synthetic rational 5-column divisions, and sampled complex winding at \(H=16384\). For each row, each correction and lattice indices \(0\le k\le4\), samples on circles of radius 0.025 at 64 and 128 angles agreed with the predicted compulsory counts. The samples are not certified root counts or localization estimates.
* [JointSHA256.txt](JointSHA256.txt) covers the Joint files in this directory, except the manifest itself. The earlier directory manifest was left unchanged.
