# Different alphabet sizes on the two strips

The separate alphabet counts and all six signed-list conclusions passed in Lean 4.37.0. The [general interval lemma](../unequal/PrimeOrbUnequal29.lean), [phase inequalities](../unequal/PrimeOrbUnequalFit29.lean), [strip construction](../unequal/PrimeOrbUnequalBox29.lean), [signed heights](../unequal/PrimeOrbUnequalHeight29.lean) and [common quaternion markings](../unequal/PrimeOrbUnequalScans29.lean) have individual receipts. [Unequal.py](Unequal.py) independently evaluates the 36 integer margins using the original coefficients. Its log is separate from the Lean receipts.

Keep the original values of \(b,k,u,e\) in [FlagHeight](PrimeOrbFlagHeight29.lean), and keep the checked frame and the exact same equations in [FlagBox](../../PrimeOrbFlagBox29.lean). Write \(N=2^w\) and \(P,Q\) for the two channel counts, with \(P\le p,\ Q\le q\). Use
\[
  H_Y=N^{h+b+1},\qquad H_G=N^h.
\]
In the second box choose every Y input from \(0,\ldots,H_Y-1\) and every G input from \(0,\ldots,H_G-1\). The number of choices is \(N^{(2h+b+1)Nm}\).

Each linear reading takes integral values in an interval of cardinality at most one plus the sum over coefficients of their absolute value times their respective input range. This follows by using the larger endpoint for positive coefficients and the smaller endpoint for negative coefficients, then reversing. If a reading is nonzero as a linear form, its cardinality is at most the sum over coefficients of their absolute value times their respective **alphabet size**. A zero form has cardinality one.

* A U reading has \(Nm\) coefficients among the Y inputs, each at most \(N\) in absolute value. It has \(Nm\) coefficients among the G inputs, each at most \(N^{b+2}\) by [coeff](../../PrimeOrbStrips29.lean). Hence the number of possible readings is at most \(2mN^{h+b+3}\le N^{h+b+4}\). Here \(2m\le N\) follows from \(m=kx\), \(UVx\le N\), and the verified \(2k\le UV\).
* Each Y triangular reading involves at most \(N\) entries with coefficients bounded by \(N\), giving \(N^{h+b+3}\) possible readings. The G triangular readings similarly cost \(N^{h+2}\). Each system has \(P m(m+1)/2\) readings.
* Each cross reading simply selects one G entry and has \(N^h\) possibilities. There are \(m^2\) such entries.

The pigeonhole condition for a nonzero difference is therefore
\[
 2(h+b+4)Q+(2h+b+5)P m(m+1)+2hm^2
 < 2(2h+b+1)Nm.
\]
To check it, use the same normalization as [the original calculation](Flags.md), writing \(D=4000UV\). One has
\[
 DQ\le 4LU^2V Nx,\quad DPm(m+1)\le k(k+1)RV Nx,\quad Dm^2\le4000k^2 Nx.
\]
The middle bound follows from \(4000UxP\le RN\), \(m=kx\), \(x\ge1\). Substituting these bounds gives exactly the strict integer comparison in Unequal.py. The first box still uses \((b+2)(Pm+m)\le bN\).

The difference solves all the same equations. At a selected letter \(d_j\) the G part vanishes by the cross readings, and only \(Y_j\) can contribute by injectivity. At every other letter the Y part vanishes, and the G part has size at most \(mN^b(H_G-1)<N^{h+b+1}\). Thus one may use \(C=h+b+1\), with the same last-active argument and the same quaternion criteria. Strict room and the separate coordinate bounds are both essential here.

| Condition | Earlier C | b | New h | New checked C |
|---|---:|---:|---:|---:|
| \(2r+25\le3w\) | 86 | 5 | 31 | 37 |
| \(2r+52\le3w\) | 58 | 4 | 22 | 27 |
| \(5r+97\le8w\) | 25060 | 38 | 7247 | 7286 |
| \(5r+161\le8w\) | 2246 | 19 | 729 | 749 |
| \(11r+361\le18w\) | 241705 | 96 | 65035 | 65132 |
| \(11r+451\le18w\) | 81866 | 66 | 22708 | 22775 |

These are sufficient values obtained by changing the input counts. There is no change to the list length range.

## Comparison of thresholds

Write \(P_1=Pm(m+1)\), \(T=Q+P_1+m^2\), and \(Z=Nm\). Let \(m\ge1\) and assume the same first box in both tests. It implies \(Pm\le N-m\), so \(P_1\le 2m(N-m)\).

The old second inequality at height \(h\) implies the unequal-alphabet inequality at the **same h**. Indeed its old left side doubled, \(2(h+b+5)T\), bounds the new left side, and the new right side exceeds \(4hZ\). Conversely the new condition gives
\[
 \begin{aligned}
  2(h+b+4)T
   &< 2(2h+b+1)Z +(b+3)P_1+2(b+4)m^2\\
   &\le 2(2h+b+1)Z+2(b+4)Z\\
   &=4(h+b+4)Z-6Z.
 \end{aligned}
\]
Thus \( (h+b+4)(2Z-T)>3Z\). At \(h'=(b+5)(h+b+4)\) it follows that \(h'(2Z-T)>(b+5)T\), which is stronger than the old second inequality at \(h'\). The conversion depends on \(b,h\) alone, so it is uniform over all dimensions and all placements.

The comparisons for the displayed inequalities are checked by [same_height and threshold](../unequal/PrimeOrbUnequal29.lean). They show exactly why no higher asymptotic list slope follows from these different alphabets alone. With the first box unchanged, both numerical second tests admit the same families when height constants may change and the gap and length m are held fixed in each instance. The additional bound \(2m\le N\) used to prove the displayed U cost holds for all 36 choices. A further written observation is that this bound can be dropped at the expense of replacing \(h+b+4\) by \(h+b+5\) in the Q coefficient. The original inequality still implies that higher-cost count at the same h, and this count implies the one already analyzed.
