# A single signed count of words in the two ellipses

This is a geometric version of [Stationary](Stationary.md) with a first-order correction at the inert prime 5. It keeps both ellipse classes coupled at every length. All contributing words are necessarily long.

## The count

Use the same \(W,Z,H,\chi\) and accuracy parameter A as in Stationary. For an integer \(2\le n<2H\) write \(n=5^j m,\ 5\nmid m\). Make a finite set of choices with three possible labels in \(\mathbb Z/3\mathbb Z\).

* Each representation of m by \(Q_0\) modulo simultaneous negation gives one choice of label 0.
* Each representation of m by \(Q_1\) modulo simultaneous negation gives two choices, one of label \(+1\) and one of label \(-1\).
* If j is odd make five copies of each choice, with the same label.

These are formal colors. Their definition does not assert uniqueness of a field-ideal orientation. Let \(N_+(n_1,\ldots,n_r)\) count ordered choices, one at each slot, whose labels sum to \(+1\) modulo 3. Put \(d=n_1\cdots n_r\). Then
\[
\boxed{\displaystyle
 T_0(Z)-T_1(Z)+Z
 =3\sum_{r\ge1}\frac1r
 \sum_{2\le n_1,\ldots,n_r<2H}
 (-1)^{r+1+v_5(d)}
       N_+(n_1,\dots,n_r)\,\log d\, W(d/Z)
       \prod_{\nu=1}^r\chi(n_\nu/H)
 +O_A(Z^{-A}).}                                                   \tag{1}
\]
Every summand without its displayed sign is nonnegative. The inner sum needs only actual form representations through \(2H\), factoring out 5 by repeated division. The support implies
\[
 \frac{\log Z-c}{\log(2H)}<r<\frac{\log Z}{\log 2}.
\]
When \(H\) is a fixed power of \(\log Z\), even the shortest contributing word has length \(\gg\log Z/\log\log Z\). Neither a word with one large prime nor a word with two large primes supplies the reading. This is a changed observable for the same coupled sum, up to the stated error. It does not estimate the imbalance of the two signs.

## Proof

Use \(D(s)=1-5^{1-s}\), whose simple zero at 1 makes \(D F_i\) entire. The proof of Stationary requires the entire functions \(D F_i\) and \(-(D F_i)'\) after algebraic cancellation. Indeed replacing \(\Lambda_i\) by the logarithmic derivative of \(D F_i\) first subtracts the same dyadic-type correction from the two rows, now \(\mathbf1_{n=5^j,\,j\ge1}5^j\log5\). The modified terms have size \(O(e^t)\) in the compact log window at scale \(e^t\). The full multiplier of the first comparison is \(-(D F_i)'\) and that of the cropped term uses \(D F_i\), so the simple zero suffices. On the line \(-B\) the multiplier and its derivative cost \(O(5^B)\), still absorbed. In the norm at 4 the new upper bound is \(\zeta(4)^2(1+5/5^4)-1<1/2\). Therefore the same proof gives (1) of Stationary with
\[
 b_i(n)=\chi(n/H)\big(a_i(n)-5a_i(n/5)\big).
\]
At 5 both rows have Euler factor \((1-T^2)^{-1}\). This follows either from the inert Euler table or from anisotropy of the discriminant \(-23\bmod 5=2\): a represented multiple of 5 forces both coordinates divisible by 5 in either form. Dividing by 5 in each coordinate proves invariance under removing \(5^2\). Thus for \(n=5^jm\)
\[
 b_i(n)=\chi(n/H)(-1)^j 5^{j\bmod2} a_i(m).
\]
This is why the sign from 5 depends only on the valuation of the whole product.

Let \(\omega=e^{2\pi i/3}\). The three raw choice counts at m are \(A(m)/2,B(m)/2,B(m)/2\) using the representation notation in Long. Simultaneous negation has no fixed point at a positive norm. The total count is \(a_0(m)\), and the two nontrivial character sums are both \(a_1(m)\) since \(\omega+\omega^2=-1\). For any word the two nontrivial label populations have equal cardinality by reversing every nonzero color. Therefore
\[
 3N_+(n_1,\dots,n_r)=
 \prod_{\nu=1}^r5^{v_5(n_\nu)\bmod 2}
   \left(\prod_\nu a_0(m_\nu)-\prod_\nu a_1(m_\nu)\right).
\]
There is only one overall factor 3, irrespective of the length.

Finally \(B_i(s)=1+\sum_{2\le n<2H} b_i(n)n^{-s}\). Expand \(\log(1+y)=\sum_{r\ge1}(-1)^{r+1}y^r/r\) on an absolute line and take the negative s derivative. Equivalently this is a coefficientwise finite identity because each nonunit slot is at least 2. The factor is \(\log d/r\), with ordered slots and repetitions allowed. Substituting the color equality and the 5-sign formula proves (1).

[VerifyWords.py](VerifyWords.py) checks the finite color and coefficient calculation through [50,000 products](Words.json) with a hard cutoff at slot 63 for the algebra alone. It uses \(\Omega\) in place of the logarithm as an exactly computable additive derivation. This does not test the contour error for smooth W.
