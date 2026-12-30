# Integral quadratic selectors at the Taylor labels

**Written theorem.** Put \(K=k+1\), \(X_m(j)=(-1/m)^j\) for \(1\le m\le K,\ 0\le j<K\). These are the entries of the actual [Recovery.table](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryMatrix.lean#L16). There are homogeneous quadratics \(P_i\) with **integer** coefficients such that
\[
P_i(X(j))=\mathbf1_{i=j},\qquad
\log(1+\|P_i\|_1)=O(K\log(K+1)).
\]
Here \(\|P\|_1\) sums the absolute values of its monomial coefficients. For \(k\ge2\), no integral affine-linear reader can select zero. The maximum order of coefficient growth is sharp up to constants in the logarithm even among arbitrary-degree polynomials. This is a finite decoding statement on the **individual labels**. It does not extend the nonlinear readers to mixed data vectors.

## Proof by local choices of reciprocal nodes

Products \(X_a(j)X_b(j)\) are exactly \((1/(ab))^j\). Write \(v_m=((1/m)^j)_{0\le j<K}\). We show the integer span of \(v_m\) for \(m=ab,\ a,b\le K\) contains \(\mathbb Z^K\).

On any \(K\) distinct such indices \(S\), the coefficient of \(v_m\) in the representation of the coordinate vector \(e_i\) is \([z^i]\) of
\[
L_m(z)=\frac{m^{K-1}\prod_{b\in S\setminus\{m\}}(bz-1)}
                 {\prod_{b\in S\setminus\{m\}}(b-m)}.
\]
Evaluation at \(1/b\) proves the formula. Hence it suffices at a prime \(p\) to choose \(S\) satisfying
\[
\sum_{b\ne m} v_p(b-m)\le(K-1)v_p(m)\quad(m\in S). \tag{1}
\]
Here \(v_p\) denotes the exponent of the prime in an integer. For \(p>K\) take \(S=[1,K]\).

For \(p\le K\) let \(J\) be largest with \(p^J\le K\). At each level \(0\le h<J\), take
\[
m=p^h b,\qquad 1\le b<p^{h+1},\quad p\nmid b.
\]
These levels have \(p^J-1\) members altogether. At level \(J\) take \(K-p^J+1\) distinct numbers \(p^J b\) with \(1\le b\le K,\ p\nmid b\). There are enough because \(\lfloor K/p\rfloor\le p^J-1\). All indices are products of two permitted indices.

For \(m\) at level \(h\), a different level \(l\) contributes \(\min(h,l)\) per member. Relative to the baseline \(h\) per member the earlier levels save
\[
\sum_{l<h}(h-l)(p-1)p^l=\sum_{t=1}^h(p^t-1).
\]
At the same level the extra cost is \(\sum_{b'\ne b}v_p(b-b')\). For the full set of units \(1\le b'<p^{h+1}\) this is exactly \(\sum_{u=1}^h (p^{h+1-u}-1)\) by counting those congruent to \(b\) modulo \(p^u\), excluding \(b\) itself. A subset costs no more. Thus (1) holds, with equality on every full level.

To combine the local representations, start with \(S=[1,K]\). Its common denominator divides \(k!\). Include one more stencil above for each \(p\le K\), clearing each with its own least common denominator, which avoids \(p\) by (1). The gcd of the finitely many clearing denominators including \(k!\) is one. Bézout combines their integral representations to give \(e_i\) exactly. This proves existence without estimating the potentially very large Bézout coefficients.

## Keeping the height small

Use the original \(K\) vectors \(v_1,\ldots,v_K\) as a basis. Their inverse matrix \(B\) has entries of absolute value at most \(K^{K-1}(K+1)!\) by the displayed formula, with denominators dividing \(k!\). For any extra index \(m\le K^2\), \(k!m^k v_m\) belongs to the integer span of the basis since \(k!m^k Bv_m\) is integral. Reduce the coefficient of every extra \(v_m\) in the exact representation modulo \(k!m^k\), absorbing the difference into the original basis. There are at most \(K^2\) extra vectors. The residual basis coefficients are integral and bounded by
\[
K\max|B_{ab}|\left(1+K^2k!K^{2k}\right),
\]
since all entries of \(v_m\) are at most one. Replacing each \(v_{ab}\) by \(X_aX_b\) gives the stated height.

For the affine obstruction when \(k\ge2\), pair the Taylor-index vector with coefficients of
\[
Q(t)=(t-1)\prod_{2\mid m,\ 1\le m\le K}(mt+1).
\]
Its degree is \(1+\lfloor K/2\rfloor\le k\). The constant observation gives \(Q(1)=0\). Every even \(m\) gives \(Q(-1/m)=0\), and each odd \(m\) gives a rational with even numerator and odd denominator. Their integer span cannot give the value \(Q(0)=-1\) required by \(e_0\).

## A degree-independent obstruction at the actual tolerance

Every monomial in the Taylor coordinates is \(y^j\) for some \(y=\pm1/m\) with \(m\ge1\) integral, including the constant \(y=1\). For \(0\le L\le k/2\) test the index vector against coefficients of
\[
Q_L(y)=y^{k-2L}\prod_{h=1}^L(1-h^2y^2),\qquad
B_L=\prod_{h=1}^L(1+h^2).
\]
The coefficient sum in absolute value is \(B_L\). The test vanishes for \(m\le L\) and otherwise has magnitude at most \((L+1)^{-k+2L}\). For exact recovery of index \(k\), it reads \((-1)^L(L!)^2\). Thus every such polynomial, in any degree, has coefficient norm at least \((L!)^2(L+1)^{k-2L}\). Taking \(L=\lfloor k/2\rfloor\) gives the logarithmic order claimed above.

Now fix the actual [binary split](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean#L21) at width \(w\), so \(K=2^{\lfloor w/2\rfloor}\). All word entries of the encoded labels are signs. Freeze words at one encoded value, fix the second and fourth labels equal, set the third Taylor index to \(k-2L\), and vary the first index \(j\). The crossing target becomes \(e_{k-2L}\). These fixed inputs have all coordinates bounded by one. Every monomial on the four inputs now equals a scalar of magnitude at most one times a permitted \(y^j\). Suppose the polynomial \(P\) satisfies the actual modular error test on this split, with \(M=2^{Aw}>1\),
\[
|P_j-\mathbf1_{j=k-2L}-M z_j|\le M^{-1},\qquad z_j\in\mathbb Z .
\]
Pairing with \(Q_L\), whose lowest nonzero coefficient is one, reads an integer congruent to one modulo \(M\), up to error \(B_L/M\). Consequently
\[
\boxed{\ \|P\|_1\ \ge\ (1-B_L/M)(L+1)^{k-2L}.\ }
\]
For fixed \(A>0\) choose \(L=\lfloor Aw/(4\log_2(w+2))\rfloor\) for sufficiently large \(w\). Then \(\log_2 B_L\le L\log_2(1+L^2)\le (1/2+o(1))Aw\). The logarithm of the height is at least \(k(\log_2 w-\log_2\log_2 w-O_A(1))\) in base two. Even \(L=1\) gives exponential growth in \(k\).

This obstruction applies to **expanded** coefficients in the actual joint input variables. It also bounds sums of products of affine quaternion factors with small total product of coefficient norms by submultiplicativity of the Hamilton coordinate one-norm. A circuit with repeated squaring may have much larger expanded height than its written constants. More importantly the competitors in Fit receive the original labels and may use arbitrary admissible local tables. Their definition does not require any such polynomial factorization through the input columns. The estimate is a limitation on that proposed interface.

## Sharp threshold for a family of splits

There is a useful equivalence for a variable binary split. Assume \(K=k+1\) is a power of two and \(K\,2^\ell=2^w\), with all binary words and all Taylor indices available. Fix any integer \(A\ge1\). The following three properties are equivalent as \(w\to\infty\) through the given family.

1. \(k\log(k+1)=O(w)\).
2. Exact crossing has a coordinate polynomial of degree at most two per input, denominator \(4^\ell\), and coefficient one-norm \(2^{O(w)}\) or less.
3. The modular crossing test with modulus \(2^{Aw}\) and tolerance \(2^{-Aw}\) has a coordinate polynomial of **any** degree and coefficient one-norm \(2^{O(w)}\) or less.

For 1 to 2, apply the quadratic construction and [binary word calculation](RawLabels.md). Each word equality has coefficient one-norm one. Its lift uses at most \(K\) choices of a common selector, each applied twice. The four-input coefficient sum is at most \(K^2(\max_i\|P_i\|_1)^4\). There are at most exponentially many input variables and the total degree is at most eight, so even the expanded term count is \(2^{O(w)}\). The denominator also divides the actual dyadic denominator. This statement does not prescribe a specific leading constant in the exponential coefficient budget.

Property 2 implies 3 with zero error. For 3 to 1 use the preceding \(L=\lfloor Aw/(4\log_2(w+2))\rfloor\). If \(k<2L\) then already \(k=O_A(w/\log w)\). Otherwise the lower bound forces \((k-2L)\log(L+1)=O(w)\), giving the same conclusion, and hence 1. This extends the [earlier selected-reader threshold](Readers.md) to the arbitrary-degree modular observation model under the stated coefficient norm. For the published half split property 1 fails, regardless of the degree allowed.
