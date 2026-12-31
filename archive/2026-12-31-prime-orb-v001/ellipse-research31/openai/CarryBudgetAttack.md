# Attempt to break the final carry budget at discriminant −23

**Verdict.** I found counterexamples to two tempting simplifications, and none to the actual archimedean bound of [OpenAI §14.4, pp. 93–94](Paper.pdf#page=93) or the different accumulator schedule in [the pinned Lean source](pin/DigitSum/Estimates.lean). This is a written check of the quantitative step given the digit width hypotheses. It does not verify the full construction of digit circuits, tag transfer or the tensor functionals.

The largest quantitative loss can be real for a full width box. In degree six the log cardinality has leading coefficient six times its log radius, even when the terminal residue is prescribed and the normalized rotations are subsequently tested. In contrast, fixing the entire accumulator leaves at most \(3^6\) carries for the paper's rounding convention, and this second bound is attained for the selected generators at every positive depth. Neither assertion assumes that actual digit circuits realize the whole box.

## 1. Concrete constants and units

Use [DigitCase.py](DigitCase.py) and [FieldCosts.py](FieldCosts.py). The ordered-root basis is \(E=(1,x,x^2,y,xy,x^2y)\), where \(x,y,z=-x-y\) are the roots of \(T^3-T-1\). The prime is \(q=1,538,701\) and the generator is \(\alpha=10+x+\omega=12+2x-y+3x^2y\) with \(2\omega=1+(x-y)(x-z)(y-z)\). In particular \(c=\log q/6\) is approximately 2.374408. Write \(B_j=q^{j/6}\), \(\rho\) for the positive real root and \(t=\log\rho\). The other two roots have modulus \(\rho^{-1/2}\). Signs and complex phases cannot increase the triangle-inequality bounds below. An automorphism permutes the six embeddings, so its operator norm in the maximum archimedean absolute value is one. The coordinate matrix need not preserve a coordinate cube.

Both x and y are integral units. On representatives of the three complex pairs their logarithms, in a suitable order, are \(t(1,-1/2,-1/2)\) and \(t(-1/2,1,-1/2)\). Take a nearest translate by this lattice of the vector of log absolute values of \(\alpha^j\) minus \(cj\) in each coordinate. The vector has sum zero by the norm. For each of the three shortest lattice directions \(v_i=t(e_i-\frac12\sum_{k\ne i}e_k)\) comparison with the two neighboring translates gives \(2|\langle r,v_i\rangle|\le\|v_i\|^2\). Thus \(|r_i|\le t/2\) in every coordinate. This gives generators
\[
 \beta_j=\alpha^j x^{u_j}y^{v_j},\qquad
 B_j/\sqrt\rho\le|\sigma\beta_j|\le B_j\sqrt\rho .
\]
The two units suffice even without proving that they generate the full unit group. At \(j=1\) the selected generator already fits. For instance \(1.324<\rho<1.325\), \(10.74<q^{1/6}<10.75\), and the bounds \(9.83<|\sigma\alpha|<12.2\) follow from \(\Re\omega=1/2\), \(|\Im\omega|=\sqrt{23}/2\) and \(|\Im x|<0.57\) for the complex roots. Thus we may keep \(\beta_1=\alpha\).

Round the coordinates of \(X/\beta_j\) to nearest integers, ties downward, and subtract the corresponding multiple of \(\beta_j\). Translation equivariance makes this a section. The normalized lift belongs to the half-open cube \((-1/2,1/2]^6\) in E-coordinates. The archimedean radius of this cube is at most
\[
 R_0=\frac12\max_{u,v}(1+u+u^2)(1+v)<4,
 \qquad (u,v)\in\{(\rho,\rho^{-1/2}),(\rho^{-1/2},\rho),(\rho^{-1/2},\rho^{-1/2})\}.
\]
Hence \(Q.C=\log5\) suffices for all three inequalities in [Primes/Digit/Defs.lean](pin/Primes/Digit/Defs.lean#L41) for this explicit choice of representatives. This is a valid choice of constant for the concrete data, not an assertion that the general existence proof chooses the same section.

These estimates use the integral basis of the **full** ring. Indeed the quadratic step over \(\mathbb Z[x]\) has polynomial \(Y^2+xY+x^2-1\) of discriminant \(4-3x^2\), of norm \(-23\). The resulting basis discriminant is \(-23^3\), the field discriminant by the unramified cubic tower over \(\mathbb Q(\sqrt{-23})\). For any \(a\in K\) with all conjugates bounded by R its coordinate sup norm is \(<2.3R\) for \(R>0\). To see this, the trace-dual basis is
\[
 ( -z(x^2-1), -zx, -z, x^2-1, x, 1 ) / ((x-y)(x-z)(y-z)).
\]
It is verified in the multiplication table by trace pairings. The numerator has every absolute value at most \(\rho^2\) since \(x^2-1=1/x\). Thus \(6\rho^2/\sqrt{23}<2.3\) suffices. A fixed change of basis changes constants only. Rounding in a new, increasingly sheared basis at each depth need not have a uniform bound and is not prescribed.

## 2. Uniform final carry bound, including worst-case alignment

For \(A=\lfloor\sqrt{\log m}\rfloor,\ N=\lfloor m^{1+2\xi}\rfloor\), [pp. 87–90, (13.1), (14.4)–(14.5)](Paper.pdf#page=87) have \(w=y-\sum_{j=m}^{N-1}z_j,\ y=Y_0+\beta_mY_1,\ C=(w-U_1-U_2-U_3)/\beta_N\). One entry of each share is an integral section modulo the same ideal. For any embedding, independently of the labels,
\[
 |\sigma C|\le \sqrt\rho\,|\sigma w|/B_N +3 R_0,\qquad
 |\sigma y|\le5B_m(1+\sqrt\rho B_A).
\]
Here the three lifts have already been divided by the very same \(\beta_N\); no independent unit loss is needed for those terms. This is valid even for adversarial phases in all sums.

Set \(L_*=\lceil\exp((\log\log m)^2)\rceil\). The three seed indices are \(m,\lceil N/2\rceil,N-L_*\). Their overheads above \(cj_i\) can be taken to be \(H_1=O(m(1+\log m)^D), H_2=O((1+\log m)^D), H_3=O((1+\log\log m)^{2D})\) for some fixed D. The last uses \(\log R=20\log(L_*+\log m)\), not \(\log m\). Each copied digit has multiplier \(\beta_j/\beta_{j_i}\) integral by ideal divisibility and of size at most \(\rho e^{c(j-j_i)}\). This direct ratio is used once. Multiplying independent worst-case constants recursively for each digit would spoil the estimate. Even a recursive product of the exact ratios telescopes.

Summing geometric series with \(r=N-j\) gives
\[
 \frac{|\sigma w|}{B_N}\le
 5e^{-c(N-m)}(1+\sqrt\rho B_A)
 +\frac{\rho}{1-e^{-c}}\left(e^{H_1-cN/2}+e^{H_2-cL_*}+e^{H_3-c}\right).
\]
No cancellation, averaging in lanes, or uniform distribution of residues enters. For fixed \(\xi>0\), the first two block terms and the y term tend to zero. The last yields log width \(O((1+\log\log m)^{2D}+1)=o(A)\). Here \(L_*\) dominates every fixed power of \(\log m\) but is smaller than every positive power of m. All these claims are eventual and not uniform as \(\xi\downarrow0\).

For \(h\ge0\), reduction modulo the **rational integer** \(M=\lfloor 2e^h\rfloor+1\) injects the width-h box into \(\mathcal O_K/M\mathcal O_K\). A nonzero difference divisible by M would have absolute norm at least \(M^6>(2e^h)^6\). Hence \(\log|\mathcal C|\le6(h+\log3)\), without any coordinate-factor assumption. This is the proof in [Primes/Digit/Box.lean](pin/Primes/Digit/Box.lean#L59). The common alphabet for n entries has at most \(|\mathcal C|^n\) values, so [p. 91, (14.6)](Paper.pdf#page=91) charges one \(\log|\mathcal C|\) after normalization by n. The additional precision losses are \(O(Nm^{-50}+N^{-9}+L_*^{-9})\). The paper's separate remark about arbitrary \(A=o(\log m)\) on p. 94 preserves the displayed **absolute error**, which is not necessarily negligible relative to a smaller A.

## 3. Attack on the high-digit overhead

A bound \(cj+O((\log m)^D)\) for the **final** high digits would not suffice. The theorem needs \(cj+O((1+\log R)^D)\) uniformly including \(j=N-1\), as in [Definition 13.1](Paper.pdf#page=88). This is precisely where the compensation at [§20.4, pp. 133–134](Paper.pdf#page=133) matters.

With \(k=\lceil m(\log m)^3\rceil,\ r_0=\lfloor m^\xi\rfloor,\ \gamma=\beta_{r_0},\ \eta=cr_0\), each correction has \(d_e\le2k,\ r_0d_e=o(N)\), so \(\beta_j/\gamma^{d_e}\) is integral for the high block. Independent balancing introduces at most \((d_e+1)t/2\) error in its log width. If the path has at least m pad letters among the scaled letters, at most \(d_e-m\) of them can cost \(\eta+O(1)\). Even summing absolute values of all terms gives an upper bound on the correction relative to \(e^{cj}\) of
\[
 \exp(-m\eta+O(k(1+\log m)^D+(\log m)^2))=o(1).
\]
This follows because \(m^\xi\) beats every fixed power of \(\log m\). The \(\exp(O((\log m)^2))\) count here is per output lane, as one permutation selects just one input lane at a given assignment. Independent splits of zero are allowed to produce nonzero children; the propagated nonnegative width bound in the paper charges those children. The argument requires a uniform path bound even on such paths. The initial bootstrap is consistent since \(k\eta+k(1+\log m)^D=o(m^4)\). Only the seed bound in terms of R survives. The estimate passes this arithmetic test assuming the stated combinatorial path and fan-split bounds. I did not independently reconstruct every path of the circuit.

## 4. The pinned Lean route and a finite-scale limitation

[Comparison/DigitIndex.lean](pin/Comparison/DigitIndex.lean#L18) uses \(N=mb^2,\ m=b^J\) with fixed J. [DigitSum/Estimates.lean](pin/DigitSum/Estimates.lean#L34) uses every digit, not three blocks. With \(s=(\log m)^{1/4},\ r=N-j\), the accumulator width at j is \(cN+s+2/(r+1)\). The log width of the added digit is eventually at most \(cN+s-2\log r\). For low digits \(r\ge N/2\) absorbs every fixed \(m(\log m)^D\). For high digits the requirement is
\[
 (20\log(r+\log m))^D+2\log r\le cr+s .
\]
When \(r\le\log m\), s dominates the left side uniformly. When \(r>\log m\), \(cr\) dominates \((20\log(2r))^D+2\log r\) uniformly. Hence the new radius is at most \(1+r^{-2}\) times the previous radius. Its log increment is at most \(r^{-2}\le2/r-2/(r+1)\), including the final step \(r=1\). [Successor.lean](pin/DigitSum/Successor.lean) uses this estimate in the width field.

At depth N the log width of w is \(cN+s+2\). [Carry.lean](pin/DigitSum/Carry.lean#L77) bounds the sum of lifted shares by \(cN+Q.C+\log3\), subtracts at cost \(\log2\), and divides at cost \(-cN+Q.C\), using [Basic.lean](pin/Primes/Digit/Basic.lean#L109). The resulting bound \(s+2+2Q.C+\log3+\log2\) is safe. With \(Q.C=\log5\), the log-cardinality charge is at most \(6s+48.656\). The coefficient of A in the manuscript gain at \(v=1/100\) and this q is \(\Delta\log q/100\simeq0.00386478434\). Comparing just the leading terms \(6s\) and \(0.00386478434\sqrt{\log m}\) already pushes the crossover to \(\log m\) around \(5.81\cdot10^{12}\). This is not an effective success threshold. The proof uses eventual estimates and further constants, and these upper bounds need not describe the realized cost.

## 5. Sharp tests on the alphabet and on rotation

**Fixed accumulator.** For fixed w, each carry coordinate belongs to a translate of a half-open interval of length three. Thus at most \(3^6=729\) values occur with the stipulated rounding. At \(w=0\), for each \(v\in\{-1,0,1\}^6\) in E-coordinates take
\[
 U_1=U_2=\operatorname{round}_E(\beta_N v/3),\qquad U_3=\beta_Nv-2U_1.
\]
Each coordinate rounding error is at most \(1/3\) since the numerator is integral. For \(N\ge2\), \(|\sigma\beta_N|>99\) at every embedding. The coordinate error in \(U_1/\beta_N-v/3\) is at most \(2.3(2R_0/3)/99<1/12\), using the trace-dual bound. Twice this error is still below \(1/6\). Thus all three normalized vectors are strictly inside the rounding cube. They are the prescribed representatives of their residues, their sum is zero modulo \(\beta_N\), and the carry is \(-v\). For \(N=1\) the exact checker verifies every triple. This yields the sharp count at zero. It is a conditional alphabet bound only. One cannot apply it uniformly across all w by simply forgetting w.

**Fixed residue only.** For the terminal width in the pinned schedule, put \(T=e^{s+2}\). For any residue a, the coset modulo \(\beta_N\) has covolume \(q^N23^{3/2}/8\) in the three complex embeddings. The centered fundamental cell has radius below \(5B_N\) in each complex coordinate. Translating the cells of all points of this coset inside the product of three discs of radius \(TB_N\) sandwiches their union between the corresponding radii \((T-5)B_N,(T+5)B_N\). Thus every a has
\[
 \frac{8\pi^3}{23^{3/2}}e^{6s+12}(1+O(e^{-s}))
\]
possible w under the width constraint alone. Fixing the same share residues for all of them gives distinct carries. This explains the leading factor six without a basis-condition-number penalty.

For two such w, write their nonzero difference as \(\beta_N u\). Then \(|Nu|\le(2\sqrt\rho T)^6<\min(q^N,m)\) eventually. A nonidentity automorphism h moves the prime above q because q is completely split. Consequently \(h(\beta_N)\) is a unit modulo the original digit ideal power, and \(h(w)\) and \(h(w')\) remain distinct modulo \(\beta_N\). They also remain distinct at every prime above \(p>m>q\), by the same norm argument. For \(h=1\) the first assertion is false by construction. This is why rotation of the lift cannot be implemented by a map on the original residue alphabet. These estimates concern all width-admissible values. The terminal circuits might only produce a subset.

## 6. Failed simplifications and exact checks

* Replacing \(\beta_N\) by \(\alpha^N\) loses the lower bound at the smaller embeddings. In fact \(\min_\sigma\log|\sigma\alpha|\simeq2.303328<c\). Let w range over \(0,\ldots,\lfloor B_{N-1}\rfloor\), and use the rounded section for the raw generator. At the smallest embedding two equal carries force \(|w-w'|\le6R_0\min|\sigma\alpha|^N\). This allows at most that many plus one consecutive integers per carry. The resulting log alphabet grows at least \((c-\min\log|\sigma\alpha|)N-O(1)\) in this artificial width-only model. The raw powers do not meet the actual balanced-generator hypothesis.
* Even with balanced generators, **ordinary rational least residues** as share lifts are unsafe. Vary \(w=tx\) for integral \(0\le t\le B_{N-1}\), take the first share to be its least rational residue and the others zero. Equal carries imply \((t-t')x\) is rational, hence \(t=t'\). This also gives exponentially many possible carries in the width-only model. The paper explicitly requires bounded lifts, and the pinned record requires width_rep.
* The balanced generators need not multiply coherently. At depth two DigitCase selects \(\beta_2=\alpha^2/x\). Exact ideal divisibility, the two-sided archimedean bounds and using actual quotients are sufficient. Rotating an arbitrary coordinate box can enlarge it, but rotating a maximum-over-embeddings width box does not.

[CarryBudgetTest.py](CarryBudgetTest.py) uses DigitCase to select exponents numerically, then checks the resulting algebraic identities, divisions and rounding over integers by multiplying the other five conjugates. [CarryBudgetResult.json](CarryBudgetResult.json) records all 729 carries at each of depths 1,2,4,8 and a nonzero difference distinguished by all five nonidentity rotations at depths 1,2,5,10,100. With \(w=\lfloor B_{N-1}\rfloor\) and one nonzero share, at \(N=1000\) the largest absolute carry coordinate is 249738916167721282713137901820 for raw powers and 0 with the selected balanced generator. These are stress tests, not computations at an admissible asymptotic scale.

The eight pin files used in the check match the supplied PinTree.json blobs. The earlier Night search on DigitSum carryWidth showed no direct preview. The matrix text search on DigitSum returned unrelated hits. This review uses the pinned source directly. No build, graph certification or registry action was performed.
