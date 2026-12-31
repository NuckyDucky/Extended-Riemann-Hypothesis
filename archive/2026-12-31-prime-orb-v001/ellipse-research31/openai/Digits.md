# Why the cubic residue field does not multiply the digit cost

Source reading of [OpenAI's paper](Paper.pdf), especially pp. 78–142, and the original Lean sources listed below. This is an independent analysis of the supplied argument, not a theorem replay. I use the paper's \(K\) for the Galois top field. For the splitting field of \(X^3-X-1\) it has degree six, with quadratic subfield \(\mathbb Q(\sqrt{-23})\). The cubic polynomial has no rational root and has nonsquare discriminant \(-23\), so its transitive Galois group is \(S_3\). The number −23 identifies the cubic polynomial discriminant and quadratic subfield, not the discriminant of the sextic field.

**The cost-bearing distinction.** At a turn prime the authors keep the full \(\mathbb F_{p^3}\) for the *test*. They do not encode one of its elements using three \(\mathbb F_p\) labels. A single automorphism chosen before the reduction replaces the need to iterate Frobenius three times. The paid *digit* is instead in \(\mathbb F_q\) at a separate, principal, completely split place. Its normalized archimedean cost is \((\log q)/6\) per digit. The construction of the geometric lower bound works for every admissible field and every allowed reduction map. It has no special S₃ discount. The genuine arithmetic specialization is how many places receive the certificate and how much weight each has.

## 1. Three different primes and two different primes above a turn

| Symbol | Field or ring | Operation | Why it has this cost |
|---|---|---|---|
| \(p\) in the excess test | \(\mathcal O_K/\mathfrak p_v\), here \(\mathbb F_{p^3}\) at a turn | Reduce \(h(x)\), then the p-power read returns \(x\bmod v\) | One p-th power, pressure weighted by local degree divided by 6 |
| Fixed \(q\) | \(\mathcal O_K/(\alpha^j)\simeq\mathbb Z/q^j\mathbb Z\), \(J\) over \(\mathbb F_q\) | Independent q-ary labels, carries and filtered powers \(m=q^u\) or \(q\) | One residue digit has q values. \((\alpha)\) has ideal norm q. |
| Growing \(\ell\) in §12.3 | \(\mathbb F_\ell\) at a completely split prime | Distinguish the catalyst's entire finite box before interpolation in characteristic zero | The catalyst is recovered. Its baseline cancels, and interpolation is shared across \(m^3\) copies. |

Here \(\ell\) is unrelated to the tag dilation \(l\in L^\circ\). The paper also uses a variable p in the later *split* batches, where Frobenius is the identity.

For a turn, arithmetic Frobenius has order 3, the two places over p have residue degree 3, and the decomposition subgroup is \(A_3\). The two Frobenius elements are opposite 3-cycles, since conjugation by a transposition inverts a 3-cycle. For a fixed \(h\) of order 3 **exactly one** of the two places has \(\operatorname{Frob}_v=h^{-1}\). At it
\[
 (h x)^p\bmod v=(h^{-1}h)x\bmod v=x\bmod v .
\]
The algebraic action of h on the residue field there is the p²-power map. Its implementation is the conjugation of the integral signal before reduction; it does not require a second charged p-th power in the spectral test. At the other place the same h gives \((hx)^p=h^2x\bmod v\) in general. Using both places for the same h would double count. Even though both 3-cycles belong to one conjugacy class, one cannot exchange them at a fixed place.

Equation (3.3), pp. 20–21, already prices this correctly.

| Class in \(S_3\) | Places above p | Degree per place | Places for one prescribed inverse | Total weight there | Class density × weight |
|---|---:|---:|---:|---:|---:|
| Identity | 6 | 1 | 6 | 1 | \(1/6\) |
| Swap | 3 | 2 | 1 | \(1/3\) | \(1/6\) |
| Turn | 2 | 3 | 1 | \(1/2\) | \(1/6\) |

The prime weight includes \(d_p\log p=(p-1)\log p/p^2\) in **all** rows. For turns the selected place contributes half this amount. The d in the denominator of the mean is the top degree 6; using the quadratic subfield degree 2 instead would change the problem. The ramified prime 23 is excluded by the unramified test. None of this says a raw cubic residue has only \(\log p\) information. The argument never has to buy a free-standing cubic residue alphabet for every counted prime.

**Simple check.** In \(\mathbb F_2[t]/(t^3+t+1)\), the p-power orbit is \(t,t^2,t^2+t,t\). Applying h as the inverse of that cycle gives \((h x)^2=x\) for all eight elements, whereas \(x^2=x\) fails. The [finite checker](DigitCheck.py) also tests the opposite mistake at a split prime. At 59 the roots are \(4,13,42\); evaluation of \(x-4\) at the first ordered root vanishes, while cycling to the second gives 9. Thus conjugation of an arbitrary element **after forgetting its lift** is not an operation on the same fixed split quotient. Neither small example asserts the size or principality requirements of the actual construction.

## 2. Where h acts, and where it must stay out

* **Definition 5.3 and Lemma 12.2.** A test is for every qualifying p, place v, dilation and virtual algebra, with \(h\) fixed. At a horizontal target \(\sigma\) rescale momenta by \(1/\sigma\), choose one \(l\) with \(p\sigma/l\) in the prescribed tolerance, and keep that choice throughout. A residue function held on a polytope can be lifted using a common section. For a low signal \(x_i\), the congruence above gives tag one for \(h(x_i)\) at the rescaled sensor profile \(\max_a W_a(ps)/p\). There is no \(p^3s\) here. Theorem 10.1 is the transfer to simultaneous certificates. One cannot choose a favorable algebra for each output.
* **§12.2.** The actual high sensor on a lane is \(w=h(y)\). Because all embeddings are included in the width, h permutes them without enlarging the maximum. The original prime-excess batch gets the tag-m gain at the specified places. Later batches use that same rule plus a disjoint rule with *completely split* primes for the earlier reads of w, using \(w^p=w\) after reduction. Both weighted means are \(1/6\). The later scales are chosen successively at fixed m; no quantitative Chebotarev rate uniform in all those choices is needed.
* **§12.3.** The growing split prime has \(m^2\le\log\ell\le2m^2\). A nonzero difference in the integral-coordinate box of radius \(e^{C_1m}\) has absolute norm at most \((C_K e^{C_1m})^6<\ell\), so reduction is injective there. The independent box signal is recovered as a catalyst. A shared interpolation index costs \(O(m)\) once for \(m^3\) copies, and the enlarged box contributes \(O(e^{-m})\) after subtracting the catalyst. Vandermonde extraction in characteristic zero recovers exact w and hence exact y because h is bijective. Cost per output is \(O(m^{-2})\). Only **then** reduce tensor coefficients at \((\alpha)\). Exact basis labels of y remain distinct even if their residues coincide. Low copies instead use the actual q-residues. Equating these two sorts of labels destroys the final read.
* **§14.1.** The shares are chosen modulo \(\alpha^N\) and lifted. A separate integral carry makes the relation exact, so that one may conjugate it before reduction at v. This is precisely where treating h as an endomorphism of the q-digit ring would fail.
* **§§17–18.** For the low-digit tag one evaluates at \(\alpha\), acts by h on the full result including coefficients, then reduces at v. The depth calculation instead works with leading signals modulo q, untouched by h. In particular one may not substitute \(\alpha\) unchanged into the conjugated polynomial in general.
* **§§20.5–20.7.** Apply h to every integral input of the high-digit tag argument and reduce at v. Since \(h(\gamma)\) generates an ideal supported above \(q\ne p\), it is a unit there. For the free correction go back to the original integral inputs modulo \(\alpha^N\) with no h and no division by \(\gamma\). These are two evaluations of one construction.


## 3. The controller gives a geometric gain after charging for the controller

The permutation is a fresh label in the **entire symmetric group on n lanes**. It is independent of the q-ary vector Y. Neither its distribution nor its action comes from the six-element Galois group. Reveal \(b=\pi Y\), with \(b_{\pi i}=Y_i\), at \(V=(-1,1)\). In Theorem 16.1 the quantity \(C_n\) subtracts both the original \(W(K_1)n\log q\) and the controller \(W(S)\log(n!)\) from J after the reveal. With the specified support hypotheses on \(K_0\subset K_1\) the result is
\[
 \lim_{n\to\infty}\frac{C_n}{n\log q}
 \ge\frac12\left(\sqrt2-\frac{T+1}{\sqrt{T^2+1}}\right).
\]
Hence the loss relative to the infinite arc is at most \(1/(2T)\). There is no \(n!\) left in this increment. This is an existence argument with n chosen after the geometry. It gives no inexpensive computational algorithm for choosing n.

Here is the part of the proof a fixed known permutation would miss.

1. Glue two planes at S. Twist n copies of a two-page tensor U by the same permutation at **all** unshared sites of page two. Sum the alternatives with the permutation index retained on S. After subtracting the controller, Lemma 16.6 gives the limiting value per lane \(t(U)\), agreeing with J on each page.
2. The controlled-vector estimate of Lemma 16.4 and the wire construction of Lemma 16.7 force the two copies of the unit point to be distance two. The matrix matching realizes paired endpoint vectors \(v_c\otimes v_c\) by a block product \(AB^{\mathsf T}=v_cv_c^{\mathsf T}\). Repeated permutations in the list keep separate indices. Taking the list-length limit before the dimension limit gives \(t(E_D)=2\log D\). Lemma 16.8 constructs a CAT(0) spectral extension for each U, simultaneously preserving the pages, enforcing this wire distance and bounding U above by \(t(U)\).
3. The upper strips therefore unfold by reflection. Corollary 16.9 prices a diagonal on A and B as \(W(A\cup B')\log D\). For \(A=\{O,V\}, B=\{V\}\) this adds \(\log q\) when \(D=q\). The original already held Y at V, but did not supply the permutation there. For the actual \(K_1\) the extra sites need not lie in the strip. Equation (16.3) bounds the increment below by the difference of the two increments of the shared point \(D_*=(T-1,0)\), conditioning on \(K_1\) and on \(K_0,V\), respectively. Integrating just the arc \(-Ts\le r<-s\) gives the displayed formula. Reflecting the whole of \(K_1\) without this step would be unjustified.

## 4. The two seeds and the two meanings of power

For \(m=q^u,\ N=\lfloor m^{1+2\xi}\rfloor,\ m\le j<N\), use the balanced generators \((\beta_j)=(\alpha)^j\) of (3.10). All conjugates have absolute value comparable to \(q^{j/6}\) by the unit adjustment. There is no requirement that \(\beta_i\beta_j=\beta_{i+j}\). Complete splitting and principality give the ring model \(\mathbb Z/q^j\mathbb Z\simeq\mathcal O_K/(\alpha^j)\) since the restriction to integers has kernel \(q^j\mathbb Z\) and both rings have size \(q^j\).

Definition 13.1 fixes \(R=m^{100}\) for \(j<N/2\), \(R=(N-j+\log m)^{20}\) otherwise, and \(\tau=R^{-1/2}\). The full circuit has four bills.

* \(h(z)\) must pass tag m on the whole enlarged arc at \(s=1\).
* Initial \(J(T^*)\ge H(T)+B_{\rm low}-O(n/R)\), including the sensor allowance.
* \(z-\beta_jo\bmod\alpha^N\) must remain readable for free on F in every extension.
* Reading \(o\bmod\alpha\) on \(\tau F\) in its own context must add at least \(n(\tau\Delta\log q-O(1/R))\) to normalized J.

The width allowed beyond \(j\log q/6\) is \(m\,\mathrm{polylog}(m)\) for low j and only \(\mathrm{polylog}(R)\) for high j. This difference is why a second construction is necessary.

**Filtered multiplication (§§15–18).** The exact integral splits use fresh independent labels with a common nominal increment in H and J and small summable errors. Even a zero signal can split into nonzero pieces. In the leading layer set \(k=m\) for low j and \(k=q\) for high j. Gap split \(b=\pi Y=u+a\), put \(v_1=u\), and use
\[
 uv=\pi(Y\cdot\pi^{-1}v)-a\cdot v .
\]
At step i fan split the two pairs \((Y,\pi^{-1}v_{i-1})\), \((a,v_{i-1})\). Multiply negative-slope first packets x by positive-slope second packets y, fan split xy, and keep outputs w for which some slopes in the three bins satisfy
\[
 \left|(a_y-a_w)/(a_y-a_x)-1/i\right|\le B^{-12}.
\]
Take \(R_i=\pi\sum_{\rm I}w-\sum_{\rm II}w\). Use its up part as \(v_i\) before the last step, and the full \(R_k\) as o. The controller is available on the needed input and common holding sets below or on the axis. The filter forces the participating horizontal momenta per degree close to \(s/i\) (Lemma 18.1). This lets the two tags add as \(1+(i-1)\) and permits the convex probe estimate for depth.

The **unfiltered** multiplication identity is exact. The **filtered** power identity \(v_i^*\equiv(u^*)^i\) is in the quotient of §18.3.4, after proving the discarded terms negligible there. The actual q-residue u satisfies \(u^k=u\). For the formal representative one must use \((u^*)^k=u-(u_{\rm rem})^k\), not impose the field equation on an indeterminate. This is the q-Frobenius calculation. It is separate from the p-Frobenius tag read of §12. The secant argument cancels the common linear depth contribution before dividing by \(B^{-60}B^{-45}\), so the \(O_q(B^{-120})\) errors remain small.

**Low j.** Introduce an independent lower coefficient \(A_0\) and start with \(A_0+\lambda Y\). At evaluation \(\lambda=\alpha\), the low residue reveals just \(A_0\), recovering the allowance. For the resulting coefficients use
\[
 z=(\beta_j/\alpha^k)\sum_{e=0}^k C_e\alpha^e,\qquad o=C_k .
\]
Here \(j\ge m=k\) makes the multiplier integral. The lower coefficients supply the free correction, and the top coefficient supplies the residue read. Evaluating the low signal and conjugating its entire value is essential for the tag.

**High j.** Definition 15.3 initially has no low signals. The output is a signed sum of packets w, with some vectors permuted. Each w comes with x, y and a controlled decomposition of \(xy-w\). The horizontal fraction lies in \([1/(2q),2/q]\), the bins have length at most \(\mathrm{dist}(I_x,I_y)/q^2\), and the distinct x sectors have bounded total integral. The seed supplies the initial and residue estimates. It still needs the tag m and the free correction.


## 5. Why the high digit stays narrow

**Factorization.** In §19 time displacement per letter, \((t(D)-t(C))/n\), is a different slope from geometric \(r/s\). For commuting letters use distinct central square-zero variables in \(E=\prod_i(1+\lambda_iM_i)\). Factor \(E=\prod_{I\ {\rm decreasing}}F_I\), with the greatest interval on the left, and write \(W_I=F_I^{-1}\). At each degree subtract known products and assign each remaining block to its unique interval. Displacements add, hence slopes average with degree weights. This proves closure within an interval and the inverse uses a finite geometric series. Distinct slots permit polarization **without dividing by factorials**. Lemma 19.2 moves one selected slot to a suitable end before the cuts, giving an expression avoiding displacements on one specified side of I in that slot. It does not promise a common expression avoiding both sides in all slots.

Reset \(k=\lceil m(\log m)^3\rceil\). For an idempotent M use
\[
 P(X)=\sum_{u=k}^{2k-1}\binom{2k-1}{u}X^u(1-X)^{2k-1-u},\quad a_i=[X^i]P.
\]
The endpoint congruences modulo \(X^k\) and \((1-X)^k\) and \(P(X)+P(1-X)=1\) imply \(P^{[i]}(1)=(-1)^{i+1}a_i\) for positive Hasse orders i. Thus in (19.1)
\[
 M=\sum_{n=1}^{2k-1}a_n S_n+
 \sum_{i=k}^{2k-1}W_i\big(-a_i+(1+(-1)^i)a_i M\big).
\]
The slow sum remains but the fast sum starts at k. For \(k=2\) this is \(3S_2-2S_3+W_2(6M-3I)+2W_3\). These integer identities survive in torsion. The idempotent comes from a **bit**, not from imposing a field equation on the entire x label.

**Clock.** Localize x to \(x_+\) and expand the signed integral-basis coordinates as bits \(x_+=\sum_b c_bb\). In the test, cutting into cells by D and summing by \(\Sigma\) gives \(\Sigma D=1\). The endomorphisms \(T_b=D M_b\Sigma\) therefore multiply as the bit functions do. This gives commutativity and \(T_b^2=T_b\) without assuming arbitrary fan pieces are linear projectors. The clipped clock of §20 agrees with \(s/\ell(P)\) on anchor and output sectors. Their necessary displacement is at least \(1/(3q)\) in (20.6), whereas slow terms cover less than \(2kv_0=1/(50q)\) with \(v_0=1/(100qk)\).

Of the \(D_f=O(\log m)\) fast dyadic windows one has at least \(k/D_f\ge 2mD_c\) slots, with \(D_c=O(\log m)\) possible dyadic scales for the unspecified test dilation. Allocate 2m to each scale **before** the test. For window \([v,2v)\) and dilation range \([d_0,2d_0]\) take \(s_i=d_0v/8\). Equation (20.1) puts the scaled range \([v/4,8v]\) inside \((s_i,qs_i)\). Use independent pads A and signals
\[
 r_0=\lfloor m^\xi\rfloor,\qquad\gamma=\beta_{r_0},\qquad L_A=\gamma b+A.
\]
The residue at \(\alpha\) returns exactly A, so adding its copy pays the allowance exactly. Reuse for every occurrence of the same data. The sector bound of the seed and geometric sums over the dyadic scales keep the budget \(\ll nk m^{2\xi}\,\mathrm{polylog}(m)\le nm^{1+10\xi}\).

**Two evaluations of the expanded identity (20.2).**

* At v, after h, one can substitute \(b=L_A/\gamma-A/\gamma\) with every term conjugated and reduced. In a Keep term fewer than m slots in total took the pad, leaving at least m low signals in the actual dilation interval. The one-slot lemma and path bounds exclude outlying horizontal displacements. In the middle range the sensor supplies tag one away from the origin, and the m designated occurrences force the requisite tag. The slow terms cannot reach the endpoint. This is the test of the retained expression.
* In a Correction term at least m slots took pads. Compute the numerator circuit integrally with \(L_A,A\), let \(R_e\) sum its end cells and replace the packet by (20.3)
\[
 \beta_jw-\sum_b c_b\sum_{e\ {\rm Correction}} C_e(\beta_j/\gamma^{d_e})R_e,\qquad d_e=2mD_c.
\]
Here \(r_0d_e=o(N)\le j\) eventually, so the **whole multiplier** is integral. Each pad in place of a low signal saves \(r_0\log q/6\) up to bounded factors in log width at every embedding. At least m savings dominate the \(O(k\,\mathrm{polylog}(m))\) overhead of paths, coefficients and splits. The remaining packet cost fits the high allowance. Lemma 20.2 controls realization errors. In the free read modulo \(\alpha^N\) use the cuts in the quotient by known signals and the induced maps between levels. Lemma 20.4 confines a pad to displacement below \(v_0\), killing its assigned fast window by Lemma 19.2. This proves free readability of the correction. In this computation one neither inverts \(\gamma\) nor needs the bit identity a second time.

## 6. Assembly and the remaining price

The [sharing diagram on page 90](Digits90.png) uses three segments for geometric reasons. With \(a=m^{10}(2,-1), b=m^{10}(-3,1)\), the profile is
\[
 F=\min(s_+,(2s-a\cdot P)_+,(2s-b\cdot P)_+),\qquad
 I_F-\Delta=O(m^{-10}),\quad
 \Delta=\tfrac12(3/\sqrt{10}-2/\sqrt5).
\]
Use equalized independent lanes and fresh labels \(Y_0,Y_1\) modulo \(\alpha^m,\alpha^A\), \(A=\lfloor\sqrt{\log m}\rfloor\). Write
\[
 y=Y_0+\beta_mY_1,\quad w=y-\sum_{m\le j<N}z_j=U_1+U_2+U_3+\beta_N C .
\]
Lifting the modular shares makes C an integral final carry. This equality permits the h-test. For the J lower bound discard the final carry copy, recover \(Y_1\) from exact y, and use the free corrections to replace \(z_j\) by \(\beta_jo_j\) in the shares. At position j the three digits sum to \(C_j-o_j\bmod\alpha\). Here \(C_j\) comes from dividing the preceding remainder by \(\beta_j\), determined by the earlier data and independent of the fresh vector \(o_j\). The entries within a vector need not be independent. Lemma 14.2 charges for the perturbed read at small scale and extrapolates.

Three circuits suffice, copied independently from \(j_i=m,\lceil N/2\rceil,N-L_*\), \(L_*=\lceil\exp((\log\log m)^2)\rceil\), scaling z by the integral \(\beta_j/\beta_{j_i}\). The total digit loss is \(O(Nm^{-50}+N^{-9}+L_*^{-9})=o(1)\). Division by \(\beta_N\) damps earlier widths by \(e^{-c(N-j)}\), \(c=\log q/6\), leaving \(\log|\mathcal C|=o(A)\) for the carry alphabet. The sharing costs per lane \(NI_F\log q\) and \(N\Delta\log q\) differ by \(o(1)\). After sensor allowances the extra exact copies yield \(A\Delta\log q/100-o(A)\) per lane. This is the geometric side of the contradiction under the paper's excess hypothesis. No discount depends on the order of h.

## 7. Source trace and verification boundary

The [source checker](DigitCheck.py) and [recorded results](DigitCheck.json) cover 27 upstream Lean files in the [original comparison tree](../../../RESULTS/erh-verification-20261212/external-comparison/original/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/). I recomputed the git blob hashes against the comparison manifest and the supplied tree. All 27 agree. The paper SHA-256, revision, finite field checks and Hasse endpoint checks for \(1\le k\le32\) are in the record. These checks identify the source and exercise particular algebraic claims. I did not compile the Lean code or audit its transitive dependencies.

| Original module under ExtendedRiemannHypothesis | What to inspect |
|---|---|
| Primes/Digit/Defs, Primes/Digit/Residue | DigitPrime, reduction and digitCost using log q divided by finrank |
| Primes/FrobAPI, Activation/Low/Frob, Activation/Low/Test | IsFrob.pow_smul_sub_mem and pass, composing h with the whole-ring map then residue at v with Frobenius inverse to h |
| Activation/High/Bridge, Activation/High/Places | Separate densities for the inverse automorphism and identity |
| Comparison/CoreTest, Comparison/TagTest, Comparison/DigitCircuit | Generic field and reduction, auxiliary prime exclusion, FullDigit |
| Reflection/Mirror/Main, Reflection/Mirror/TwistMain, Reflection/Mirror/Spec | mirrorBound via unfolding and controlled vectors, eventual bound with slack \(5/T\) |
| Resonance/Integration/Digits, Resonance/Pulse | digits uses the mirror bound, pulse passes from raw seed to seed |
| Clock/Upgrade/Packet, Clock/JobTheorem, Clock/Tag/Compare, Clock/Tag/Correction, Clock/Digit | beta_tag_ne, the same integral trace for tag and peel, jobThm and digit |
| Comparison/UnboundedGain, DigitSum/UnboundedGain | hasDigitCircuits with \(q\ge10^6\), gainLowerBound via unboundedGain_of_digitCircuits |

The narrow conclusion is that **the general construction already prices the cubic case**. A fixed order-three action is free as a relabeling of exact integral data and a permutation of embeddings. The arithmetic pressure still counts only the appropriate place with its actual local weight. Neither the reflection controller nor the bit clock assumes a two-dimensional representation or a special cancellation in \(S_3\).



## 8. Attempts to break §§17–20 by moving the prime

### An actual principal split example above the cutoff

Let \(\theta^3-\theta-1=0\), choose a 3-cycle h and put
\[
 \delta=f'(\theta)(h\theta-h^2\theta),\qquad
 \alpha=12+\theta+\delta,\qquad f(X)=X^3-X-1.
\]
The Vandermonde identity gives \(\delta^2=-23\), and \(h\delta=\delta\). Taking the relative norm first over the quadratic subfield gives \((12+\delta)^3-(12+\delta)+1=889+408\delta\). Thus
\[
 N_{K/\mathbb Q}(\alpha)=889^2+23\cdot408^2=4\,618\,993=q.
\]
The [integer test](DigitMove.py) checks primality by trial division, then evaluates all three roots and lifts them to \(q^3\) by Newton steps. Since the norm is prime, \((\alpha)\) is prime of degree one. The polynomial has three distinct roots modulo q, so q splits completely. This example exceeds the explicit \(10^6\) lower bound in Clock/Digit. It tests the local maps only, without needing the asymptotic hypotheses on scale or a balanced family of generators.

At \((\alpha)\), first solve \(889+408\delta=0\), then \(\theta=-12-\delta\). The ordering comes from the definition of \(\delta\). The [results](DigitMove.json) are

| Element | Residue |
|---|---:|
| \(\delta\) | 3,543,490 |
| \(\theta,h\theta,h^2\theta\) | 1,075,491 / 392,174 / 3,151,328 |
| \(\alpha,h\alpha,h^2\alpha\) | 0 / 3,935,676 / 2,075,837 |

Consequently \(0,\alpha^3\) are indistinguishable modulo \(\alpha^3\) but their h-images differ by \(59\,580\,203\,827\,159\,087\,546\bmod q^3\) in that same split quotient. This disproves any attempt to derive \(h(x)\bmod\alpha^3\) from \(x\bmod\alpha^3\) in general. In fact \((h\alpha)\) is comaximal with \((\alpha)\), so the failure persists for every positive precision and survives every choice of balancing units.

With a bit b, pad \(A=7\), \(\gamma=\alpha\) and \(b=1\), the correct digit of \(L_A\) is 7. The conjugated one is 3,935,683. Even with uniformly random A, the pair \((A,h(L_A)\bmod\alpha)\) determines b exactly. Adding both reads to J could therefore leak a bit. For a second diagnostic take \(w=1,\ \beta_2=\alpha^2,\ R=\alpha+7,\ d_e=1\). The integral identity \(\alpha^2-\alpha R=-7\alpha\) survives conjugation. Applying h to the outside coefficients alone and keeping R unaltered instead leaves error 1,977,098 modulo q. These are counterexamples to tempting intermediate shortcuts. The next checks locate why the argument avoids each.

### Tests against the original code

1. **Could the low residual be used as a conjugated value?** In Resonance/Propagate/Low.lean the tag map is t.eval on the second component of the pair (leading, full). The peeling map in lines 123–155 computes \(r_i(x)=Q.\mathrm{red}_N(x_2-\alpha^i x_1)\). Multiplication uses
\[
 r_{1+i}(xy)=x_2r_i(y)+\alpha^i y_1r_1(x)
\]
with coefficients reduced in the same ring. Lines 166 onward propagate first the full tag, scaling by t.eval_smul, then the original residual, scaling by Q.red. A moved ideal breaks a cross-identification, but neither propagation imports one.
2. **Could h make the denominator vanish?** Clock/Upgrade/Packet.lean lines 61–66 use \(\beta_r\mid q^r\) in the integers of K. Every unital test map sending q to a nonzero element of a field therefore sends \(\beta_r\) to a nonzero element. This holds even with h folded into the map. If p were q the argument would fail. The tag test requires q_ne. At the digit place \(\gamma\) actually vanishes modulo \(\alpha\), so reducing each factor of \(\beta_j/\gamma^{d_e}\) separately would be invalid. Lines 188–242 use quotPow_mul and the integral quotient instead.
3. **Could the coefficients of the packet be left unconjugated?** The equation endpoint_identity in that file holds before mapping, with \(u\gamma^{d_e}=\beta_j\). It writes the adjusted packet as
\[
 \beta_j(w-xy)+u\sum_b c_b\big(\gamma^{d_e}b y-R_b\big).
\]
The tag branch rewrites this equality and maps the scalars using CoreTest.eval_smul. In Clock/Tag/Job.lean the relation is literally evaluated as \(t(L_A)-t(A)=t.\mathrm{red}(\gamma)\,t(b)\). Thus h acts on \(\beta_j,u,c_b,\gamma\) and all integral signals together. Powers of the order-three automorphism never occur as exponents of the clock.
4. **Could conjugation rotate a momentum or move the packet outside the tested sector?** A cell is a subset of the real momentum plane attached to a holding, independent of which root is called \(\theta\). Availability applies to mapped functions of held labels. It does not assert equality of spectra before and after h. Inside \(E_w\), changing the momentum by a vector of norm at most \(M^{-10}\) changes the slope by at most \((1+M)M^{-10}/(0.9-M^{-10})<g/(2q)\). This cannot close the gap to \(I_y\). Outside \(E_w\) in the relevant strip, w and the correction vanish spectrally separately. The two branches are explicit in Packet.correct. In Clock/Tag/Compare.lean split_error, block_error and trace_tag bound defects between actual splits and linear cuts up to \(2k\) steps. They do not require the **same** cut maps to work before and after applying h. Boundary cells are covered by the end-cell condition, and the off-sector argument uses the holding walls.
5. **Could reducing R require knowing its conjugated integral lift?** Clock/JobTheorem.lean passes the very same integral trace to Job.tag and Job.peel. Clock/Peel/Job.lean maps it via the supplied digit homomorphism, using pad holdings and wall bounds. Packet.correct instantiates that homomorphism with Q.red, multiplies by Q.red of the whole u and original coefficients, and sums. Clock/Upgrade/Merge.lean applies knows_scramble to the correction and pass_scramble to the entire adjusted packet, using the corresponding controller holdings. No descent of h to the digit quotient is required.
6. **Could the correction lower the J increment by conditioning on extra information?** An arbitrary extension could. The proof needs standalone saturation only for the particular extension it builds. Clock/Upgrade/Finish.lean first uses the independent product equality readCost_prod_fst with the fresh pads and their copies, then Saturation.pull with the nominal birth bound including the reads. In paper §20.4, the two evaluations with and without the target read charge identical pad increments and split increments differing by \(O(n/R)\). The later free correction is a knowledge derivation from existing labels. It adds no independent disclosure of a conjugated pad, bit, or correction to that comparison. The stronger all-extensions guarantee belongs to free readability alone.
7. **Could degree three spoil the formal power or denominator argument?** The field equation \(u^{q^a}=u\) applies only to actual q-residues in §18. The bit identity in §19 is over integers, with an integral binomial expansion and no factorial denominators. In Clock/Tag/Job.lean the relation uses \(b^2=b\) for bit values, transported by the ring map. In \(\mathbb F_8\) a general element such as t fails this equation, but the images of 0 and 1 still satisfy it. Coefficients that vanish in characteristic p preserve the identities and can only remove terms from the support bounds. This step would fail if one treated arbitrary turn-field elements as bits.

I found no implication in these paths needing h to stabilize the auxiliary prime. The concrete failure examples delimit what can be transported between the two computations. This is a source-level check of that possible failure, not a validation of every analytic, geometric or formal dependency of the paper.

