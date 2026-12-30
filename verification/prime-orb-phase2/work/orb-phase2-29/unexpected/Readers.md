# A sharp common denominator for the joint cylinder readers

**GOOD NEWS.** A diagonal change of physical coordinates puts every joint column and every dual reader of the binary turn code over a common denominator \(12^\ell k!\), while keeping the columns integral. This denominator is the least possible common denominator for the entries of all joint matrix units under diagonal changes of physical coordinates. It yields a sharp order threshold \(k\log(k+1)=O(w)\) if one separately asks for \(2^{O(w)}\) heights in this presentation. I treat this as a new representation question. The actual [price definition](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean#L33) bounds competing products and makes no such demand of these readers.

## Exact row and height

Use [RecoveryMatrix](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryMatrix.lean#L13). With \(k+1\) distinct positive integer nodes \(m\in S\), write \(V_{mj}=(-1/m)^j,\ 0\le j\le k\). The inverse column at physical sample \(m\) consists of the coefficients of
\[
L_m(y)=\frac{m^k\prod_{b\in S,\ b\ne m}(1+by)}{\prod_{b\in S,\ b\ne m}(m-b)}.
\]
Indeed at \(-1/m\) it is one and at the other nodes it vanishes. The last inverse row is
\[
w_m=m^k\prod_{b\ne m}\frac{b}{m-b}.
\]
For any consecutive nodes \(S=\{a,\ldots,N\},\ a=N-k\ge1\), this is the **integer**
\[
w_m=(-1)^{N-m}m^k\binom{m-1}{m-a}\binom{N}{m}.
\]
The first binomial counts the product over lower nodes, and the second counts the upper nodes in absolute value. At \(a=1\) the first factor is one. For the published \(w=6,\ k=7\) example the actual top row is
\[
(-8,\ 3584,\ -122472,\ 1146880,\ -4375000,\ 7838208,\ -6588344,\ 2097152).
\]
Its coefficient one-norm is \(22\,171\,648\).

**Lean-checked lower bound.** Any linear reader exact on the degree at most \(k\) polynomials has coefficient one-norm at least \(k!\), even with oversampling, repeated nodes, complex weights and an arbitrary choice of positive integer indices. Apply it to
\[
D_k(y)=\prod_{h=1}^{k}(1+hy).
\]
Its leading coefficient is \(k!\). At \(y=-1/m\), it vanishes for \(m\le k\) and lies in \([0,1]\) otherwise. The [proof](Height.lean) establishes this bound for the actual sectionSum and inverse row. The [log](../../../reports/orb-phase2-29/unexpected/Height.log) reports the three standard axioms and one deprecation warning for a multiplication inequality. Thus an exact unscaled linear reader with \(2^{O(w)}\) entries each of magnitude \(2^{O(w)}\) requires \(k\log(k+1)=O(w)\).

## A change of coordinates that attains the height scale

Now use \(S=\{1,\ldots,k+1\}\). A physical coordinate is \((m,c)\) with \(c\) a word of length \(\ell\) on twelve symbols. The [binary code](../../../../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderWire.lean#L62) uses turn letters only. The [twelve-class matrix](../../../../cylinder-channels/source/CylinderTwelve.lean#L14) has turn row entries \(\pm1\), with multiplicity two. Consequently every word row entry is \(\pm1\) and every dual word entry is \(\pm12^{-\ell}\).

[Joint](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryJoint.lean#L17) uses columns \(C_a\) and readers \(D_b\) given by multiplication of the respective Taylor and word entries. Replace
\[
C_a(m,c)\mapsto m^k C_a(m,c),\qquad D_b(m,c)\mapsto m^{-k}D_b(m,c).
\]
Each term of every bilinear pairing stays unchanged. The units \(C_a D_b^T\) undergo one common diagonal similarity, preserving their compositions and traces. For a measurement packet one must scale its physical coordinates in the same way as the columns.

The new column entries are \(\pm m^{k-j}\), of size at most \((k+1)^k\). Multiply all new reader entries by \(K=12^\ell k!\). The results, up to sign, are
\[
\binom{k}{m-1}[y^h]\prod_{b\ne m}(1+by).
\]
They are integers of absolute value at most \(2^k(k+2)!\), by summing the coefficients. Thus \(K\) also clears all matrix unit entries, whose cleared sizes are at most \((k+1)^k2^k(k+2)!\).

**Optimality.** Use the unit with both Taylor labels zero and any encoded word. At a physical diagonal with \(m=1\) its magnitude is \(1/(12^\ell k!)\). Every invertible diagonal similarity preserves that entry. This proves optimality for the full family of units, including when using only the two turn letters. At \(m=k+1\) the unit with primal Taylor index zero and dual Taylor index \(k\) has diagonal magnitude \((k+1)^k/12^\ell\). Clearing all units therefore requires some numerator at least \(k!(k+1)^k\). The given upper bound on the largest cleared numerator is within a factor \(2^k(k+1)(k+2)\) of this exact lower bound. These statements concern the chosen Taylor and turn labels with complete Taylor range. They do not claim optimality under arbitrary nondiagonal changes of basis, or for codes skipping those labels.

The original unscaled columns by themselves need the common denominator \(\mathop{\mathrm{lcm}}\nolimits(1,\ldots,k+1)^k\), since their last entries at each node are \(\pm m^{-k}\). Its log has order \(k^2\). For the lower bound each binomial \(\binom{n}{j}\) divides \(\mathop{\mathrm{lcm}}\nolimits(1,\ldots,n)\) by the factorial floor counts, since each prime power contributes at most one. One binomial is at least \(2^n/(n+1)\) for \(n=k+1\). For the upper bound use the [existing psi estimate](../../../../liu-cylinder/LiuAverageFactorial.lean#L60). Thus the diagonal change removes a genuine common-denominator loss.

For \(w=6,\ k=7,\ \ell=3\), the original columns alone require \(840^7=295\,090\,346\,557\,440\,000\,000\). The rescaled columns are integral, and \(12^3\cdot7!=8\,709\,120\) clears all duals and units. The [exact arithmetic check](ReciprocalChecks.py) verifies the normalized coordinate identities for every \(0\le k\le9\) at word length three.

At width \(w\), take \(k+1=2^h\) of order \(w/\log(w+2)\) and \(\ell=w-h\) for large \(w\). The ordinary product labeling has exactly \(2^w\) addresses. The displayed construction then gives numerator and denominator bounds \(2^{O(w)}\) and retains all labels, with \(12^\ell(k+1)=2^{O(w)}\) physical coordinates. By comparison the balanced split \(h=\lfloor w/2\rfloor\) used in the original matrix makes this presentation superexponential in \(w\). The existing price equivalence continues to use exact traces. No implication for the competing list follows from either presentation. In particular \(K\) generally has odd prime factors and is not a substitute for a demanded power-of-two denominator.

## A separate issue, stability of measurements

The [minimax calculation](Minimax.md) addresses the original \(2^{-m}\) absolute error envelope, with \(m\) the prefix index. For the original multiples \(m=in,\ 1\le i\le k+1\), the worst-case polynomial error for the specified top row is exactly
\[
\sum_{i=1}^{k+1}n^k i^k\binom{k+1}{i}2^{-in}.
\]
The first summand already forces a largest index of order at least \(k^2\log k\) to make the error vanish. Indeed \(n^k2^{-n}\) is unimodal on \(n\ge1\), so the lower bound throughout \(1\le n\le(1-\eta)k\log_2k\) for fixed \(0<\eta<1\) follows by checking both ends. Conversely \(n=\lceil(1+\eta)k\log_2 k\rceil\) works since successive summands have ratio at most \((k+1)2^{k-n}\).

A direct integral alternative is the translated consecutive stencil above. With \(N=k(\log_2 k+2\log_2\log_2 k+c)+O(1)\), each \(|w_{N-r}|\) lies between \((N-k)^{2k}\binom{k}{r}/k!\) and \(N^{2k}\binom{k}{r}/k!\) by its product formula. Hence the worst error has exponential rate
\[
2^{-N}N^{2k}\,3^k/k!\ \exp(o(k)).
\]
This gives threshold constant \(\log_2(3e)\), one greater than the unrestricted optimum. The same analytic tail estimate as in the minimax proof applies. Both schedules reduce the largest index to order \(k\log k\). The original physical prefix width is \(4^m\), so such a stage can still be very large.

## Verification notes

[ReciprocalChecks.py](ReciprocalChecks.py) checks twenty exact rows and compares some small subsets by exhaustive rational arithmetic. Its output also checks the orthogonal basis used in Minimax. Numerical examples are separate from the written proofs. I consulted Night prior, release and revision-work snapshots, MCP history, structural and type search, context, and equivalent previews. The active source for RecoveryMatrix matched the revision-work copy byte for byte, as did RecoveryLimit, RecoveryJoint and RecoveryPrice. I used the pinned paths in order under the shared 4.37.0 gate for Height.lean. RecoveryMatrix.olean in L37/day19/unified20/lib shared file identity with L37/root19/lib, SHA-256 prefix c53e97a5. The same checks on RecoveryLimit, RecoveryJoint, RecoveryPacket and RecoveryPrice gave 24a34e0d, 763d92d5, 53868717, 88173d11 respectively. This application check uses existing objects and does not constitute a fresh transitive replay.
