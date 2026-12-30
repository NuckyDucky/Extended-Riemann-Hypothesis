# Sharp menu size for independent random signed columns

Private written argument, using [Atoms](Atoms.md). Let \(n=2^w\), \(1\le r\le n\) and \(w\to\infty\). Use \(r\) independent ternary networks with uniform independent entries, each at a fixed saturated split \(a b=n\) with \(a,b\) within a fixed factor of \(\sqrt n\). The splits need not coincide. A mark \(f\) succeeds if its pairings with the \(r\) columns vanish and its pairing with \(X\) is nonzero. Write \(L\) for the cardinality of a fixed menu of marks covering a constant positive fraction of random lists.

Then
\[
 \log_2 L \ \ge\ r(w+\tfrac12\log_2 r-O(1)),
\]
even for arbitrary real marks. Conversely a fixed **ternary** menu achieves
\[
 \log_2 L \ \le\ r(w+\tfrac12\log_2 r+O(1)).
\]
It may use only the \(n^2\) signal coordinates \((p,q,p,q)\), at most \(6r\) per mark. The success probability can be taken at least \(1-e^{-\Omega(n)}-e^{-2^{\Omega(r)}}\), or at least \(1-e^{-\Omega(n)}\) with an additional \(O(w)\) in the logarithm. In the latter case the extra term is absorbed by \(O(r)\) for \(r\ge w\).

## Lower bound

For a fixed nonzero real mark of support \(m\), the probability of a zero pairing with a column is at most \(C/(n\sqrt m)\). For integer marks this follows from the matching proof in Atoms, including its Hölder bound, since \(m\le n^4\) and the split is balanced. For real marks choose a rational linear functional on the finite-dimensional rational span of their entries, nonzero on every nonzero entry. Such a functional exists by avoiding finitely many proper hyperplanes. Clear denominators. Every original vanishing against integer data remains a vanishing, with no support loss.

With probability \(1-o(1)\) there is no real annihilator of support \(1\le m\le r/8\). Otherwise on one of these supports \(m-1\) selected projected columns span all projected columns. For any given selection, condition on it, choose a containing proper hyperplane, and apply the individual bound \(C/n\) to the remaining independent columns. The probability is at most
\[
 \sum_{1\le m\le r/8}\binom{n^4}{m}\binom r{m-1}(C/n)^{r-m+1}.
\]
This tends to zero uniformly, since \(r\le n\) and \(5m-(r-m+1)\le-r/4-1\). The sum is empty for \(r<8\). Each fixed mark of support above that range succeeds with probability at most \((C'/(n\sqrt r))^r\). A union bound gives the lower estimate.

## A sparse family of collisions

Write \(t_j(p,q)\) for column \(j\) at \((p,q,p,q)\). Fix a list satisfying
\[
 \sum_{p,q,j} t_j(p,q)^2\le C_0 r n^4. \tag{1}
\]
A proof of high probability for (1) is below. Put \(k=3r\). Choose independent uniform \(k\)-subsets \(x,y\) of the \(n^2\) signal cells, identified with indicator vectors. Independently choose signs \(\eta_p,\zeta_q\), all uniform and independent. Sample the mark
\[
 f_{pqpq}=\eta_p\zeta_q(x_{pq}-y_{pq})
\]
and set all other entries to zero. Its law is invariant under additional row and column signs.

For **any** \(I,J\) with \(|I|,|J|\ge0.9n\), the probability of a nonzero annihilator supported inside \(I\times J\) is at least
\[
 \mu=(c/(n\sqrt r))^r. \tag{2}
\]
Indeed the event that both \(x,y\) lie in the rectangle has probability at least \(c_0^{2k}\), since \(k\le3n\) and \(|I||J|\ge0.81n^2\). Conditional on this event, set \(Y(x)_j=\sum_{pq}\eta_p\zeta_q x_{pq}t_j(p,q)\). Distinct sign products are pairwise orthogonal. Thus
\[
 \mathbb E_{\eta,\zeta,x}|Y(x)|^2\le C_0 k r n^4/(|I||J|)\le C_1 k r n^2.
\]
For at least half of the sign choices, at least half of \(x\) have image in a ball of radius \(2\sqrt{C_1 k r}\,n\). The ball contains at most \((C_2 n\sqrt k)^r\) integer vectors. For example place disjoint unit cubes about its lattice points and enlarge the radius by \(\sqrt r/2\). A radius \(R\) ball has volume at most \((C R/\sqrt r)^r\) by integrating \(\exp(-r|z|^2/(2R^2))\). Cauchy–Schwarz gives conditional collision probability at least \(1/(4(C_2 n\sqrt k)^r)\) for these signs. The identical pair probability \(\binom{|I||J|}{k}^{-1}\le (C_3/n)^{3r}\) is negligible. Restoring the restriction cost proves (2).

## Exposing the signal by signs

For this fixed list, call signs \((\sigma,\tau)\) bad if the probability over the sampled mark that it annihilates the list and \(\sum_{p,q}\sigma_p\tau_q f_{pqpq}\ne0\) is below \(\mu/10\). The fraction of bad signs is at most \(2^{-c_4 n}\).

Otherwise the uniform law on bad signs has base-two entropy at least \(2n-c_4n\). Reveal first all \(\sigma\), then all \(\tau\), in increasing index order. The chain rule bounds the sum of conditional entropy deficits by \(c_4 n\). For each coordinate with conditional probability \(p\) of a plus, its deficit is at least \(2\mathbb E(p-1/2)^2/\log 2\), by the second derivative of binary entropy (here \(\log\) denotes natural logarithm). Thus for \(c_4\) sufficiently small there are sets \(I,J\) of at least \(0.9n\) indices in each family where \(\mathbb E|p-1/2|\le0.03\).

For any nonzero \(f\) supported on this rectangle take the largest active column \(q\), then the largest active row \(p\) in that column. When \(\sigma_p\) is revealed, at most one value kills the coefficient of \(\tau_q\). Hence this coefficient is nonzero with probability at least \(0.47\). At \(\tau_q\), on this event at most one sign makes the entire sum zero. The unconditional probability of a nonzero sum is at least \(0.47/2-0.03>0.2\). By (2), the average success probability on bad signs is at least \(0.2\mu\), a contradiction.

Multiplying all columns by physical signs on the first two sites preserves their joint law and (1). Since sampled marks also have this invariance, the preceding bad-sign bound shows that except for the energy failure and \(2^{-c_4 n}\), the random list has success probability at least \(\mu/10\) for one mark with the original target. Draw \(\lceil10\cdot2^r/\mu\rceil\) independent marks. Conditional failure on the good lists is at most \(\exp(-2^r)\). Averaging fixes one menu. Replacing \(2^r\) by \(\max(n,2^r)\) proves the stronger tail claim.

## Diagonal and full energy

For a single column, let \(A_p,C_r\) denote its \(a\times b\) slices (here \(r\) denotes a physical label), and write \(B_q,D_z\) as vectors of length \(n\). Then
\[
 t(p,q,r,z)=B_q^t M_{pr}D_z,
\]
where \(M_{pr}\) is a row and column permutation of \(A_p\otimes C_r^t\), from its entry \(A_{pit}C_{rjs}\) at row \((i,s)\), column \((t,j)\).

In fact no balance is needed for the energy proof. Relabel if needed so \(a\le b\). For fixed unit vectors the bilinear form of \(C_r\) has tail at most \(2e^{-t^2/2}\) by independence and \(\mathbb E e^{u\xi}\le e^{u^2/2}\) for ternary \(\xi\). Unit spheres in dimension \(d\) have \(1/4\)-nets of size at most \(9^d\) by disjoint balls of radius \(1/8\), and passing to both nets costs at most a factor two in norm. Hence
\[
 \mathbb P(\|C_r\|_{\mathrm{op}}^2>C b+x)\le e^{-cx}\qquad(x\ge0).
\]
Independently across slices, excesses \(e_r\) above \(C b\) have uniformly bounded exponential moments at a small positive parameter. Their sum is bounded by \(C'n\) except with probability \(e^{-c'n}\).

Reshape \(D_z\) as an \(a\times b\) matrix with entries \(D_{zjt}\). Condition on arbitrary \(D\). For each \(z\), set \(U_{pz}=\|A_p D_z^t\|_{\mathrm F}^2\le n^2\). Its sum over \(p\) is a sum of \(an\) independent quadratic forms on the rows of the \(A_p\), each with matrix \(D_z^t D_z\) of trace at most \(n\). By the moment estimate below with \(L=n\), the sum is at most \(4 a n^2\) except with probability \(e^{-an/2}\). Union over \(z\). Then
\[
 |M_{pr}D_z|^2=\|A_p D_z^t C_r\|_{\mathrm F}^2
 \le U_{pz}(C b+e_r).
\]

Condition on these \(A,C\) and arbitrary \(D\). Put \(W_q=\sum_p (M_{pp}D_q)(M_{pp}D_q)^t\) for the diagonal, or \(W_q=\sum_{p,r,z}(M_{pr}D_z)(M_{pr}D_z)^t\) for full energy. Then \(\mathop{\mathrm{tr}}\nolimits W_q\le L\) with \(L=C n^3\) or \(Cn^5\) respectively, since the diagonal sum is at most \(4C abn^2+n^2\sum_r e_r\), and the full sum at most \(4an^3(Cbn+\sum_r e_r)\). For independent ternary \(B_q\), positive semidefinite \(W_q\), and \(0<\lambda\le1/(4L)\),
\[
 \mathbb E \exp(\lambda B_q^t W_q B_q)
 \le \det(I-2\lambda W_q)^{-1/2}
 \le \exp(2\lambda\mathop{\mathrm{tr}}\nolimits W_q).
\]
Indeed linearize the exponential with a standard Gaussian vector \(G\) using \(\mathbb E_G e^{\sqrt{2\lambda}G^t W_q^{1/2}B_q}\), apply the ternary moment bound coordinatewise, and diagonalize the remaining Gaussian integral. Taking the product over \(q\) and using Markov at the indicated endpoint bounds the probability of exceeding \(4nL\) by \(e^{-n/2}\). Union over any polynomial number of columns proves (1) and the corresponding full energy bound \(C n^6\) per column, with failure probability \(e^{-\Omega(n)}\).

Only the lower menu bound here uses independence across columns. For the upper bound, joint invariance under the stated physical signs and the diagonal energy estimate suffice.
