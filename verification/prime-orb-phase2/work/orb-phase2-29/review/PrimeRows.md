# Prime rows, rotation masks and Gaussian translation

Written review of [PrimeBarrier](../unexpected/PrimeBarrier.md), [Rotation](../unexpected/Rotation.md) and [MeshTilt](../unexpected/MeshTilt.md). No Lean build. The [finite check](../unexpected/PrimeRead.py) reproduced the saved log, including the floating checks distinguished there from exact tests.

## Verification

The three arguments check in their stated models.

* The [original test](../../../../liu-cylinder/LiuPrime.lean#L33), [paint identity](../../../../liu-cylinder/LiuAverage.lean#L122), [common selector](../../../../liu-cylinder/LiuAverage.lean#L206) and [carry identity](../../../../liu-cylinder/LiuAveragePhase.lean#L107) have the claimed support, normalization and order of witnesses. With \(d\ge1\), the painted factor is positive and less than two. For a prescribed field it is fixed, while the negative result varies arbitrary hidden labels.
* In the transport identity the jump interval is open on the left and closed on the right, including when a coordinate is zero or an endpoint hits a jump. At a nonintegral fraction with prime denominator the reduced denominator identifies the candidate uniquely. The minimum fraction spacing \(4A^2/x^2\) exceeds \(N\eta/x\), since \(2N^2\eta/A^2=2e^{-\tau+2J}\). The neighborhoods occupy \(O(e^{-4\tau+4J}/J)=o(\eta)\). All rescaled centers are between \(2A\) and \(4A\), and the initial high center is below \(3B/4\). Thus the cells fit with room to spare.
* On the cells, \(\log z>0.93T\), \(6\tau\le0.00375T\), so \(\rho z\gg z^{0.99}\). Packing intervals of length \(z^{0.95}\) gives the claimed count by [Guth and Maynard, Corollary 1.3, pp. 2–3](https://arxiv.org/pdf/2405.20552#page=2), whose length range is \(x^{17/30+\epsilon}\) to \(x^{0.99}\). This is an external analytic input. The separation exponent checks since \(J^2/(2v)=(1/2-3\delta)T-10\tau\) and the cell and multiplicity losses are \(6\tau\) and \(3\tau\). The binary rounding leaves at most \(m+1\) fractional entries on each side. The total perturbation in each constraint is \(o(e^{-0.9T})\) even at the largest allowed shift. The forced half-label transcript handles deterministic adaptivity. Exact arbitrary binary Gaussian data remain outside this conclusion.
* The quaternion commutator gives \(2\mathbf k\sin\alpha\) for \(U=\exp(\mathbf i\alpha)\). The [ordered product](../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean#L70) and [ink definition](../../../../liu-cylinder/research/hankel/PaintBlock.lean#L15) yield the positive \(\sqrt3\) multiplier on the signed mixed moment. Pairing the roots of unity handles the unpaired midpoint for odd \(r\). The rank obstruction uses perturbation norm strictly below one. Its hypotheses on mask class and attained counts are necessary. The alternating sum gives the exact polynomial degree obstruction. Both support and \(p^2\) conditions hold on the complete inner dyadic band at late scales.
* Mesh interpolation uses fixed labels on the full union. Cauchy's estimate has exponential factor \(e^{-0.9T+T/2}\), the real interpolation remainder works outside the sample nodes, and \((10T)^{m-1}/(m-1)!\le e^{4T}\) eventually. Error amplification \(e^{5.01T}\) times \(e^{-6T}\) is \(o(e^{-0.9T})\). Translation goes to \(c+v\) with multiplier \(e^{c+v/2}\). The reciprocal truncation and replacing \(1-1/p\) by one incur the asserted error. The equivalence of tests permits an additive one in the existential constant and a late restriction in \(T\) for fixed \(\delta\). This argument samples other centers and later endpoints. It supplies no bound on the arithmetic row values.

## Stronger lower exponent by averaging transport

The same single-center theorem holds with \(J=H\sqrt{1-6.021\delta}\) and all other public parameters unchanged. More generally the proof below works for any fixed positive \(J/T\le H/T\) satisfying
\[
 \lambda T-J^2/(2v)>\tau+5J
\]
with linear slack. Here and below use the notation in [PrimeBarrier](../unexpected/PrimeBarrier.md).

Take \(\eta=T^{-2}e^{-\tau-3J}\) and \(\rho=T^{-4}e^{-\tau-5J}\). Use the same log grid of spacing between \(\eta/3\) and \(\eta/2\), now avoiding only the \(2\rho\)-neighborhoods of the ordinary jumps \(\log(t_j/k)\), \(k\ge1\). In each perturbation interval of radius \(\eta/12\) there is at most one such relevant jump per row, since \((N/B)\eta=o(1)\). The excluded length is at most \(4m\rho=o(\eta)\), so we can move every node as required. The resulting spacing is at least \(\eta/6\).

For each successive pair \(x,y\), enlarge the jump interval to \([t_j e^{-\rho}/y,t_j e^{\rho}/x]\). Its length is \(O(N\eta/x)\). The number of bad prime denominators in \([x/(3A),x/(2A)]\) for that row is at most \(1+O(N\eta x/A^2)\) by the same fraction spacing. There are \(\gg(x/A)/\log(x/A)\) candidates. The first term summed over rows costs at most a small fraction for sufficiently small \(c_0\), as in the original proof. The second costs a fraction
\[
 O(m(N/A)\eta\log(x/A))=o(1).
\]
A positive proportion therefore works. For every good denominator the transport identity holds and the two low cells of log width \(\rho\) have constant vectors. Indeed the enlargement excludes nonmultiples, and the displaced nodes exclude the jumps coming from multiples. The high initial cell is also constant.

Average each successive difference over **all** its good denominators before telescoping. The resulting coefficients still sum to one and their absolute sum is at most \(1+2s\), where \(s=O(\tau/\eta)\). An occurrence with denominator \(\ell\) has absolute coefficient \(O(T/\ell)\). For a given prime \(p\) and fixed \(\ell\), inclusion in a low cell forces the log grid node to lie in \([\log(p\ell)-\rho,\log(p\ell)]\). At most one node qualifies by the spacing, and at most two adjacent differences use that node. Since \(\ell\le Q\), the sum of absolute coefficients charging a given prime is \(O(1+T\sum_{\ell\le Q}1/\ell)=O(T^2)\), including the high cell.

Distribute each occurrence as in the original proof with \(D_0\) equal to the smallest cell mass divided by a sufficiently large constant times \(T^2\). The preceding bound ensures \(|u_p|\le1\). The prime interval input still applies and gives
\[
 D_0\gg_\delta T^{-5/2}\rho e^{-J^2/(2v)}=\omega_\delta(\varepsilon).
\]
The correction from \(1/p\) is at most \((1+2s)D_0/A=o(D_0)\). Rounding and adaptivity are unchanged. For the displayed choice of \(J\), the slack is at least \((0.0105-0.01-0.000005)\delta T>0\). This strengthens the exponential rate for early rows. The full later endpoint range remains unaddressed by this argument.
