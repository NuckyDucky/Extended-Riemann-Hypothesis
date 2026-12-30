# Square samples and moving dyadic windows

This is a written finite-interval estimate for the prior review. No new Lean check was requested. The formula and the sign convention are in [LiuFrequency](../../../liu-cylinder/LiuFrequency.lean#L11), especially **area**. The actual coefficients have multipliers in \(\{-16,0,8\}\).

For any real \(|Y_p|\le M\) put \(F(t)=g(2\log t)=S(t)/t\), where
\(S(t)=\sum_{t^2/2\le p<t^2}Y_p\log p\).
When \(1\le t\le s\) and \(s-t\le H\), the symmetric difference is contained in two moving half-open strips. They contain at most \(3(s^2-t^2)/2+2\) integers altogether. Since \(|S(t)|\le M t^2\log(s^2)\),

\[
 |F(s)-F(t)| \le |S(s)-S(t)|/s + |S(t)|(s-t)/(st)
 \le M(4H+2)\log(s^2).
\]

For \(0\le U\le V\) set \(A=e^{U/2}\), \(B=e^{V/2}\). Integrate \(F_+\) against \(2\,dt/t\) over \([A,B]\). Replace it by \(F(m)_+\) on each intersection with \([m,m+1)\), weighting by **twice the log ratio** of the clipped endpoints. Every reading is at \(x=m^2\). The absolute error is at most
\(M(4H+2)(V+2\log(1+H))(V-U)\), with \(H=1\).
The positive part is 1-Lipschitz. The same bound applies to any measurable probability average of readings within distance \(H\) of each \(t\), with arguments at least one, whether the positive part is taken before or after the average. It holds pathwise for a measurable bounded random displacement. One-sided boxes are included.

Using \(2/m\) on whole cells adds at most \(O(M(1+V)^2)\), by the bound \(0\le 2/m-2\log(1+1/m)\le1/m^2\). Including or dropping either partial endpoint costs \(O(M(1+V))\). A plain unweighted sum or maximum is a different statistic. For a cofinal subexponential upper bound, take the witness for half the requested positive exponent first. Keep its window ratio fixed and absorb the polynomial error on sufficiently late windows. The comparison works in both directions. A displacement bounded by a polynomial in \(V\) still has polynomial loss.

## A coarse mesh stress test

Take a finite block of primes in \([X,2X)\), with \(X>1\), and zero weights elsewhere. Cut at every sampled \(x_j\) and \(x_j/2\) in the block. In each left-closed, right-open cell containing \(k_i\) primes let \(h_i=\lfloor k_i/2\rfloor\). Assign the first \(h_i\) primes multipliers \(\log X/\log p\), the last \(h_i\) their negatives with the same normalization, and any middle term zero. Every sampled window consists of whole cells and gives zero. For \(x\in[X,2X]\) only the moving upper endpoint changes the sum. The partial sums are nonnegative. Consecutive primes are at least one apart, so the integral in log coordinates is at least
\((\log X)(2X)^{-3/2}\sum_i h_i^2\).
If the block has \(\gg X/\log X\) primes and there are \(O(X^{1/2-\eta})\) cuts, Cauchy–Schwarz gives \(\gg X^\eta/\log X\) for \(0<\eta<1/2\). This is a finite signed-coefficient example. It gives no field realization or global equivalence failure.
