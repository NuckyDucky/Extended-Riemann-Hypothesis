# One less power in the taper upper bound

[JointTaper](JointTaper.md) and [JointDyadic](JointDyadic.md) admit a common improvement. Uniformly for \(1\le w\le h=\log H,\ B=h/w\), the factor
\[
 \exp\!\left(\frac{L}{h}[(m+2)\log B+C]\right)
\]
in both norm estimates of JointTaper may be replaced by
\[
 \boxed{\displaystyle \exp\!\left(\frac{L}{h}[(m+1)\log B+C']\right).}
\]
Together with JointDyadic, this gives the same constants m and \(m+1\) for the lower and upper limits in units \(L\log B/h\) whenever both w and B tend to infinity, as the original fixed cutoff gave in units \(L\log h/h\). The proof uses the disjoint decomposition into primes below and above the logarithmic width of the taper.

## An interval of rough products

Call primes at most \(Y=5e^w\) small. For any real X one has
\[
 \sum_{\substack{X<\log n\le X+w\\p\mid n\Rightarrow p>Y}}
            \frac{a_0(n)}n\ll1 .                                  \tag{1}
\]
The same holds with either choice of endpoints. To prove it multiply the sum by \(\sum_{u\le e^w} a_0(u)/u\gg w\), from the positive area term for the mass ellipse and partial summation. All products un have a unique such decomposition, their weights multiply by coprimality and \(\log(un)\) lies in an interval of length \(2w\). The linear summatory bound for the mass table gives an upper bound \(O(w)\) on the product of the sums, proving (1). This estimate saves an entire factor B against the unrestricted rough harmonic sum at exponent \(1+1/h\).

## The convolution residual

Put \(\sigma=1+\delta\), where \(1/h\le\delta\le1/4\) for now. Factor \(F_i=F_s F_r\) into the small and rough Euler series. Here the subscript s denotes the small part only. Put \(G_s=DF_s\). Write
\[
 g(x)=1-\overline\chi(e^x),\qquad
 K_X=G_s^{*-1}*\big(g(X+\log n)\,[n]G_s\big)_{n\ge1},
\]
where \([n]\) denotes a Dirichlet coefficient. All norms below are at \(\sigma\). The full relative tail \(c_i^{*-1}*(c_i-\bar b_i)\) has norm at most
\[
 \|F_r^{*-1}\|_\sigma
    \sum_{\substack{n\ge1\\p\mid n\Rightarrow p>Y}}
       a_0(n)n^{-\sigma}\|K_{\log n}\|_\sigma .                     \tag{2}
\]
Indeed first condition on the rough component of the product in the removed part of the short table, then apply the small inverse before the rough one. The rough inverse norm is \(O(B)\) by the local absolute coefficient comparison with mass and (1) on successive intervals of length w, using \(\delta w\ge 1/B\).

We have \(K_X=\delta_1\) for \(X\ge h+w+\log 2\) since every slot then lies past the taper. For the rest, put \(\gamma=\delta+1/(4w)\). We claim
\[
 \|K_X\|_\sigma\ll B^m e^{\gamma(X-h)}.                            \tag{3}
\]
Use the bilateral Laplace inversion of JointTaper at \(z=\gamma+it\). The factor \(g(X+\log n)\) introduces \(e^{zX}n^z\), and the small inverse supplies the ratio \(G_s(s-z)/G_s(s)\). Although \(\sigma-\gamma=1-1/(4w)\), all small-prime series converge absolutely there since they involve only finitely many primes and the real part is positive. The log norm of the small field ratio is bounded by
\[
 \sum_{p\le Y}\frac{a_0(p)}{p^{1-1/(4w)}}\min(2,|z|\log p)+O(1)
 \ll 1+\log(1+w|z|).
\]
The prime powers \(k\ge2\) are absolutely bounded since \(1-1/(4w)\ge3/4\). For the displayed first powers \(p^{1/(4w)}\ll1\) uniformly. Split at \(\log p=1/|z|\), then use the weighted prime and Mertens estimates from FixedK as in JointTaper. The norm of the D ratio is at most \(C(1+|z|/\delta)^m\le C' B^m(1+w|z|)^m\). Hence the entire ratio costs \(O(B^m(1+w|z|)^C)\) with fixed C. The transform of g contributes \(H^{-\gamma}|z|^{-1}(1+w|z|)^{-N}\) up to a fixed constant for any N. Since \(w\gamma\ge1/4\), substitution \(v=wt\) and sufficiently large N yield (3), with constants independent of \(\delta,w,H\).

## Summing before inversion

In (2) the inner contribution with \(X=\log n\le h+w+\log2\) is at most
\[
 C B^m H^{-\delta}
   \sum_{\substack{n\ {\rm rough}\\\log n\le h+w+\log2}}
          \frac{a_0(n)}n\,e^{(\log n-h)/(4w)}
 \ \ll\ B^m H^{-\delta}.
\]
In fact the last sum is bounded by a geometric series using (1) on successive intervals of length w descending from the endpoint. The remaining contribution, where \(K_X=\delta_1\), is \(O(B H^{-\delta})\) by (1) on ascending intervals. Thus (2) is \(O(B^{m+1}H^{-\delta})\). Choose
\(\delta=((m+1)\log B+C')/h\)
with sufficiently large fixed \(C'\), so the norm is below \(1/2\). Applying the same geometric inverse, one differentiation and Rankin estimate as in JointTaper proves the claim. No variation of the input tables or of the averaged switch is needed.
