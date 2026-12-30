# An exponential lower bound on the primes themselves

**Written theorem.** Keep the original Gaussian marks and allow a fresh choice of the even factorial endpoint at every query. For arbitrary hidden labels, polynomially many such rows cannot attain the cylinder tolerance. The argument permits endpoints extending far past both edges of the prime window. It handles nonlinear processing, adaptive sampling and differencing closely spaced endpoints. Two changes of access have [polynomial alternatives](Rotation.md).

## Precise scope

Fix \(0<\delta\le1/16\), let \(T\) be sufficiently large depending on \(\delta\), and fix an allowed shift \(i\) with \(0\le i/T\le\delta T\). Use the [original support and kernel](../../../../liu-cylinder/LiuAverage.lean#L19). Write
\[
 c=T-i/T,\quad v=\delta^2T/10^{12},\quad H=\delta T/10^6,\quad
 \lambda=\tfrac12-3\delta,\quad \varepsilon=e^{-\lambda T}.
\]
Let \(P\) consist of the primes with \(|\log p-c|\le50H\), and define
\[
 a_p=\frac{\log p}{p\sqrt{2\pi v}}e^{-(\log p-c)^2/(2v)},\quad
 R_t(z)=\sum_{p\in P}a_p z_p\,(\lfloor t/p\rfloor\bmod2),\qquad
 D(z)=\tfrac12\sum_{p\in P} a_p z_p(1-1/p).
\]
The oracle gives one real scalar \(R_t\) for an arbitrary \(0\le t\le N\) where
\[
 \tau=\delta T/100,\quad N=e^{c+\tau},\quad
 J=H\sqrt{1-6.2\delta},\qquad A=e^{c-J},\quad B=e^{c+J}.
\]
This more permissive oracle includes \(t=2n\), the [central binomial rows](../../../../liu-cylinder/LiuAveragePhase.lean#L107), since \(N<p^2\) throughout the support. The endpoint upper bound in log coordinates exceeds the upper support displacement by a factor 200. It still lies below the full [box length](../../../../liu-cylinder/LiuAverage.lean#L16).

There is an absolute \(c_0>0\) such that any deterministic procedure using at most \(c_0 e^{2J}/J\) queries has two indistinguishable inputs whose targets differ by \(\omega_\delta(\varepsilon)\), in either of these settings.

1. Arbitrary labels \(0\le z_p\le1\) and exact observations.
2. Binary labels \(z_p\in\{0,1\}\) and adversarial absolute errors allowed up to \(e^{-0.9T}\) in each observation.

The ratio of the guaranteed separation to \(\varepsilon\) tends to infinity as \(T\) increases at fixed \(\delta\). In particular, this rules out uniform estimation to any fixed multiple of the tolerance. It applies also after multiplying each unknown label by a fixed nonzero scale and adding a known background, with the corresponding rescaling of errors. The [painted split indicator](../../../../liu-cylinder/LiuAverage.lean#L92) has this form algebraically. These are worst-case arbitrary labels. No ambiguity for a field-specific selector, no obstruction to a one-sided arithmetic proof, and no lower bound for unrestricted later endpoints, other Gaussian centers or widths, or simultaneous access to different masks is asserted.

## A transport identity for the entire vector of readings

Fix \(m\le c_0 e^{2J}/J\) queried endpoints \(t_1,\ldots,t_m\). For real \(x>0\), let
\[
 V(x)=\big(\lfloor t_j/x\rfloor\bmod2\big)_{j=1}^m,\qquad
 Q=N/A=e^{\tau+J},\quad \eta=e^{-3\tau},\quad \rho=e^{-6\tau}.
\]
Here \(J\le10^{-4}\tau\). We will show that a value of this vector near \(B\) is an integer sum of differences of values near \(A\). The equality holds coordinate by coordinate, before any linear combination.

Take \(B/2\le x<y\le2N\) with \(\log(y/x)\le\eta\). Choose an odd prime \(\ell\) in \([x/(3A),x/(2A)]\). Then \(x/\ell,y/\ell\in[2A,4A]\). There are \(\gg(x/A)/\log(x/A)\gg e^{2J}/J\) candidates by the prime number theorem. For each \(j\), the interval
\[
 (t_j/y,t_j/x]
\]
has length at most \(N\eta/x\). A candidate is bad for this coordinate if the interval contains a fraction \(k/\ell\) with \(k\) an integer not divisible by \(\ell\). For two distinct bad prime denominators the fractions are distinct, separated by at least \(4A^2/x^2\). This exceeds the interval length since \(Nx\eta\le2N^2\eta<4A^2\). Thus **each coordinate excludes at most one candidate**. Take \(c_0\) sufficiently small. Some common \(\ell\) works for all coordinates.

All integer crossings of the rescaled interval are therefore multiples of \(\ell\). At the jump level \(k\) the parity change is \((-1)^{k-1}\), preserved when \(k\) is multiplied by an odd integer. The half-open interval gives the right endpoint convention even at a jump. Hence
\[
 V(x)-V(y)=V(x/\ell)-V(y/\ell). \tag{1}
\]
The prime \(\ell\) can depend on the pair. Its primality ensures the denominator separation, and its oddness ensures the sign.

## Enough actual primes to support the identity

To transfer (1) to actual primes, avoid in log coordinates the closed \(\rho\)-neighborhoods of every
\[
 \log(t_j b/k),\qquad t_j>0,\quad 1\le b,k\le\lceil Q\rceil.
\]
Their total length is \(\le2\rho m\lceil Q\rceil^2=o(\eta)\). In the interval from \(\log(3B/5)\) to \(\log(3N/2)\), take equally spaced grid points with separation between \(\eta/3\) and \(\eta/2\), adjusting the integer grid count to fit. Move each point by at most \(\eta/12\) to avoid the forbidden set. Exponentiating gives
\[
 B/2<x_0<3B/4,\qquad N<x_s<2N,\qquad
 s=O(\tau e^{3\tau}),\qquad 0<\log(x_{r+1}/x_r)<\eta.
\]
Apply (1) to successive pairs, using \(\ell_r\) for pair \(r\). Since \(V(x_s)=0\),
\[
 V(x_0)-\sum_{r<s}\big[V(x_r/\ell_r)-V(x_{r+1}/\ell_r)\big]=0. \tag{2}
\]
The signed scalar coefficients in (2) sum to **one**. All \(1+2s\) displayed centers \(z\) have \(V\) constant throughout \([z,ze^\rho]\). In fact the relevant rescalings \(b=1,\ell_r\) are at most \(Q\), and every possible jump \(t_j/k\) there has \(k\le Q\). All these short intervals lie in \([A,B]\) for large \(T\).

**External analytic input.** Each interval \([z,ze^\rho]\) contains \(\gg \rho z/\log z\) primes. This follows from [Guth and Maynard, *New large value estimates for Dirichlet polynomials*, Corollary 1.3, pp. 2–3](https://arxiv.org/pdf/2405.20552#page=2). Indeed \(\log z>0.93T\), so \(\rho z\gg z^{0.99}\). Pack disjoint intervals of length \(z^{0.95}\) into \([z,z+\rho z]\). Their starting points are asymptotic to \(z\), and the length lies strictly inside the corollary's range. This also yields the weaker fixed-ratio count of candidate denominators above by packing subintervals of length \(X^{0.95}\) in \([X,3X/2]\). The result is used as a published mathematical input external to the loaded Lean receipts.

Each such cell consequently has mass
\[
 \sum_{p\ {\rm in\ cell}}a_p\gg_\delta
 T^{-1/2} \rho\, e^{-J^2/(2v)}
 = T^{-1/2}\varepsilon e^{4\tau},
\]
using \(J^2/(2v)=\lambda T-10\tau\).

## Signed witnesses, adaptivity and binary labels

Distribute each signed occurrence of (2) among the primes of its cell. Let \(D_0\) be the smallest cell mass divided by \(1+2s\). For a cell of mass \(M\) and coefficient \(\sigma=\pm1\), add \(\sigma D_0/M\) to \(u_p\) for each prime in the cell. This allows arbitrary overlap and gives \(|u_p|\le1\). The identity yields
\[
 \sum a_p u_p V(p)=0,\qquad
 \sum a_p u_p=D_0,\qquad
 D_0\gg_\delta \varepsilon e^\tau/T^{3/2}.
\]
Also \(\sum |a_p u_p|\le(1+2s)D_0\). Thus the correction to the signed sum on multiplying by \(1-1/p\) is at most \((1+2s)D_0/A=o(D_0)\). The inputs \(z^\pm=(1\pm u)/2\) have identical rows with target separation \((1+o(1))D_0/2\).

For an adaptive algorithm choose the endpoints by returning the responses for the constant half-label vector every time. The pair just constructed follows exactly this transcript. For binary labels, separately round each \(z^\pm\) while preserving the \(m\) row sums and the target until at most \(m+1\) fractional entries remain. Whenever there are more, the corresponding columns in these \(m+1\) constraints admit a nontrivial real linear dependence. Move along it to the first face of the unit cube, reducing the fractional count. Round the remaining fractions arbitrarily. The error in each constraint is at most
\[
 (m+1)\max_{p\in P} a_p
 = O_\delta((m+1)\sqrt T\,e^{-(c-50H)})=o(e^{-0.9T}).
\]
Both binary inputs therefore permit the same half-label responses, and the target separation persists. A difference query made from two endpoints uses two coordinates in this argument.

For bare unweighted prime counts and nonadaptive queries there is an exact binary version of (2). Choose a distinct prime for each occurrence, possible even for coincident cells since the prime count per cell exceeds \(1+2s\). The positive and negative occurrences then give two sets with identical queried carry counts whose cardinalities differ by one. Ordinary exact real Gaussian readings with binary marks have a different precision model.

## Comparison

The [sparse inverse](SparseTest.md) uses \(O(e^{2H})\) rows within this endpoint budget and reaches \(o_\delta(\varepsilon)\) before rounding. The lower exponent relative to that upper exponent is \(\sqrt{1-6.2\delta}\), tending to one as \(\delta\) tends to zero. The comparison is for the same access to scalar rows and arbitrary bounded labels. At each fixed \(\delta>0\), even the lower bound is exponential in \(T\).

The [exact finite checks](PrimeRead.py) exercise 520,448 coordinate transports, including 12,927 nonzero jumps. The log also records the excluded denominators. A [polynomial upper bound](MeshTilt.md) becomes available by permitting centers from the same mesh and allowing the larger original endpoint range.
