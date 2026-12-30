# Sharp support threshold via pairs of physical matchings

Private written proof. Use \(n=2^w\to\infty\) and \(r\to\infty\) with \(r\le n\). The \(r\) columns are independent ternary networks with uniform independent entries and prescribed saturated splits, each balanced within fixed factors. Write
\[
 B=w+\tfrac12\log_2 r,\qquad D=4w-\log_2 r,\qquad \beta=B/D\in[1/4,1/2].
\]
With probability tending to one, the smallest support of a ternary separator lies in
\[
 [\beta r-O(r/w+1),\ \beta r+O(r/w+1)].
\]
The upper construction has only entries zero and one, with exactly one hit on the target. All four physical projections of the support are injective. The lower bound even excludes ternary annihilators other than zero, whether or not they separate. We also get a fixed menu with \(\log_2 L\le r(B+O(1))\) covering probability tending to one at this support size. The [menu lower bound](Menus.md) applies even to unrestricted real marks.

## Support lower bound

For a fixed nonzero mark on \(j\) cells, the probability of a zero pairing with any one column is at most \(C/(n\sqrt j)\) by [Atoms](Atoms.md). Count the at most \(\binom{n^4}{j}2^j\) such ternary marks. The logarithm in base two of the union estimate is at most
\[
 j(4w-\log_2 j+O(1))-r(w+\tfrac12\log_2 j-O(1)).
\]
For \(1\le j\le r/8\) this is at most \(-rw/2+O(r)\). For \(r/8<j\le r\) it is at most \(jD-rB+O(r)\). Thus all \(j\le\beta r-Kr/w\) are excluded with probability tending to one, for sufficiently large constant \(K\).

## The family and its overlaps

Choose
\[
 m=\left\lceil\frac{rB+K(r+w)}{D}\right\rceil
\]
for a sufficiently large fixed \(K\). Then \(m=\beta r+O(r/w+1)\) and eventually \(r/4\le m\le0.6r\). Write \(\mathcal F\) for the family of sets of \(m\) cells with each physical label used at most once per site and exactly one target cell. Identify sets with their positive indicator marks.

A uniform member is obtained by choosing its target cell uniformly among the \(n^2\) possibilities, then sampling four independent ordered injections of the other \(m-1\) positions into the remaining labels at the respective sites, conditioning on no further hit. Each position has chance \(1/(n-1)^2\) of a further hit because the omitted labels at opposite sites coincide. Hence the acceptance probability is \(1-O(1/n)\). With falling factorials,
\[
 |\mathcal F|=(1-O(1/n))\,n^2 (n-1)_{m-1}^4/(m-1)!,
 \qquad
 \log_2|\mathcal F|\ge mD-2w-O(m).
\]

For \(F\) fixed and \(G\) uniform, let \(J=|F\cap G|\). Before the final conditioning, the probability that \(G\) contains \(j\) prescribed nontarget cells of \(F\), given a compatible target choice, is
\[
 \frac{(m-1)_j}{(n-1)_j^4}\le (C m/n^4)^j.
\]
There are \((m-1)_j\) distinct position assignments and each forces the four injections there. Incompatible choices only decrease this bound. Separating the shared-target possibility and paying at most two for conditioning gives for \(1\le j\le m\)
\[
 \Pr(J\ge j)\le 2\binom{m-1}j(Cm/n^4)^j+
 \frac2{n^2}\binom{m-1}{j-1}(Cm/n^4)^{j-1}. \tag{1}
\]
In particular \(\Pr(J\ge j)\le (C'/n^2)^j\). We will also use the sharper estimate \(C^m(m/n^4)^{j-1}\) for large \(j\).

## Single and joint local probabilities

Put \(s_n=4n/9\), the standard deviation of one coordinate. For one sampled column and a mark \(F\in\mathcal F\), let \(p\) be the probability of a vanishing. For \(F,G\in\mathcal F\), let \(p_{FG}\) be the probability both vanish. The choice of column split is suppressed. The estimates proved below are uniform over the admissible splits.
\[
 p=\frac{1+o(1/m)}{\sqrt{2\pi m}\,s_n},\qquad
 p_{FG}=\frac{1+o(1/m)}{2\pi m\,s_n^2\sqrt{1-(j/m)^2}}
 \quad(0\le j=|F\cap G|\le m/2). \tag{2}
\]
For \(m/2<j<m\), one has
\[
 p_{FG}\le\frac{C}{n^2\sqrt{j(m-j)}}. \tag{3}
\]
Indeed [Atoms](Atoms.md) gives exponential errors \(O(e^{-c\sqrt n})\) and the Fourier integral with
\[
 T=(m-j)(\|\theta\|^2+\|\phi\|^2)+j\|\theta+\phi\|^2.
\]
Keeping only \((m-j)\|\theta\|^2+j\|\theta+\phi\|^2\) and changing torus coordinates proves (3).

## Second moment and menu

Write \(Z\) for the fraction of successful marks in \(\mathcal F\). By column independence and (2),
\[
 \mathbb E Z=(1+o(1))\left(\frac{9}{4\sqrt{2\pi}\, n\sqrt m}\right)^r .
\]
For its second moment average the joint probabilities over independent \(F,G\), and divide by \((\mathbb E Z)^2\). We show the ratio tends to one.

* For \(j=0\) the ratio per pair tends to one by (2), since \(r=O(m)\). For \(1\le j\le m/2\) it is at most \((1+o(1))\exp(Cr j^2/m^2)\le (1+o(1))e^{C' j}\). Equation (1) makes the total from these overlaps \(o(1)\).
* For \(m/2<j<m\), equation (3) bounds the ratio per pair by \((C\sqrt m)^r\). Equation (1) bounds the logarithm of the total from this range by
\[
 -\tfrac m2(4w-\log_2 m)+\tfrac r2\log_2 m+O(r+w)
 \le -\tfrac14rw+O(r+w).
\]
Here \(m\le r\le n\) and \(mD\ge rB\). This contribution tends to zero.
* The diagonal \(j=m\) contributes \(1/(|\mathcal F|\mathbb E Z)\). Its logarithm is at most \(-mD+2w+rB+O(r)\), tending to minus infinity for sufficiently large \(K\).

Consequently \(Z/\mathbb E Z\to1\) in probability. In particular a separator with the stated support exists with probability tending to one. Sampling \(\lceil 2r/\mathbb E Z\rceil\) independent uniform family members misses the lists with \(Z\ge\mathbb E Z/2\) with probability at most \(e^{-r}\). Averaging fixes a menu of the stated size.

## An independent derivation of (2)

Write \(U_i\) for the value at physical cell \(i\) divided by \(s_n\). Distinct \(U_i\) are orthogonal, with variance one. Symmetry under negating all entries on one site makes every mixed odd moment vanish. The sixth absolute moments are bounded uniformly. To see this expand the six products. At each site the six table labels must be grouped into equality classes of size at least two. There are at most three classes, so each virtual edge has at most three free labels. There are only constantly many partitions, giving \(O(n^6)\) terms before normalization.

Every joint fourth moment is the Gaussian pairing expression plus \(O(n^{-1/2})\). At each site the fourth moment of the entries is the sum over three pairings of the equality constraints times \((2/3)^2\), plus the all-equal constraint times \(2/3-3(2/3)^2\). If all four sites use the same pairing, every edge has two free labels and the spatial factors force matching physical cells within pairs. These are precisely the three Gaussian terms after normalization. Any other choice loses at least one free edge label by connectedness, a factor \(O(n^{-1/2})\) by balance.

Use either one matching or the union of two, identifying shared cells. Join two distinct cells if they use a common label at the same site. This dependency graph has degree at most four. Groups of variables with no edges between them are independent. For a unit direction in dimension one or two, let \(W\) be the corresponding linear combination of the one or two sums of the \(U_i\), divided by \(\sqrt m\). Thus \(W=\sum_i \xi_i\) where \(\xi_i\) is a multiple of \(U_i\) of magnitude at most \(2/\sqrt m\). Its variance \(\gamma\) is one in dimension one and the directional quadratic form of
\[
 \begin{pmatrix}1&j/m\\j/m&1\end{pmatrix}
\]
in dimension two. In the range of (2), \(1/2\le\gamma\le3/2\). Its fourth cumulant \(\kappa_4=\mathbb E W^4-3\gamma^2\) is \(O(1/(m\sqrt n))\). Indeed disconnected tuples give zero joint cumulant by independence, which follows directly by subtracting the three pair products from the fourth moment. There are \(O(m)\) connected ordered quadruples, counting repetitions, by the bounded degree. Each contribution is \(O(m^{-2}n^{-1/2})\).

Here is a finite recursion for the characteristic function \(\varphi(u)=\mathbb E e^{iuW}\). Begin with \(P=\xi_i\), of grade \(d=1\). At grade \(1\le d\le4\), put \(Y\) equal to the sum of the \(\xi_j\) in the closed graph neighborhood of the variables used by \(P\). Then \(P\) is independent of \(W-Y\), so
\[
 \mathbb E[P e^{iuW}]
 =\mathbb EP\,\varphi(u)-
 \sum_{l=1}^{4-d}\frac{(-iu)^l}{l!}
 \mathbb E[(P-\mathbb EP)Y^l e^{iuW}]
 +O(|u|^{5-d}m^{-5/2}). \tag{4}
\]
This expands \(1-e^{-iuY}\) on the centered term. The new polynomials have grade \(d+l\). All supports encountered have bounded size by the degree bound and the four steps. At grade \(d\), \(\|P\|_{L^{5/d}}\le C m^{-d/2}\) by induction using Hölder, since \(\|Y\|_{L^5}\le C/\sqrt m\). This also bounds the Taylor remainder in (4).

Iterating (4), multiplying by \(i=\sqrt{-1}\) and summing over the starting terms gives \(\varphi'(u)=Q(u)\varphi(u)+O(|u|^4 m^{-3/2})\) for a polynomial of degree at most three. Its coefficients are fixed by Taylor expansion at zero since \(\varphi(0)=1\). By odd symmetry,
\[
 \varphi'(u)=(-\gamma u+\kappa_4 u^3/6)\varphi(u)+O(|u|^4m^{-3/2}).
\]
Using \(|\varphi|\le1\), the integrating factor for the linear Gaussian term gives, for \(u\ge0\),
\[
 |\varphi(u)-e^{-\gamma u^2/2}|
 \le C m^{-3/2}(u^4+u^5),
\]
since \(m\le n\) and \(e^{-\gamma(u^2-v^2)/2}\le1\) for \(0\le v\le u\).

Change variables in Fourier inversion from the centered unit cube to \(2\pi s_n\sqrt m\) times that cube. Within the ball of radius \(L\sqrt{\log m}\), the integrated error is \(O_L((1+\log m)^{7/2}/m^{3/2})=o(1/m)\). On the complement in the cube, [Atoms](Atoms.md) gives a Gaussian tail of fixed scale because \(T\) is at least \(m/2\) times the squared Euclidean norm in the original centered cube. Its other error \(O(e^{-c\sqrt n})\) is still negligible after integration on the rescaled cube. Choose \(L\) sufficiently large. The Gaussian comparison has the same tail bound, so the full Gaussian integral gives (2), including the indicated normalizing factors.

## Check of the alternative interpolation

The interpolation \(X\cos t+G\sin t\), with one independent standard Gaussian per distinct cell and \(X\) the corresponding \(U_i\), also works. The derivative at cell \(i\) inserts \(-X_i\sin t+G_i\cos t\), orthogonal to every interpolated variable. Expand the exponential only on the radius-four graph ball through degree three. Any connected component of a term containing the inserted variable reaches distance at most three, so is independent both of other components and of the remote phase outside the ball. The Gaussian contributions vanish by orthogonality. The remaining fourth-order error is \(O(u^4/(m\sqrt n))\) after summing over the insertion index, and the Taylor error is \(O(|u|^5/m^{3/2})\) by the bounded fifth absolute moments. Shared cells must use the same Gaussian in the two sums. This gives the same uniform estimate.

## Fixed support and the Poisson boundary

For fixed \(s\ge1\), let \(r=4s-2\), and count all successful ternary marks of support exactly \(s\), identifying a mark with its negative. The count converges in distribution to a Poisson random variable of mean
\[
 \lambda=\frac{2^{s-1}}{(s-1)!}
 \left(\frac{9}{4\sqrt{2\pi s}}\right)^{4s-2}.
\]
Here is a direct verification.

There are \((1+o(1)) n^{4s-2}/(s-1)!\) supports with one target hit and all four physical projections injective. There are only \(O_s(n^{4s-3})\) additional supports meeting the target. In fact after specifying the first target hit, any physical repeat costs a factor \(n\) and any extra hit costs \(n^2\). The leading supports each admit all \(2^{s-1}\) choices of signs modulo overall sign. Each other support contributes \(O_s(n^{-r})\) expected successes by [Atoms](Atoms.md), per sign choice.

For fixed \(s\), the probability of a zero on one column for a leading mark is \((1+o(1))9/(4n\sqrt{2\pi s})\). To see this, each coordinate normalized by \(s_n\) converges to a standard Gaussian by moments. In any fixed even moment \(2h\), use equality partitions at each site of blocks of size at least two. At most \(h\) free labels occur per edge, and achieving \(h\) at all edges forces one common pairing throughout the cycle. Each of the \((2h-1)!!\) common pairings contributes asymptotically one, since enforcing distinct values across all its pairs only removes choices of relative size \(O_h(1/\min(a,b))\). Other partitions lose at least one edge label. Odd moments vanish. The Gaussian moments determine its distribution, and the \(s\) cells are independent by injectivity. The one-dimensional [Atoms](Atoms.md) tail, rescaled as in (2), turns this convergence into the stated local limit. Independence across columns gives the asserted limiting mean.

Index the leading events by \(i\), with indicators \(I_i\) and probabilities \(p_i\). Their dependency graph connects marks sharing a label at a common site. The closed neighborhoods \(N_i\) have size \(O_s(n^{4s-3})\), since fixing one label costs a factor \(n\) even when it belongs to the forced target cell. Distinct representatives modulo overall sign are linearly independent, since a nonzero scalar relating two ternary vectors must be \(1\) or \(-1\). Thus the rank-two [Atoms](Atoms.md) estimate bounds every joint probability by \(O_s(n^{-2r})\). Both sums
\[
 \sum_i p_i\sum_{j\in N_i}p_j,\qquad
 \sum_i\sum_{j\in N_i\setminus\{i\}}\mathbb E(I_i I_j)
\]
are \(O_s(n^{-1})\).

Set \(V=\sum_i I_i\), \(V_i=\sum_{j\notin N_i}I_j\), and \(G(z)=\mathbb E z^V\). For \(0<z\le1\), replacing \(I_i z^{V-1}\) by \(I_i z^{V_i}\) in \(G'\) costs at most the second sum in total. Independence makes the new expectation \(p_i\mathbb E z^{V_i}\), and replacing \(V_i\) by \(V\) costs the first sum. Hence \(G'=(\sum p_i)G+O_s(n^{-1})\). Integrating from \(G(1)=1\) proves convergence of the probability generating functions to \(e^{\lambda(z-1)}\). The discarded supports contribute with probability \(o(1)\).

For fixed \(r>4s-2\) the first moment excludes all support sizes through \(s\). For fixed \(r<4s-2\), the leading count has diverging mean with variance at most that mean plus \(O_s(1/n)\) times its squared mean, by the same pair bound. Thus it is positive with probability tending to one.
