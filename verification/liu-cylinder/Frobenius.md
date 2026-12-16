# Which part of the Frobenius argument needs tensor geometry?

I can follow the Dedekind argument using just **two intervals at one fixed width**. The arithmetic task is to bound a weighted Frobenius count from above for every class and every sufficiently large separation. Liu proves more, including many intervals of unequal widths. The additional strength lets him separate orders of Artin factors at a common zero. Both analytic paths start from the same arithmetic estimate.

## Editions and proof dependencies

* **Short** means Baiying Liu, *An alternative proof of the extended Riemann hypothesis via Frobenius correlations*, Hexagon 2612.02752v1, pp. 1–15. Theorem 1.1 covers Dedekind zeta and finite-order Hecke functions, including the principal character and removal of finitely many Euler factors. Pages 1–2 credit the translation and main term to work described in Nelson’s ART exercises. The references on pp. 14–15 distinguish Liu’s earlier covolume paper, the long companion, and OpenAI’s two papers.
* **Long** means Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, Hexagon 2612.02665v2, 261 pages. The short bibliography lists 260 pages for its companion. I use v2 pagination from pp. 1–3. Theorem 1.1 on p. 3 adds entireness for every nontrivial irreducible Artin representation over every number field, entireness and critical-line zeros for its completion, and the Dedekind assertion. Corollary 1.2 on p. 4 deduces the finite-order Hecke result.
* Long §1, pp. 3–7, especially Table 1 on p. 5, separates the analytic tests from the imported arithmetic comparison. Long §3, pp. 10–11, gives the dependency order. Parts III–VIII and Appendices A–D are outside both main proof chains. The long introduction reports Lean formalization in progress.

I used the short text and the aligned earlier long print with v2 page images, including the revised opening. The following tracks Liu’s deductions and the inputs I would need to replace. It does not certify the cited OpenAI results or independently formalize either paper.

## The common arithmetic target

Short §2, pp. 2–3, and long §2, pp. 7–8, use a finite Galois extension $L/\mathbb Q$, group $G$, $m=|G|$, and cutoff $K$ covering ramification. For $p>K$, let $s_p$ be uniform on the arithmetic Frobenius conjugacy class. The log coordinate is $u$. Put

$$
P(f)=\sum_{p>K,\ j\ge1}\log p
\sum_{c,\tau\in G}s_p(c)
\int_{\mathbb R} f_\tau(u-j\log p)f_{c^j\tau}(u)e^{-u}\,du,
\quad I_a=\sum_\tau\int f_\tau(u)e^{-au}\,du,\quad M=\frac{I_1I_0}{m}.
$$

Theorem 2.1 in both papers prescribes nonnegative heights $n_i$, nonnegative starts $t_i$ and positive widths $b_i$. Half-open intervals must be disjoint within each label $\tau_i$. With $f_\tau$ the resulting sum and $D_L=m^{-1}\log|\mathrm{disc}\,L|$, (1) is

$$
P(f)-M(f)\le\sum_i n_i^2e^{-t_i}C_L(b_i),\qquad
C_L(b)=\frac{1-e^{-b}}2
\left(D_L-\gamma_E-\log(2\pi)-\log(1-e^{-b})+\frac b{e^b-1}\right).
$$

### How the scalar orders give (1)

**Short §5, pp. 7–9, long §4, pp. 11–13.** The main external input is OpenAI’s *Absolute spectral height inequalities on the projective line*, short [9], long [47], Theorem 8.4, with Lemmas 6.18(a), 9.6 and 9.10. The short bibliography specifies the 14 December 2026 edition. The separate OpenAI Dedekind paper is short [10], long [52].

Over a totally imaginary Galois field $E$ of degree $e$, a slot is $(g,u)$ with $u>0$, now a **multiplicative** coordinate. Sum over $g$ and integrate against $du/u$ for $B(q)$ and $du/u^2$ for $R(q)$. The finite form $C_E$ averages local contacts. At $u=p^ay$ the component records the place and the residue embedding corrected by $\mathrm{Fr}^{-a}$. Distinct components give zero. Unequal exponents on the same component give a scaled $\log p/e_v$, equal exponents give a uniformizer difference. At infinity $A_\Gamma$ uses reciprocal intervals and the two kernels for equal and conjugate embeddings. Adjacent singularities are integrable, so subdivision preserves the value.

Set $W_E(q)=A_\Gamma(q)+D_ER(q^2)/2+B(q)R(q)/e-C_E(q)$. Liu assumes no sign for this form. An integral order specifies how many initial coefficients of a local expansion are required. At each positive level the map $(x,y)\mapsto(x,y-x)$ gives a diagonal subspace and a quotient with orders $\min(a,b),\max(a,b)$. With both lines present the determinant is one, with one present its quotient image is a unit. This explains preservation of level volumes. The global inequality still comes from Theorem 8.4.

For initial orders $q_j=\sum_l d_{jl}$ with indicator leaves and common dyadic shares $c_l$ summing to one, put $\mathcal D=\sum_j(\sum_l W_E(d_{jl})/c_l-W_E(q_j))$. For selected output $F$, remaining outputs $z_h$ and coordinate bound $\Lambda$, short (3) and long (4) read

$$
C_E(F)\le \frac{B(F)R(F)}e+\frac{D_E}2R(F^2)+\mathcal D
+\sum_h W_E(z_h)+\sum_j A_\Gamma(q_j)-\sum_h A_\Gamma(z_h)
+(\log\Lambda)\sum_jR(q_j).
$$

Unit determinants alone do not give this filtered-jet volume inequality.

**Short §6, pp. 9–12, long §4, pp. 13–15.** Take $E_0=L(i)$, $E=E_0(\zeta_\ell)$ at a large unramified odd prime of $E_0$, $s=[E:L]=[E_0:L](\ell-1)$. For each interval and lift $g$ make a separate indicator $S$ at $g$ on $[A,B')=[e^{t_i},e^{t_i+b_i})$. Let $w_i=\lfloor Nn_i\rfloor$, and choose the smallest dyadic integer $Z\ge\max(2,\max_i w_i)$. The carry at cutoff $X$ is

$$
D=\mathbf1_{u<X}\big(\lfloor(U+V)u+\theta\rfloor-\lfloor Uu+\theta\rfloor-\lfloor Vu\rfloor\big),
\quad U+V=1/(\ell A),\quad U=1/(\ell B').
$$

For $g(\zeta_\ell)=\zeta_\ell^h$ choose $ch\equiv-1\bmod\ell$ and on fiber $h'$ set $\theta=\{ch'/\ell\}$. The first jumps give the desired interval on $h$ and zero on $-h$ below $(\ell-1)u_-$, with $u_-$ a common positive lower endpoint. In particular $S\le D$. Only $g$ and its complex conjugates interact with $S$ at infinity. The carry need not isolate $g$ on its entire fiber. Lemma 9.6 gives $W_E(D),\langle D,S\rangle_{W_E}\to0$ at fixed $\ell$ as $X\to\infty$. Short p. 11 describes the classical Dirichlet zero-free input behind these limits.

Decrease integer heights $a_j$ from $Z$ to $w_i$ in $J$ steps of size $\Delta_j\le1+Z/J$. Comparing $a_{j-1}S$ with $a_jD$ leaves $a_jS$ as minimum and $a_jD+\Delta_j S$ as maximum. The discarded quadratic cost after the cutoff limit is $W_E(S)\sum_j\Delta_j^2$. The archimedean change only involves opposite signs of the input difference at two slots, so the distant support costs $O(N^2/\ell)$ per construction. Combine the surviving lines by maxima **after** estimating each one. Their supports are disjoint and the maxima add. This retains the single-interval archimedean diagonals.

Divide by $sN^2$. Take $X\to\infty$, then $N\to\infty$, then $J\to\infty$ at fixed $\ell$. The metric term is $O_{\ell,J}(1/N)$, the discarded lines cost $O_\ell(J(1/N+1/J)^2)$, and $O(1/\ell)$ remains. Short (4) equals long (5). Sending $\ell$ to infinity waits until descent.

**Short §7, pp. 13–14, long §4, pp. 15–16.** Write $q_L(\tau,u)=f_\tau(\log u)$ and lift it to $q$. For exponents $a-j,a$ equal components mean $g'g^{-1}\in\mathrm{Frob}_v^j I_v$. At $p>K$ the $e_v$ inertia choices cancel $1/e_v$, even if the auxiliary extension ramifies there. Averaging the places gives $sP(f)$. At equal exponents the relative inertia sum of valuations of $\pi-\sigma\pi$ gives the relative different, with a half for double counting. Including wild ramification, the retained contacts imply short (5), long (6),

$$
\frac{C_E(q)-D_ER(q^2)/2}{s}\ge P(f)-\frac{D_L}2R_L(q_L^2).
$$

Now $B(q)R(q)/(es)=M(f)$. With $r=e^{-b_i}$ and $d=1-r$, twice the single-interval archimedean term is $e^{-t_i}[-(\gamma_E+\log(2\pi))d-r\log r-d\log d]$. Adding the surviving discriminant term and sending $\ell\to\infty$ gives (1).

## Two intervals, then a subgroup sum

**Short §3, pp. 3–5, long §7, pp. 25–27.** Fix $0<\beta\le1/10$. At $1_G$ take $[0,\beta)$ of height one, at $c$ take $[x,x+\beta)$ of height $e^{x/2}$ for $x>\beta$. The diagonal is $1+e^xe^{-x}=2$. Define

$$
a_{p,j}(c)=\sum_{d^j=c}s_p(d),\quad
H(v)=e^{-|v|/2}(1-e^{-(\beta-|v|)_+}),\quad B=\beta(1-e^{-\beta}),
$$

$$
q_c(x)=\sum_{p>K,j\ge1}a_{p,j}(c)\frac{\log p}{p^{j/2}}H(x-j\log p)-\frac Bm e^{x/2}.
$$

Only forward shifts contribute. The actual excess is $E_c=q_c-B(2+e^{-x/2})/m$, bounded above by $2C_L(\beta)$. The bilateral transform $W(z)$ of $H$ is the product over both signs of $(1-e^{-(1/2\pm z)\beta})/(1/2\pm z)$. It has $W(1/2)=B$ and no zeros in $|\Re z|<1/2$.

Short Lemma 3.1 and long Lemma 7.1 allow even $E_c\le Ce^{\alpha x}$ with $0\le\alpha<1/2$. Choose $C'$ so $R_c=C'e^{\alpha x}-q_c\ge0$. **Sum before selecting a character.** Since $\sum_c a_{p,j}(c)=1$, the transform of $\sum_c R_c$ involves only the rational negative logarithmic derivative at $s=1/2+z$, with finitely many Euler terms removed. At $z=1/2$ the residue cancels by $W(1/2)=B$. The alternating series excludes other real singularities for $z>\alpha$. A nonnegative function cannot have its convergence boundary at such a regular real point. Taylor expansion from the right and monotone convergence would extend convergence to the left.

Hence $\int_0^\infty |q_c(x)|e^{-\sigma x}dx<\infty$ for every $\sigma>\alpha$. Now $ma_{p,j}(1_G)=m\mathbf1_{f_p\mid j}$ gives the coefficients of $-\zeta'_L/\zeta_L$. A zero to the right of $1/2+\alpha$ in the strip would leave a nonzero residue. Take $\alpha=0$ and reflect. Aramata–Brauer descends from a Galois closure to any field. This deduction from (1) uses no explicit formula.

**Short §4, pp. 5–7.** For finite-order $\psi$ over $F$, choose the abelian extension it cuts out inside $L$, put $H_0=\mathrm{Gal}(L/F)$ and inflate to $\chi$ on $H_0$. Lemma 4.1 gives

$$
\frac m{|H_0|}\sum_{h\in H_0}\chi(h)a_{p,j}(h)
=\sum_{\mathfrak p\mid p,\ f_{\mathfrak p}\mid j}
f_{\mathfrak p}\psi(\mathfrak p)^{j/f_{\mathfrak p}}.
$$

The Frobenius power belongs to $H_0$ exactly at multiples of the lower residue degree. Counting lifts gives the coefficient $f_{\mathfrak p}$. Thus short (2) recovers $W(z)(-L'_F/L_F)$ with the omitted Euler terms removed and $B/(z-1/2)$ subtracted for the trivial character only. Absolute convergence above and reflection with $\bar\psi$ give the result. Alternatively §4.2 checks the abelian product including inertia, since every residue root occurs with the same multiplicity among characters trivial on inertia.

This also explains the relative reading. With $F$ the degree-eight base, $L$ the degree-24 top and trivial $\chi$, the subgroup sum reads the base. Subtract the identity **inside** the sum. The remaining transform has order coefficient $\mathrm{ord}\,\zeta_L/24-\mathrm{ord}\,\zeta_F/8$ before smoothing. The two inverse turns share it equally. This is the [cylinder normalization](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md) with the ordinary zeta argument set to twice the Super Zeta variable. The uniform upper bound on $E_c$ remains to prove independently.

## How the long paper gets individual Artin orders

**Long §2, pp. 9–10.** The regular representation gives $\mathrm{ord}\,\zeta_L=\sum_\chi\chi(1)\mathrm{ord}\,L(s,\chi)$. Brauer induction into linear characters, abelian factorization and Aramata–Brauer confine all strip divisors to zeros of $\zeta_L$. Lemma 2.2 still needs $d_\chi(y)=\mathrm{ord}_{1/2+iy}L(s,\chi)\ge0$. Reciprocity controls the order at one, the functional equation handles the other side, and induction to a rational Galois closure has no trivial constituent for a nontrivial irreducible. The local inertia calculation identifies the induced determinant even at ramified primes. With poles excluded, the completed zeros follow from the regular product.

**Long §§4.1–5, pp. 16–21.** Corollary 4.1 realizes the stronger $U_L$ of (2)–(3), p. 8, with common rectangles $n\mathbf1_{[0,\beta)}$ and mesh $\beta/\lceil e^T\rceil$. Equation (7) is a one-sided explicit formula. Positive support kills reflected prime terms, leaving both endpoint evaluations for the principal character, the zero sum and a logarithmically weighted transform error.

Proposition 5.1 independently shifts two tests on a fine mesh. The same averaged transform must work for every label and separation and stay nonzero at the target. Equation (9) takes the total, identity and complement **before** upper bounds. These read $Z_{\mathbb Q}$, $Z_L/m$ and $Z_{\mathbb Q}-Z_L/m$ up to controlled errors. Gaussian averaging in (11) multiplies centered zero $z$ by $\exp(R(z+\nu z^2)+hz)$. Varying $\nu$ separates leading rates. A bounded shift $h$ chooses a positive contribution from a conjugate pair. First rule out right-hand rational zeros, where real ones are already excluded. The complement then gives the other sign for $L$, including a real leader. Corollary 5.2 uses $R=T^{1/3}$ and a width chosen for the selected frequency.

**Long §6, pp. 21–25.** Theorem 6.1 uses the line and step inequality (2). The signed explicit formula (12) expresses $2(M-P)$ as the sum of orders times Fourier correlation weights plus a continuous error. Random starts in half-unit cells are independent across any prime shift since $\log2>1/2$. Keeping at most one start per cell and label approximates the weighted test $(2\chi(1)+2\Re(\chi(\tau)e^{-i\gamma u}))/u$ on $[U,V)$. With $H=\log(V/U)$ the diagonal costs $O_\beta(1+H)$ against a selected term of order $H^2$. Variation and the unit zero count control leakage. Divide by $H^2$, send $T\to\infty$, then $\epsilon\downarrow0$, then $\beta\downarrow0$. Orthogonality leaves $2m(1+\mathbf1_{\gamma=0,\chi=\bar\chi})d_\chi(\gamma)/\chi(1)\ge0$.

**Long §8, pp. 27–29.** Starting instead from §7, subtract the other cross term $J_c=q_c-Be^{-x/2}/m$. The character-weighted Laplace transform $Q_\chi$ in (13) gives $\lim_{\epsilon\downarrow0}\epsilon Q_\chi(\epsilon+i\gamma)=-W(i\gamma)d_\chi(\gamma)$ by (14). Lemma 8.1 applies (1) to finite randomized separated starts. Nonadjacent cells have joint density $1/16$ and the omitted near pairs cost $O(A^2/\epsilon)$ for amplitude bound $A$. §7 justifies the limit in (15). Average the tests $2d+2\Re(\omega\chi(\tau)e^{-i\gamma t})$, $d=\chi(1)$, over $\omega=1,i$. Schur orthogonality removes the linear terms and phase averaging removes the unwanted product. A negative order would produce positive growth of size $\epsilon^{-2}$ against the $\epsilon^{-1}$ upper bound. This argument includes $\gamma=0$ without a separate coincident-frequency factor.

The two routes share the volume and carry estimates. For a Dedekind-only replacement the narrower goal is the two-interval upper bound, even with every arbitrarily small positive exponential loss, for each required field and all classes. For the Artin sign argument one would also need the many-interval estimate or a separate proof of (15). The [later criteria](Applications-I.md) make the distinction quantitative.
