# What does the geometry measure?

I want to use our own equality test as the running example. This is a reconstruction of the published mathematics. It makes no claim about the authors' private route to the ideas. I use [our Lean argument](TensorRoute.md) to track which part we actually spend, [the interval argument](Frobenius.md) for Liu's use, and the linked OpenAI sources for the shared mathematics. Liu's long bibliography uses [47]–[53] for these papers.

## 1 · Start with one copy of a label

Put a coordinate at each of four sites $a,b,c,d$. A leg is just an index of the array, with a specified location. At one site we may combine all its indices and apply a linear map. A tensor restriction applies such maps separately at each site. The placement matters because a joint operation on separated indices would be a different operation. A tensor product runs two arrays in parallel. A direct sum tags the alternatives by disjoint coordinate blocks at every site in its support.

The shared label $D_S(q)=\sum_{j=1}^q\bigotimes_{s\in S}e_j$ means that all the sites in $S$ read the same symbol. At two sites it is the identity matrix. In our example $q=2^w$ and the target is

$$
Y_{abcd}=\mathbf1_{a=c}\mathbf1_{b=d}=D_{\{a,c\}}(q)\otimes D_{\{b,d\}}(q).
$$

Our character rows and Taylor columns already give both tests exactly by pairing with their duals. If I relabel by an injective code, equality is preserved. The opposite implication from the coded target back to the ordinary crossing is what makes the comparison exact in the current proof. See [shared labels and restriction](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L593-L624) and [placement conventions](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L120-L148).

## 2 · First try the ranks we already know

Arrange rows as $(a,b)$ and columns as $(c,d)$. I get the identity of size $q^2$. Swap $b,d$ and order the columns to match and I still get the identity. Group $a,c$ together and I get rank one. Each flattening measures one cut. Rank multiplies under tensor product, adds under a tagged direct sum and cannot increase under a restriction.

Take a weighted list of four-site traces from our proof. Cutting the cycle in one direction expands a term into at most $2^{2v}$ outer products. The other cut gives $2^{2u}$, with $u+v\le w$. One term can be cheap on the first cut, another cheap on the second. To add their ranks I must choose the **same arrangement of all rows and columns**. The two extreme budgets $(w,0)$ and $(0,w)$ already pass both separate numerical lower bounds from Appendix D. This says nothing about their fitting $Y$. Our [calculation from Liu's D.1](Supplements.md) retains both modular and ordinary errors and gives $40/89$ of the full dimension in each cut. This is the exact limitation of that calculation.

## 3 · Turn rank into a price for several distances at once

A spectral point assigns a nonnegative number $\varphi$ to each tensor, monotone under restriction, additive on direct sums and multiplicative on products. Rank for a fixed cut is one example. In base-two logarithms $h=\log_2\varphi$ makes the cost of a product a sum. For $q=2^w$ the cost of the two-site label is $w$ times the price of the binary label. A cut charges 0 or 1 for that binary label depending on whether it separates the sites. The collection of binary prices induces distances or pseudodistances. The hard issue is which simultaneous distances survive **all** allowable operations. [The spectral definition and comparison result](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L593-L624) give the setting.

Now put the four points on a unit square in cyclic order. In a Euclidean evaluation with the wire normalization, two diagonal labels cost $2\sqrt2\,w$ bits of length. The four boundary wires of one cyclic product cost $2u+2v\le2w$. Their difference is $2(\sqrt2-1)w$. That number explains why a plane is useful. It is an illustration for exact labels. An actual proof must still charge the direct-sum tag, handle coefficients, the allowed error and the modular correction, and justify the existence of an evaluation with those prices. Simply drawing the square proves none of these. The Lean route uses a non-tree configuration to obtain a usable price. Its scale and normalizations are recorded [here](TensorRoute.md).

## 4 · Allow both sorts of error

The field of coefficients matters. If the fitting equation permits an arbitrary multiple of a large integer in each entry, the usual real norm of the difference may be enormous. If the equation also permits a tiny real remainder, merely reducing entries modulo an integer can lose the remainder or require a denominator. Liu's determinant proof uses integer minors after clearing denominators and counts how much smallness and divisibility can coexist.

In the [high-precision theorem for shared labels](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1483-L1501) an approximation $Y_m=A_m+P_m+N_m$ has a large divisible part $P_m$, a small real part $N_m$ and a controlled clearing exponent $h_m$. In its stated high-precision regime the spectral budget of $A_m$ plus $\Delta(S)\log_2(2+h_m)$ must cover the label value up to $o(m)$. Its precision parameter tends to infinity. Our fixed $A=40$ example uses a different quantifier. Passing from the entire family of alleged cheap fits to the required precision is part of the obstruction argument.

## 5 · Where the Euclidean evaluation comes from

The [dimension argument](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1279-L1308) assumes a first missing Euclidean dimension. With the available $k$ dimensions one can prove a lower bound on shared wires with both errors. The failure to extend the configuration also gives an exclusion for cubes. The ensuing compression, reduction to permutation calls and shorter routing construct a computation that violates the lower bound available in those same $k$ dimensions. This rules out a first missing dimension. A separate compatibility construction then gives functionals on finite Euclidean configurations. This is the long paper's [49] route. Our project implements a direct diagonal contradiction for its own four-site rule, described in [steps 2–4 of our proof](TensorRoute.md). The two arguments have related mechanisms and distinct statements.

## 6 · Pass from geometry to arithmetic

Let $n_v$ be the normalized local degree. A scalar obeys $\sum_v n_v\log|a|_v=0$. A tensor carries information about which indices can be joined. The geometric value $H$ charges placement and restrictions. A local value $P_{v,\lambda}$ additionally sees coefficient size. Products have additive value, local integral maps cannot increase the finite-place value, and moving a $q$-dimensional leg a distance $r$ costs at most $r\log q$. At scale $\lambda$ a scalar contributes $\lambda\log |a|_v$. For example, the finite loss of $p^a$ matches its archimedean cost $\lambda a\log p$. This fixes the sign. At finite places the cost of a shared label is its geometric price times $\log q$. The archimedean direct-sum rule in [48] includes an additional $\lambda/2$. See [the original adelic comparison A.1](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L305-L419).

For integral tensors the useful quantity is the loss of local value relative to $H$. The product inequality gives a global **upper bound** on the sum of those losses. A proposed prime excess must produce a large enough **lower bound** on the same loss. Our code achieves this via the price, readout, clock, gain and collision steps. Liu achieves it through the filtered volume and the explicit calculation of contacts.

## 7 · Which comparison is stronger?

| Input | What is fixed before the test | What the argument can use |
|---|---|---|
| [48, A.1](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L305-L419) | A totally imaginary field, a geometric functional, and comparison laws for each scale | Weighted expectations, operator-norm and movement bounds within that field |
| [52, Thm 4.2](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2361-L2406) | A common geometric functional, then a field and a scale | For each tensor take the local supremum $B_v(T)$ over admissible functionals. The integral loss $\sum n_v(H(T)-B_v(T))$ is bounded by the archimedean budget |
| [53, simultaneous comparison](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L255) | One $H$ and one probability law per rational prime on pairs of a place and a scale-one functional over $\overline{\mathbb Q}$ | Evaluate multiple tensors at the same realization, rescale placements to change $\lambda$, then take expectations |
| [47, Thm 8.4](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L12103-L12141) | A compatible filtered system of packets, flags and triangularizations | A bound on a weighted sum of local jet volumes with specified correction terms. Liu specializes this to scalar orders |
| Our two Lean theorems | A finite crossing model followed by the arithmetic transfer | An obstruction at unbounded widths and then a cofinal bound on prime weights for all directions |

For the **same admissible family** at a fixed place and scale, $P(T)\le B_v(T)$ gives $H(T)-B_v(T)\le H(T)-P(T)$. Taking expectation and averaging places gives the integral supremum bound from a compatible simultaneous bound. The extra power is that the latter keeps joint information. Two candidate values $(1,0)$ and $(0,1)$ on a pair of tests give coordinatewise suprema $(1,1)$, while every mixture has coordinate sum one. This elementary example explains the quantifier issue. It is not an independence proof for the arithmetic theorems. Comparing entire statements would also have to account for their field, coefficient and scale conventions.

The cylinder proof uses its own Lean prices. I am comparing what the papers supply, without identifying the Lean predicate with the entire statement of [52]. Neither the volume comparison nor a local supremum is literally the finite four-table assertion. A ranking of those two different statements would need an actual reduction.

## 8 · How Liu spends the simultaneous comparison

[47, introduction](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L557-L583) and [§8](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L12103-L12141) explain the chain. Auxiliary polynomials measure linear forms at chosen frequencies. Two triangular factorizations at infinity retain the same-embedding and conjugate-embedding kernels. Finite-place jets record contact at successive orders. Shared input makes it necessary to charge overlap once. Packet dispersion records what was lost by measuring leaves separately. The volume bound also includes the flag and determinant contributions and row norms.

In Liu's scalar specialization, unimodular minimum/maximum operations keep the level volumes. A cyclotomic carry supplies the desired interval up to controlled tails. The two estimates in [47, Lemma 9.6] dispose of the carry's self-pairing and mixed pairing. Equal exponents of a prime account for the relative different. Unequal exponents give exactly the translated Frobenius count. This is why the final cost can be written in terms of the lower field's discriminant and interval widths. See [the complete calculation](Frobenius.md).

## 9 · What we can remove from our route

Our new [input](LiuPrime.lean) uses the split indicator, one irrational multiplier and a Gaussian mesh. Our [proof of necessity and sufficiency](LiuGaussian.lean) compares the prime sum and a finite residue sum in both directions. No volume inequality or carry estimate occurs there. The price of that change is now visible as one precise prime bound. To establish the bound by the current matrix route, [the comparison file](CompareRoutes.lean) first obtains the old control, then the line, then the bound. That direction is useful as a check. It cannot supply independent evidence for the bound. A proof of the prime bound directly from the prime data would fill the input of [the new entry point](LiuCylinder.lean).
