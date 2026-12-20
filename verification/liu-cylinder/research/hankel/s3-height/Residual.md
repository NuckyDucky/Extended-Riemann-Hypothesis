# Bounding the difference of the two moment series

The first [coefficient estimate](README.md#1-from-66-moments-to-all-degrees) bounded the two moment sequences separately after they ceased to agree. I can keep the cancellation between them. With exactly the same three matrices and 70 Taylor coefficients of the same three entire functions, the resulting estimate is

$$
\boxed{\displaystyle \sum_{k\ge0}(k+1)|a_k-b_k|<2\cdot10^{-167}.}
$$

This raises the ceiling on the coefficients of the test polynomials from $10^{31}$ to $10^{83}$. The degree is unrestricted. A failure of the full integer criterion would therefore need a coefficient larger than $10^{83}$ in absolute value.

## The recurrence supplied by the last column

Write $r=33$, let $G,J,A$ be the Gram matrix, shifted matrix and symmetric shift from [the original comparison](README.md), and write $v=Ae_{r-1}$. This is the solution of

$$
Gv=(a_r,a_{r+1},\ldots,a_{2r-1})^\mathsf{T}.
$$

We know $A^je_0=e_j$ for $0\le j<r$. Applying $A^k$ to $A^re_0=\sum v_i A^ie_0$ and taking the inner product with $e_0$ gives $b_{k+r}=\sum_{i<r}v_i b_{k+i}$. Define

$$
Q(z)=1-\sum_{i<r}v_i z^{r-i},\qquad
\mathcal A(z)=\sum_{k\ge0} a_k z^k,\qquad
V=[Q\mathcal A]_{<r}.
$$

The brackets keep degrees strictly below the subscript. Since $a_k=b_k$ for $k<2r$, the series $\mathcal B(z)=\sum b_k z^k$ equals $V/Q$ as a formal power series. This uses only the first two blocks and one linear solve.

## Clear denominators before bounding the error

Put $P=P_0P_1I$ and $L=-(P_0'P_1I+P_0P_1'I+2P_0P_1I')$. Then $Y=L/P$ is the pole-free logarithmic derivative in [the arithmetic calculation](README.md#2-arithmetic-input-and-regularization). The standard factor occurs twice in the derivative and once in the common denominator. With

$$
D_*(z)=z^3-\tfrac{25}4z^2+13z-9,\qquad T=[D_*Y]_{<3},
$$

the four-term difference gives $z^3\mathcal A=D_*Y-T$. The exact numerator of the error is

$$
R=D_*Q L-(QT+z^3 V)P=z^3 Q P(\mathcal A-\mathcal B).
$$

In particular $[R]_{<69}=0$. This is an exact algebraic cancellation from the matched moments. I use it before taking absolute values. The numerical check that the first 69 enclosures contain zero tests the implementation only.

## The two coefficient norms

For $F(z)=\sum f_k z^k$ put

$$
\|F\|_*=\sum_k(1+k)|f_k|,\qquad
\|F\|_w=\sum_k(1+k/67)|f_k|.
$$

Both are submultiplicative by multiplying the weights. If $E$ vanishes below order 66, then

$$
\|EF\|_* \le \|E\|_*\|F\|_w
$$

because $i+1\ge67$ implies $1+i+j\le(1+i)(1+j/67)$. Thus, writing $\mu(F)=|f_0|-\|F-f_0\|_w$, a positive margin gives $\|1/F\|_w\le1/\mu(F)$ by the geometric series. As $R/z^3$ starts at order 66, this proves

$$
\|\mathcal A-\mathcal B\|_*
\le\frac{\|R/z^3\|_*}{\mu(P_0)\mu(P_1)\mu(I)\mu(Q)}
\le\frac{\|R\|_*}{\mu(P_0)\mu(P_1)\mu(I)\mu(Q)}.
$$

## Outward bounds

For each factor $F=P_0,P_1,I$ write $F_*$ for its Taylor polynomial through order 69. With $K=70$ and the bound $B_F$ on the disk of radius 1024 from [the entire-function estimates](README.md#entire-function-bounds), both $\|F-F_*\|_*$ and $\|F'-F_*'\|_*$ are bounded by

$$
e_F=2B_F(K+1)^2/1024^K.
$$

Indeed the respective weights of omitted coefficients are $j+1$ and $j^2$ for $j\ge K$. The majorant $(j+1)^2/1024^j$ has consecutive ratio less than $1/2$. Subtract $e_F$ from the margin computed for $F_*$. The coefficients of $Q,V,T$ come from the first 69 coefficients of $Y$ and need no analytic truncation error.

Let $R_*$ use the three Taylor polynomials in place of the three factors in $P,L$. For a product of three factors, if the truncated norms are bounded by $a,b,c$ and the errors by $e,f,g$, telescoping bounds the error by

$$
e(b+f)(c+g)+af(c+g)+abg.
$$

I sum these errors with the displayed multiplicities in $L$, multiply by $\|D_* Q\|_*$, and add the product error of $P$ times $\|QT+z^3V\|_*$. The polynomial part requires only orders 69 and higher, since $\|R\|_*\le \|R_*-[R_*]_{<69}\|_*+\|R-R_*\|_*$. The [interval computation](residual_w.py) gives the following outward bounds.

| Quantity | Direction | Bound |
| --- | --- | ---: |
| $\mu(P_0),\mu(P_1),\mu(I),\mu(Q)$ | lower | $1.0224,\ 17.5538,\ 0.3217,\ 0.6120$ respectively |
| $\|R_*-[R_*]_{<69}\|_*$ | upper | $4.608\cdot10^{-167}$ |
| $\|R-R_*\|_*$ | upper | $2.289\cdot10^{-167}$ |
| Weighted error on the two sequences | upper | $1.952\cdot10^{-167}$ |

The verifier uses the interval endpoints directly. Run [verify.py](verify.py) as described in [the main calculation](README.md#reproduce-the-calculation).

## Return to the prime cutoff

In the quadratic form, at most $k+1$ ordered pairs lie on the diagonal $i+j=k$. The positive model gives, in every dimension and for every row of height $h$,

$$
F(p)\ge -2\cdot10^{-167}h^2.
$$

At stage 10 the [omitted prime powers](README.md#3-removing-prime-powers-above-the-finite-cutoff) cost at most $65/72$ and $h\le10$. From stage 11 onward the tail is at most $65/108$, since $(11/10)^4<(2/3)(1+6/5)<(2/3)e^{6/5}$. At height $10^{83}$ the model costs at most $1/5$. Their sum is less than one. The finite checks at stages 0 through 9 are unchanged.

[ResidualBudget.lean](ResidualBudget.lean) formalizes the counting, positivity transfer and final bound with the weighted residual estimate and prime tail supplied. The identification of the field data and the interval estimates above remain outside Lean. To remove the height restriction by this method one would need positive models with arbitrarily small weighted errors.
