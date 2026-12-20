# From the quartic to three projections

*Nick Scott · 19 December 2026*

At $p=59$ the point $(12,2)$ satisfies $12^2+23\cdot 2^2=4p$. It has three different readings in this construction. One rounded projection has integer label $1\,916\,044$. Two perpendicular squared projections recover $236$. Three squared projections recover the point $(26,24)$ on the shell for $59^2$. These calculations answer different questions about the same point.

## 1. What the quartic supplies

I use the [original coefficients](../../../../lean/SuperZeta/Meme.lean). Put
$$
\begin{aligned}
N&=465x^2-183x-659,& D&=155x^2+396x-936,& A&=N-D,\\
Q(x,y)&=Ay^2+(N-3D)y-N-2D,\\
H(x)&=\frac{3D-N+\sqrt{A^2+4N^2}}{2A},& h&=H(e).
\end{aligned}
$$
The curve has total degree four. The substitution $s=2y+3$ gives $As^2-4Ns-A=0$ after multiplication by four. The two slopes therefore have product $-1$. For $D_s(u,v)=(u+sv)^2/(1+s^2)$ the identity
$$
 D_s(a,\sqrt{23}b)+D_{-1/s}(a,\sqrt{23}b)=a^2+23b^2
$$
holds at every parameter. When this sum equals $4p$ the depth in the original $64n^2$ window is $16n^2-p$ after division by four. The [perpendicularity](MemeFrame.lean) is exact, independently of the accuracy of $h$. The same two directions give zero overlap in [the rotation calculation](RotationGeometry.lean) at imaginary displacement zero.

## 2. Which quantity approaches $\pi$?

The value $h$ is fixed. [The certified crossing](MemeLimit.lean) is at a unique $x_*$ on the branch $x\ge 5/2$, where $H$ decreases and $H(x_*)=\pi$. The two gaps have different sizes.
$$
\begin{aligned}
8.682007272724 &<10^{20}(\pi-h)<8.682007272726,\\
2.2636040061208 &<10^{19}(e-x_*)<2.2636040061210 .
\end{aligned}
$$

Write $B_n=\binom{2n}n/4^n$. The [quartet and factorial limits](MemeStirling.lean) connect the earlier radii $R_n$ to the same coefficients. For the sequence of quartet roots constructed there,
$$
 \frac{R_n}{2n}\to\pi,\qquad
 n\left(\frac1{nB_n^2}-\pi\right)\to\frac\pi4,\qquad
 n\left(1-\frac{R_n B_n^2}{2}\right)\to\frac14 .
$$
Replacing $\pi$ by $h$ in the normalization leaves a limiting ratio $h/\pi<1$.

Two different approximations start exactly at $h$.

* The [Stirling target](StirlingTarget.lean) is $V_n=e^{-1/(4n)}/(nB_n^2)$. Set $x_0=e$ and $x_{k+1}=x_k-Q(x_k,V_{10^6\cdot 2^k})/1820$. The [step estimates](QuarticProgress.lean) and [iteration](QuarticWalk.lean) show $H(x_k)$ increases strictly and $0<\pi-H(x_k)\le 10^{-18}8^{-k}$. The definitions require no value of $\pi$.
* The [inverse sine correction](MemeCorrection.lean) uses $\pi=h+\arcsin(\sin h)$ on the principal branch. The [finite expansion](MemeTruncation.lean) gives
$$
 0<\pi-\left(h+\sum_{j=0}^{m-1}\frac{B_j}{2j+1}\sin^{2j+1}h\right)
 \le \frac{B_m}{2m+1}(\pi-h)^{2m+1}.
$$
In particular $h+\sin h$ has error less than $1.1\cdot 10^{-58}$. This correction uses the period of sine. It makes no claim of algebraic generation of $\pi$ from $e$.

## 3. Why one rounded projection works on a finite ellipse

For nonnegative integers $a,b$ satisfying $a^2+23b^2\le 64000^2$ we have $b\le13344$. Uniformly over $h\le z\le\pi$ the error in replacing $18963(2z+3)\sqrt{23}$ by $844244$, multiplied by $b$, is less than $1/2$. Therefore
$$
 J=\left\lfloor 18963(a+(2z+3)\sqrt{23}b)+\tfrac12\right\rfloor
 =18963a+844244b .
$$
Since $4589\cdot844244\equiv 1\pmod{18963}$ and $b<18963$, we recover $b=4589J\bmod 18963$ and $a=(J-844244b)/18963$. This is [a finite injectivity theorem](MemeReadout.lean). The real slope alone would not justify rounding at unlimited radius. For $4p=a^2+23b^2$ the stated radius reaches $p=1\,024\,000\,000$.

The [separate scan](../prime-lists/meme_scan.py) uses integer inequalities to enclose both roundings. It checked 52,005,085 primes and decoded 8,667,073 represented norms, with largest $b=13344$ and largest label $11\,331\,286\,454$. Run `python -B meme_scan.py` from `prime-lists` with NumPy installed.

## 4. Three squared colors

For $z=x+iy$ write $R=x^2$, $G=(x+\sqrt3y)^2/4$ and $B=(x-\sqrt3y)^2/4$. A sixty-degree rotation cycles the three **unoriented** lines. The [old quaternion rows](MemeTriad.lean) read
$$
 \frac23(R+G+B)=|z|^2,\qquad
 \frac23(2R-G-B)+\frac{2i}{\sqrt3}(G-B)=z^2,\qquad
 32RGB=|z|^6+\Re(z^6).
$$
For $z=12+2i\sqrt{23}$ the colors are $144,105+12\sqrt{69},105-12\sqrt{69}$. Now $z^2/2=26+24i\sqrt{23}$. Taking norms gives the prime-square claim. Under conjugation the last two colors interchange. Under negation all three stay put. In [the Dottie application](DottieTriad.lean) the colors determine which of two transverse coordinates has greater absolute value. Keeping its sign distinguishes the antipodes, and its square is at least half the transverse squared length. The common real coordinate is retained separately.

## 5. The cubic test for the two forms

Take $p=x^2+xy+6y^2$ or $p=2x^2+xy+3y^2$. For each form [the cubic identities](TriadCubes.lean) supply integers $U,V$ for integer input, with $U^2+23V^2=4p^3$. In the first case $U=2x^3+3x^2y-33xy^2-17y^3$. In the second $U=3x^3-15x^2y-21xy^2+4y^3$. The color equation is
$$
 X(X-3p)^2=U^2 .
$$
The first form gives the root $X=(2x+y)^2$. For the second, each $r^3-6r-3=0$ supplies $X=((x+y)r+y(4-r^2))^2$. At nonzero rational input the second equation has [no rational root](TriadRational.lean). Indeed a rational root would give a rational trace $t=U/(X-3p)$ satisfying $t^3-3pt-U=0$. The inverse substitution in the proof would then give a rational root of $r^3-6r-3$.

One must distinguish these squared projections of **one vector** from the signed differences of **counts on entire shells**. A change of direction in this calculation preserves the depth. A change of shell can change how many lattice points are present.

## Verification

The Lean 4.37 scope `meme-rotation` contains the indicated identities, bounds, decoding, limits and dichotomy. A local replay of the closure checked 69 modules and 2,079 declarations, including 908 public theorems. The numerical scan is separate. The analytic use of rotation weights at arbitrarily large cutoff requires its own estimates.
