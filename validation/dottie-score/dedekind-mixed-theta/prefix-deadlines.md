# Ordered prime pairs in the discriminant −23 sextic

Write $c_i$ for the $i$th three-cycle prime and $g_i$ for the $i$th completely split prime, excluding the ramified prime $23$. Each green prime matches two cycles. For a deadline function $d$, the two arrival inequalities are $g_j\le d(c_{2j-1})$ and $c_{2j}\le d(g_j)$. The proposed rate is $d(m)=m+\lfloor K_\varepsilon m^{1/2+\varepsilon}\rfloor$. A finite calculation measures one wait.

For $y=p-q$, write $f(y+\sqrt{23}\,j)=a+b\sqrt{23}\,j$, where $a=y^3-70y-1$ and $b=3y^2-24$. The norm is $a^2+23b^2$. Remove all factors shared with $m!\,|b|$, repeating until coprime. For a surviving prime $\ell$, the element $s=-a/b$ satisfies $s^2=-23$ and $f(y+s)=0$ modulo $\ell$. The Frobenius permutation has a fixed root and even sign, so it is the identity. The same argument applies at $-y$. Pairwise coprime gcds greater than one each supply a distinct green divisor no larger than the corresponding gcd.

At $151$ the five gcds are $167,173,211,223,307$. At $31$, exhaustive enumeration of all pairs of distinct differences gives only $1$ and $59$. This rules out the stated all-rank witness construction even with an unlimited deadline at that rank. Finite exceptions can be certified independently when studying the asymptotic rate.

## Reproducibility

From this directory run `python prefix_norm_deadline.py 151` and `python prefix_norm_deadline.py 31`. The default exclusion ends at the input cutoff. The earlier blind test is `python prefix_norm_deadline.py 151 302`. The search uses only the Python standard library.

For the formal replay, use the repository's pinned Lean 4.35.0-rc3 Mathlib environment. With the compiled Mathlib on the import path, compile `PrimeHornFrobenius.lean` to `PrimeHornFrobenius.olean`, add its output directory to `LEAN_PATH`, and run `lean -DwarningAsError=true PrimeHornPrefixDeadlines.lean`. The module prints its four axiom reports. [Lean source](PrimeHornPrefixDeadlines.lean) · [Replay](prefix-deadlines-replay.txt)
