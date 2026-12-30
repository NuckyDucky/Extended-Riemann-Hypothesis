# Ordered columns and the quadratic split

**GOOD NEWS.** The ordered proof and proposed \(4r+45\le5w,\ C=500\) arithmetic check out. With the same three side bounds a single auxiliary width suffices for **\(4r+5\le5w,\ C=308\)**. The following refinements are mathematical checks by hand, separate from the existing Lean receipts. I checked matching object and source hashes for [Ordered](../PrimeOrbOrdered29.lean) (afbc95590ebb0e) and [Sides](../PrimeOrbSides29.lean) (9c1c62f2de383b), and read [Split](../PrimeOrbSplit29.lean) as work in progress.

## The checked mechanism

The reflected top contraction uses the selected second letter \(d\) at its second face and the earlier letter \(b\) at the opposite face. Its equation is supported on rows of second letter \(b\). Selecting a last active letter after choosing the kernel vector justifies ignoring \(b>d\). Ties at the last letter require the entire diagonal, hence \(m(m+1)/2\). Injectivity of both embeddings is what turns the target reading into the one nonzero coefficient at the chosen row.

For label widths \(v_j\) use \(u_j\le w-v_j\) in the increasing factor. Reflection is valid for the saturated surrogate, since the actual reflected widths satisfy \(v'_j=u_j\le w-v_j\) and \(u'_j=v_j\). For \(N=2^w,\ \lambda=4^i/N,\ m=c\lambda\), put
\[
 L=\sum_{v_j\le i}4^{v_j-i},\qquad R=\sum_{v_j> i}4^{i+1-v_j}.
\]
The normalized row count is at most \(L/c+R(c+1/\lambda)/8\). Any \(c\le4\) gives \(m\le N\) for \(i<w\). Check integrality separately.

The insertion and deletion inequalities at a score maximum give \(4p^2\le10\sum d+ap\), replacing \(a\) by \(10-a\) on the right. The tent sums \(T_h=\sum(h-d)_+\) satisfy \(T_h\le\lfloor(10h+a)^2/160\rfloor\) by maximizing over the number of active letters, with \(T_1=0\) if \(a\le3\). Independently of the finite Lean recurrence,
\[
 \sum 4^{-d}=\frac94\sum_{h\ge1}4^{-h}T_h .
\]
Round the first four terms and use the quadratic without rounding thereafter. The three exact bounds at \(a=3,5,9\) are \(387521/491520,\ 137533/98304,\ 1154249/491520\), all below \(0.8,1.4,2.35\). The total unrounded series uses the moments \(1/3,4/9,20/27\). The ten-ghost argument forces all identical widths onto one side, at distance at least four. With \(\lambda\ge64\), the proposed costs are at most \(0.992090,0.993076,0.989063\).

## A single ghost pays the triangular correction

Add one ghost at \(\lfloor w/2\rfloor\). Use the linear score coefficient 1, so Split.oriented applies at \(4(r+1)+1\le5w\). After reflection if needed \(10i+a\ge5w,\ i<w\). The ghost lies at either central integer. For \(\lambda\ge2\) it is on the left and contributes at least \(1/(2\lambda)\) to the measured left mass. Only genuine letters count toward rows. With the coarse side caps \(L_0,R_0\), the real charge is at most
\[
 L_0/c+R_0 c/8+(R_0/8-1/(2c))/\lambda .
\]

| Case | \(c=m/\lambda\) | Upper bound |
|---|---:|---:|
| \(a\le3\) | \(3/2\) | \(0.973959\) |
| \(a=5,\lambda=2\) | \(5/2\) | \(0.985\) |
| \(a=5,\lambda\ge4\) | \(11/4\) | \(1743/1760\) |
| \(a\ge7\) | \(4\) | \(0.9875\) |

The only smaller possibilities are \(\lambda=1\) and \(1/2\). At 1 the ghost lies on the left, at distance zero. At \(1/2\) a right ghost requires \(a=5\) by orientation and the singleton bound. Otherwise it is a left ghost at distance zero. Subtract one from the corresponding mass. Take \(c=2\) for \(a=5\), \(c=4\) for \(a\ge7\). The charge is at most \(0.9375\). All choices give integer \(m\ge1\). Since \(311\cdot1743=542073<542080=308\cdot1760\), Ordered.binary applies. A finite recurrence requiring radius at least five can use \(w+5\) throughout the mass bound and cancel \(4^5\).

The implementation in [Fifths](../PrimeOrbFifths29.lean) equivalently subtracts a fee of at least \(N/2\) for the ghost before normalizing, uniformly on both sides. Its integer scale \(l=2\lambda\) satisfies \(2l4^i=Nl^2\) and \(2l4^{w-i-1}=N\), so the factors 480 and 960 in Pays agree with this calculation. At \(\lambda=1\) the uniform fee gives the looser valid bounds 0.975 for the centered choice and 0.9625 for the upper choice.

## Tighter height

Rounding through \(h=8\) for \(a=5\) reduces its mass to at most \(35152045/25165824<1.39682\). Keep the preceding choices except in the centered case with \(\lambda\ge4\). Use \(c=11/4\) for \(\lambda=4,8\), \(45/16\) for \(16,32\), and \(181/64\) thereafter. The single-ghost formula gives upper bounds \(0.987190,0.987618,0.987701\) respectively, each below \(241/244\). This gives **\(C=241\)**.

The centered bound itself is nearly exact. Sort the left distances and write \(g(p)=\lceil(4p^2-5p)/10\rceil\). The first \(p\) distances sum to at least \(g(p)\). The increments of \(g\) are nondecreasing, beginning \(0,1,2,2,3,4,5,5,6,7\), then repeating with eight added every ten terms. This sequence simultaneously maximizes every tent because \(T_h\) is the maximum over \(p\) of \(ph\) minus the prefix sum. Hence the sharp one-sided supremum is \(4/3+(4^{-2}+4^{-5})/(1-4^{-8})\). Squaring that cap in the continuous two-side bound makes \(C=240\) insufficient **for that estimate**, without ruling out better coupling.

One can also price the kernel equations separately. Across rows have one-norm at most \(Nm\,2^{u_j}\le2^{2w+1+d}\) with \(d=i-v_j\), and reflected rows are supported at one letter with one-norm at most \(N2^{v_j}\le2^{2w}\). If the row exponents are \(p_j\), a box of side \(2^{Cw}\) needs only \(\sum_j(Cw+p_j)<CwNm\), by multiplying the individual output counts. The extra exponent above \(2w\) per normalized variable is at most \(\sum_{left}(1+d)4^{-d}/c\). The prefix count through distance \(d\) is at most \((10d+9)/4\) from the subset bound. Summation by parts with the decreasing weights gives a bound \(9/4+(5/2)(16/9-1)=151/36\) before division by \(c\). Since \(c\ge3/2\), the normalized extra is at most \(151/54\). Thus the \(241/244\) charge gives **\(C=161\) for \(w\ge683\)** because \(163(241/244)+151/(54w)<161\). This uses a refined pigeonhole lemma.

## Why five per four is the limiting slope here

Take \(w=4n>0\), one term at every width \(v=0,\ldots,w\), with an extra copy at every multiple of four and \(u=w-v\). There are \(5n+2\) terms and reflection preserves the profile. For any \(1\le m\le N\) the true minimum in each row switches once at an index \(0\le i<w\), since \(1\le\mathrm{tri}(m)<N^2\). The charge above is therefore exact. At \(i\equiv0,3\pmod4\), one of \(L,R\) is at least 2 and the other at least 1. At residues 1 and 2 the bounds are \(3/2,11/8\) in either order. Thus \(LR\ge2\) for every possible switch. AM–GM gives charge at least \(\sqrt{LR(1+1/m)/2}>1\). No choice of height can make this **row-count criterion** work there. This proves asymptotic sharpness of its slope. It says nothing against actual separation or another construction.
