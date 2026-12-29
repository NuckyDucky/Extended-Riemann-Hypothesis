# Exact recovery with faulty counts and a single forward walk

**Written theorem.** Use the cylinder's [independent prime axes](../../../../liu-cylinder/research/hankel/EllipseTower.lean#L11) and one fixed unnamed ellipse at height \(A+2B=12\). Let the dimension be \(d\ge2\). For any \(e,s\ge0\), the exact minimum number of adaptive visits guaranteeing recovery of the whole scalar trace after at most \(e\) arbitrary incorrect counts and \(s\) recognized erasures is
\[
 m=2e+s+2.
\]
Visits can stay put or go forward. After one initial point with coordinates \(O((m+1)d^2)\), the walk adds only zero or one to each exponent per visit, even on histories with incorrect answers. An erasure is a distinct lost observation. Repeating a location costs a visit, and every incorrect answer counts against the budget. The conclusion concerns the entire function on the chosen axes, allowing different starts or labels that give identical functions.

The [fixed schedules](HelixFaults.md) exhibit a sharp contrast. One incorrect count permits 22 axes in twelve fixed readings. Four adaptive visits handle every dimension.

## The actual scalar model

Use the two [lattice ellipses](../../../../liu-cylinder/research/hankel/FullTurn.md#1-what-the-camera-measures) and the original [scalar population](../../../../liu-cylinder/research/hankel/HelixAllTraces.lean#L13). Let \(\chi\) take values \(0,1,-1\) on residues \(0,1,2\) modulo three. For some tuple \(x_i\ge1\), \(P=\prod x_i\mid6\), the offset \(j\) gives
\[
 3 f(j)=\frac{12}{P}V +u\chi(V),\qquad V=\prod_i(x_i+j_i),\qquad |u|\le24 .
\]
Indeed [marks and grids_image](../../../../liu-cylinder/research/hankel/HelixMarks.lean#L15), [read_shift](../../../../liu-cylinder/research/hankel/HelixAlong.lean#L27) and [trace_model](../../../../liu-cylinder/research/hankel/HelixAllTraces.lean#L26) give exactly
\[
 u\in\{2b\chi(c)a:\ b,c\ge1,\ Pbc=6,\ a\in\{2,-1\}\}.
\]
The [color bound](../../../../liu-cylinder/research/hankel/HelixColorBound.lean#L30) also gives \(|u|P\le24\). Each admissible pair \((x,u)\) is realized. Distinct pairs give distinct functions. For example the decoder below identifies \(x\), and a single follow-up can read \(u\). For \(P=1\) only the all-ones tuple occurs. For \(P=2,3\) there is a single nontrivial factor. For \(P=6\) either one coordinate is six or two distinct coordinates carry two and three.

## A point that keeps working after every allowed step

The existing [selection theorem](../../../../liu-cylinder/research/hankel/HelixSelectPhase.lean) picks one point for one phase. Here a single explicit point identifies the profile after **every** bounded perturbation at once. It uses disjoint binary places for the two possible prime factors of \(P\).

Index axes by \(0\le i<d\), put \(k=\lceil\log_2 d\rceil\), and write \(i=\sum_{\ell<k}i_\ell2^\ell\) with bit digits. Define
\[
 a_i=\sum_{\ell<k} i_\ell4^\ell,\qquad
 W=16\cdot4^k,\quad R=4096(m+1)W,\quad t_i=1+a_i/W,\quad
 j_i^0=3\left\lfloor\frac{R}{3t_i}\right\rfloor .
\]
The sums \(a_i+2a_h\) are injective in the ordered pair \((i,h)\), since even binary places give \(i\) and odd places give \(h\). Also \(1\le t_i<17/16\).

For any \(j=j^0+r,\ 0\le r_i\le m\), put \(b_i=1+j_i,\ B=\prod b_i,\ h_i=x_i-1\). The bounds \(b_i\ge R/2\) and \(|b_i-R/t_i|\le m+2\) imply
\[
 |1/b_i-t_i/R|\le 4(m+2)/R^2 .
\]
Normalize the integer answer as \(F=3f(j)/B\). Writing \(C=12/P\) gives
\[
 F/C = 1+\frac{\sum_i h_it_i}{R} + E,\qquad
 |E|\le\frac{20(m+2)+8+48}{R^2}.
\]
Indeed \(\sum h_i\le5\), the only possible cross term in \(\prod(1+h_i/b_i)\) is \(2/(b_i b_h)\), and the signed part costs at most \(24/(2B)\le48/R^2\) by \(d\ge2\).

First round \(F\) to the nearest integer to obtain \(C\), since \(C\le12\) and \(\sum h_i t_i<6\). Then round \(WR(F/C-1)\) to the nearest integer, giving
\[
 \sum_i h_i(W+a_i).
\]
The second rounding error is at most \((20(m+2)+56)/(4096(m+1))<1/2\). For \(P=2\) or \(3\) the code specifies the one exceptional position. For \(P=6\) a six contributes at least \(5W\), while separate factors give \(3W+a_i+2a_h<4W\). Reading even and odd binary places now identifies both locations. Thus **every valid count identifies \(x\)** at every allowed point. If \(\chi(V)\ne0\), it gives \(u=(3f(j)-CV)\chi(V)\) as well. After checking the finite feasible list, assign every impossible answer a special invalid symbol, distinct from all profiles. Use a fixed fallback tuple only to choose its next increment. This uses exact counts, not rounding of the observations themselves.

The location size here is an exponent bound. It still permits large multipliers of the starting integer. For this **simultaneous profile decoder** the maximum starting exponent has to be at least \((m+1)(d-1)\). If two starting coordinates differ by at most \(m\), a permitted perturbation makes them equal. Swapping a profile's only factor two between these axes, with the same \(u\), then gives the same answer. Thus the intervals of \(m+1\) possible coordinate values must be disjoint. This argument assumes identification at every displacement, a stronger property than success just along the realized histories.

## Forward strategy and proof

Begin at \(j^0\). At each non-erased reply decode its reported profile \(x'\), using the fallback tuple for motion on an invalid answer. For the next visit increment exactly the coordinates where \(x'_i+j_i\) is divisible by three. On erasure, keep the location and try again. The increments stay within the proved box. If a reported profile was correct, the next non-erased visit is at a location that reads the true color, regardless of whether the previous color was correct.

At the end use a majority vote on profiles, followed by a majority vote on reported colors attached to that winning profile, dropping absent colors. There are \(n\ge2e+2\) non-erased replies. The true profile is a strict majority. Suppose \(b\) of the \(n\) replies have a wrong profile, including every invalid symbol. At most \(1+b\) visits in this sequence are potentially blind for the true profile, consisting of the first visit and those following an incorrect profile. Discarding the \(b\) replies with wrong profile leaves at least \(n-1-2b\ge 2(e-b)+1\) color readings, at most \(e-b\) of them wrong. This establishes both votes.

For the lower bound, every first location misses an affordable pattern. Choose a single axis, put \(x_i\in\{1,2,3\}\) there to cancel its offset modulo three, and put ones elsewhere. The [hidden labels](../../../../liu-cylinder/research/hankel/HelixCover.lean#L22) give distinct functions agreeing there. If at most \(2e+s\) visits remain, erase up to \(s\) of them and divide the remaining positions between the two functions, using at most \(e\) positions for each. Answer from the assigned function on the actual adaptive path. Each function is consistent with that transcript within budget. This proves necessity even with arbitrary later jumps.

## Arbitrary positive half-height

There is an exact extension in the number of visits. For \(d\ge1\) independent axes and \(N>0\), let \(k\) count factors three in \(N\), and \(l\) the prime factors congruent to two modulo three, both counted with multiplicity. With the same fault model the minimum is
\[
 2e+s+1+\mathbf1_{k l>0}.
\]
Use \(P\mid N,\ C=2N/P,\ Pbc=N\) in the original formulas, so \(|u|\le4N\). If \(k=0\), all-zero offsets see every profile. If \(l=0\), all-one offsets see every profile. These are phase choices. Lift once by [select_phase](../../../../liu-cylinder/research/hankel/HelixSelectPhase.lean#L32) and [phase_recovers](../../../../liu-cylinder/research/hankel/HelixPhaseInformation.lean#L55), then repeat that location. At least two functions occur by [hidden_labels](../../../../liu-cylinder/research/hankel/HelixCover.lean#L22) at \(x_i=1\) for all \(i\). The ordinary splitting of an adversarial transcript gives the matching lower bound. If \(kl>0\), every first visit misses some affordable pattern. One coordinate can be one, three or a prime divisor of \(N\) congruent to two. The previous two-trace lower bound applies.

For the remaining upper bound a common point identifying every profile throughout the box suffices. Here is a quantitative existence argument. Let \(K=\Omega(N)\) count prime factors with repetitions, let \(\tau(N)\) count divisors, put \(m=2e+s+2\), and set
\[
 V_0=2\tau(N)(d+1)^K,\qquad B_0=1+2K(m+1)^{2K}\binom{V_0}{2}.
\]
There are at most \(V_0\) pairs \((x,u)\), by allocating prime factors to axes or to a remainder and choosing one of two ellipses and a divisor of that remainder. Take \(j^0_i=3z_i\) with \(z_i\) in a common block of \(B_0\) consecutive integers starting at \(3N\). For two different profiles, at most \(2K\) coordinates differ. Fix the displacements on this nonempty set \(I\) only. Factoring the common coordinates out of the difference of the two mass terms leaves
\[
 C_x\prod_{i\in I}(x_i+3z_i+r_i)-C_y\prod_{i\in I}(y_i+3z_i+r_i).
\]
This is a nonzero integer polynomial of degree at most \(2K\). If \(C_x\ne C_y\) compare top coefficients. Otherwise compare coefficients missing one variable, using a differing coordinate. When any common coordinate exists, the factored-out product exceeds \(8N\). Avoiding zero of the remaining polynomial then precludes cancellation by the two signed terms. When all coordinates differ, add the difference of the signed terms to the polynomial. It is constant in \(z\) since the shifts are whole turns. The polynomial remains nonzero by the same nonconstant coefficient comparison. In the singleton case unequal profiles necessarily have different \(C\).

Each forbidden polynomial excludes at most \(2K/B_0\) of the grid by the elementary polynomial root bound applied inductively in the last variable. There are at most \((m+1)^{2K}\binom{V_0}{2}\) polynomials to avoid. Thus some common initial point works throughout the box. The same forward motion and two majority votes finish the proof. This argument gives polynomially bounded exponents in \(d,m\) for each fixed \(N\). The explicit \(N=6\) decoder above improves those exponents and avoids searching the grid.

[HelixForward.py](HelixForward.py) checks the exact integer decoder at every displacement in \(\{0,\ldots,5\}^d\) for \(d=2,3,4\), and at two axes it tests one wrong count and one erasure over all placements, true traces and feasible false reports plus an invalid reply. Log · [fixed table and shared source evidence](HelixFaults.md)
