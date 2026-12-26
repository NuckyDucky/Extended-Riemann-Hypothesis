# Ordered Hamilton words without intermediate decoding

I keep the ordered product until the final reading. Use coordinates $1,i,j,k$ with $ij=k$, and digits $0\le a<q$, $q\ge2$. All products are genuine Hamilton products. Conjugating every letter and the probe by the same nonzero quaternion carries a word to its conjugate and leaves every real probe invariant. A component in the original frame can itself be read as $-\Re(Wi)$, and similarly for j and k. Move the frame with the word when using these readings. The modular operations below refer to the integral coordinates **in this frame**.

## The original short instruction

For $Q_a=(1,a,1,0)$,
$$
 Q_aQ_b=(-ab,a+b,2,a-b),\qquad
 \Re(Q_aQ_b(0,q+1,-m,q-1))=-2(qa+b-m).
$$
But for any positive digit b, both $Q_0Q_b$ and $Q_bQ_0$ are pure, of squared norm $2(2+b^2)$. Their squares are identical negative reals. In particular the words 0101 and 1010 both equal $-6$. No later probe of the product can distinguish them.

| q | distinct full products at lengths 1 through 6 |
|---|---|
| 3 | 3, 9, 27, 79, 218, 596 |
| 5 | 5, 25, 125, 615, 2922, 13783 |

These finite counts follow by starting with the singleton identity and replacing the set at each step by all products with one digit appended on the right, deduplicating exact integer quadruples.

## A free dictionary with a calibrated two-digit probe

Take positive even $r$ with $M=1+r^2\ge q$. In particular r can be 2 for both examples. Set
$$
 D=1+rj,\quad E=Di=i-rk,\quad X_a=D+aE,\quad
 N=(0,2rq,-mM,q(1-r^2)-M).
$$
The order matters. I get $ED=Mi,\ DE=(1-r^2)i-2rk,\ E^2=-M,\ D^2=2D-M$. Thus
$$
 \Re(X_aX_bN)=-2rM(qa+b-m).
$$
Indeed the imaginary coordinates are $(Ma+(1-r^2)b,2r,-2rb)$. The coefficient q belongs on the first digit.

Since $X_aD\equiv2D\bmod M$, every nonempty product satisfies
$$
 W=X_{a_1}\cdots X_{a_n}\equiv 2^{n-1} X_{a_n}\pmod M.
$$
The real coordinate is a unit modulo M because r is even, so M is odd. Dividing the i coordinate by it gives the final digit without knowing n. Cancel this factor on the right by multiplying by its conjugate and dividing by its squared norm $M(1+a_n^2)$. No nonempty product is the identity since every squared norm exceeds one. This proves uniqueness for all finite words, with no intermediate recoding. The proof requires no primality assumption on M.

**Keeping the original letters.** One can instead insert the same separator $T=1+rk$ at each seam, producing $W=Q_{a_1}TQ_{a_2}\cdots TQ_{a_n}$. The identity $TQ_aT=2T-M\bar Q_a$ follows by adding $TQ_a$ to its conjugate and multiplying on the right by T. Hence $TW\equiv2^{n-1}TQ_{a_n}\bmod M$, and the real and i coordinates of $TQ_a$ are $1,a-r$. The same ratio plus r decodes the last digit. Cancel the letter, then the separator if a prefix remains. For a matching probe put $L=1+2r^2,\ d=q-1-rm$. Direct multiplication gives
$$
 \Re\big(Q_aTQ_b\,(-rd,(q+1)L,-mL-rd,d)\big)=-2L(qa+b-m).
$$

**Unit-size parameters for two or three letters.** Simply putting $r=1$ in the first dictionary fails, since $X_0^4=-4$ commutes with every digit. Instead take $D=1+j+k,\ E=Di=i+j-k,\ X_a=D+aE$. The preceding modular argument works modulo 3 since $D^2=2D-3,\ ED=3i$, and the real and i coordinates remain $1,a$. Now $DE=-i+2j-2k$, and
$$
 \Re\big(X_aX_b(0,4q,-3m+q+3,-3m-q-3)\big)=-12(qa+b-m).
$$
For binary digits the $m=3$ zero test is exactly AND. A separately supplied classical target bit can be flipped on that predicate, giving the Toffoli truth table. This uses a reading followed by classical postprocessing. A normalized rotation implementing the Hadamard action on the three axes is conjugation by $(i+k)/\sqrt2$, carrying $i,j,k$ to $k,-j,i$. It is a separate operation. Its square is central, so adjoining it as an unrestricted free letter alongside a different letter would force a collision. No coherent three-qubit gate implementation follows from a real equality test.

## Smaller growth for longer products

The calibrated family has maximum factor norm $\sqrt{M(1+(q-1)^2)}=O(q^{3/2})$ with the least eligible even r. If only full-word recovery is required, one can reduce this to $O(\sqrt q)$. The following construction has no scalar two-digit calibration assumption.

Use the four atoms $A_{s,t}=1+si+tj$, $s,t=\pm1$, of squared norm 3, with inverse *labels* given by conjugation. In a reduced word no atom is followed by its conjugate. Such products of equal length are all distinct. Here is a proof.

Reduce modulo 3 and represent i and j by
$$
 I=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 J=\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$
These square to minus identity, anticommute, and $1,I,J,IJ$ are independent. The determinant is the squared quaternion norm. Every atom gives a nonzero rank-one matrix. The product of two atoms vanishes modulo 3 exactly for conjugate neighbors, as their real coordinate is $1-ss'-tt'$ and conjugate neighbors give 3. A product of rank-one matrices is nonzero precisely when every adjacent product is nonzero, by writing each matrix as a column times a row. The nonzero product has the kernel of its last factor. Equivalently appending the conjugate of a trial last atom gives zero modulo 3 for just the correct trial. Cancel on the right over the integers as before.

Fix a first atom A. For length $t\ge2$ there are at least $2\cdot3^{t-2}$ reduced blocks starting at A and ending anywhere except $\bar A$. Each intermediate step has three choices, and at least two final choices remain. Select q of these in a fixed lexicographic order at the smallest t with that lower bound at least q. Any block concatenation is reduced. Take the integer product of each block as one dictionary letter. Every length-n code has squared norm $3^{tn}$ so the length is known and every coordinate is at most $(\sqrt{3^t})^n$ in modulus, with $3^t\le 27q/2$. This uses a fixed dictionary and ordinary multiplication alone.

For small alphabets even shorter tables work. The following rows are individual letters.

```
q=3, squared norm 3
(1,-1,-1,0) (1,0,1,-1) (1,1,0,1)

q=5, squared norm 7
(1,-2,-1,-1) (1,-2,-1,1) (1,-2,1,-1) (1,-1,1,-2) (2,1,-1,1)
```

To verify either list modulo its squared norm p, check $AB\ne0$ for every ordered pair and $A\bar B\ne0$ whenever $A\ne B$, all modulo p. Use the matrices above for 3, and the same I with $J=\left(\begin{smallmatrix}3&2\\2&-3\end{smallmatrix}\right)$ for 7, since $9+4\equiv-1\bmod7$. The preceding rank-one proof applies.

**Growth obstruction.** If any fixed integer dictionary with q letters is injective at every length and has maximum factor norm R, then $R\ge\sqrt q$. Indeed the squared norms of length-n words take at most $(n+1)^q$ values by digit multiplicities. Each is at most $R^{2n}$. By [Jacobi's four-square formula](https://web.maths.unsw.edu.au/~mikeh/webpapers/paper18.pdf#page=1) a positive integer m has $O_\epsilon(m^{1+\epsilon})$ representations by four squares, since the divisor sum is at most m times the divisor count. To bound the latter by $O_\epsilon(m^\epsilon)$, use $a+1\le2^a\le p^{\epsilon a}$ at every sufficiently large prime in $p^a\Vert m$ and absorb the finitely many remaining bounded ratios $(a+1)/p^{\epsilon a}$ into the constant. A zero letter precludes injectivity for $q\ge2$. Thus $q^n\ll_\epsilon(n+1)^q R^{2n(1+\epsilon)}$. Take nth roots for fixed q and then send $\epsilon$ to zero. This proves the scale of the block construction up to an absolute factor and proves optimal maximum norm for the displayed ternary table.

## Finite checks and scope

The [exact verifier](../checks/BudgetTest.py) checks the calibrated $X_a X_b$ probe at $r=2,4$, $q=3,5$, every ordered digit pair and $0\le m<q^2$. For each of those alphabet sizes the [saved counts](../checks/BudgetTest.json) compare the original table to the $r=2$ repair through length 6. The repaired counts are $q^k$ at every tested length k.

The [Lean proof](../LongWords.lean) includes the calibrated pair, reduction of the final digit, injectivity for arbitrary finite words under the modulus hypotheses, and a choice for each alphabet size. The separator variant, small tables and growth comparison above are written arguments. These results concern exact integer products. They give neither a rounding guarantee nor injectivity of one scalar reading.
