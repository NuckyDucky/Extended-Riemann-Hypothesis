# Exact centered height in degree one

Fix \(s\ge0\), \(X=2^s\), \(B=2^{\lfloor s/2\rfloor+1}\). Choose a separate integer affine polynomial for every integer \(|x|\le X\), evaluated at the prescribed B. The height is the maximum modulus on the five integer nodes from −2 to 2. The results below are written arguments and finite tests.

## Exact answer

| s | Worst minimum height | Smallest dyadic cap | Height at ±X |
|---|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 2 | 2 | 2 |
| even, ≥2 | B−1 | B | B/2 |
| odd, ≥3 | 3B/2−1 | 2B | B |

For \(s\ge2\) the only worst inputs are \(x=\pm(X-B/2+1)\). At s = 2 these are ±3, of height 3. At s = 3 these are ±7, of height 5, agreeing with the [specific draft](OrbDigitLimit29.lean#L11). The positive endpoint itself is easier. The first inward step \(X-1\) already costs \(B+1\) for odd s ≥ 3, so removing the two endpoints does not rescue a cap B there.

## Residue calculation

Negate the polynomial for negative input. For nonnegative x write \(x=qB+r\) with \(0\le r<B\). A slope k forces \(P(z)=x-Bk+kz\). The two endpoints give the maximum
\[
\max(|P(-2)|,|P(2)|)=|x-Bk|+2|k|.
\]
The triangle inequality bounds all other nodes by the same quantity. Negative slopes cannot improve on zero. From 0 to q the cost is \(x-(B-2)k\), nonincreasing. From \(q+1\) onwards the cost is \((B+2)k-x\), strictly increasing. Hence
\[
h_B(x)=2q+\min(r,B+2-r).
\]
A minimizing slope is q for \(r\le B/2+1\), and \(q+1\) for larger residues. At equality both choices attain the minimum. For B = 2 the value is always x, including the constant lift, giving the first two cases of the table.

For B ≥ 4 put \(U=X/B\), an integer. The residue tent has its unique maximum \(B/2+1\) at \(r=B/2+1\le B-1\). Each complete block raises that maximum by two. The final complete block has \(q=U-1\), giving peak \(2U+B/2-1\). The remaining endpoint \(X\) has residue zero and height \(2U\), strictly smaller. Now \(U=B/4\) for even s and \(U=B/2\) for odd s. This gives the table. At \(X-1\) the residue is \(B-1\), hence the cost is \(2U+1\).

## Comparison with the scalar drafts

[scalar_centered](OrbDigitCentered29.lean#L8) gives 4B. [scalar_sharp](OrbDigitSharp29.lean#L53) gives 2B. For odd s ≥ 3 its dyadic cap is optimal even among arbitrary integral affine lifts. For even s ≥ 2 the residue rule saves another bit. For s = 0,1 the cap 2B can instead be reduced to 1,2 respectively.

The ordinary sign-magnitude construction always takes slope q on the positive side. For s ≥ 2 its exact worst height is \(2U+B-3\), reached at \(X-1\), since each full block’s cost increases with r. For even s ≥ 4 this exceeds B, so the sharper dyadic cap requires a change of representation. The residue rule above suffices with the same radix and degree. Near the top of a block it uses the next slope with a negative constant term.

## Independent check

Run **python -I -B DigitTwo29.py** in this directory. Python 3.9+ and assertions enabled suffice. The local run exhaustively checked 262,159 signed inputs for s = 0 through 16, with 481,139 trial slopes in 0.502 wall seconds. For each x a trial slope gives a feasible height C. Every competing slope satisfies \(|x-Bk|=|P(0)|\le C\), so the checker enumerates every integer in that interval and evaluates all five nodes directly. It compares these minima against the residue formula, verifies both maximizing inputs, endpoint and adjacent costs, ordinary-digit worst height and the smallest dyadic cap. No Lean replay was performed.
