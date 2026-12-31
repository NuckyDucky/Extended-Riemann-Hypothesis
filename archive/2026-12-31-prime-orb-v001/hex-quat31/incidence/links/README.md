# Six slots and 31 real measurements

Five low-reasoning researchers searched earlier work. All five discovery reports are on the local matrix at `slotlinks31`, with five separate Lean proof tasks open. The [receipts](Awards.json) show 13 points for reviewing existing indexed declarations. The five new proofs have a separate 13-point budget. This round produced written arguments, direct checks and interval certificates. No new Lean build or proof credit is implied.

## Finite result

Use the [31-prime test](../../../orb-lean31/Mixed31/PrimeExample.py) and its [pinned data](../../../orb-lean31/Mixed31/PrimeExample.json). At a prime with ordered signs \(u,v\), the two marks are \(G=(u+v)/2\) and \(D=(u-v)/2\). The combination \(G+D=u\) happens to have modulus one for **every** entry in this dictionary. At 31 use discriminant signs. At 41 the smaller residue of \(i\) gives the surviving sign, so the ordered pair is \((1,0)\). Ordering instead by the Gaussian generator in the [selector check](selector.md) gives \((0,1)\) at 41. Swap back or use \(G-D\) there before combining. No translation between these orders is implicit.

Use the original angle
\[
 \theta_p=\frac{2\pi}{3\log(500/24)}\log\left(\frac{p}{\sqrt{12000}}\right).
\]
For each slot e, frequency k and unknown real coefficients \(c_p\), measure
\[
 Y_{e,k}=\sum_{p\in e}u_p c_p\,e^{ik\theta_p}.
\]
Take cosines as real parts and sines as imaginary parts. Each design uses one triple of positive frequencies for the entire dictionary. The rows below specify the retained real coordinates. C and S list positions 1, 2, 3 in that triple. Full uses all six coordinates.

|Slot|Number of primes|Design A, (33, 67, 89)|Design B, (53, 92, 97)|
|---|---:|---|---|
|a|6|Full|Full|
|b|5|C13 S123|C23 S123|
|c|4|C12 S12|C23 S23|
|o|6|Full|Full|
|z|4|C3 S123|C23 S23|
|k|6|Full|Full|
|Complex observations if supplied as pairs| |17|16|
|Real coordinates used| |31|31|
|Certified upper bound on Euclidean inverse norm| |1.588|1.779|

Write M for the resulting block diagonal real matrix. [Single31.py](Single31.py) certifies that every leading principal minor of each block of \(M^TM-3rI\) is positive, with \(r=0.1323\) for A and \(0.1054\) for B. Thus \(\|Mc\|_2^2>3r\|c\|_2^2\) for every nonzero real c. Recovery by solving the six square systems amplifies additive Euclidean error by less than the tabulated norm. An uncertainty in the angles or sign convention changes M and is outside this bound.

Both designs were checked at 62 and 107 decimal digits, with interval enclosures on all 31 basis columns and on the original prime weights. Floating-point screening considered all 161,700 triples in 1 through 100 with pruning. Interval verification concerned the two selected designs. No claim of globally best frequencies is needed.

For arbitrary real inputs on this fixed support, a real-linear map to fewer than 31 real coordinates has a nontrivial kernel. This proves minimality in the number of real coordinates. It does not bound the resources needed to locate the support, form the signs or produce the readings. The 16-complex figure assumes direct access to the chosen one-mark sum and separate labelled slots. If only the two original channels can be observed separately, their acquisition cost remains. Recovering the weight vector alone does not reveal unknown Gaussian signs.

## What earlier work contributed

|Report|Finding|Boundary|
|---|---|---|
|[Exception](exception.md)|The old Hasse charts hit different roots at 41. Only the simple root 28 lifts to 110 modulo 1681. The two charts coincide at 101.|Root multiplicity alone does not determine lifting.|
|[Selector](selector.md)|73 and 92233 share slot b but reverse their ordered signs. The archived conductor formula matched all 23 finite cases.|Orientation depends on the convention. The general identification remains written.|
|[Sparse recovery](sparse.md)|A five-prime signed vector kills harmonics 1 and 2. For 1,2,3 the inverse noise gain is at least 7137 on the original unscaled rows.|The new designs use larger harmonics and assume known support.|
|[Energy](energy.md)|Earlier four-beam identities give sharp bounds of one to three times the input squared norm per mark. All 729 ternary vectors pass.|Pooling opposite slots too early can erase the signal.|
|[Window](window.md)|Shifting the phase together with the dilation gives a single signed integral on a fixed region. It avoids a separate absolute bound for each frequency.|An independent upper estimate for the actual prime windows remains necessary.|

The matrix comparison tagged channels pins PrimeOrb.Fejer31.two_marks in the PrimeTest31 import group on revision 304d45f77e3a17fa6b9607ff785925cfa67a0d662021002358fefdee279e05c0. The frozen full audit reached 27,959 declarations, found joint and reported zero missing, with back edges flagged. This documents use of the older theorem in the local snapshot. The single-mark finite calculation is separate.

## Recheck

From ERH-Local in PowerShell with the existing python-flint environment, run

~~~powershell
$py = "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
$dir = "work/hex-quat31/incidence/links"
$before = $env:PYTHONPATH
try {
    $env:PYTHONPATH = (Resolve-Path "work/orb-integrated30/review/maintest/Lib/site-packages").Path + ";" + (Resolve-Path "work/orb-lean31/Mixed31").Path
    & $py -B "$dir/Single31.py" --search
    & $py -B "$dir/exception.py"
    & $py -B "$dir/selector.py"
    & $py -B "$dir/sparse.py"
} finally {
    $env:PYTHONPATH = $before
}
& ./work/lean-research-engine/research.ps1 priority show slotlinks31 --brief
~~~
