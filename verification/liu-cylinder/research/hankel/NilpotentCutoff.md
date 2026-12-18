# What the nilpotent coefficient measures

Take the finite gap $H=G_K-S_{K,2n}$ from [the integer test](CommonCutoff.md). I split the positions $0,\ldots,n$ into two sets. For each row $p$ of the integer box, write $p=u+v$ by retaining the coefficients in the first set in $u$ and the rest in $v$. The reflected row $u-v$ is in the same box.

In the dual numbers, $\varepsilon^2=0$. Apply the [opening construction](../../early/LiuOpeningCarry.lean) to the finite matrix of $H$ in both orders. The two readings are

$$
H(u+\varepsilon v)=H(u)+\varepsilon L,\qquad
H(v+\varepsilon u)=H(v)+\varepsilon L,
\qquad L=H(u+v)-H(u)-H(v).
$$

The second reading restores the diagonal $H(v)$ lost to $\varepsilon^2=0$. If $D=H(u)+H(v)$, then

$$
H(u+v)=D+L,\qquad H(u-v)=D-L,\qquad
\min\{H(u+v),H(u-v)\}=D-|L|.
$$

For example, at degree one take $H(a+bX)=h_0a^2+2h_1ab+h_2b^2$. Splitting the constant and linear positions gives $L=2h_1ab$. The worse sign costs exactly $2|h_1ab|$ relative to $D=h_0a^2+h_2b^2$.

## What changes when the partition varies

For any one partition, the following are equivalent at each stage.

* Every row $p$ satisfies $H(p)\ge-1$.
* Every row satisfies $|L|\le 1+D$.

The forward implication uses both rows. The reverse implication uses the minimum. Thus one partition suffices at each stage. The bound ranges over the whole box. A favorable reading on a chosen row gives no such bound.

Suppose $\mathrm{RH}(\zeta_K)$ fails. For any $M\ge0$ there is a **single integer polynomial** $p$ with $H_{K,n}(p)<-M$ for all sufficiently large $n$. Pad it with zeros. For every partition, even one chosen after seeing that row, the smaller of the two readings is at most $H_{K,n}(p)$. Consequently $|L|>M+D$ for all those partitions. This does not imply that $|L|$ is large. For the empty second set $L=0$ and $D<-M$.

## Verification and remaining estimate

[NilpotentCutoff.lean](NilpotentCutoff.lean) proves `gaps`, `lower_gap`, `pass_iff_paint`, `field_iff_paint` and `fixed_paint_failure` under `FieldTarget.CylinderThesis`. The finite identities use no assumption on zeros. The field equivalence follows from the integer criterion. Proving $|L|\le 1+D$ for all rows at arbitrarily late stages by independent arithmetic means remains open.
