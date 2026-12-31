# Recovering a canceled pole from the first two surviving poles

In three constructed tests a degree-ten fit recovered the deliberately canceled cosine root using only the observed stream, the assumption of affine transfer, and the unit-coupling geometry. Neither the index, the filter coefficients nor a list of previously computed roots entered the estimator. At the longer endpoint, the largest absolute error among the three recovered roots was below $2.438\cdot10^{-53}$.

Two control filters had zeros with the **right modulus and wrong phase**. The inferred points passed the horizontal strip and cosine checks, yet neither filter canceled a site. In both controls the measured phase discrepancy exceeded 1.9999 on a scale from 0 to 2.

## Observations and blinding

The measured stream is
\[
 Y_k=(2+i)(F_k-F_{k-1}/\zeta)
   +10^6[(k+1)+i(1-k)]\mathbf 1_{\{0,1,5,11\}}(k),
 \qquad F_{-1}=0 .
\]
I used the [direct-quadrature balls](../data/All.json) for the original stream. The generating function has transfer $A(q)=(2+i)(1-q/\zeta)$, with a fixed additive polynomial for the edits. Write $u_j$ for the original upper root of zero-based index j and $q_j=\exp(2i\operatorname{Log}u_j)$. The three positive tests take $\zeta=q_j$ for $j=0,1,2$. The negative controls take $-q_0$ and $-q_2$.

[Cases.py](Cases.py) computes an enclosure for each exact filter zero solely to synthesize the unknown channel. It brackets the level equation using $\arccos(-y/\sinh y)$. The response to the exact filter lies in the resulting input balls. [Blind.py](Blind.py) receives only a vector of measured complex numbers. It has no file access, reference inputs, fixture import or case identifier. All comparisons to target positions are in [Score.py](Score.py), which reads the saved fitted quantities and independently brackets the reference roots with the arcsine formula.

## Procedure

1. For each last height $M=203,320$, minimize $\sum_{k=0}^M |[q^k]Q\sum_{a=0}^M Y_a q^a|^2$ under $Q(0)=1$, $\deg Q\le10$. All rows have equal weight and missing predecessors are zero. Put $P=\Pi_{\le M}(Q\sum_{a=0}^M Y_a q^a)$. The midpoint basis and trial coefficients from the [unit-prefix method](../Unit.py) are approximate. The changed-basis interval normal equations certify the solution with Gram defect below 0.001. Every computed numerator coefficient was checked against direct convolution.
2. Around each approximate denominator root w the fitter verifies $|Q(w)|+\sup_{D}|Q''|r^2/2<r|Q'(w)|$ for $r=10^{-152}$, evaluating the derivative bound on a square enclosing the disk D. All ten disks have strictly ordered, disjoint modulus intervals. Rouché's theorem isolates one simple denominator root in each. Only the first two fitted poles $t_0,t_1$ by increasing modulus enter the interpolation. Their amplitudes $d_i=-P(t_i)/(t_iQ'(t_i))$ are verified nonzero.
3. For each t use $\phi=-\log|t|/2$, and solve
\[
 \frac{\cosh y}{y}\sqrt{1-(y/\sinh y)^2}=\cot\phi,\qquad U(t)=y(\cot\phi+i).
\]
   The [radial inverse](../CalibrationReview.md) is strictly increasing on the chosen bracket $[1.8,10]$. Each call checks both strict endpoint inequalities and a final width below $10^{-130}$ by monotone bisection. The index is inferred from $j=\lfloor\Re U(t)/\pi\rfloor$, with strict membership in $\pi(j+1/2)<\Re U(t)<\pi(j+1)$. No label is used to select a pole.
4. Set $v_i=d_i\sqrt{U(t_i)}$ using the principal square root. The exact transfer would satisfy $v_i=A(t_i)$ at true surviving sites. Interpolate $\widehat b=(v_1-v_0)/(t_1-t_0)$ and $\widehat a=v_0-\widehat b t_0$. After verifying a nonzero slope, the estimated filter zero is $\widehat\zeta=-\widehat a/\widehat b$. The candidate missing root is $U(\widehat\zeta)$ using the same radial routine.
5. Test the candidate z and label j against $\cos z=(-1)^{j+1}z$ and measure
\[
 \Delta=\left|
 \frac{\widehat\zeta}{|\widehat\zeta|}-
 \frac{\exp(2i\operatorname{Log} z)}{|\exp(2i\operatorname{Log} z)|}
 \right|.
\]
   The radial formula sets the modulus automatically. The phase check supplies independent information. For this finite test I used $\Delta<10^{-15}$ as the matching threshold. The largest positive-case gap was below $1.768\cdot10^{-33}$ and the smallest control gap exceeded 1.9999.

## Results

The first two surviving labels and the recovered label were identical at both endpoints. Errors below are absolute and rounded for display.

| Erased index | Leading labels | Root error at 203 | Root error at 320 | Zero error at 320 | Cosine residual at 320 |
|---:|---|---:|---:|---:|---:|
| 0 | 1, 2 | $2.21528\cdot10^{-33}$ | $2.43728\cdot10^{-53}$ | $2.33403\cdot10^{-54}$ | $6.15711\cdot10^{-53}$ |
| 1 | 0, 2 | $6.40609\cdot10^{-34}$ | $3.96434\cdot10^{-54}$ | $3.69381\cdot10^{-55}$ | $2.38185\cdot10^{-53}$ |
| 2 | 0, 1 | $3.42755\cdot10^{-51}$ | $1.57240\cdot10^{-80}$ | $4.29042\cdot10^{-82}$ | $1.45779\cdot10^{-79}$ |

The control $\zeta=-q_2$ is particularly useful. Its leading labels 0 and 1 and its radial candidate label 2 are exactly the same as when $q_2$ was erased. At $M=320$ its cosine residual was below $2.45\cdot10^{-77}$, but the inferred zero was more than 1.069 from $q_2$. The other control, $-q_0$, gave a cosine residual below $1.181\cdot10^{-77}$ and zero-to-site distance above 0.568. Both controls were rejected by the phase test.

For every candidate and both leading survivors I also checked the strict Rouché inequality
\[
 |f(z)|+\cosh(|\Im z|+r)r^2/2<r|f'(z)|,\qquad
 f(z)=\cos z-(-1)^{j+1}z,
\]
with $r$ just above $1.002|f(z)/f'(z)|$. The independently bracketed target lies inside the disk. This certifies a unique cosine root there even for the misleading controls. The two precision runs overlapped in all stored pole, amplitude, radial, transfer and inferred-zero quantities and agreed on every label. Their Gram defects are separate bounds from different arithmetic precisions.

This is finite evidence under an affine, fixed, nonconstant transfer with at least two distinct surviving sites. The diagnostic threshold is specific to the experiment. A transfer zero arbitrarily close to a genuine site would require a resolution hypothesis for a finite yes/no guarantee.

## Reproduction

Run serially from the workspace root with assertions on and the existing python-flint 0.9.0 environment.

```powershell
$py = '.\work\orb-integrated30\review\maintest\Scripts\python.exe'
$q = '.\work\ellipse-research31\review-session\growing\reverse-test'
& $py -B "$q\Cases.py" 640
& $py -B "$q\Cases.py" 760
& $py -B "$q\Score.py"
```

The scripts save [Run640.json](Run640.json), [Run760.json](Run760.json) and [Checked.json](Checked.json) with source and input hashes. Each process uses one arithmetic thread. No Lean build or registry action was performed.

