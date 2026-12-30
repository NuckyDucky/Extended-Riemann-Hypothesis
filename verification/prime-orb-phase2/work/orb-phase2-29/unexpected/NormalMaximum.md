# The two Dottie points are the sharp normal stability extremizers

**Written theorem for every complex lift.** For any planar fixed pair of the ordered map
\[
(P,Q)\mapsto(\exp(LQ),\exp(-LP)),
\]
suppose its planar differential has spectral radius at most one. Then the differential on the four real dimensions perpendicular to the two complex slots has spectral radius at most
\[
 \boxed{\tan d=0.911\ldots,\qquad d=\cos d\in(0,1).}
\]
The absolute two-step normal multiplier is at most \(\tan^2 d=0.83067422546\ldots\). Equality holds exactly at the two central Dottie pairs at \(L=\pm i e^{-\sin d}\). No marked capture or strip assumption enters this theorem. It is valid at every neutral planar fixed pair, including the outer folds.

## Proof

At \(L=0\) the multiplier is zero. Otherwise put \(z=LQ,\ V=-LP,\ t=(z-V)/(2i),\ v=(z+V)/2\). Then \(P=e^z,\ Q=e^V,\ it=Le^v\cos t,\ v=-iLe^v\sin t\). In particular \(\cos t\ne0,\ v=t\tan t\). The planar two-step multiplier is
\[
\mu=zV=t^2\sec^2 t,\qquad |\mu|\le1.
\]
These are the fixed-locus coordinates. Using [normal_exp and normal_left](../../../../liu-cylinder/DottieWords.lean#L56) or differentiating the quaternion exponential, the normal two-step multiplier on either slot is \(-L^2 e^{\Re z+\Re V}\mathop{\mathrm{sinc}}\nolimits(\Im z)\mathop{\mathrm{sinc}}\nolimits(\Im V)\). The continuous sinc is one at zero. Thus its absolute value is
\[
G=|\mu|\,|\mathop{\mathrm{sinc}}\nolimits(\Im z)\mathop{\mathrm{sinc}}\nolimits(\Im V)|.
\tag{1}
\]
The spectral radius for one step is \(\sqrt G\), because the square acts on both normal components by the same complex multiplier. This need not be the one-step operator norm.

Write \(a=|\Re t|,\ b=|\Im t|\). If either imaginary coordinate in (1) has modulus at least \(\pi\), then \(G\le1/\pi<\tan^2d\). Otherwise apply strict concavity of \(\log\mathop{\mathrm{sinc}}\nolimits(x)\) on \((-\pi,\pi)\) to \(\Im z\) and \(-\Im V\), whose midpoint is \(\Re t\). Its second derivative is \(1/x^2-\csc^2x<0\) with limit \(-1/3\). We obtain
\[
G\le|\mu|\,\mathop{\mathrm{sinc}}\nolimits^2 a .
\]
For \(a\ge d\), decrease of sinc on \([0,\pi)\) gives the result. Equality requires \(a=d,\ |\mu|=1\) and hence \(b=0\) since \(\sinh^2 b>b^2\) for \(b>0\).

For \(0\le a\le d\) use the explicit deficit
\[
 \cos^2a-a^2+\sinh^2 b-b^2
 \ge (d-a)/d+b^4/3\ge (d-a)(a^2+b^2).
\]
The first bound uses the chord of \(\cos^2a-a^2\), whose second derivative is \(-4\cos^2a\), and the hyperbolic series. For the second, complete the square in \(b^2\), reducing to \(1/d-a^2-3(d-a)/4\ge0\). This is concave in \(a\) and positive at both endpoints. Therefore
\[
G\le\frac{\mathop{\mathrm{sinc}}\nolimits^2 a}{1+d-a}.
\]
This majorant is strictly increasing. Its log derivative is \(1/(1+d-a)-2(1/a-\cot a)\). The second term in parentheses increases to \(1/d-d/s\), \(s=\sin d=\sqrt{1-d^2}\), and
\[
2(1/d-d/s)<1/(1+d).
\]
For a simple rational check, \(0.739<d<0.740\) by alternating cosine bounds, so \(s<0.674\) and \(2(1/0.739-0.739/0.674)<1/1.740\). Thus \(G\le\mathop{\mathrm{sinc}}\nolimits^2 d=\tan^2d\), since \(\cos d=d\).

Only \(t=\pm d\) can attain equality. Their fixed coordinates yield \(L=\pm i e^{-s}, z=s\pm id,\ V=s\mp id\), and they do attain it, in agreement with [DottieGain.factor_value](../../../../liu-cylinder/DottieGain.lean#L43). This proves an extremal statement for all lifts from a one-parameter centerline calculation.

## Sources and scope

I checked the release and revision-work copies of DottieGain by hash, the loaded factor_value, structural search, history, equivalents and audit in the mathematical research engine, and the existing project pin. The DottieGain, DottieCircle and DottieWords objects in L37/day19/joint-project20/lib share identities with their counterparts in L37/revision-audit/lib, SHA-256 prefixes e8b349b5, 2419939e and 7cd62021. These are references to the available sources and objects. The general extremum above is a written deduction. No Lean job was started.
