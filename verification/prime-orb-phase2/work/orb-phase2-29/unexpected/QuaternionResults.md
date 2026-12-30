# Stability in the full quaternion space

**GREAT NEWS.** Genuine quaternion perturbations of the two marked seeds preserve the sharp \(1/n\) planar convergence scale throughout a uniform tube. The radius has to shrink along the unbounded strip. The two central Dottie tips maximize the normal spectral radius among **all** linearly nonrepelling planar fixed pairs.

Write \(d=\cos d\in(0,1),\ s=\sin d,\ \rho=e^{-s},\ r=\tan d\), and \(\gamma=2/(s(1+s))\).

| Question | Answer and proof |
|---|---|
| How large can the transverse multiplier be? | [NormalMaximum](NormalMaximum.md) proves spectral radius at most \(r=0.9114133\ldots\) per step, with equality only at the two central tips. This holds at every complex lift under the stated planar spectral condition, independently of the strip certificate. |
| Does the actual marked cap remain stable when both seeds leave the plane? | [QuaternionStrip](QuaternionStrip.md) proves capture for \(\max(|P_0-1|,|Q_0-1|)\le\epsilon/(1+|L|)\), uniformly for \(|\Im L|\le\rho\). The sharp worst error constant \(4.288086983\ldots\) survives, with the same \(n^{-2}\) transition in the parameter. The positive \(\epsilon\) is existential. |
| How quickly do the transverse components disappear? | [NormalProfile](NormalProfile.md) proves the sharp uniform order \(r^n n^{-1.7740480\ldots}\). The transition factor for each signed vector is \(|\tau/\sinh\tau|^\gamma\) with \(\tau\) as in the planar scaling. It differs from the total error transition. |
| Why not a fixed-radius ball everywhere? | [BasinRadius](BasinRadius.md) proves that as \(x=\Re L\to+\infty\) the maximal guaranteed radius is asymptotic to \((\pi/2-|\Im L|)/x\). It gives the angular and exponentially small corrections as well. A high-winding planar saddle supplies genuine two-cycle counterexamples even with both initial slots off-plane. This large-\(x\) proof is independent of the global certificate. |
| What if the lift itself is moved? | Rotating the whole slice preserves the statements. At \(L=i\rho+t j\) with marked seeds fixed, all but at most countably many real \(t\) fail to converge to a single pair. The sharp ball for purely transverse lifts of \(iy\), \(|y|<\rho\), has radius \(\sqrt{\rho^2-y^2}\) by the same rotation and strip sharpness. |

The cylinder library and fixed-locus work supply the conventions. The word normal and centerline factor identities in the existing shared 4.37.0 pin are recorded in NormalMaximum. The [strip disk](MarkedStrip.md) and [uniform scalar rate](StripRate.md) have separate [disk](../review/Strip.md) and [rate](../review/StripRate.md) reviews. These new quaternion extensions are written proofs, without a new Lean build or an independent review of the extensions.

[BasinCheck.py](BasinCheck.py) and its output give floating-point consistency checks at eight outer parameters, two quaternion seeds and five near-tip transitions for three time choices. The normal products are tracked by log magnitudes to avoid underflow, with direct coordinate comparison through step 2,000. At step 40,000 the two perturbed tip trajectories give rescaled maximum errors \(4.287486387\) and \(4.287486142\). The near-tip normal ratios agree with their predicted limits within \(0.00011\) there. The tested seed sizes are examples, without a certified numerical value of the tube constant.
