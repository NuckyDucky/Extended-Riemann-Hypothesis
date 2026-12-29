# Winding labels and a full shift inside the quaternion pair

**GREAT NEWS.** The original ordered pair has a compact invariant subsystem for its second iterate carrying any prescribed finite alphabet of ordered winding pairs, with a free circle of phase. Two consecutive ordinary readings decode a winding label at sharp error scale \(1/N\) for windings of order \(N\). A common physical \(j\)-mark then identifies the **current** state exactly. The shift and sharpness arguments are written proofs. The observation theorem is [Lean checked](../../../../orb-cylinder/proofs/SignedOrbit.lean#L68). [Rings](Rings.md) classifies every nonplanar fixed pair and gives a numerical check.

This concerns the [Spire dynamics](../../../../liu-cylinder/Spire.md#L33) in the cylinder library. The [cylinder matrix](../../../../liu-cylinder/Cylinder.md#L24) uses the related convention of decoding a marked contribution before summation. Here winding labels are new dynamical data. No arithmetic interpretation of their values is assumed.

## A strict contraction over two inverse steps

Write a quaternion \(X=(a,p,z)\), with real component \(a\), coefficient \(p\) on \(i\), and \(z=X_j+iX_k\). Work off the complex plane, so \(u=|z|>0\). Quotient by the simultaneous rotation of \(z\) for one trajectory, retaining \(x=(a,p,u)\). Set \(Y>0\) and rescale each slot by \(Y\). The [ordered step](../../../../liu-cylinder/DottieCircle.lean#L99) at \(L=iY\) becomes
\[
(A,B)\longmapsto(T_+B,T_-A),\qquad T_\epsilon X=Y\exp(\epsilon i X).
\]
The results below concern actual quaternion exponentials. A planar initial condition remains planar throughout.

Each leg has a single smooth quotient inverse on every winding interval \(I_n=(n\pi,(n+1)\pi)\), \(n\ge0\). Given its output \(x=(a,p,u)\), put \(R=|x|,\ c=\sqrt{p^2+u^2},\ b=\log(R/Y),\ \sigma=(-1)^n\). Let \(r\in I_n\) have \(\cos r=a/R\). The unique quotient input is
\[
B_{\epsilon,n}(x)=(\epsilon\sigma rp/c,\ -\epsilon b,\ ru/c).
\]
Indeed the exponent has quotient coordinates \((b,\sigma rp/c,ru/c)\). Left multiplication by \(\epsilon i\) rotates the first two coordinates and preserves \(u\). The output phase is the input phase times \(\epsilon\sigma i\). This sign matters even though the quotient forgets it.

For points \(x,x'\) define the nonnegative chord quantity
\[
D(x,x')=\frac{|x-x'|^2}{uu'}.
\]
It vanishes exactly on the diagonal. No triangle inequality is required. For points in the same inverse branch put \(v=(\sigma p/c,u/c)\) and define \(v'\) similarly. Divide both chords into an angular and a scalar term. Both angular terms are \(2(1-v\cdot v')/(v_2v'_2)\). After multiplication by \(v_2v'_2\), the scalar terms are
\[
\begin{aligned}
\text{output}&=\frac{2\{\cosh(b-b')-\cos(r-r')\}}{|\sin r\sin r'|},\\
\text{input}&=\frac{(b-b')^2+(r-r')^2}{rr'} .
\end{aligned}
\]
These identities follow by expanding squared lengths. The output dominates the input strictly unless \(b=b'\) and \(r=r'\). For the first difference use \(2(\cosh h-1)\ge h^2\) and \(|\sin r\sin r'|<rr'\). For the second, let \(d=|r-r'|/2\in(0,\pi/2)\), \(m=(r+r')/2>d\). Then
\[
\frac{\sin^2 d}{d^2}>\frac{\sin^2 m}{m^2}
\quad\Longleftrightarrow\quad
\frac{\sin^2 d}{d^2}>\frac{\sin r\sin r'}{rr'}.
\]
Use strict decrease of \(\sin t/t\) on \((0,\pi)\), obtained by differentiating, and the bound \(1/\pi\) for the absolute sinc beyond \(\pi\).

Thus an inverse leg never increases \(D\). Equality forces equal real components and equal norms in the output. **Two successive inverse legs strictly decrease \(D\) on every distinct pair.** Equality through both would force equality of the first inverse's real components \(\epsilon\sigma rp/c\) as well. Given the same \(a,R,r\), this determines \(p\) and then the positive \(u\).

The same proof works with any unit complex multiplier in place of \(\epsilon i\) provided the first inverse multiplier is nonreal. The inverse real component is then \((\Re l)b+(\Im l)\sigma rp/c\) for a forward multiplier \(l\). This proves at most one quotient periodic point per prescribed finite itinerary, by iterating a one-leg return twice if needed. It also rules out convergence to such a periodic orbit in the prescribed phase of the itinerary except by eventual equality in the quotient. Indeed a convergent orbit eventually uses the same branches, and its two-leg forward chord from the target strictly increases whenever positive.

## A full shift with the phase preserved

Choose even \(N\ge2\) large enough for
\[
\max_{R\in[\pi N/\sqrt2,\,2\pi N\sqrt3]}|\log(R/Y)|\le\pi N/\sqrt2 .
\tag{1}
\]
This is possible for every fixed \(Y\). Each branch \(N\le n<2N\) for either sign sends the compact box
\[
K=\{(a,p,u):\ \pi N/\sqrt2\le u\le 2\pi N,\quad |a|,|p|\le u\}
\]
into itself. In fact \(u_-=ru/c\in[\pi N/\sqrt2,2\pi N]\), \(|a_-|/u_-=|p|/u\), and \(|p_-|=|b|\) satisfies (1).

For the first slot of the second iterate \(F=T_+T_-\), use the inverse branches \(B_{-,n}B_{+,m}\) with \(n,m\) of matching parity. The forward phase multiplier is \((+i)(-i)(-1)^{n+m}=1\). Their images of \(K\) are disjoint because the two forward winding indices can be read from the point. There are \(N^2/2\) choices. Each is a strict contraction of the chord on distinct points. The second slot has the same construction with signs reversed.

For clarity, strictness here is enough without uniform estimates on derivatives. For a finite family of these branches \(C_s\), start at \(d_0=\max_{K^2} D\) and set
\[
d_{k+1}=\max_{s,\,x,y\in K,\,D(x,y)\le d_k}D(C_sx,C_sy).
\]
The maximum exists and \(d_k\downarrow0\). A positive limit would give a maximizing subsequence converging by compactness to a pair with chord at most the limit whose image has chord equal to that limit, contradicting strictness. The nested images \(C_{s_0}\cdots C_{s_{k-1}}K\) have Euclidean diameters tending uniformly to zero since \(u\) is bounded. Every infinite sequence therefore specifies a unique point. Disjoint images give injectivity, and uniform shrinking gives continuity. The compact coding space maps homeomorphically onto its image. Forward \(F\) deletes the first symbol. Restoring the circle gives the one-sided full shift times the identity on \(S^1\).

This is an invariant subset of the **original** second iterate by fixing any one constant-symbol point and phase in its second slot. Allowing both slots to vary instead gives the product of two shifts with two phases. In particular the pair has periodic orbits of unbounded period. This result makes no accessibility assertion from the planar cap. The strict forward separation explains why ordinary forward iteration need not select these orbits.

## Sharp precision for winding labels

On this subsystem consider a forward leg from \(X\) to \(X'\), still in scaled coordinates. Its two ordinary log lengths are
\[
\ell=\log(|X|/Y),\qquad h=\log(|X'|/Y).
\]
These come from the previous and current unmarked readings in **opposite** slots. The first step of an experiment additionally needs the initial norm if the preceding round is unavailable. Since the exponent has length \(|X|\) and real part \(h\), the label is
\[
n=\left\lfloor\frac{\sqrt{Y^2e^{2\ell}-h^2}}{\pi}\right\rfloor.
\]
The next output obeys \(|a'|\le u'\), hence \(|\cos r|\le1/\sqrt2\). Its angular distance from a boundary is at least \(\pi/4\).

Every error of size at most \(\eta=1/(200N)\) in each log is safe. The radicand's perturbation is bounded by
\[
36\pi^2N^2\eta+2\pi N\eta+\eta^2
\]
using \(e^{2\eta}-1\le3\eta,\ |X|\le2\pi N\sqrt3,\ |h|\le\pi N\). Dividing by \(\pi N\) gives less than \(\pi/4\), so the perturbed radicand is positive and the radius changes by less than \(\pi/4\). The log interval has constant width \(\log(2\sqrt6)\) with a known offset. A quantized record uses \(O(\log N)\) bits per slot per round. This is a direct comparison test for two labels irrespective of the phase. The two-leg symbol takes three consecutive lengths.

The order cannot be improved uniformly. The \(N^2/2\) distinct constant-symbol fixed circles have two ordinary log readings each in this fixed-width square. Indeed a fixed first-slot return \(A=T_+T_- A\) gives the genuine fixed pair \((A,T_- A)\). Packing gives two different winding pairs with both log differences \(O(1/N)\), even on infinite repeated records. Adversarial errors at half their separation can identify both with the same record. [The sharper example](Rings.md#the-same-obstruction-with-a-signed-mark) retains a bounded common mark. No precision lower bound is claimed for freely amplified probes or access to the original coordinates.

## A signed observation theorem without any winding bounds

Return to unscaled states and let \(L=\alpha+i\beta\), \(\beta\ne0\), be any complex lift. From a given pair take the two log lengths after the actual step. In the same round take them also after a separate trial from the **same** state with \(L+t j\), \(t\ne0\). Only the unmarked output advances the trajectory. The [response](../../../../liu-cylinder/DottieMarks.lean#L32) is \((-tQ_j,tP_j)\). A fixed physical axis and both labelled slots are essential to this experiment.

**Lean checked.** [three_rounds](../../../../orb-cylinder/proofs/SignedOrbit.lean#L68) shows that the ordinary readings at round zero and the full samples at rounds one and two determine the state at round two. [fixed](../../../../orb-cylinder/proofs/SignedOrbit.lean#L91) proves injectivity of just one sample on **all** fixed pairs. Neither theorem assumes nonzero transverse coordinates, a selected branch, or a nonvanishing gain.

For a direct decoder follow an incoming leg \(X=\exp(L_1 R)\) and the outgoing leg at \(X\) with \(L_2\), where \(L_j=a_j+ib_j\) are the actual signed lifts. Let \(h=\log|X|\) and \(k=\Re(L_2 X)\). The observations give \(|R|, h,k,R_j,X_j\), where subscripts on quaternions denote coordinates. Then
\[
\begin{aligned}
\rho^2&=|L_1|^2 |R|^2-h^2,\quad g=e^h\sin(\rho)/\rho,\\
X_{\rm re}&=e^h\cos\rho,\quad b_2 X_i=a_2 X_{\rm re}-k,\\
b_1 X_k&=g|L_1|^2 R_j-a_1 X_j .
\end{aligned}
\]
The last line follows from the transverse components of \(X\) and avoids division by the gain. At \(\rho=0\) both transverse inputs vanish, so either the Lean zero-division convention or the continuous sinc value works there. The ordinary readings alone also determine the quotient by the remaining length identity \(|X_\perp|^2=e^{2h}-X_{\rm re}^2-X_i^2\). Full state conditioning for small \(|\beta|\) or small \(|t|\) is separate from label precision.

**Two rounds fail for general trajectories even when every incoming gain is nonzero.** Set \(L=i\), \(P=Q=(a,0,1,0)\), \(a>0\). The first reading and both signed coordinates agree for all \(a\). Put \(r=\sqrt{1+a^2}\). At the next state the slots are \((\cos r,\pm a\sin r/r,0,\pm\sin r/r)\) with matching signs. Thus the next ordinary readings coincide between two experiments whenever
\[
\sqrt{1-1/r^2}\sin r
\]
coincides, and the new \(j\) coordinates are zero. Choose one \(r\) on each side of \(\pi/2\) in \((1,\pi)\) giving half the value there, by continuity and zeros at both endpoints. The new real coordinates differ even though the two full samples coincide for every mark amplitude. These initial states can themselves have predecessors since nonreal quaternions admit logarithms.

**Real lifts can fail forever.** With \(L=1/4\), start at \(P=Q=i\) or its complex conjugate. All readings coincide by conjugation and vanishing \(j\) coordinates. Both slots remain bounded by \(2\) because \(e^{1/2}<2\). A nonzero imaginary component stays nonzero since each argument has modulus at most \(1/2\). Thus the two trajectories stay distinct.

## Source checks

The global proof map and [Spire](../../../../liu-cylinder/Spire.md#L44) led to [normal_exp and normal_left](../../../../liu-cylinder/DottieWords.lean#L56), [the scalar gain](../../../../liu-cylinder/DottieGain.lean#L12), [projection defect](../../../../liu-cylinder/DottieShadow.lean#L13), and [signed measurements](../../../../liu-cylinder/DottieMarks.lean#L85). The earlier probe on an explicit point family uses a supplied real coordinate. The moving-state calculation infers it from consecutive lengths. Recovering a previous state through an inverse logarithm is a different task.

The source copies of DottieWords, DottieMarks, DottieCircle, Spire and research/HigherCircles agreed by SHA-256 between release28 and revision-work. The 4.37.0 pin resolves the joint erh437 replay. Both imported objects in L37/day19/joint-project20/lib shared file identity with L37/revision-audit/lib, with hash prefixes 7cd62021 and 91013659. I checked the prior index, the loaded type, context, tree, history, equivalents and audit of the response in the research engine. The bounded graph audit truncated. The [shared gate log](../../../reports/orb-phase2-29/unexpected/SignedOrbit.log) confirms the two application proofs with only propext, Classical.choice and Quot.sound. This check used existing verified dependencies, without a fresh transitive replay.
