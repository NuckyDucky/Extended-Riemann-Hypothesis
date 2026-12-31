# Exact ideal interpretation for discriminant −23

Written proof. The separate [matching estimate](Matching.md) uses the ideal coordinates. Neither file is a new Lean certification.

## 1. The quadratic order, and why three classes suffice

Write \(F=\mathbb Q(\sqrt{-23})\), \(\omega=(1+\sqrt{-23})/2\), \(R=\mathbb Z[\omega]\), with \(\omega^2-\omega+6=0\). The nontrivial involution sends \(\omega\) to \(1-\omega\). For a nonrational algebraic integer \((a+b\sqrt{-23})/2\) trace and norm give \(a\in\mathbb Z,\ 23b^2\in\mathbb Z\), hence \(b\in\mathbb Z\) by squarefreeness of 23, and \(a^2+23b^2\equiv0\bmod4\) forces equal parity. Rational algebraic integers are integers. Conversely \(\omega\) is integral. Thus \(R=\mathcal O_F\) and
\[
 N(x+y\omega)=x^2+xy+6y^2=((2x+y)^2+23y^2)/4.
\]
The only units are \(\pm1\). The complex embedding has fundamental area \(\sqrt{23}/2\).

Here is a direct ideal argument to specify every prerequisite. Each nonzero ideal \(I\) contains a positive integer by taking a norm. Project onto the coefficient of \(\omega\), choose its positive generator \(d\), and let \(a\) generate \(I\cap\mathbb Z\) positively. Then \(I=\langle a,b+d\omega\rangle_{\mathbb Z}\). Multiplying each generator by \(\omega\) gives \(d\mid a,b\). Thus \(I=dJ\) with \(J=\langle h,t+\omega\rangle_{\mathbb Z}\), \(h=a/d,t=b/d\). The condition for stability is \(h\mid t^2+t+6\). The index norm is \(NI=d^2h\).

In fact \(J\bar J=hR\). Divide the four generator products by \(h\). They are \(h,t+\omega,t+\bar\omega,(t^2+t+6)/h\). Their integer span contains \(h,2t+1,(t^2+t+6)/h\), whose gcd is one because a common prime would have its square dividing \(4(t^2+t+6)-(2t+1)^2=23\). Hence \(I\bar I=(NI)R\). This proves invertibility and norm multiplicativity by applying the identity to \(I,J,IJ\). A principal ideal has norm equal to the element norm by the multiplication determinant. Unique ideal factorization follows directly. A proper nonzero ideal lies in a maximal ideal \(P\) by finiteness of its quotient. Then \(P^{-1}I\subseteq R\) has smaller norm. Induct and use primality of maximal ideals and cancellation for uniqueness.

For a shorter alternative to the norm-three class calculation, take a shortest nonzero element \(u\) of \(I\). It is primitive in the underlying rank-two lattice and so extends to a basis by Bézout. Translate the second vector by an integer multiple of \(u\) to make its projection on \(u\) at most \(|u|/2\) in magnitude. It has length at least \(|u|\), so its perpendicular component is at least \(\sqrt3 |u|/2\). Comparing areas gives
\[
 \frac{\sqrt3}2 |u|^2\le\frac{\sqrt{23}}2 NI,\qquad N((u)I^{-1})\le\sqrt{23/3}<3 .
\]
The integral ideal \((u)I^{-1}\) represents the inverse class. Clearing denominators and taking inverses shows every class has a representative of norm 1 or 2.

Exactly two ideals have norm 2, \(P=(2,\omega)\) and \(\bar P=(2,1-\omega)\), by the two roots modulo 2. They are distinct and nonprincipal since \(N\alpha=2\) is impossible. If their classes coincided, \(P^2\) would be principal of norm four. But the only elements of norm four are \(\pm2\) and \((2)=P\bar P\), a contradiction. Therefore the class group is exactly \(\{1,C,C^{-1}\}\), cyclic of order three with \(C=[P]\).

## 2. Bijections and the direction of the class

For any nonzero integral ideal \(J\), the map
\[
 0\ne\alpha\in J \longmapsto (\alpha)J^{-1}
\]
is two-to-one onto integral ideals of class \([J]^{-1}\). Indeed the image is integral by inclusion, and \(IJ=(\alpha)\) for an ideal \(I\) of that class implies \(\alpha\in J\). The two generators differ by sign, and the image norm is \(N\alpha/NJ\). This argument is fiberwise for every positive norm.

For \(J=R\) use \(\alpha=x+y\omega\), giving \(Q_0\). For \(J=P\) use \(\alpha=2x+y\omega\), giving \(N\alpha/2=Q_1(x,y)=2x^2+xy+3y^2\). For \(J=\bar P\) use the conjugate basis to get exactly the same form. Thus the ordered signed counts give the class populations
\[
 \#_1(n)=A(n)/2,\qquad \#_{C^{-1}}(n)=B(n)/2,\qquad \#_C(n)=B(n)/2.
\]
The inverse on the class is important for a single oriented ideal. The choice \(\chi(C)=\exp(2\pi i/3)\) or its conjugate yields identical sums on every norm by conjugation. For \(\psi=1,\chi\), set \(a_\psi(n)=\sum_{NI=n}\psi([I])\). Then \(a_1=m=(A+2B)/2,\ a_\chi=a=(A-B)/2\). At \(n=1\) the sole ideal is \(R\), with weight one. No zero ideal is included.

## 3. Inverse and squarefree ideals

Use \(\mu_F\) on nonzero integral ideals, with value zero if a prime ideal square divides, and \((-1)^r\) on products of \(r\) distinct prime ideals. Define \(b_\psi,q_\psi\) by inserting \(\mu_F,\mu_F^2\), respectively, in \(a_\psi\). Grouping by absolute norm is a homomorphism for Dirichlet convolution since ideal products have multiplicative norm and all fibers are finite. The ideal Möbius identity follows by expanding \((1-1)^r\) over the prime support, with value one at \(R\). Thus \(b_\psi*a_\psi=1_*\) and \(b_\chi\) is the actual signed inverse by uniqueness.

For squarefree ideals, \(1_{\rm sf}(I)=\sum_{D^2\mid I}\mu_F(D)\) by the same expansion on the repeated prime ideals. The character factor on \(D\) is \(\psi([D])^2\). For \(\chi\) this conjugate character has the same norm fibers, including the Möbius weight, since conjugation preserves prime ideals and inverts classes. Consequently
\[
 q_\psi(n)=\sum_{d^2\mid n}b_\psi(d)a_\psi(n/d^2).
\]
The equality uses the character square before taking fibers. It would generally fail with this same \(b_\psi\) for a higher-order character. For \(\Re s>1\), with \(L_\psi(s)=\sum a_\psi(n)n^{-s}\), the three series are \(L_\psi(s),1/L_\psi(s),L_\psi(s)/L_\psi(2s)\). Absolute convergence and nonvanishing of \(L_\psi\) there follow from the local factors below, since \(\sum_p p^{-\Re s}<\infty\). The substitution \(2s\) comes from squaring an ideal.

## 4. Local accounting, including 2 and 23

Reduce \(R\) modulo \(p\) as \(\mathbb F_p[T]/(T^2-T+6)\). For odd \(p\ne23\) it splits iff \(-23\) is a square modulo \(p\). Quadratic reciprocity gives \((-23/p)=(p/23)\), also verified in [Mass31](../Mass31.lean). The prime 2 splits, with \(P,\bar P\) nonprincipal, and \(2\equiv5^2\bmod23\). At 23 there is one degree-one prime \((\sqrt{-23})\), of norm 23 and square \((23)\). At an inert prime the unique prime ideal is \((p)\), principal of norm \(p^2\). At split primes the conjugate primes are both principal or have opposite nontrivial classes. The fiber statement proves that these alternatives are precisely representation by \(Q_0\) and \(Q_1\), respectively. At every unramified split prime there are exactly two signed representations by \(Q_1\) in the second case, and four by \(Q_0\) in the first case.

For variable \(T\) recording rational exponent, the local inverse and squarefree factors are products of \(1-\psi(\mathfrak p)T^{f_{\mathfrak p}}\) and \(1+\psi(\mathfrak p)T^{f_{\mathfrak p}}\) over primes above \(p\). The ordinary factor is the reciprocal of the inverse. Hence

| Prime | \(b_1\) | \(b_\chi\) | \(q_1\) | \(q_\chi\) |
|---|---|---|---|---|
| principal split | \((1-T)^2\) | \((1-T)^2\) | \((1+T)^2\) | \((1+T)^2\) |
| nonprincipal split | \((1-T)^2\) | \(1+T+T^2\) | \((1+T)^2\) | \(1-T+T^2\) |
| inert | \(1-T^2\) | \(1-T^2\) | \(1+T^2\) | \(1+T^2\) |
| 23 | \(1-T\) | \(1-T\) | \(1+T\) | \(1+T\) |

In particular \(|q_\psi|=|b_\psi|\) coefficientwise. For positive even ideal-factor count the weighted coefficient is \((q_\psi+b_\psi)/2-1_*\). The local signs at an inert square separate ideal parity from rational exponent-one parity. No field beyond the quadratic base is needed for these statements.

## 5. Evidence and exact reuse boundaries

[Outer](../../../hex-window/Lead23/Outer.md) and the [local manuscript](../../../liu-list-living/main.tex) state the class formulas. The proof above derives them directly without the sextic Hilbert class field claim. Historical Lean sources are in [the discriminant library](../../../../L37/revision-work/validation/dottie-score/dedekind-mixed-theta). In particular:

* DedekindDiscriminant23NormForms.lean gives discriminant23NormTwoIdeal_coordinates, discriminant23_principal_norm_form, discriminant23_norm_two_form and discriminant23_units_eq_one_or_neg_one with this basis.
* DedekindDiscriminant23ClassNumber.lean gives discriminant23_class_candidates, discriminant23_class_number, discriminant23_class_group_cyclic. It also analyzes norm three. The shortest-vector proof above avoids that case. Audit.json is the full historical audit of FieldTarget.discriminant23_class_number, erh437 revision d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb, with 64,115 reached and no missing names.
* DedekindDiscriminant23EulerProduct.lean gives the actual faithful character by a noncanonical equivalence to the cube roots, its injectivity, cube identity, and discriminant23ClassSeries_hasProd for \(1<\Re w\). Either orientation works. DedekindDiscriminant23ClassSeries.lean splits by class. DedekindDiscriminant23ThetaForms.lean gives three centered theta equalities with the two nonprincipal forms identical.
* The first discovery bridge OrbWinding.Price.principal_root uses the sextic number-field instance and a principal representation at a prime to rule out Missing p by reduction and principal Artin action. Bridge.json confirms the instance path, with 122,934 reached and no missing names. The instance alone gives no fiber equality. The immediate Lean target is an equivalence from nonzero elements in a fixed ideal modulo units to the inverse-class integral ideals, restricted to each norm. Applying it to the explicit bases then identifies the finite coefficient with the existing arithmetic sequence. The historical theta equalities have a different conclusion and are not used as a checked finite equivalence here.
* No new Lean replay of the ideal reasoning was attempted. The checked arithmetic identities in Mass31 and Eps31 and the historical results above remain separate checks.

### Concrete finite Lean route

The class-to-principal step already has an exact supplier. The loaded erh437 declaration DedekindZetaZeroFree.AbelianQuotient.Theta.inverseIdealClassEquivPrincipalIdealAbove (ID 2552203) sends I to JI. Its private norm lemma in [IdealClassConeSeries](../../../../L37/revision-work/vendor/dedekind-zeta-zero-free/DedekindZetaZeroFree/LFunctions/Dedekind/IdealClassConeSeries.lean) at lines 433–440 follows from map_mul. Restrict that equivalence by norm via subtypeEquiv and positive cancellation of NJ. Then use the same module's principalIdealAboveNormFiberEquiv and fundamentalConeNormCount_eq_torsion_mul (ID 2552176). The latter counts elements in the fundamental cone with the torsion multiplicity. One must identify the cone in the imaginary quadratic instance with all nonzero generators, or directly use the two generators differing only by sign. The norm-two form is loaded as ID 2564613 and the principal theta identity as 2565082. Coordinate equivalences in the historical ThetaForms source are private. Their definitions use the explicit integral basis and ideal membership equivalence. A new finite restriction and change of coordinates is still required. CharacterSearch.json found the character definition as a source hit in src-orb-reader30-1c3a762ac1, plus previews. No active loaded seed was returned for the class character, its HasProd or the partial-zeta identity in this query. This is a coverage limit, not a nonexistence result.

For comparison, the general Dedekind-domain approach to unique ideal factorization is developed in [Sutherland, MIT 18.785, Lecture 3](https://math.mit.edu/classes/18.785/2016fa/LectureNotes3.pdf). Section 1 above proves the needed facts for this specific ring by elementary rank-two calculations.

## 6. Independent ideal enumeration

[Ideals.py](Ideals.py) enumerates the actual ideals \(d\langle h,t+\omega\rangle\) for \(0\le t<h,\ h\mid t^2+t+6,\ d^2h\le5000\). A shortest-vector reduction finds the class of the primitive part J from \((u)\bar J/h\). If it has norm two, membership of both generators distinguishes the two residue ideals. The scalar \(d\) does not affect the class.

A primitive J is contained in no rational principal ideal \((p)\), since the second generator has coefficient one on \(\omega\). Thus J has no inert prime factor, at most one orientation over each split prime, and ramified exponent at most one. Hence \(dJ\) is squarefree as an ideal iff \(h,d\) are squarefree, \((h,d)=1\) and \(23\nmid d\). Its Möbius sign then equals \(\mu(h)\varepsilon(d)\), since a split scalar prime contributes two prime ideals and an inert scalar one. These are the precise selection and sign tests in the program.

[Ideals.json](Ideals.json) records 9,832 integral ideals, 4,245 squarefree ideals and all 5,000 norm comparisons. Both nonprincipal populations agreed for ordinary, Möbius and squarefree counts. The ordinary populations matched the direct signed representation boxes. For both characters, convolution of the ideal Möbius and ordinary sums gave the unit, and the square-divisor expression matched the directly selected squarefree population.
