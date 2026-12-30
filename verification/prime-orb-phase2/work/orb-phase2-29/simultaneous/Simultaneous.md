# Exact crossings and integer tests from off-diagonal residues

## Scope and verification

The input conventions are those of `comparison/CylinderRelation.lean` in
`work/prime-orb-release28/verification/liu-cylinder/research/prime-orb`,
commit `fe4b594f1b26f1713821b6e79b5ebea09c88bc47`.
Write \(N=2^w\), \(B=N^2\). There are \(B\) diagonal positions
\(X(a,b,a,b)=1\) and \(B^2-B\) off-diagonal positions.

* [Routes](PrimeOrbRawRoutes29.lean) and [the successful check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbRawRoutes29-2.log)
  give the zero-one constructions. [Square](PrimeOrbRawSquare29.lean) and
  [the successful check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbRawSquare29-3.log) give the converse under
  a condition on the signs of off-diagonal summands.
* The **full weighted criterion** and a simpler sufficient condition on
  shared inputs passed Lean against `FieldTarget.CylinderTest.Separates`.
  The six modules and their checked statements are listed below.
  The optional sharper sum of square roots, the shortest-path proof of
  the \(\ell^1\) estimate, the modular-fit consequence and the signed examples
  remain written arguments. ProbePrivate and
  its transcript exercise selected finite instances.
* All proof modules passed the guarded Lean 4.37.0 single-file check with
  `propext`, `Classical.choice` and `Quot.sound` for each printed root.
  The route and square modules import `PrimeOrbRawRank29`. Its only project
  import is `PrimeOrbRawWitness29`. I compared both sources with the release
  and checked both object hashes against receipt bundle
  `b516ee989d89bd5b45a6482bb557eb875ee0b412294107369bfcee1d178b7e62`
  for `orb-width29-e356072b52` using `Link-Proof.ps1 -ArtifactsOnly`.
  The live graph did not attest the import group during this check.
  These are local checks without a separate joined replay.

## Lean results for the list criterion

| Source | Main checked result | Transcript |
|---|---|---|
| [PrivateResidue](PrimeOrbPrivateResidue29.lean) | Product of residue orders on triangular submatrices | [Check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbPrivateResidue29-3.log) |
| [Directed](PrimeOrbDirected29.lean) | Directed selection and averaging, including the strict aggregate threshold | [Check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbDirected29-2.log) |
| [ResidueGraph](PrimeOrbResidueGraph29.lean) | One common diagonal and a positive multiplier strictly below \(B\) | [Check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbResidueGraph29-2.log) |
| [SignedCorrection](PrimeOrbSignedCorrection29.lean) | Bounded integral combinations with the required exact sum | [Check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbSignedCorrection29-2.log) |
| [PrivateTest](PrimeOrbPrivateTest29.lean) | Two factorizations, direct entry bounds, disjoint corrections and `separate`, `unweighted` at height \(N^4\) | [Check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbPrivateTest29-3.log) |
| [SharedRows](PrimeOrbSharedRows29.lean) | `edges_le`, `sparse_parity`, `odd_full`, `sparse`, `exponential`, `coprime_private` and `tests_iff` | [Check](../../../reports/orb-phase2-29/simultaneous/PrimeOrbSharedRows29-3.log) |

The final two proof modules use the DirectProbe pin
in its verified library order, followed by the matching private objects.
The local copies are bound by CorePin,
GraphPin, TestPin and
SharedPin. The checked private objects and source hashes
were compared against their receipt manifests before reuse. A receipt
bundle alone does not certify its transitive imports.

In particular, the following are checked in namespace `PrimeOrb.PrivateTest`.

1. For all \(w>0\), `sparse` proves exact separation with height \(N^4\)
   for every signed list satisfying \(r(N^2+E_0)<N^3\), where \(E_0\)
   counts all shared nonzero off-diagonal incidences before selecting cuts.
2. For every \(w\ge3\), `exponential` takes every signed list with
   \(r\le2^{\lfloor w/2\rfloor}\) and \(E_0\le N^2\) to
   `Separates 4 t`. This gives \(C=4,D=2\) on that class.
3. `sparse_parity` sharpens the right side in the first result to
   \(2^{w\bmod 2}N^3\). At odd widths, `odd_full` takes \(r\le N\)
   and \(E_0<N^2\). Each short cut uses at most \(N/2\) labels.
4. `coprime_private` gives height \(N^2\) with no list-length condition
   when every private gcd is one.
5. For \(w>0,C\ge4\), `tests_iff` reduces the full `Tests C D w`
   exactly to its restriction to lists failing the weighted criterion
   `Room`. Neither \(D\) nor the chosen width changes. The restricted
   universal statement remains an obligation.

## Removing two suppliers from the signed list proof

The [control proof](../../../drafts/orb-phase2-29/simultaneous/control/PrimeOrbPrivateTest29.lean.txt) used
`CylinderTest.read_bound` to bound each entry and `CylinderShop.flip` to
construct another legal term at the opposite cut. Its
dependency walk reached 18,485
declarations with no missing names. The strict namespace check failed.
Of 45 OAI names, 30 belonged to the price or layout machinery outside
`Crossing`. The type of `AxisTables.column_bound` works over
`(cross w).X` and brings that machinery into the dependency graph.
Rebuilding a term also reads `Term.width` and `Term.e`.

The replacements in [PrivateTest](PrimeOrbPrivateTest29.lean) are public.

* `trace_flip` expands the contraction at the second cut into two finite
  sums. It reads the four tables directly and uses no certificate for
  a newly constructed term. The first cut still uses
  `CylinderShop.trace_split`. The older flip remains useful when a
  consumer actually needs another term.
* `actual` bounds a reading on an ordinary quadruple by
  \(2^{2(u+v)}\). `capacity` recovers \(u+v\le w\) using the constructor.
  `valid` puts those bounds together. The price layout disappears
  while the capacity inequality survives. The old bound still works
  directly on inputs already expressed in price coordinates.

The [revised walk](PrimeOrbPrivateAudit29.lean) and
successful log cover the transitive
type and proof closure of the same `PrimeOrb.PrivateTest.exponential`
statement in the imported local environment. The walk reached **18,447**
declarations including its root, with zero missing declarations or
owners. It found the three standard axioms, checked 22 required names
and 27 exclusions, and found **13 OAI names**, all in `Crossing`.
The remaining data are the label and table definitions, the term
structure, constructor and eliminators, the two dimensions, the four
table projections and the contraction. The log lists all twelve
`FieldTarget` names. The proof also goes through the strengthened
parity estimate. The net change of 38 declarations reflects all these
changes together.

AuditPin records the local bundle after this check.
All nine source and object digests matched its manifest and the eight
earlier source and object digests matched SharedPin.
For the list proofs use the two `project_libs` paths in
DirectPin in order, then SharedPin's `artifact_path`.
The raw-width proofs separately need the raw-width imports above.
At verification, `Workflow.ps1` reported matching receipts and a pending
research catalogue. The local Lean dependency walk is separate from
that catalogue. No claim about every declaration resident in the
environment or about an independent replay follows from the walk.

## Exact raw width

**The minimum total width for an exact zero-one column is
\(2w+(w\bmod 2)\).** The same minimum holds for nonnegative integer
entries. Even at odd \(w\), a signed exception to the formula must cancel
terms at some off-diagonal coordinate.

Split each letter into a \(p=\lceil w/2\rceil\) bit part and a
\(q=\lfloor w/2\rfloor\) bit part. Use the four edge labels
\[
 i=(a_1,b_1),\qquad s=(a_1,b_2),\qquad
 j=(a_2,b_2),\qquad t=(b_1,a_2).
\]
Embed the pair of \(q\)-bit letters into the \(2p\)-bit alphabet for
\(j\). Site 1 checks its two parts and consistency of \(b_1\) across
\(i,t\). Site 2 checks both parts of \(b\) and consistency of \(a_1\)
across \(i,s\). Site 3 checks both parts of \(c\) and consistency of
\(b_2\) across \(s,j\). Site 4 checks both parts of \(d\) and consistency
of \(a_2\) across \(t,j\). There is exactly one contributing assignment
when \(X=1\), and none otherwise. The widths are \((2p,w)\).
The earlier `RawWitness.exact_widths` proves optimality for even \(w\).

For the odd lower bound the key statement is purely about finite sets.
Suppose all eight alphabets have cardinality \(N\), every diagonal pair
has a supported assignment, and a supported assignment always has
\(a=c,b=d\). A supported assignment means that each of the four local
relations holds. Then \(N\) is a square.

Choose one supported assignment per pair \(a,b\). Two chosen assignments
sharing \(s,t\) can be spliced between sites 12 and 34, so they have the
same \(a,b\). Splicing between 14 and 23 gives the analogous fact for
\(i,j\). Hence \(ab,ts,ij\) all index the chosen assignments bijectively.
View \(a,b,t,s\) as functions of the grid position \((i,j)\).

Within a row \(i\), any two cells can be recombined by taking \(a,t\) from
the first and \(b,s\) from the second. To justify this for the chosen
assignments, find the unique selected cell \((m,n)\) having those \(t,s\).
Splice its sites 3 and 4 to the two proposed sites 1 and 2. This forces
its \(a,b\) to be the proposed pair. Now use the same sites 1 and 4
with sites 2 and 3 from cell \((i,n)\). This forces the same \(a,b\) at
\((i,n)\), hence \(m=i\). Within a column \(j\) the analogous mixing
takes \(a,s\) from one cell and \(b,t\) from the other. These are
`mix_row` and `mix_col`.

Consequently both \(ab\) and \(ts\) give Cartesian products on each row
and on each column. On any row the values of \(a\) and \(t\) determine
one another, and on any column the values of \(a\) and \(s\) determine
one another. For example, if two cells on a row have the same \(a\),
mix their \(a,t\) and \(b,s\) pairs. The resulting \(a,b\) agree with
the second cell, so its \(t\) agrees with the first.

Let \(r_f(i)\) and \(c_f(j)\) count the distinct values of \(f\) on a
row and column respectively. For either grid pair \(f,g\), or its swap,
\[
 r_f(i)\,r_g(i)=N,\qquad
 Nr_f(i)=\sum_j c_g(j).
\]
For the second identity, count all cells with first value in the given
row's set. In column \(j\) the only such first value is \(f(i,j)\).
Indeed any common first value, combined with \(g(i,j)\), gives a cell
in both that row and that column by Cartesian closure and injectivity.
It must be \((i,j)\). Thus
\[
 Nr_a(i)=Nr_t(i)=\sum_j c_s(j)=\sum_j c_a(j)=Nr_b(i).
\]
This proves \(r_a(i)^2=N\). The proof needs no prior uniqueness of
supported assignments, invertibility of a nonnegative matrix or
assumption on the magnitude of a positive weight.

For ordered-ring tables take support to mean nonzero. On the diagonal
the sum need only survive. Off the diagonal a zero sum of nonnegative
products forces every product to vanish. This gives
`Square.exact_square`, including nonnegative real weights. In the integer
Raw API, the two old cut bounds force \(u=v=w\) in case of total width
\(2w\). The square condition then forces even \(w\). This proves
`Square.odd_lower`, `odd_nonnegative` and `odd_bits`.

The signed odd case outside this hypothesis remains separate. Here is a
further restriction over a field. At \(u=v=w\) write the first half of
the \(12|34\) cut as the invertible matrix
\[
 U_{ab,ts}=\sum_i A_i(a,t) B_i(b,s).
\]
Its inverse has entries \(U^{-1}_{ts,ab}=\sum_j C_j(a,s)D_j(b,t)\).
Thus the transpose in the first tensor factor alone, with indices
\((a,s)|(t,b)\), has rank at most \(N\). Suppose there are spaces
\(P,Q\) of the same dimension \(d\) strictly between 0 and \(N\) with
\(A_i P\subseteq Q\) for every \(i\). In adapted bases \(U\) is block
upper triangular with invertible diagonal blocks of sizes \(dN\) and
\((N-d)N\). The partial transpose of the inverse is block lower
triangular. Its diagonal blocks have ranks at least
\(\lceil N/d\rceil\) and \(\lceil N/(N-d)\rceil\). Indeed, partial
transpose on a first factor of dimension \(h\) takes a rank-one term
to rank at most \(h^2\) by expanding its two vectors in first-factor
coordinates. Applying it twice recovers the invertible block. Changes
of basis in the first factor preserve partial-transpose rank. Therefore
\[
 \lceil N/d\rceil+\lceil N/(N-d)\rceil\le N.
\]
The same proof gives a sum over all block sizes in simultaneous flags.
In particular no one-dimensional block is possible, also after extension
of scalars. For \(N=2\), any two \(A_i\) have a common one-dimensional
input with dependent images over the algebraic closure, by a root of
\(\det(A_1x,A_2x)\). This recovers the signed width-three lower bound for
\(w=1\) by a second argument. See also the independent rank-one
obstruction in [Review](../review/Review.md).

## A list criterion using the private entries of each column

Here the tables are signed, the terms are legal, and \(w\ge1\).
In each column \(L_j\) choose either cut independently, according to its
smaller integer factorization length
\[
 R_j=\min(4^{u_j},4^{v_j})\le 4^{\lfloor w/2\rfloor}=\frac{N}{2^{w\bmod 2}}.
\]
Both give \(B\times B\) matrices, with \(X\) the identity in either.
The diagonal index \(x=(a,b)\) names the same input in both cuts.
Off-diagonal **inputs** always refer to the original quadruples, since
different cuts generally put them at different matrix addresses.
Every reading has magnitude at most \(B\).

Call an off-diagonal input private to \(j\) if its \(j\)-th reading is
nonzero and every other reading there is zero. Let \(g_j\) be the positive
gcd of the absolute private readings, or zero if there are none.
In column \(j\)'s chosen matrix draw an arc \(x\to y\), for \(x\ne y\),
when its entry is not divisible by \(g_j\). Use \(0\mid z\) exactly when
\(z=0\). Write \(E_j\) for the arc count. Every arc comes from an input
shared by at least two columns. Many shared inputs can disappear in this
test. If \(g_j=1\) the graph is empty.

Define
\[
 \lambda_j=\begin{cases}1&g_j=0,\\
 \log_B(g_j)&g_j>0,\end{cases}
 \qquad R=\sum_j\lambda_jR_j,\qquad E=\sum_j\lambda_jE_j.
\]
**Theorem.** If \(R(B+E)<B^2\), then the list satisfies
\(\mathrm{Separates}(4,t)\). The test has exactly one nonzero diagonal
entry \(m\), with \(1\le m<B\). It obeys
\[
 \|f\|_\infty\le mB,\qquad \|f\|_1\le m+r(mB+B-1).
\]
The sharper sufficient condition
\[
 \sum_j \lambda_j \frac{R_j+\sqrt{R_j^2+4R_j E_j}}{2}<B
\]
works as well. For an acyclic graph one may replace its \(E_j\) by zero
in either test. The graph order may differ from column to column.

### Proof of the divisibility bound

For a diagonal entry \(d_{jx}\), assign weight
\[
 w_{jx}=\begin{cases}
 [d_{jx}\ne0],&g_j=0,\\
 \log_B(g_j/\gcd(g_j,|d_{jx}|)),&g_j>0.
 \end{cases}
\]
These numbers lie in \([0,\lambda_j]\).
On each acyclic induced set \(S\), order the vertices so all arcs point
backward. Then
\[
 \sum_{x\in S} w_{jx}\le\lambda_j R_j. \tag{1}
\]
For \(g_j=0\), restrict further to the nonzero diagonal entries and
use triangular rank over the rationals. For \(g=g_j>0\), the matrix on
\(S\) is lower triangular modulo \(g\). The map modulo \(g\) factors
through \((\mathbb Z/g)^{R_j}\) by the **integer** cut factorization.
Allow input coordinate \(x\) to range from zero through
\(g/\gcd(g,|d_{jx}|)-1\). Distinct input vectors give different outputs,
as the first changed digit survives multiplication by the diagonal entry.
Therefore
\[
 \prod_{x\in S} \frac{g}{\gcd(g,|d_{jx}|)}\le g^{R_j}.
\]
This is `PrimeOrb.PrivateResidue.private_divisors` in Lean. The abstract
`triangular` also applies when the intermediate state is any finite
abelian group and the decoders are additive homomorphisms. Using the
order of each digit handles composite moduli and zero divisors directly.
For example, the matrix
\(\left(\begin{smallmatrix}2&0\\1&2\end{smallmatrix}\right)\)
modulo four factors as \((2,1)^\top(1,2)\). Two nonzero diagonal entries
can survive one factor, and their orders multiply to exactly four.

Write \(d^+_{jx}\) for the outdegree of \(x\). In a uniformly random
vertex order, keep each vertex earlier than all its outgoing neighbors.
Every retained arc points forward, hence the retained set is acyclic.
Taking expectations in (1) gives
\[
 \sum_x \frac{w_{jx}}{1+d^+_{jx}}\le \lambda_j R_j.
\]
With \(A=\sum_{j,x}w_{jx}\), Cauchy–Schwarz now gives
\[
 A^2\le\left(\sum_{j,x}\frac{w_{jx}}{1+d^+_{jx}}\right)
       \left(\sum_{j,x} w_{jx}(1+d^+_{jx})\right)
 \le R(A+E).
\]
Since \(A^2/(A+E)\) is increasing for \(A>0\), the stated hypothesis
gives \(A<B\). Applying the same calculation separately to each column
yields the sharper condition. For an acyclic column use (1) directly.

The Lean proof uses the equivalent estimate with indegrees and a
deterministic choice. On a remaining set \(S\), try prepending a vertex
\(i\) and delete \(i\) together with its out-neighbors in \(S\). Charge each
deleted \(x\) at \(w_x/(1+d^-_x)\), using its original indegree. Summed
over possible \(i\in S\), each \(x\) is charged at most \(1+d^-_x\) times.
Hence one \(i\) pays at most \(w_i\). Induct on the remaining set. For
the aggregate estimate take \(p=B/(B+E)\) and use
\[
 (2p-p^2)w\le w/d+p^2\lambda(d-1)
\]
for \(d=1+d^-_x\), by expanding \(w(1-pd)^2\ge0\) and using \(w\le\lambda\).
Summing gives the same strict threshold. For \(g_j=0\) the formal proof
uses an auxiliary prime \(P>B\), since each nonzero diagonal then has
order \(P\) modulo \(P\). This auxiliary choice changes no table.

### Construction and height

Choose \(x\) with \(\sum_j w_{jx}<1\). For each \(g_j=0\) the selected
entry is zero. Put
\[
 m=\mathop{\mathrm{lcm}}\nolimits_{g_j>0}\frac{g_j}{\gcd(g_j,|d_{jx}|)}
 \quad(\mathop{\mathrm{lcm}}\nolimits\varnothing=1).
\]
Then \(m<B\) by bounding the lcm by the product. The checked proof
uses the product directly. Put \(m\) at the chosen
diagonal input. To remove its reading in column \(j\) it suffices to
represent \(z=-m d_{jx}\), divisible by \(g_j\), using private entries.

Let \(b\le B\) be the largest magnitude of a private entry in this
column. Modulo \(b\), the private readings generate the subgroup of
multiples of \(g_j\), of size \(b/g_j\). Repeated **addition** suffices
in a finite group. A shortest path from zero to \(z\bmod b\) uses at most
\(b/g_j-1\) steps, since no vertex repeats. It uses no entry of
magnitude \(b\), which would give a self-loop. The path gives a sum \(s\)
with \(|s|\le b(b/g_j-1)\). Use one unused entry of magnitude \(b\) to
correct by \(z-s\). Its coefficient has magnitude at most
\[
 mB/b + b/g_j-1\le mB/b+b-1\le mB
\]
because \(b\le mB\). Every other coefficient is at most \(b/g_j-1\).
The correction supports are disjoint, and each affects only its own
column. This proves both norm bounds. The target pairing is exactly \(m\).

The Lean proof of the height estimate uses a second construction. Given
a finite integer dictionary with gcd \(g\), entries bounded by \(K\) in
magnitude and a goal \(z\) satisfying \(g\mid z,\ |z|\le Kg\), it produces
coefficients bounded by \(K\). Remove one entry \(a\). If the remaining
gcd \(d\) is zero, use \(a\) alone or the zero vector. Otherwise reduce a
Bézout coefficient for \(a\) modulo \(d\). The two representatives \(r\)
and \(r-d\), for \(0\le r<d\), let us choose \(c\) with \(|c|\le d\le K\)
such that \(ca\) and \(z\) lie on the same side of zero. Thus \(d\mid z-ca\)
and
\[
 |z-ca|\le\max(|z|,|ca|)\le Kd.
\]
Induction now applies. At the chosen diagonal set \(K=mB\).
This proves the desired height. The extra \(\ell^1\) estimate belongs
to the shortest-path construction.

### Consequences and limits

* Put \(R_0=\sum R_j\) and let \(E_0\) count all shared nonzero
  off-diagonal incidences, counted once per active column. Failure at
  height \(N^4\) requires \(R_0(B+E_0)\ge B^2\), hence
  \(E_0\ge 2^{w\bmod 2}N^3/r-N^2\) when \(r>0\). This holds for arbitrary mixed
  orientations and signed integral readings. The number of distinct
  shared inputs must be at least \(2^{w\bmod 2}N^3/r^2-N^2/r\).
* If \(r\le N^\delta\), \(0<\delta<1\), then
  \(E_0=o(N^{3-\delta})\) suffices at all sufficiently large widths.
  Here \(A=o(B)\), so one can choose \(m<N\) and height \(N^3\).
  The same conclusion follows from the effective residue count \(E\),
  even if the shared support itself is large. If the graphs are acyclic
  and \(r<N\), the criterion always holds.
* For \(r<N\), the bound on \(\|f\|_1\) is strictly below \(N^5\).
  Thus the same hypotheses exclude real-coefficient fits within
  \(1/N^5\) modulo \(N^5\). Pairing would put the integer \(m\), lying
  strictly between zero and \(N^5\), less than one away from a multiple
  of \(N^5\).
* If every \(g_j=1\), take \(m=1\) and any diagonal position. Height
  \(N^2\) suffices regardless of list size. If every \(g_j=0\), the
  criterion finds a diagonal entry zero in every column, giving height one.
  The mixed case uses the multiplier to avoid a loss proportional to
  the number of distinct prime factors.
* The method has a genuine limitation. Duplicate all-one columns have
  \(g_j=0\), dense residue graphs and a trivial separator obtained by
  subtracting a single off-diagonal row. Even after removing duplicates,
  two independent dense rank-one columns can have this behavior. Take
  the constant column and a sign depending nontrivially on \(a\) alone.
  Every off-diagonal reading is nonzero in both, and one can still
  subtract a row with the same \(a\). The inequality is sufficient.
  It cannot on its own handle every signed list. The unresolved case has
  many shared residues and may require joint relations among the columns.

## A family with every width present

For \(w\ge3\) take one column of each saturated split \(u+v=w\),
\(u=0,\ldots,w\). Reserve marker letters \(1,\ldots,w+1\) and put
\(S_u=\{u+1\}\cup\{\text{unmarked letters}\}\). Define
\[
 L_u(a,b,c,d)=2[a\in S_u]-[2\le u<w][a=b=c=d=0].
\]
Realize the first summand by allowing just two complete paths. If
\(u>0\), vary \(i\) through \(0,1\) and fix \(j=s=t=0\). If \(u=0\),
vary \(s\) instead. The first site tests \(a\in S_u\), and the other
three accept all external letters. For \(2\le u<w\) add the disjoint
edge assignment \(i=2,\ j=s=t=1\), with all external letters tested
against zero and a single negative sign at the first site. Disjoint
edge alphabets prevent cross terms.

No diagonal is zero in every column. Most off-diagonal inputs are
shared. Each \(g_u=2\), and all off-diagonal entries are divisible by two,
so \(E=0\). At the all-zero diagonal take \(m=2\) and put
\(-L_u(0,0,0,0)\) at \((u+1,0,0,0)\). This gives target pairing two,
height two, and exact annihilation. In contrast, the unweighted equation
count in `CylinderScale.lean` is at least \(B\) at every integer scale,
since each even scale has a centered term and each odd scale two
neighbors supplying half each. The example separates the criteria.
It does not claim the multiplier is globally necessary for this list.

The same construction works with any \(w+1\le r<N\), assigning distinct
markers to all columns and repeating splits as needed. This gives a
family of exponential lengths at every fixed rate \(0<\delta<1\), with
\(r=\lfloor N^\delta\rfloor\) for sufficiently large widths.

The finite checks used one copy of each split.
The shared-input counts in this table count individual quadruples, so
they are smaller than the shared incidence counts \(E_0\).

| Width | Inputs checked | Shared off-diagonal inputs | Least rectangle count | Required strict upper bound | Residue edges |
|---|---:|---:|---:|---:|---:|
| 3 | 4,096 | 2,016 | 74 | 64 | 0 |
| 4 | 65,536 | 44,880 | 298 | 256 | 0 |
| 5 | 1,048,576 | 851,136 | 1,194 | 1,024 | 0 |

All three explicit tests have height two and target pairing two.

## Prior controls

The local `work/grand-rh-publish/verification/cylinder-crossing` archive
already contains the mixed rectangle argument in `CylinderRectangle.lean`
and `CylinderScale.lean`. Its `experiments/support-leakage/README.md`
establishes the sharp positive term-count comparison in writing and
measures cancellation mass for zero-one faces with real coefficients.
The present condition counts shared residues of signed columns, uses
neither a bound on coefficient size nor an absence of modular wraps,
and constructs exact integer annihilators. The prior searches and
working catalogue are incomplete. No priority or historical novelty
claim follows.
