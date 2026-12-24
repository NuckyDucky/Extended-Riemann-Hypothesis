# Liu's ERH reconstruction and the prime cylinder: a bridge (2026-12-23)

Checks: Lemma 115.A verified symbolically (`wolfram/liu_mellin.out`). Formulas (235) and (292) verified against the page images (`liu-notes/PARTS-II-IV.md`, end).

Private working notes. Keep them local. Source: Baiying Liu, *On a complete written proof of the
Extended Riemann Hypothesis for Dedekind zeta functions* (Hexagon 2612.04369v1, 1232 pp.), a
reconstruction of the Alpöge–Anonymous–Claude Lean proof. I read §§1–7 and Part X directly. The
other Parts were read by two reading agents; their notes are in `liu-notes/` and are summarized
here. Companion items: `LIU-READING.md` (page references), and Nick's earlier bridge to Liu's
*Artin holomorphy* and *Frobenius correlations* papers in
`ERH-Local/erh-wolfram-accepted-20261215/verification/liu-cylinder/` (README, Frobenius.md,
Geometry.md, TensorRoute.md). That earlier work is not repeated here.

The aim is not ERH as such. It is to find out what Liu's machinery says about the cylinder, and
which of his objects the cylinder already has, under another name, or should gain.

## 1. Liu's proof in five moves

1. **One-sided averaged estimate (Input 1.1, p. 17).** For completely split q with
   m^{2A−1} ≤ q ≤ m^{2B} and one shift v ∈ [q(1−6/m), q(1−4/m)] common to all classes c:
   Σ a_c(p) log p (K_{m²}(p) − K_{vm²}(p)) ≤ (4/d) log q + O((log m)^N/m).
   The kernel is K_X(p) = X^{-1}W(X/p) with W(y) = ∫_0^y (1−(1−u)₊⁴)/u du. Divided by 4, the left
   side is *exactly* an average, against a mass-one measure dμ(r) = b(r)dr/(4r), of short sums
   over windows 1 ≤ rp/m² ≤ v (p. 21). So it is an average over dilations of a window of log length
   ≈ log q, at precision ≈ X^{−1/2}. This is the same shape as our `BandExcess`.
2. **Integer step functions (Part I, pp. 42–53).** The kernel is rebuilt from integer-valued
   nonincreasing step functions on a geometric grid with layers t(u) − t(vu). The levels come from
   an iteration of averaged positive parts, (Tz)_i = ½[((z_{i−1}+z_i)/2 − e)₊ + ((z_i+z_{i+1})/2 − e)₊]
   (Lemma 5.1), whose fixed points are quadratic. With e = 0 this is a lazy random walk (§40).
3. **Two heights on one dataset (Parts II–IV, pp. 54–311).** A global Arakelov-type height and a
   sum of local Busemann pairings are compared on the *same* step functions, moduli, observations
   and split primes. Auxiliary digit entropies enter both sides and cancel exactly (Prop. 8.2). What
   survives is one prime sum against a length term. Entropy is measured geometrically: a residue
   observation X is a point [X] with ‖[X]‖² = H(X), realized as Brownian motion run to time H(X)
   (§33.1). A uniform residue mod p is the measure du/u on [1,p), of mass log p (Lemma 48.1, via
   irrational rotation of log q mod log p).
4. **Tensor inequality → valuation → ranks (Parts V–IX, pp. 312–1221).** See §5 below.
5. **Analytic deduction (Part X, pp. 1222–1228), Hecke only.**
   - Upper bounds are summed over a subgroup H and its complement G∖H. Their total is n times the
     rational reading, so each one-sided bound becomes two-sided (Prop. 117.A, (1199)→(1200)).
   - Positivity is used only for ℚ: ζ_ℚ has no real zeros in (0,1).
   - Increments are chained along split primes, t_{j+1} = t_j + log q_j.
   - The Mellin multiplier M(z) = 24/((1+z)²(1−z)(2−z)(3−z)) has no zeros for |Re z| < 1
     (Lemma 115.A), which turns the bound into continuation of −ζ'_K/ζ_K.

Liu's §1.7 reads Nick's argument directly. His Theorem 91.2 gives Nick's obstruction with
A = 1106, D = 3, ruling out the fit at *every* large width (Nick's statement needs only arbitrarily
large ones). On p. 34 he restates Nick's force/cap pair in Nick's own parameters
b = q^h, m = b^J, X = m²b^100, T_h = log q/d + b/m.

## 2. Dictionary

Status key: **Lean** = proved in `lean/` (4.37, standard axioms only); **data** = tested in
`numerics/`; **proposal** = not yet tested.

| Liu | Cylinder | Status |
|---|---|---|
| One-sided estimate, averaged over dilations (Input 1.1) | Paint net of κ·sample ≤ Σ_p w_p (G(z_p+h) − G(z_p)) − c (G b − G a) + mesh error (`PaintLiu.net_liu_le`, cap form `sample_liu_le`). G = F(eᵗ)/4 and κ = G′ are Liu's kernel in log coordinates, so G(z+h) − G(z) is his window weight D_{eʰ} | **Lean** with Liu's μ, alongside the box version (`net_le_integral`) |
| Positive part of the sample / excess | Paint price = positive volume P (`PaintVolumes.price_eq_pos`); bill = log q · P | **Lean** |
| Cancellation between classes and complement | Fees = 𝒜 = min(P,N) (`fees_eq`); price = max(net,0) + 𝒜 | **Lean** |
| Subgroup + complement ⇒ two-sided (Prop. 117.A) | **Complement volumes**: N_g ≤ N_total + Σ_{c≠g} P_c, and 𝒜_g obeys the same bound (`neg_complement`, `fees_complement`, `pos_sum`) | **Lean**, now for the actual classes: `FrobMass.sum_mass` proves Σ_g mass g p = 1 at unramified p (Mathlib Frobenius existence + \|inertia\| = e = 1), and `sum_primeWeight` gives Σ_g primeWeight g⁻¹ p = dLog p |
| Rational positivity, no real zeros of ζ_ℚ | Nick's `LiuCancellation` with `OrbitAnalyticTurn.fixed` and `DyadicSign` | Already in Nick's Lean (4.35) |
| Split-prime chain t_{j+1} = t_j + log q_j | `Along q` (frequently in powers q^k); GreenGrid = identity class | Same role; quantifiers differ (see §4) |
| Mellin multiplier zero-free on \|Re z\| < 1 | Cell Mellin multiplier p^{−w}(1−2^{−w})/w (never zero on Re w = 1/2) | Proposal: build Liu's μ from cylinder cells |
| Submodular join inequality (224) with defect δ_P; binary recursion M(N) ≪ N log N | `price_join`: the paint price is *exactly* additive at a join, and the join's cancellation goes into the fee | **Lean** (the cylinder is sharper here: zero join defect for P) |
| Digit entropies cancel exactly between two heights (Prop. 8.2) | net = (one interval prime sum) − (length)·h, the h-terms cancel (`net_exchange`) | **Lean** (exchange form) |
| Residue observation: entropy = log-length; Brownian in entropy time | Normalized window volume √Y·sample | **data**, 10^6–10^12: Gaussian moments (kurtosis ≈ 2.5–3.1) ✓. Brownian (Var ≈ 0.1–0.27·h·log Y) only for h ≲ 1/log Y; beyond that Var saturates at ≈ 0.05–0.16 (`numerics/brownian_test.out`, `numerics/rigidity_big.out` at 10^10, `wolfram/count_rigidity.out` at 10^12 on prime counts) |
| Residue degree f: entropy f log p, compensated by a window of log-length (f−1) log p | Spire clock of order ord(g) | **Lean**: `FrobMass.orderOf_frob` (ord Frob = f at unramified places) and `log_card_residue` (log #residue field = ord(Frob)·log p) |
| Galois-averaged rank formula, atoms, invariant projection Π (§49) | Fixed slots, twelve-class Gram identity M Mᵀ/24 = diag(1/m_a) | Proposal (agent P7) |
| Lattice index (graph lemma, local length 𝓛) | log det T / N = Σ I(p)(p−1) log p/(2p²) | Proposal (agent P11): the cylinder may already have a tensor-free height |
| K(ζ₁₂) base change, sextic residue characters (liu-2, liu-3) | Twelve classes S₃ × (ℤ/12)^× | Structural match; not developed |

## 3. What the cylinder gains in definition

- **Price is a height with no join defect.** Liu pays C_L(N+1) at every binary join (§37.2) and
  recovers only N log N overall. The paint pays nothing at a join: `price_join` is an equality, and
  the cancellation is recorded separately in the fee. In Liu's language the paint price is an
  exactly additive height, and the fees play the role of his reduction defects δ_P.
- **One-sided is enough, and the cylinder now says why.** `neg_complement` is the volume form of
  Liu's (1199)→(1200). If every class has a small excess volume and the total (rational) reading
  has a small deficit, then every class has a small deficit and a small 𝒜. The cap then needs only
  the excess side for each class plus the rational reading. That is exactly the `Pair` split:
  ℚ identity ∧ K non-identity.
- **Liu's kernel is now in the paint** (`PaintLiu` in `lean/PaintExchange.lean`).
  - It is proved that G is C¹ with G′ = κ, that 0 ≤ κ ≤ 1, and that |κ′| ≤ 3.
  - The weighted exchange `net_weighted` is exact. `wcount_le` and `wtotal_ge` turn grid sums of
    κ into kernel increments.
  - `net_liu_le` bounds the paint net by Liu's window sum. The error is
    (δ + 3δ(h+2δ))·W + 3cδ(b−a), where δ is the mesh and W the prime weight meeting the window.
- **Which kernel.** The box version remains, for comparison. The paint averages over dilations with a box. A box's Mellin transform vanishes
  on the imaginary axis, so it cannot carry the Part X deduction by itself. Liu's μ (a mixture of
  boxes [1,v] with a fourth-power profile) has a zero-free transform. Since `net_le_integral` holds
  for any window, putting μ-weighted windows into the paint is a concrete next step.
- **Rigidity scale.** In the data the cylinder is Poisson-like (Brownian in log-length) below
  log-length ≈ 1/log Y and rigid above it. Liu's entropy-time Brownian motion lives in the first
  regime. The √Y normalization that makes long windows rigid is exactly what Input 1.1 and the cap
  ask for.

## 4. Quantifiers side by side

| | Liu Input 1.1 | Cylinder cap (`Small`/`Guard`) |
|---|---|---|
| Window log-length | log v ≈ log q, with q ∈ [m^{2A−1}, m^{2B}] growing | log q, q fixed |
| Scale | m² | X = m² b^100, b = q^k, m = b^J |
| Precision | (log m)^N/m ≈ X^{−1/2+ε} | b/m = X^{−1/2 + 51/(2J+100)} |
| Dilations | averaged against μ | ∃ one good dilation (cap) vs ∀ (excess) |
| Classes | one v for all c | per class g; may vary with g |
| Split prime | every scale (Lemma 116.1) | frequently in powers of one q |

## 5. Parts V–IX: from the tensor inequality to the heights

Full notes: `liu-notes/PARTS-V-IX.md` (and `liu-notes/PARTS-II-IV.md` for Parts II–IV).

The chain, in dependence order:
1. **Crossing bound (Thm 91.2).** No ≤ 2^{2n/5} four-cycle sums approximate
   2^{−1106n}·X_n mod ℤ to within 2^{−2212n}, at *every* size n.
2. **Duality (§50).** The optimal count exponent equals the largest normalized four-point gap,
   g = d02 + d13 − max(d01 + d23, d03 + d12), which is ≥ √2 − 1 (the Euclidean unit square).
3. **Plane (§§51–53).** Geodesics, a parallelogram law and a positive altitude give a Euclidean
   planar valuation F. Liu fixes a *pointwise-minimal* F in the whole compact family.
4. **Diagonal value (Prop. 69.1).** Reading one index at a point set S costs
   (half-perimeter of conv S)·log m, the same for every member of the family.
5. **Prime values and a product formula.** F_p is a p-adic infimum (§63). A Liouville-type
   congruence bound (§§64–68) gives log|a| ≤ Σ_p log p (F − F_p) ≤ log‖T‖₁ (Prop. 114.A).
6. **Entropy tensor (§60).** One vertical leg and horizontal legs at filtration breakpoints.
   It turns F and F_p into the rank integral J and the prime functionals J_p, proving the
   entropy bound Σ log p (J − J_p) ≤ E_V(w) (Prop. 114.B, eq. (188)).
7. **Ranks, pure lifts, one degree (§§54–59, Part VI).** The local loss is
   Σ_p log p · length((DS)°/D(S°)). Lemma 56.1 says the volume of a lattice from a decreasing
   chain equals an integral of ranks.
8. **One sample for all places (§114.3) and Corollary 114.40.** Input 32.1 ⇒ Input 1.1.

How Thm 91.2 itself is proved: if the bound fails, either some cubic valuation is non-tree,
which builds a cubic plane that a grid count excludes, or every valuation is tree-like (a sum
of cut metrics). The tree-like branch builds circuits ending in a matrix A ≡ ½I mod ℤ of small
rank, contradicting an odd-determinant rank bound (Lemma 84.1).

**Against Nick's `RootedPrice`.**
- The constants match: A ↔ Liu's C = 1106, and D = 3 is inside Liu's δ = 2/5.
- The quantifier matches: `Obstruction` asks only for arbitrarily large widths.
- Still to check: that the `Binary` terms in CylinderShop are four-cycles with equal opposite
  edges, Liu's (182).
- Liu adds two things RootedPrice does not have: the minimal plane, and his own
  parallelogram/altitude step (RootedPrice imports `Schanuel.Cube.Geodesic.plane`).

**Cylinder readings proposed by the reader (untested).**
- The §60 entropy tensor is literally a cylinder: a vertical log axis with horizontal
  cross-section legs.
- Prop. 114.A matches the lattice-index identity log det T / N = Σ I(p)(p−1) log p/(2p²).
- The dyadic window tree alone is tree-like (§83.6). So the non-tree gap has to come from the
  S₃ cross-section. Under Euclidean contrast the quaternion corners ±i, ±j form exactly Liu's
  √2 − 1 square.

## 6. Tensor ledger

- Direct tensor geometry in Liu: Theorem 91.2 (Part VII, four-variable estimate) → Input 32.1 →
  §32 strict four-point crossing inequality → a planar valuation (Prop. 32.5) → the height and
  degree rules used throughout Parts II–IV, and Part IX's simultaneous choices.
- Elementary given those rules: Parts I, III–IV mechanics (§§37–40, 48), and all of Part X.
- Our Lean in this note (`PaintVolumes`, `PaintExchange`): OpenAI items `Scale`, `primeWeight`,
  `Xval` only. No tensor geometry.

## 7. The main open target: a four-point gap from the cylinder

Liu §83.6 proves that a pseudometric satisfying the tree inequality (531) is a sum of cuts. It also
shows that (531) for *all* cubic valuations would give cheap dyadic expansions of X_n, which Part VII
rules out. (An earlier version of this note claimed §83.6 shows dyadic-tree structures are tree-like.
That was the agent's proposal P11, not Liu's result.) A strict gap
d02 + d13 > max(d01 + d23, d03 + d12) is needed, and round 1 of the test is in `GAP-TEST.md`.

The cylinder's only non-tree source is the Frobenius action on the cross-section: S₃ fixed slots
and quaternion corners. Under the quaternion contrast √(−q²), which is the Euclidean norm on pure
quaternions, the corners ±i, ±j form exactly Liu's square, with normalized gap √2 − 1.

**The test.** Does a price the cylinder defines itself, on its own S₃ or quaternion action, show a
strict four-point gap?
- **Yes:** this is a cylinder replacement for the tensor geometry.
- **No:** it marks where the cylinder's reach ends.

**Idle structure to develop rather than prune.**
- The non-commutative quaternion join: `contrast_eq` currently reduces it to |x|.
- The S₃ corners.
- The spire clock of order f, against Liu's compensating window of log-length (f−1)·log p.
- The entropy = log-length reading.

## 8. Synthesis with Dottie and Super Zeta (2026-12-23)

See `SYNTHESIS.md`. In short:
- Liu's Euclidean planar valuation corresponds to the plane recorded by the Super Zeta ordered readout D(Q) = jQk − kQj. D is invariant exactly under turns about i (`SuperZetaGauge.readout_turn_iff`).
- The Dottie fold parameter L* = i·e^{−sin d} generates that turn (`dottie_turn_readout`).
- Independent per-prime repainting leaves only class readings, which give no gap (`GaugeTurn`).
- With Frobenius points, the gap in the recorded plane is a zero statistic.

## 9. Where the spire meets Liu's inequality (24 December)

**What is in Lean.**
- **Paint ↔ Liu's window sum.** `PaintLiu.net_liu_le` bounds the paint net by Liu's μ-weighted window sum plus an explicit mesh error. So Liu's Input 1.1 bounds the paint net.
- **Spire clock ↔ residue degree.** `FrobMass.orderOf_frob` and `log_card_residue` give ord Frob = f and log #residue field = f·log p.
- **Class masses.** `FrobMass.sum_mass` and `sum_primeWeight`.

**Where they meet.** Liu's Input 1.1 and Nick's cylinder cap are both downstream of the same crossing statement:
- Liu: Thm 91.2 ≡ Nick's `Obstruction` at A = 1106, D = 3 (§5), then the plane, product formula and rank steps, then Input 1.1.
- Nick: `Obstruction`, then `control_of_matrix`, then the cap, then ERH.

The quantifiers (§4) differ:
- **Liu averages over dilations against a probability measure μ.** An average bound gives *some* dilation at or below it, so it supplies the cylinder's ∃-dilation cap.
- **The cap does not give back an average,** and Liu's one-sided average says nothing about the cylinder's ∀-dilation excess side.

So neither inequality is derived from the other in general. What both need is the obstruction.

**What the spire and castle contribute, and what they don't.**
- **Contribute:** Euclidean four-point configurations with gap √2−1 (the quaternion corners ±i, ±j). The exact readout plane (`SuperZetaGauge.readout_turn_iff`, `dottie_turn_readout`). The fact that the castle's off-slice dynamics have only repellers and no attracting relative cycles (`castle/README.md`).
- **Missing:** spectrality of the induced diversity, that is, monotonicity under the cylinder's arithmetic order. One direction is **[OpenAI]** `plane`. The other is the open converse in `PRICE-CHAIN-MAP.md`.

So "derive Liu's inequality from the spire dynamics" comes down to the same single statement as everything else: an independent proof of `Obstruction` (≡ `Core`, the dense residual lists). Nothing found today shortens that path. The two-sided tests (`lean/TwoSided.lean`) and the dense-list computations are the current attack.
