# Study note: how OpenAI's shifted crossing decomposition works (24 December 2026)

**[OpenAI]** material, studied for understanding and comparison. Nothing here is used in our formalization. Clean-room agents are barred from this folder. This note is my reading of the statements, definitions and docstrings in `Shared/SpectralBooks/{Fermion,Wick,Kernel,Energy,Extraction}.lean` and `Tensor/WireGeometry/Crossing.lean` (local 4.35 stage). I did not reproduce the proofs line by line.

## 1. What is being built

The crossing tensor of two wires is [i=j]·[α=β], where i, j range over X (wire 1) and α, β over Y (wire 2). Each piece of the decomposition is cheap across one of the two edge cuts:

[i=j][α=β] = Σ_{k∈R} f_L(i,α,k) f_R(j,β,k) + Σ_{k′∈R′} g_L(i,β,k′) g_R(j,α,k′).

- The first piece factors across {i,α}|{j,β} through R.
- The second factors across {i,β}|{j,α} through R′.
- The trivial way puts everything through one cut, at a cost of |X||Y|.

OpenAI's construction gets |R| ≈ 2^{√(t²+u²+δ)n} and |R′| ≈ 2^{√(t²+u²−δ)n}, where |X| ≈ 2^{tn} and |Y| ≈ 2^{un}. This identity, `WireGeometry.shifted`, is the single tensor input to the crossing law `WireLaws.crossing`, and through it to `plane` (`CHAIN-ANATOMY.md` §3).

## 2. The idea in one line

**The canonical anticommutation relation of free fermions, read as a tensor decomposition.** For fermion operators, ψ_i ψ_j† + ψ_j† ψ_i = δ_ij. In matrix elements over Fock states α, β:

Σ_k (ψ_i)_{αk} (ψ_j†)_{kβ} + Σ_k (ψ_j†)_{αk} (ψ_i)_{kβ} = δ_ij δ_αβ.

The left side is a sum of two pieces:
- The first depends on (i,α) and (j,β) through k: a factorization across {i,α}|{j,β}.
- The second depends on (j,α) and (i,β) through k: a factorization across the *other* edge cut.

**The two operator orderings are the two layouts.** The intermediate index k is a Fock state.

## 3. Making the savings exponential: composite fields and energy

With single modes the savings are only polynomial. OpenAI scales the idea up as follows.

- **States and energy** (`Fermion.lean`).
  - A state is a finite set S ⊂ ℕ of occupied modes, with doubled energy weight(S) = Σ_{i∈S}(2i+1). Each mode k has energy k+½, as for Neveu–Schwarz fermions.
  - Wire 1 is X = `Label H`, the nonempty states of doubled energy ≤ H.
  - Wire 2 is Y = `states E`.
- **Composite fields** (`Extraction.lean`, `fieldMatrix`).
  - For each label state i there is a field Ψ_i: a normal-ordered product of fermion fields, one divided derivative for each occupied mode.
  - It is represented as a matrix on Fock states with Laurent-polynomial entries; the Laurent degree tracks energy transfer.
  - The two wires use the two Boolean "sides" (creator-type and annihilator-type blocks).
- **Wick expansion** (`Wick.lean`). The product of two normal-ordered words expands as a signed sum over partial matchings (contractions) between them, `normal_mul_normal`. Exchanging the two blocks reverses the matchings with controlled signs. This is the abstract CAR calculus.
- **The kernel and its two tails** (`Kernel.lean`).
  - After setting z = 1 and w = X, a single contraction is a power of (1−X)⁻¹.
  - The forward ordering expands it at 0 and the reversed ordering at ∞.
  - Multiplying by (1−X) is a backward difference of coefficient sequences.
  - **Clearing all poles makes the two expansions agree** (`kernel_partial_cancellation`). **Leaving exactly one pole makes their difference the formal delta**, with every coefficient 1 (`kernel_full_delta`).
  - This is the radial-ordering mechanism of conformal field theory: the two orderings differ only by contact terms.
- **The crossing identity** (`Extraction.laurentCrossingIdentity`). For states with |i| = |j| and equal-weight a, b:

  coeff_s [ (1−T)^L · ( Ψ_i Ψ_j − (−1)^{|i||j|} Ψ_j Ψ_i )_{ab} ] = pairing(i,j) · [a=b],

  with L = order(weight i, weight j).
  - Multiplying by (1−T)^L clears every *partial* contraction, whose pole orders are at most L.
  - The *full* contractions keep one extra pole and yield the delta, times a determinant: the signed Pascal minor `pairing(i,j)` (Cauchy–Binet, `pascal_gram_entry`).
  - The result is the identity in (a, b), with a scalar depending on (i, j).
- **Truncation and the shift** (`truncatedIdentity_of_laurent`, `CoefficientIdentity`). Energy is conserved, so at a fixed Laurent coefficient the intermediate states k are confined. Choosing which coefficients to pair introduces the free integer **shift s**:
  - The Ψ_iΨ_j ordering passes through states of doubled energy ≤ E + H + 2s (`PlusStates`).
  - The Ψ_jΨ_i ordering passes through states of doubled energy ≤ E + H − 2s (`MinusStates`).
  - **That is the "shift": it moves energy from one layout to the other.**
- **Removing the scalar** (`exists_integral_factors`). The matrix C(i,j) = pairing(i,j) is unimodular on labels, with an integer inverse B. Multiplying the first leg by B turns C(i,j)·[α=β] into [i=j]·[α=β] and keeps all factors integral.
  - The middle index is `Channel H K` = (cardinality and energy tag of the second block) × (multiplier index a) × (intermediate state k), so |R| = (H+1)³ · #PlusStates.
  - The cubic factor is polynomial and invisible at exponential rates.

## 4. Why the rates add in quadrature

`Energy.lean` counts fermionic states with a partition-function bound: log #states(doubled energy ≤ B) grows like c√B (`tendsto_log_fermionCount_div_sqrt_of_partition`). This is the Hardy–Ramanujan growth of partitions into distinct parts.

Choose energies proportional to n²: H ∝ t²n², E ∝ u²n² and s ∝ δn² (`exists_scaled_dimensions`). Then:
- |X| ≈ 2^{tn} and |Y| ≈ 2^{un};
- |R| ≈ 2^{√(t²+u²+δ)·n}, because the plus bridge sits at energy E + H + 2s;
- |R′| ≈ 2^{√(t²+u²−δ)·n}.

Bits behave like √energy and energies add, so the bridge pays √(t²+u²) where routing the two wires separately pays t + u. **Euclidean geometry enters the tensor prices here**, from the square-root growth of free-fermion state counts together with energy conservation in the anticommutator.

## 5. What we learn, and what it suggests

1. **The construction is entirely explicit and integral.** It is a CAR identity plus counting. No spectral theory or lower bound is involved. A clean-room version (`cleanroom-shifted-20261224`, running) has to find its own construction; the spec contains none of this.
2. **The "two layouts" are the two operator orders.** This is a clean conceptual statement: a crossing becomes cheap when the two wires anticommute, because the identity splits into the two orderings.
3. **Contact with Nick's quaternions.**
   - The Clifford algebra of the plane is generated by i and j, with ij = −ji. After complexification it is the algebra of one fermion mode, M₂(ℂ) ≅ ℍ ⊗ ℂ.
   - The single-mode CAR, ψψ† + ψ†ψ = 1, is the quaternion relation in disguise.
   - The *exponential* savings needs the composite fields and the energy grading. Nick's cylinder supplies a grading through its prime weights and theta functions; whether that grading can play the role of fermion energy is open.
   - Earlier I wrote that the quaternion quadrature identity was an analogy, not the mechanism (`CHAIN-ANATOMY.md` §5). That still holds for the *rates*. But the *two-ordering* structure is exactly the Clifford anticommutation.
4. **Connection to Bulgaru's N^√2 upper bound.** His "Neveu–Schwarz real free fermions" are this construction or a close relative: the mode energies are k+½.
4a. **Lead: the prime cylinder as a fermionic Fock space** (24 December; numerics in `numerics/prime_fock/`).
   - **The model.** Each prime is one fermion mode, carrying an anticommuting quaternion paint. The states are the squarefree numbers, since each prime is occupied at most once. A state's energy is the sum of its prime factors. Counting these states is counting partitions into distinct primes, which grow like exp(c·√(n/log n)).
   - **Measured, up to B = 20,000.** The prime-Fock bit counts combine in quadrature: bits(E+H) / √(bits(E)² + bits(H)²) = 0.977–0.989, against 0.69–0.77 for plain addition. The OpenAI (Neveu–Schwarz) grading gives 1.007–1.012. The prime ratio sits slightly *below* 1 because of the log factor, and the shortfall shrinks as the sizes grow.
   - So **ingredient (b) (square-root state counts with additive energy) holds for prime modes.**
   - **The grading matters.** The cylinder's Mellin grading uses log p (the primon gas, whose partition function is ζ(β)/ζ(2β) for fermions). That gives *exponential* counts, so bits add linearly and nothing is saved. The saving needs a *linear* energy such as p itself, as in partitions into primes and the product Π(1 + q^p).
   - **Open: ingredient (a).** OpenAI's exact two-ordering identity relies on the uniform spacing of Neveu–Schwarz energies. That spacing is what makes the contraction kernel a power of (1−X)⁻¹. Primes are irregularly spaced, so a prime-mode identity would need a different kernel. This has not been attempted.
4b. **Which mode spectra the two-ordering mechanism can use** (24 December, later).
   - **The mechanism.** Ingredient (a) works because the one-contraction kernel K(X) = Σ_{n∈S} X^n is cleared by a polynomial: (1−X)^L·(partial contractions) is a polynomial and the full contraction leaves a delta. The two tails of the expansion (at 0 and at ∞) exist and agree only because K is a *rational* function. Whatever polynomial Q is used, Q·K polynomial forces K rational.
   - **Pólya–Carlson.** A power series with integer coefficients and radius of convergence 1 is either rational or has the unit circle as its natural boundary. For a 0/1 series, rational means the mode set S is eventually periodic: a bounded integer sequence satisfying a linear recurrence is eventually periodic.
   - **Consequence (a theorem about this mechanism only).**
     - **Primes.** The pole-clearing route works for a mode set S exactly when S is a finite union of arithmetic progressions, up to finitely many exceptions. For prime modes, P(X) = Σ_p X^p has the unit circle as natural boundary. So **the radial-ordering identity cannot be moved to prime modes as it stands.** A prime-mode two-ordering identity would need a different mechanism.
     - **Residue classes.** Residue-class mode sets {n ≡ a mod q} *are* admissible: K = X^a/(1−X^q). Counting distinct partitions into parts ≡ a (mod q) still grows like exp(c√(E/q)), so ingredient (b) holds as well. Neveu–Schwarz is the case 1 mod 2.
   - **Where the primes can still enter.** Not as modes, but through the *character*. The Neveu–Schwarz Fock character is a Jacobi theta product, Π(1 + zq^{n+½})(1 + z⁻¹q^{n+½}), which is the boson–fermion correspondence. Its charge sectors z^m are the |i| = |j| condition of the crossing identity. Two questions are open, and the theta route is the remaining contact point:
     - whether the cylinder's theta functions (`RayTheta`) can serve as this character;
     - whether its per-class (residue-class) structure can index the admissible mode sets.
   - **Checked** (`numerics/prime_fock/progression_counts.py`, B = 40,000). Mode sets 1 mod 2, 1 and 3 mod 4, and 1 and 2 mod 3 all give quadrature ratios falling toward 1: 1.004–1.006 at E + H = 40,000 and 1.009–1.013 at 10,000.
   - The 4a numerics stand. Prime modes have quadrature *counting*; this item only rules out *this* identity for them.

4c. **The cylinder's ray-class theta is the Fock character of a charge class** (24 December; `numerics/prime_fock/theta_charge_sectors.py`).
   - **The cylinder object.** `RayTheta.fδ` (`DedekindZetaZeroFree/Theta/Profiles/RayThetaKernelsAndZeroModes.lean`) is Hecke's theta for a ray coset: a unit-averaged Gaussian sum over the shifted ideal lattice, with a parity factor g_δ. For K = ℚ, δ = ∅ and modulus k it reduces to the residue-class theta θ_{c mod k}(q) = Σ_{m ≡ c (k)} q^{m²/2}, up to the normalization in `fδ`.
   - **The identity** (boson–fermion correspondence, a classical theorem). Restrict the Neveu–Schwarz Fock space (particles and holes in modes of energy n + ½) to charge ≡ c (mod k). Its character is θ_{c mod k}(q) / Π_{n≥1}(1 − qⁿ).
   - **Checked** coefficient by coefficient through doubled energy 240, for every class with k = 2, 3, 4, 5. A negative control (charge 0 mod 3 against θ_{1 mod 3}) fails as it should.
   - **What this gives the crossing.**
     - OpenAI's identity holds within a charge sector: it needs |i| = |j|, and the CAR conserves charge.
     - The cylinder's ray-class theta is that sector's character, with the boson factor 1/Π(1−qⁿ) carrying the √E state growth (the partition asymptotic exp(π√(2n/3))).
     - So **the cylinder already contains ingredient (b), sector by sector, in the per-class form the Chebotarev side uses.** Restricting to one class out of k costs only a constant factor in the state count, so the rates √(t² + u² ± δ) are unchanged.
   - **Still open.**
     - Ingredient (a), the exact two-ordering identity, still comes from the CAR. The theta function is its character, not its proof.
     - For a general number field K the ray theta is a rank-[K:ℚ] lattice theta (trace form on the ideal lattice). θ/η^{[K:ℚ]} is then the character of a lattice-VOA module, which is free fermions only for special lattices. Whether a two-ordering identity holds there has not been examined.
   - **Status of the chain.** Nothing here replaces `WireGeometry.shifted`. It identifies which part of OpenAI's construction the cylinder supplies (the graded counting) and which part it does not (the CAR identity).

4d. **Dottie, Super Zeta and the ray theta are one U(1) structure seen three ways** (24 December; `numerics/prime_fock/readout_charge.py`).
   - **Set-up.** Quaternions are 2×2 complex matrices, with i ↦ iσ_z, j ↦ iσ_y, k ↦ iσ_x. One fermion mode is ψ = σ⁻ with N = ψ†ψ. The CAR ψψ† + ψ†ψ = 1 holds (checked).
   - **Dottie.** Conjugation by e^{iθN} fixes the axis i and rotates (j, k) by θ (checked). So the fermion-number U(1) *is* the group of turns about i, which the Dottie L* = i·e^{−sin d} generates (`erh-four-point-gap-target`).
   - **Super Zeta.** The readout D(Q) = jQk − kQj (`SuperZetaGauge`) equals exactly **−2i(ψQψ† − ψ†Qψ)**. The coefficients of ψQψ and ψ†Qψ† are 0, with residual 1.5·10⁻¹⁵ over random Q (checked).
     - So D is a *charge-conserving two-ordering expression*: ψ and ψ† in the two orders around Q.
     - Its invariance under turns about i (`SuperZetaGauge.readout_turn_iff`) is charge conservation (checked: D(UQU⁻¹) = U D(Q) U⁻¹).
     - OpenAI's crossing identity has the same shape, Ψ_iΨ_j − (−1)^{|i||j|}Ψ_jΨ_i, with composite fields. At one mode with Q = 1 its sign gives the anticommutator (the CAR); D uses the difference, D(1) = jk − kj = 2i.
   - **Ray theta.** The class projection onto charge ≡ c (mod k) is the average over the turns e^{2πi r N/k}, r = 0, …, k − 1: the Dottie U(1) restricted to its k-th roots. By 4c, its character is the cylinder's ray-class theta θ_{c mod k}/Π(1 − qⁿ).
   - **Reading.**
     - The Dottie turn is the conserved charge of the fermion algebra behind `shifted`.
     - The Super Zeta readout is that algebra's one-mode two-ordering expression.
     - The ray-class theta counts the charge-class states whose square-root growth gives the rates.
     - **This is exact at one mode and at the level of characters.** It is not a proof of the crossing identity. The composite fields (one divided derivative per occupied mode) and the energy-graded pole clearing remain OpenAI's construction, and NoCrossing still has no independent proof.
   - **Next question this makes precise.** Can the Super Zeta readout be extended from one mode to the composite fields Ψ_i, as a readout on the many-mode Fock space, so that its two-ordering form becomes the crossing identity itself? That would be our own route to ingredient (a). By 4b it must use a rational kernel: residue-class modes, not prime modes.

4e. **The many-mode readout by Wick's theorem alone: exact, but no cheaper than trivial** (24 December; `numerics/prime_fock/wick_two_layout.py`).
   - **Construction (ours).** Extend the readout of 4d to composite fields Ψ_i = ψ_{i₁}⋯ψ_{i_r} with no energy grading. Wick's theorem gives

     [i=j]·Id = Ψ_iΨ_j† − Σ_{S ⊊ ..., S ⊆ i∩j} c_{i,j,S} Ψ_{j∖S}†Ψ_{i∖S},

     with c_{i,j,S} = s(S,i)·s(S,j)·ε(|S|) = ±1, where s(S,i) = (−1)^{positions of S in i}. Verified exactly on the full Fock space for (M, r) = (6, 2) (225 label pairs) and (7, 3) (1,225 pairs). The signs factor across the cut.
   - **So it is an exact integer two-layout decomposition of [i=j][a=b].**
     - Layout 1 is Ψ_iΨ_j† (cut {i,a}|{j,b}). Its bridge is the states of energy ≤ E + H, the quadrature rate √(t²+u²).
     - Layout 2 is the S-sum (cut {j,a}|{i,b}). Its intermediate index is the pair (S, k).
   - **Cost.** S must cross the cut along with k, because the j-side needs j∖S. So layout 2 costs about #labels × #states(E), the naive rate t + u. The trivial decomposition already achieves (t + u, 0), so **this one is dominated by the trivial one.**
   - **What this teaches.**
     - The whole difficulty of ingredient (a) is the partial contractions: in CFT language, the contact terms in the reversed ordering.
     - OpenAI's (1−T)^L pole clearing makes them vanish *at the chosen Laurent coefficient*. That leaves a single reversed term Ψ_jΨ_i with no S index, which is why both bridges come out sub-naive at √(t² + u² ± δ).
     - Any replacement, a many-mode Super Zeta readout included, must remove the S index: the reversed ordering must carry no contact terms at the extracted coefficient.
     - By 4b, doing this through a polynomial in a shift operator requires a rational kernel, hence residue-class modes.

4f. **Ingredient (a) is the locality of a vertex (super)algebra, a textbook theorem** (24 December, later; `numerics/prime_fock/ideal_lattice_integrality.py`). This item is *idea-informed*: it was written after reading OpenAI's construction.
   - **The theorem.** In any vertex superalgebra, Kac's commutator formula (Kac, *Vertex Algebras for Beginners*, 1998; Borcherds 1986) reads
     [Y(u,z), Y(v,w)} = Σ_{j≥0} Y(u_{(j)}v, w) ∂_w^{(j)} δ(z − w).
     - If u and v have the same weight h, then u_{(j)}v has weight 2h − j − 1, so the terms with j > 2h − 1 vanish.
     - Since (z−w)^m ∂^{(j)}δ = 0 for m > j, multiplying by (z − w)^{2h−1} kills every j < 2h − 1. Only the vacuum term survives:
       **(z − w)^{2h−1} [Y(u,z), Y(v,w)} = ⟨u, v⟩ · δ(z − w) · Id**, where ⟨·,·⟩ is the invariant bilinear form.
   - **This has the shape of the crossing identity** (`laurentCrossingIdentity`).
     - The j < 2h − 1 terms are the contact terms of 4e. The polynomial (z − w)^{2h−1} plays the role of OpenAI's (1−T)^L.
     - Its binomial expansion gives the Pascal coefficients and a polynomial bridge overhead. ⟨u, v⟩ is the pairing, and it must be unimodular over ℤ.
     - Laurent truncation by energy gives the Plus/Minus state bridges.
     - So **an independent source for ingredient (a) exists in the literature**: locality and the commutator formula for a concrete vertex superalgebra with a unimodular integral invariant form. The free-fermion (Neveu–Schwarz) algebra is OpenAI's instance.
   - **The cylinder's instance.** By 4c, the ray-class theta is the character of a lattice vertex algebra V_L (for K = ℚ, L = ℤ and V_ℤ is the complex fermion). For a number field, V_L has local vertex operators only when the lattice form is *integral*. Checked:
     - The trace form is integral on ℚ(√2) (Gram diag(2, 4)) and ℚ(√5) ([[2,1],[1,3]]), both totally real.
     - Tr(x ȳ) is integral on ℚ(i) (diag(2, 2)), which is CM.
     - The Minkowski form of ℚ(∛2), with one real and one complex place, is *not* integral (diagonal 3, 4.76, 7.56).
     - So **for totally real and CM fields the cylinder's ray lattice carries a lattice vertex (super)algebra whose character is the ray theta and whose locality gives the two-ordering identity.** For mixed-signature fields the lattice VOA is non-local (monodromy), and this route needs more.
   - **Open, with status.**
     1. Is the invariant form on these V_L unimodular over ℤ for a basis of fixed-weight labels? This needs an integral form, such as Borcherds' ℤ-form. Unchecked.
     2. Do the energy-truncated bridges of V_L have the counts √(t² + u² ± δ)? Rank d = [K:ℚ] gives log #states ~ c√(dE), still square-root, so quadrature should persist. Unchecked beyond K = ℚ.
     3. A formal proof needs the commutator formula for that algebra in Lean. Mathlib has no vertex algebras. OpenAI's files prove the fermion case directly.
   - **Follow-up on open items 1 and 2 (same day).**
     - **Item 2: counts (`lattice_voa_counts.py`, doubled weight 6,000).** The V_L state counts for ℚ(√2), ℚ(√5) and ℚ(i) add in quadrature like the rank-1 fermion case. The ratios are 1.007–1.014, falling toward 1. Their bits are √2 times the rank-1 value, matching √(dE). **Item 2 holds numerically.**
     - **Item 1: pairing (`zform_gram.py`).** On Borcherds' ℤ-form of the Heisenberg sector, the Z-span of the Schur coefficients of exp(Σ α₋ₙzⁿ/n) for α ∈ L, the invariant form has these Gram determinants:
       - L = ℤ: 1 at weights 1–4. It is **unimodular**, the fermion case OpenAI uses.
       - A₁ = √2ℤ: 2, 2³, 2⁶, 2¹².
       - The ℚ(√5) trace lattice: 5, 5⁴, 5¹¹.
       - The exponent is the total number of parts over all partitions of the weight (rank 1). So **for det L ≠ ±1 the pairing is not unimodular** and removing the scalar needs denominators that are powers of det L.
     - **What the rule tolerates** (read from `Diagonal/PatchCrossing.lean`). Each term carries a dyadic scalar 2^e with |e| ≤ Cw and integer tables of height ≤ 2^{Cw}. The sum must match the crossing to within 2^{−Aw}, modulo 2^{Aw}ℤ. So a denominator, of any parity, can be absorbed by dyadic approximation **if its bit size is O(w)**. The constraint is size, not parity.
     - **Sketch of a way through (withdrawn in 4g: truncation reintroduces mode-number factors).**
       - A Heisenberg label with r parts has inverse-pairing denominators of about det(L)^r.
       - Restrict the labels to states with at most K√h parts, where h is the label weight. These are still exp(c_K√h) many, with c_K → c as K → ∞, so the rates come arbitrarily close.
       - Their denominators have O(K√h) = O(w) bits, since h ∝ n² and w ∝ n.
       - If this works, non-unimodular ray lattices (ℚ(√2), ℚ(√5), ℚ(i)) cost only a constant in C.
       - **Not checked:** the part-count bound on the inverse Gram entries, and that the truncated label set still pairs to a delta.
   - **The chain is unchanged.** `WireGeometry.shifted` stays. This item names the theorem a replacement would formalize and the cylinder object it would apply to.

4g. **Unimodularity fails on the trace lattices but holds at Hecke points of the cylinder's theta family** (24 December, later; `numerics/prime_fock/zform_truncation.py`, `zform_smith.py`, `hecke_unimodular_points.py`).
   - **Truncating labels by part count does not work.** On X_r = (ℤ-form) ∩ (≤ r Heisenberg factors), the pairing determinant picks up the mode numbers and multiplicities: factors 2, 3, 5 even for L = ℤ, where the full space is unimodular. So the 4f sketch is withdrawn.
   - **The full weight space for det L > 1.**
     - The largest elementary divisor of the pairing grows linearly in the weight h: 2³, 2⁴, 2⁷, 2⁸, 2¹⁰, 2¹¹ for g = 2 and 5², 5³, 5⁴, 5⁶, 5⁷, 5⁸ for g = 5, at h = 2, …, 7.
     - Labels of w bits have h ∝ w², so the inverse pairing needs Θ(w²)-bit denominators, beyond `CrossingRule`'s 2^{Cw} heights.
     - **On the plain trace lattices (det = |d_K| > 1) this scalar removal fails.**
   - **But the cylinder's theta is a family.**
     - `RayTheta` integrates over unit directions h, which reweight the places: Σ_v e^{h_v}|σ_v(x)|².
     - By Hecke's theorem the class of the different 𝔡 is a square in the class group. If 𝔞²𝔡 = (μ) with μ **totally positive**, the form Tr(xy/μ) on 𝔞 is integral, unimodular and positive definite, and it is the member of the family with e^{h_v} ∝ 1/σ_v(μ).
     - Checked: ℚ(√5) with 𝔞 = O_K and μ = (5+√5)/2; ℚ(√2) with 𝔞 = (1/√2)O_K and μ = 2+√2; ℚ(i) with 𝔞 = (1+i)⁻¹ℤ[i] and Tr(xȳ). All three give Gram determinant 1, so the lattice is ℤ².
   - **Consequence.**
     - An odd unimodular positive lattice of rank below 8 is ℤ^d. So at these Hecke points the cylinder's lattice vertex algebra is **d free complex fermions**, with a unimodular ℤ-form pairing (4f: L = ℤ gives determinant 1 at every weight, and tensor products preserve this).
     - Ingredients (a) and (b) then both hold *in the cylinder's own object*, through the textbook commutator formula and the ray-theta count. The mathematics lands back on free fermions, which explains why OpenAI's fermion construction is the natural one.
     - **Condition:** 𝔡 must be a square in the *narrow* class group, so that μ can be totally positive. That holds for the three fields checked; in general it is unchecked.
   - **Scope correction.**
     - This whole line (4a–4g) concerns `WireGeometry.shifted`, the crossing law inside `plane`, which `laws` and `nonTree` use.
     - It does not touch **NoCrossing**. `CHAIN-ANATOMY.md` §2 records NoCrossing as OpenAI's separate planarization, compression and diagonalization argument, with no fermion module.
     - An independent `shifted` would still need two more steps: the energy truncation and shift assembly into integer arrays, and a formal proof.

4h. **The many-mode two-ordering identity, built and checked in our own code** (24 December, later; `numerics/prime_fock/voa_crossing_identity.py`; idea-informed).
   - **Construction.** The charged Neveu–Schwarz fermion is the d = 1 Hecke point of 4g.
     - Labels are composite states: u = ψ₋ᵣ₁⋯ψ₋ᵣ_K|0⟩ on the creator side and v = ψ*₋ₛ₁⋯ψ*₋ₛ_K|0⟩ on the annihilator side, over all K-subsets of the first n modes (all weights).
     - The fields are Y(u,z) = :∏ ∂^{(rᵢ−½)}ψ(z):, with modes computed from the mode expansion and normal ordering. No OpenAI file was used.
   - **The identity checked** exactly on every state of weight ≤ 1 inside a truncated Fock space:
     Σ_m C(N,m)(−1)^{N−m} [u_{(A+m)} v_{(B+N−m)} − (−1)^{K²} v_{(B+N−m)} u_{(A+m)}] = c(u,v)·Id,
     with N = h_u + h_v − 1 and A + B = −1, for all label pairs. The free integer A is the energy shift: it moves weight between the two orderings, like OpenAI's s.
     - (K, n) = (1, 5): 5 labels.
     - (K, n) = (2, 3): 3 labels.
     - (K, n) = (2, 4): 6 labels.
     - (K, n) = (3, 4): 4 labels.
     - All hold at A ∈ {−1, 0}; the same-weight h = 2 and h = 4 runs also pass at A ∈ {−3, −1, 0, 2}.
   - **The pairing c is unimodular**, with det = ±1 in all four cases. For K = 1 it is the signed Pascal matrix [(−1)^i C(i+j, i)]. In general it is the K-th compound of P_n = L_nL_nᵀ, so det = 1 by Cauchy–Binet.
     - Same-weight label sets are *not* unimodular: the h = 4, K = 2 pairing is [[19, 6], [6, 3]], det 21.
     - So the label set must span all weights, and the pair's weight tag (log H bits) must cross the bridge so that each pair gets its own N. This is the polynomial overhead.
   - **What this establishes.** The exact many-mode two-ordering identity, with a free shift and a unimodular integer pairing, holds in the cylinder's d = 1 object. It comes from a textbook commutator formula and is verified in our code. Together with 4c and 4f–4g (ray-theta counts, quadrature, Hecke points), every ingredient listed in item 5 now has a construction of our own.
   - **Not yet done.**
     - The assembly: truncating the bridges by energy into the finite integer arrays of `WireGeometry.shifted`'s statement, and checking the sizes √(t² + u² ± δ).
     - A Lean proof.
     - Bulk numerical rate checks beyond these small sizes.
     - **Scope, again.** This line targets `shifted` in `plane`. It is not NoCrossing.

4i. **Assembly into finite integer crossing arrays: exact** (24 December, later; `numerics/prime_fock/assemble_shifted.py`; idea-informed).
   - **The arrays.** From the 4h identity we build [i=j][a=b] = Σ_{R₁} f₁(i,a,r) g₁(j,b,r) + Σ_{R₂} f₂(j,a,r) g₂(i,b,r), for Fock states a, b of weight ≤ E.
     - **Layout 1** (cut {i,a}|{j,b}), bridge r = (m, η₁, η₂, k):
       - f₁ = Σ_{i′: h(i′)=η₁} B(i,i′) C(N,m)(−1)^{N−m} ⟨a|u_{i′(A+m)}|k⟩;
       - g₁ = [h(j)=η₂] ⟨k|v_{j(−1−A+N−m)}|b⟩.
     - **Layout 2** (cut {j,a}|{i,b}) is symmetric.
     - Here N = η₁ + η₂ − 1, and B = C⁻¹ is integral because C is unimodular (4h).
     - The weight tags (η₁, η₂) and the binomial index m are the polynomial overhead. They are our analogue of OpenAI's (H+1)³ channel factor.
   - **Checked exactly**, with every integer entry compared against the target:
     - K = 1, 4 modes, |X| = 4, |Y| = 10: exact for shifts A = −2, …, 2.
     - K = 2, 4 modes, |X| = 6, |Y| = 4: exact for A = −1, 0, 1.
     - The same results with truncation weight 13 as with 11, so truncation is not affecting the check.
     - max |B| = 14 (K = 1) and 24 (K = 2).
   - **The shift trades the bridges.** K = 1, |R₁| / |R₂|:

     | A | −2 | −1 | 0 | 1 | 2 |
     |---|---|---|---|---|---|
     | \|R₁\| | 36 | 28 | 132 | 274 | 414 |
     | \|R₂\| | 274 | 132 | 28 | 36 | 26 |

     The largest intermediate weight is exactly E + h_max + A on the growing side: 5.5, 6.5, 7.5 for A = 0, 1, 2, and symmetrically E + h_max − A − 1. This is the energy-additivity structure **E + H ± s** that produces √(t² + u² ± δ) once combined with the √-counts of 4c and 4f.
     - At these tiny sizes the polynomial overhead exceeds the naive |X||Y|. The exponential gain appears only at scale, where the bridge is poly(H)·#states(E + H ± s) ≈ 2^{√(t²+u²±δ)n}.
   - **Status of the `shifted` replacement.**
     - Every *ingredient* (item 5) and their *assembly* now exist in our own code and are verified exactly at small sizes.
     - Three things remain open:
       1. a proof (not numerics) of the identity for all labels: Kac's commutator formula, or a direct Wick argument;
       2. the asymptotic size bound, which combines the 4c/4f counting with the poly(H) overhead;
       3. a Lean formalization.
     - `WireGeometry.shifted` stays in the chain until those are done and compared, per the learn-before-replacing rule. NoCrossing is untouched by this line.

4j. **Proof of the identity for all labels, and the right label set** (24 December, later; idea-informed).
   - **Set-up.**
     - Charged free fermion fields ψ(z), ψ*(w) with contraction ⟨ψ(z)ψ*(w)⟩ = ι_{z,w}(z−w)⁻¹.
     - A label u is a monomial: fields ∂^{(aᵢ)}ψ (i ∈ I) and ∂^{(a′ₖ)}ψ* (k ∈ I′), of weight h_u = Σ(aᵢ+½) + Σ(a′ₖ+½). Its field is Y(u,z) = :∏∂^{(·)}φ(z):.
     - v is a monomial of the same kind.
   - **Claim.** With N = ⌈h_u + h_v⌉ − 1 and ε = (−1)^{|u||v|},
     (z−w)^N [Y(u,z)Y(v,w) − ε Y(v,w)Y(u,z)] = c(u,v) · δ(z−w) · Id,
     where c(u,v) is the full-contraction coefficient (0 when no perfect matching exists).
   - **Proof.**
     1. **Wick's theorem** for normally ordered products of free fields. Y(u,z)Y(v,w) is a signed sum over partial matchings M that pair ψ-fields of u with ψ*-fields of v and ψ*-fields of u with ψ-fields of v. Each term is a contraction factor R_M(z,w) = ∏_{(p,q)∈M} ∂_z^{(a_p)}∂_w^{(b_q)}(z−w)⁻¹, expanded by ι_{z,w}, times a normally ordered remainder :rem_M(z,w):.
     2. **Same terms in both orders.** The reversed product εY(v,w)Y(u,z) has the *same* terms, with R_M expanded by ι_{w,z}. Normal ordering of free fields is supercommutative, and the signs agree up to the global ε.
     3. **Pole orders.** R_M is a rational function with pole order p_M = Σ_{(p,q)∈M}(1 + a_p + b_q) = Σ over matched fields of (weight). Each unmatched field removes at least ½, so p_M ≤ h_u + h_v − ½ whenever M is not perfect. Hence p_M ≤ N.
     4. **Partial matchings vanish.** For non-perfect M, (z−w)^N R_M is a polynomial, and ι_{z,w} and ι_{w,z} of a polynomial agree. These terms cancel.
     5. **Perfect matchings.** These exist only if the ψ-count of u equals the ψ*-count of v and vice versa. Then rem = Id and p_M = h_u + h_v = N + 1, so (z−w)^N R_M = (coefficient)·(z−w)⁻¹. Moreover ι_{z,w}(z−w)⁻¹ − ι_{w,z}(z−w)⁻¹ = δ(z−w).
     6. **The coefficient.** Summing the perfect matchings with their signs gives a product of two determinants, c(u,v) = det[(−1)^{aᵢ}C(aᵢ+b_j, aᵢ)] · det[(−1)^{a′ₖ}C(a′ₖ+b′_l, a′ₖ)]. ∎
     7. **The array identity.** The coefficient of z^{−A−1}w^{−B−1} is the identity used in 4h–4i, Σ_m C(N,m)(−1)^{N−m}[u_{(A+m)}v_{(B+N−m)} − ε …] = c(u,v)[A+B = −1]·Id.
   - **Unimodularity, for all labels.**
     - Order the labels by sector (|I|, |I′|). Then C = (c(u,v)) is block diagonal. Each block is a tensor product of two compound matrices Λ^K(SP_n), where S = diag((−1)^a) and P_n = L_nL_nᵀ is the Pascal matrix with L_n unitriangular.
     - By Sylvester–Franke, det Λ^K(M) = det(M)^{C(n−1,K−1)}, so **det C = ±1** and B = C⁻¹ is an integer matrix.
     - `shifted` constrains only bit *sizes*, not entry heights (`cleanroom-shifted-strict-20261224/SPEC.md`: `Works`, `CutSizes`). So integer B of any height is allowed.
   - **Correct label set (correcting 4h's choice).**
     - ψ-only labels count like *half* the Fock space, log #X ≈ π√(H/3), while the bridges run over full two-species states. That would give the rate √(2t² + u²), not √(t² + u²).
     - The labels must therefore be **all monomials** (both species), paired with their conjugates.
     - Checked: K = 1 + 1 on 3 modes, 9 labels, det C = 1, exact arrays at A = −1, 0, 1 (`assemble_shifted.py 2 24 1 3 "-1,0,1" 1`).
     - Pairs in different sectors vanish by step 4. This is not yet run numerically across sectors.
   - **Sizes (sketch; the remaining analytic step).**
     - X = monomials of weight ≤ H and Y = Fock states of weight ≤ E. Bridge R₁ ⊆ {(m, η₁, η₂)} × states(weight ≤ E + H + A + O(1)), and R₂ likewise with −A.
     - So bits(R₁) ≤ O(log H) + log #states(E + H + A). With log #states(E) ~ c√E (two-species count, `progression_counts.py`/4c) and the scaling H = t²n²/c², E = u²n²/c², A = δn²/c², this gives bits(R) ~ √(t² + u² ± δ)·n.
     - Making this an exact `CutSizes` statement needs the bits to be *equalities* x·n for chosen sequences. That requires padding or choosing sizes, plus the asymptotic count. Not yet written.

4k. **The size argument for Theorem S** (24 December, later; idea-informed; analytic, with one classical input).
   - **Data.**
     - X = nonempty two-species Fock monomials of weight ≤ H, and Y = Fock states of weight ≤ E.
     - The integer shift is A = s ≥ 0; the case s < 0 is symmetric, swapping the layouts.
     - Bridges, from 4i–4j:
       - R₁ = {(m, η₁, η₂, k)} with 0 ≤ m ≤ N = η₁ + η₂ − 1, η₁, η₂ ∈ ½ℤ ∩ [0, H], and k a Fock state;
       - R₂ likewise.
   - **Weight bounds** (exact, from v_{(p)} shifting weight by h_v − p − 1):
     - Layout 1: k = v_{j(−1−s+N−m)}|b⟩ has weight wt(b) + h_j + s − N + m ≤ **E + H + s**.
     - Layout 2: k = u_{i′(s+m)}|b⟩ has weight wt(b) + h_{i′} − s − m − 1 ≤ **E + H − s − 1**.
     - These match the measured maxima in 4i (E + h_max + A).
   - **Counting.**
     - |R₁| ≤ (2H+1)(2H+1)²·S(E + H + s) and |R₂| ≤ (2H+1)³·S(E + H − s − 1), where S(W) is the number of Fock states of weight ≤ W.
     - **Classical input:** log S(W) = c√W + O(log W), with c = π√(2/3). This is the two-species Neveu–Schwarz generating function ∏(1 + q^{n+½})², by Meinardus' theorem or a direct saddle-point estimate, the same kind of input as OpenAI's `tendsto_log_fermionCount_div_sqrt_of_partition`.
     - Numerically the quadrature behaviour is already visible: `progression_counts.py` for 1 mod 2, and `lattice_voa_counts.py`.
     - Direct check of the constant: log S(W)/√W = 2.467, 2.510, 2.528 at W = 1,000, 4,000, 10,000. It rises toward c = 2.565 as the O(log W) term predicts.
   - **Scaling.** Put κ = ln 2 / c, with H = ⌊(κtn)²⌋, E = ⌊(κun)²⌋ and s = ⌊δ(κn)²⌋, for 0 < t, u and |δ| < 2tu (outside that range Theorem S is trivial, by routing through one side). Then:
     - bits X = log₂(S(H) − 1) = tn + O(log n);
     - bits Y = un + O(log n);
     - bits R₁ ≤ log₂((2H+1)³) + c√(E+H+s)/ln 2 + O(log n) = n√(t² + u² + δ) + O(log n);
     - bits R₂ ≤ n√(t² + u² − δ) + O(log n). This needs t² + u² − δ > 0, which holds since |δ| < 2tu ≤ t² + u².
   - **Exact `CutSizes`.**
     - Set x(n) = bits X/n → t and y(n) = bits Y/n → u.
     - Pad R₁ and R₂ with dummy indices whose tables are 0, up to 2^{⌈n·r*⌉} with r* = √(t² + u² ± δ) + 1/√n. Padding does not change the contracted sums, so `Works` still holds, and r(n) = bits R/n → r*.
     - The upper bounds above guarantee that the padding is never negative for large n.
     - **So Theorem S follows from:** (i) the identity of 4j, which is proved; (ii) the unimodular pairing of 4j, which is proved; (iii) the classical count log S(W) ~ c√W.
   - **What this is and is not.**
     - This is a complete *paper* route to `WireGeometry.shifted` in our own derivation. It goes through the cylinder's d = 1 Hecke-point object (4g), with Kac/Wick locality supplying the two-ordering identity.
     - **It is idea-informed:** written after studying OpenAI's construction, so it is not a clean-room proof.
     - It is **not formalized**. A Lean version needs Wick's theorem for these finite truncations (or a direct combinatorial proof of the array identity), Sylvester–Franke for compounds, and the partition asymptotic.
     - It does not touch NoCrossing.
     - Per the learn-before-replacing rule, OpenAI's `shifted` stays in the chain.

5. **What our replacement must cover.** Any replacement of `shifted` must deliver both pieces:
   - (a) an exact two-ordering identity;
   - (b) intermediate spaces whose log-size grows like the square root of an additive "energy".

   Following the rule to keep OpenAI pieces until we understand the replacement fully, `WireGeometry.shifted` stays in the chain. A clean-room proof will be compared against this note before anything is swapped.
