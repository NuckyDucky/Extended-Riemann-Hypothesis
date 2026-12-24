# Liu, Parts II-IV: heights, residue observations, simultaneous approximation, height bounds

Source: B. Liu, "On a complete written proof of the Extended Riemann Hypothesis for Dedekind zeta functions" (Hexagon 2612.04369v1), OCR chunks c0000-c0300. Range read: Part II (Sections 8-17, printed pp. 54-96), Part III (Sections 18-31, pp. 97-196), Part IV (Sections 32-49, pp. 197-311). Page numbers below are printed page numbers (PDF index + 1).

How this was read. All section and subsection openings were read, plus every Lemma, Proposition and "Arithmetic input" statement in the range. Proofs were read in full for Sections 8-13, 18, 19.3-19.4, 27-29, 32-33, 37-39, 40.1, 48 and 49. The other proofs were skimmed or only their statements read (Sections 14-17, 20-26, 30-31, 34-36, 41-47). Anything marked "not read in detail" is from the opening and the statements only.

Labels used:
- **[TG]**: uses OpenAI-style arithmetic tensor geometry directly (tensor order, admissible valuations, four-point/crossing obstruction, adelic comparison of a global functional with prime functionals).
- **[TG-indirect]**: the section proves nothing tensor-theoretic, but its hypotheses ("Arithmetic inputs", the degree/height rules, the J/J_p functionals) are supplied later by the tensor machinery in Parts V-IX.
- **[EL]**: purely elementary or classical (probability coupling, CRT, Euclidean division, CAT(0) geometry, Riemann-Hurwitz, binomial random walks, Fourier analysis on the circle).

---

## (a) Overview: how Parts II-IV prove what they prove, in order of dependence

### The target
Part I has reduced Input 1.1 to Input 6.1, written as inequality (9): an upper bound U+V for the weighted global sum Σ_i R_i(log N_0 + (n_i+1)/d · log q + ...) must beat a lower bound made of local contributions at the auxiliary primes. Section 1.1 says no fixed relative loss in the coefficient of log N_0 is allowed. Part II turns (9) into a statement about **two heights evaluated on one common dataset**. Part III builds the two approximations and their local comparisons. Part IV proves the height bounds that Part III uses as inputs.

### The space (Section 8.3, Section 9, Section 33.1, Section 49)
Everything lives in a metric cone of **filtrations** y(t) of a rank-one "lattice" of rational subobjects (words over L). The rank can be continuous and the height is an Arakelov-type degree: deg_L of a step, normalized by d and averaged over the d Galois conjugates. The definitions:
- **Global height** H(y) = -∫ deg_L y(t) dt (the integral of step heights h = -deg ≥ 0).
- **Local term at a place ι**: b_ι(y, ν_ι) = lim_{t→∞} [dist(o, γ_y(t))² - dist(ν_ι, γ_y(t))²]/(2t). This is a Busemann function: the pairing of the ray through y with a local point ν_ι in a CAT(0) local space. It is positive when ν lies on the forward ray (Section 9.1, eq. (21)).
- **Modified height** H_ν(y) = H(y) - B_ν(y), with B_ν = Σ_ι ω_ι b_ι(y, ν_ι) and ω_ι = (log p)/d.
- **Operations**: |x| = dist(x,0); pairing (x,y)_0 = ½(|x|²+|y|²-dist(x,y)²); "sum" x ⊞ y = 2·mid(x,y). This sum is not associative or bilinear in general. Liu says plainly that ordinary vector addition cannot replace the midpoint operation.
- **Residue observations**: a finite random variable X gives the point [X], the filtration of its partition into fibres. The normalization (Section 9.2, proved via the Gaussian realization in Section 33.1) is |[X]|² = H(X); ([A],[X])_0 = H(A) when A is a function of X; dist([X],[A])² = H(X) - H(A). Independent observations on disjoint coordinates are orthogonal, so [(X,Y)] = [X] ⊞ [Y] and norms add.

### Why the two heights must be evaluated on the same data (Section 8)
Section 8 says that estimating the two approximations separately would lose a logarithm in the local contribution. The data are:
- Two arrays (Section 18). A is the single layer 1_{E_α < u ≤ R_α} at the identity automorphism. B is the layers t_i(u) - t_i(vu) at automorphism c.
- Two approximations y_A, y_B with height bounds U_A = U and U_B = V (Input 8.1(1), proved as Prop. 18.4 / Prop. 19.4).
- Every coordinate of the uniform input X_i ∈ (Z/Q_*)^d splits by Euclidean division into four independent digits: X_i = x_0 + m_1(x_1 + M_i(x_2 + v_1 x_3)) (Section 8.2). The shorter modulus keeps x_0, x_1, x_2. The two "extra" variables are Φ_1 = [all x_3 digits] and Φ_2 = [all (x_2, x_0) digits]. Their joint record has alphabet D_i of size (m_1 v_1 v'_i)^d, with entropy h_i = log|D_i|.

The proof of Prop. 8.2 then works by exact bookkeeping of the h_i:
- The h_i enter three times: -N Σ ω Σ s_i h_i from the two lower bounds (17), and +N Σ ω Σ s_i h_i plus +N a_2 Σ ω Σ h_i from the local terms (18) and (19).
- They cancel exactly. In Liu's words, "Both D_j have canceled exactly."
- What remains on P_1 is s_i log p - L_i^A - L_i^B = -𝓛_i(p), i.e. the prime sum. On P_2 (the divisors of N_0) it is (1-η)(R-E) log N_0.
- The resulting inequality is N((A_1+B_1-C) + (A_2+B_2)) ≤ N(U+V) + e_H.

So the digit entropies are scaffolding that must cancel to the last digit. That is only possible when both approximations, the step functions, the moduli and the observations are literally the same objects (Input 8.1 opens with "For one and the same choice of the step functions..."). This is the "exchange" structure: what is left is one prime sum (A_1+B_1-C) against the log N_0 length term.

### The deduction chain (Section 8.5, Section 9)
1. **Addition rule** (Section 8.5). Combining y_B ⊞ Φ_1, then y_A ⊞ (that), then ⊞ Φ_2 costs at most C_0 R log(R/δ) per addition in H_ν. This uses the submodular mesh inequality (24): H_ν(x ⊞ y) ≤ H_ν(x) + H_ν(y) + C_0 R log(2R/δ). Part IV (Sections 37, 49.5) proves (24).
2. **Lower bound** (Section 9.3-9.5, Prop. 49.2). The combined point must have modified height not much below that of an independent "generic" summand S. This gives (20): 0 ≤ H_ν(y_A) + H_ν(y_B) - B_ν(Φ_1) - B_ν(Φ_2) + Σ_{P_1} ω b(Y_*, ν) + Σ_{P_2} ω a_2((Y_*, F_*)_0 + |Y_*|²/2ρ) + 𝓔'.
3. **Local estimates** (18)-(19). At Frobenius places, b_ι(Y_*, ν_ι) ≤ N Σ s(log p + h_i + 3η) + ... (Sections 10-12). At the divisors of N_0, (Y_*, F_*)_0 ≤ N Σ h_i + kN/T_2 (Section 13).

### The residue-degree problem (Sections 10-12, 24)
At a place with residue degree f = ord(c) > 1, a uniform residue has entropy f log p, but only log p is affordable. Liu subtracts (f-1) log p by adjoining a compensating single layer on the cells E_i e^η < μ ≤ E_i Q e^{-η}, Q = p^{f-1}. That layer has logarithmic mass m'_i ≥ (f-1) log p - 3η (Section 10.2, eq. (29)).

Lemma 10.1 is the metric engine. It takes an isometry g fixing 0 and F, plus points a, D, C, Z with D ⊞ C = F, (F,C)_0 ≥ |F|² - K and (u,a) ≥ V_0, and bounds (y,a) ≤ K - V_0 + small. Here K = Σ t_α f log p is the full residue entropy and V_0 = Σ t_α m'_i is the compensating mass.

The points are realized as follows:
- g is a **random translation** X_α ↦ X_α + W_α, with W_α uniform in a box B_ω and p | ω (Section 12).
- F = [(W_α)].
- D = ⊞ t_α [ι(W_α)].
- C = the fibre-index observation.
- So (F,C)_0 = |F|² - Σ t_α f log p is the entropy chain rule H(W) = H(ι(W)) + H(fibre).

The lower bound (u, A_α) ≥ m'_i comes from **resampling with prescribed residue** (Section 11). Three translations, by s = Γ², by π ∈ 𝔭 (order exactly one at 𝔭, Lemma 11.1) and by s again, replace X by an X̃ with the same residue ι(X̃) = ι(X) but a fresh fibre index. Input 11.2 (proved in Section 24, Prop. 24.2) requires that translating by bZ with ι(cb) = 0 moves the point u by at most 8 T_3^{-9}. That is where Frobenius enters: ι(cx) = ι(x)^p.

### The split prime and the exponent (n_i+1)/d (Section 13)
The coefficient (n_i+1)/d · log q comes from decomposing the layers into D = n_i + 1 "rectangles" and translating them by elements of a product ideal 𝔞 = (Δ, S) of norm q^D. The ideal is built from π_k with order one at the conjugate primes 𝔮_k = σ_k^{-1}𝔮.

Pigeonhole in a box gives every class mod N_0 a representative in 𝔞 of size ≪ N_0 q^{D/d} (Lemma 13.1, eq. (39)). Liu: "This is where taking a dth root is justified". It needs no principal-ideal hypothesis on the individual factors.

Coupling (Lemma 13.2), averaging the Busemann function over J_* independent translates (Lemma 13.3, linearity of b on independent observations) and returning to the original modulus (Section 13.4) give ([A], B)_0 ≤ 1/(2T_0). That is (19).

The strict margin v ≤ q(1 - 1/T_0') is used exactly here: rectangle endpoints have ratio h'/l ≤ v.

### Polynomial jets (Sections 14-17)
The one-rectangle comparison (Input 13.5) is reduced to ranks of **saturated families of binary forms** B_e ⊂ (coefficients of degree e-1). Saturation means l^{-1} B_{e+1} = B_e for every linear form l. Such a family has a rank slope ρ and a **defect** D(B) = sup(eρ - b_e).

Reduction mod a prime loses rank at residue points. The defect bounds the total loss: D(B̄) + Σ_x o_x(B, r) ≤ D(B) (Lemma 14.2). Comparing two lifts of the same residue costs evaluation length along an arithmetic progression, ≤ 2r²ρ + a·o_x (Lemma 16.1). The interpolating family with prescribed Taylor conditions has rank growth Σ I_{a_i} - D (Lemma 17.A).

### Simultaneous approximation of the two arrays (Section 18)
Each array is approximated by ramps ψ_α(x) = min(1, (Px - α)_+), with P ≈ m^6 a power of two. The interval endpoints are rounded on a logarithmic grid with a random offset law π. The rising and falling edges use reversed index orders, so both lists are decreasing in α (Lemma 18.1). The total squared log-L² error is o(k/m^4) (Prop. 18.2).

Input 18.3 then requires height bounds for three families (one-layer ramps; the ψ_j(D_{α,d'}) iterates; B^0) **with the same height and the same weighted set of split primes 𝒮** (masses log p'/Λ). Prop. 18.4 gives U_A = Σ R_i log Q(n_i) + O(ka ℓ^c) and U_B = O(ka ℓ^c).

Section 18.4 passes from local to global distance. It picks one good split prime p' by Markov's inequality and uses (79): dist(y_1, y_2)² ≤ dist(r_{p'} y_1, r_{p'} y_2)² + 8R f_0(p'). In words, the global distance is controlled by the reduced distance at a single good split prime, plus a reduction defect that is small on average over 𝒮.

### Part III body (Sections 19-31)
These sections supply the local inputs:
- one copy at one place (Section 20: digit recovery, opposite rays);
- many copies sharing one auxiliary observation (Section 19);
- split auxiliary primes, where reduction preserves norms (Section 21);
- the variation of the interpolating family (Section 22);
- interpolation at a second prime (Section 23);
- the residue-degree f > 1 translation estimate (Section 24, which proves Input 11.2);
- the sharp coefficient 2(K-2)/K² for comparing two changing weight functions (Section 25);
- the cone rules and the common point (Section 26);
- the sharp log N_0 coefficient via a single bump e and the exact increment identity Σ(Z_j, KV_{-j}) - |KV_r|² = K(2J(g) - J(f)) (Sections 27-28);
- the starting weight from extremal contact orders of rational maps over F_p (Section 29);
- the evaluation height inequality (Section 30);
- the residue formulas from a single varying digit (Section 31).

### Part IV: height bounds (Sections 32-49)
- Section 32 is the only **direct tensor-geometry** section in the range. A four-variable lower bound on approximating X_n = 1_{x0=x2} 1_{x1=x3} mod Z by cycle contractions (Input 32.1), plus tensor separation (Input 32.2), gives an admissible valuation F with the strict crossing inequality d(0,2) + d(1,3) > max{d(0,1)+d(2,3), d(0,3)+d(1,2)}. A strict four-point gap then forces a planar point (Prop. 32.5).
- Section 33 sets the rational-side rules:
  - partition filtrations with a **Gaussian realization**: Cov(G_i, G_j) = ∫ λ_{x_i} λ_{x_j} dh, with λ_X = 1_{(0, H(X)]};
  - the global functional J and prime functionals J_p, linked by the entropy bound (188): Σ_p log p (J - J_p) ≤ Σ w log(|v|/w);
  - the graph lemma h(U) + h(TV) + 𝓛(T,V) ≤ h(V) + rk(TV) log M + n log(2+2n);
  - Lemma 33.A: one observation contributes O(√H(X)) in height.
- Section 37 proves the core inequalities:
  - submodularity h(U+V) + h(U∩V) + (1/d) Σ_P log P · δ_P(U,V) ≤ h(U) + h(V) + C_L (eq. (224));
  - the binary recursion M(N) = M(⌊N/2⌋) + M(⌈N/2⌉) + C_L(N+1) ≪ N log 2N, giving (229): H(x ⊞ y) ≤ H(x) + H(y) + O(R log(2R/δ));
  - the simultaneous height-and-reduction bound (Prop. 37.1), which accounts for reduction defects along a binary tree.
- Section 38 covers operations: addition, discarding by averaging M independent copies through binary midpoints, the **splitting identity** (235) that splits a weight function a into min(a,θ) and (a-θ)_+ on two independent residues, changing the modulus, and all layers at once (Thm. 38.3).
- Section 39 bounds the height of the iterative weight functions of Lemma 5.1. The Nth iterate has height O(Nλ(1 + log q_0)L_0^5). The key step is the midpoint rule (239), obtained by swapping the two inputs (E_1, E_2) → (E_1+E_2, -E_2) and averaging.
- Section 40 uses a lazy random walk with reflection to cut rectangles from three iterates.
- Sections 41-47 cover the passage to equivariant points, specialization at nodes, transfers, real interpolation in characteristic p, and the rank-two bundle 𝓔 ≅ O(d_0) ⊕ O(-d_0) explaining the "two weights" (kω ± Δ)/2 of a rational map (Section 45). Sections 46-47 recover the SL_2 action from three flags at 0, 1, ∞.
- Section 48 identifies the **logarithmic measure**. The spectral measure on [1,p) is du/u with mass log p. This follows from replication invariance under rotation by log q mod log p (q ≠ p, so the rotation is irrational), plus Fourier/Stone-Weierstrass. Gaussian moments then follow from many small replicated summands.
- Section 49 handles the **invariant directions**:
  - The Galois-averaged rank formula Σ_{g∈G} rk(U ∩ gV) = d rk U rk V on disjoint coordinates decomposes the lattice into Galois-conjugate atoms A_i of rank ≥ 1/d.
  - The projection Π is the vector of component means. Pairings on disjoint supports equal pairings of projections: (x,y)_0 = (Πx, Πy)_0.
  - Π is corrected at bounded height. Prop. 49.2 is the lower bound for adding a small-projection term.
  - The local (modified) version of the mesh inequality follows (Section 49.5).
  - The exponents are fixed in Sections 49.7-49.8.

---

## (b) Per-section notes

Format: § / printed page / goal / main statement (compact) / mechanism / tensor geometry (TG).

### Part II: Heights and residue observations

**§8 The comparison of two heights (p. 54).** Goal: deduce Input 6.1 from Input 8.1, keeping the two approximations together.
- 8.1 Places with multiplicity. P_1 = embeddings ι over p ∈ 𝒫 with ι(cx) = ι(x)^p, omitting ramified p. P_2 = all d embeddings over p ∈ ℬ (divisors of N_0). ω_ι = log p/d. Each 𝔓 | p gives f_p embeddings, so P_1 counts Frob = c with the right weight. At P_2: L_i^A(p, a_2) ≥ (1-η)(R_i - E_i), the source of the negative term in (9).
- 8.2 Four digits. X_i = x_0 + m_1(x_1 + M_i(x_2 + v_1 x_3)), with digit ranges (m_1, M_i, v_1, v'_i), M_i = N_0 2^{e(n_i)}. Extra record (x_2 + v_1 x_3, x_0), |D_i| = (m_1 v_1 v'_i)^d, h_i = log|D_i|. The observation at P_1 is (ι(x_1), x_2 + v_1 x_3, x_0); at P_2 it is (x_1 mod N_0, ...). Note: ι(x_1) need not take only p values; that is the residue-degree problem.
- 8.3 Height functional: H, B_ν, H_ν as above; centering y° (subtract the mean); "two-flag law" d(y,z)² = d(y°,z°)² + (mean y - mean z)²; cone pairing and ⊞.
- 8.4 Input 8.1 (height estimates): (1) two approximations y_A, y_B with U_A = U, U_B = V and error 𝓔; (2) joint lower bound for B_ν(Φ_1) + B_ν(Φ_2) (OCR garbled, see (d)); (3) a point Y_* built from an independent random S, with b_ι(Y_*, ν_ι) ≤ N Σ s(log p + h_i + 3η) + ..., (Y_*, F_*)_0 ≤ N Σ h_i + kN/T_2, |Y_*|² ≤ T_2^9; (4) the combined lower bound (20). Prop. 8.2: Input 8.1 ⇒ (9). Mechanism: exact cancellation of the h_i, leaving P ≤ 4 q_* + O(ℓ^b/m) with q_* = log q/d, so the coefficient 4/d of log q is untouched.
- 8.5 Sufficient conditions for (20): the addition rule (cost C_0 D log(2D/δ_0) per ⊞), applied three times. Final range R' = 22R + 56.
- Mechanism: bookkeeping in a CAT(0) cone; all numerical content is in the inputs. **TG-indirect** (the height H and its rules come from the tensor valuation, Section 3 "Ranks and heights from a common valuation").

**§9 Local pairings and the lower estimate (p. 59).** Goal: the geometry for Section 8; the existence of the filtered spaces is an input.
- 9.1 Lemma 9.1: (x,u)_0 ≤ b(x, j(u)) and |b(x,n)| ≤ |x| dist(o,n). Proof: the CAT(0) inequality along the ray makes the Busemann quotient monotone. **EL**.
- 9.2 Entropy of retained digits, Lemma 9.2: two observation properties, (i) [X] centered with ([A],[X])_0 = H(A) for A = f(X), and (ii) the independent product rule. These give (17), with entropies d log v'_i and d log(v_1 m_1). **EL given the realization.**
- 9.3 Lemma 9.3: apply (24) twice to eliminate the intermediate height H(u) - B_2(u).
- 9.4 Lemma 9.A (rounding without height increase): averaging the height over a random offset θ ∈ [0,δ) gives exactly H(x), so some θ does not increase it. The Berg-Nikolaev Cauchy-Schwarz inequality |d(a,d')² + d(b,c')² - d(a,c')² - d(b,d')²| ≤ 2 d(a,b) d(c',d') gives the Lipschitz bound |B_J(x) - B_J(y)| ≤ r_{ν,J} dist(x,y). **EL**.
- 9.5 Projection away from an independent observation: Π is the metric projection onto the fixed set of coordinate permutations. The three properties are disjoint supports, the projection correction, and the lower bound H(S_1) ≤ H(S_1 ⊞ x) + C_0 + C_0 R_0 log²(2R_0/δ) for small-projection x. The Galois group is transitive on the invariant atoms, which forces (X, e_{A_j})_0 to be constant, so ΠX = 0 for observation flags. Hence b_ι(S, ν) ≥ 0.
- TG-indirect.

**§10 The entropy contribution of observing a residue (p. 64).** Goal: cut the entropy bound f log p down to log p + grid error.
- 10.1 Lemma 10.1 (moving an observation by an isometry): if g moves y⊞F and u⊞F by ≤ ξ and (y,u) ≤ (u,gy) + e, then dist(P, gP)² ≤ 2e + 2ξ(|P|+|u|). With the auxiliary a, D, C, Z: (y,a) ≤ K - V_0 + |a|√(2e + 2ξ(|P|+|u|)) + δ|P|. Liu's remark: V_0 needs a second point u whose pairing with the *same* observation is large, and both pairings must share the bound K.
- 10.2 Compensating interval: a single layer r = 0 on cells I_i+1 ≤ l < I_i + b_Q - 1, with b_Q = ⌊η^{-1} log Q⌋ and Q = p^{f-1}. Its log mass is m'_i = η(b_Q - 2)_+ ≥ (f-1) log p - 3η, so f log p - m'_i ≤ log p + 3η. Also 2n+1 auxiliary positions per copy, with layers sliding one step at a time on cells in [β, 5E_i/p].
- 10.3 Prop. 10.2: sufficient conditions for (18), namely (30) removing the extra digits, the comparison with the residue cone, the one-step advance cost 16 log(βT^{61}) · 5E_i/p, and the Lemma 10.1 hypotheses with K = Σ t_α f log p and (u, A_α)_0 ≥ m'_i - T_3^{-4}.
- Mechanism: entropy (f log p) minus compensating log-length ((f-1) log p) equals log p. **TG-indirect** (Section 1.3 says the common rank/index comparisons of the tensor argument are "visible already in Section 10").

**§11 Resampling a vector with prescribed residue (p. 68).** Goal: reduce (u, A_α)_0 ≥ m'_i - T_3^{-4} to translations in ker ι.
- Lemma 11.1 (CRT): π ∈ 𝔭 with house(π) ≪ p and (π, p^a) = 𝔭. **EL**.
- Input 11.2 (translation estimate): X' = X + bZ with ι(cb) = 0, log(1 + house b) ≤ T_3², Pr(X' ≠ X + bZ) ≤ τ/4 ⇒ dist(u(X'), u(X)) ≤ 8 T_3^{-9}.
- Lemma 11.3: three translations (by s, π, s) give X̃ uniform with ι(X̃) = ι(X), independent of (W, X_-), and dist ≤ 24 T_3^{-9}. Conditional law Pr(X̃ = x | F) = (p^f/H^d) 1_{ι(x) = ι(X)}.
- 11.2 Removing the fibre: write [X] = [ι(X)] ⊞ [W] (residue ⊕ fibre index). An "opposite" W^- cancels [W] after reduction, so (u, A_α)_0 ≥ m'_i - T_3^{-4}.
- Mechanism: entropy chain rule plus measure-preserving translations that fix the residue. **EL** except the cancellation by opposites (a geometric input).

**§12 The random translation and its correlation (p. 72).** Goal: realize F, D, C, Z for Lemma 10.1.
- g: X_α ↦ [X_α + W_α]_{H_α}. F = [(W_α)], Z = [(X_α)], D = ⊞ t_α [ι(W_α)], C = the fibre-index part. Identities (34): gF = F, D ⊞ C = F, (F,C)_0 = |F|² - Σ t_α f log p, (F, a')_0 = 0.
- Lemma 12.1: wrap errors cost ≤ 2kN√(h(τ/4) + (τ/4)T_3), via H(A|B) ≤ h(θ) + θ log p^f. The cost is zero if p | H_α.
- 12.1 Lemma 12.2: moving the terminal observation from position n to 2n+1 costs ≤ (n+1)kN T^{-30}.
- 12.2 Prop. 12.3: (y,u)_0 ≤ (u, gy)_0 + 3T^{-28}, via inverse translation and a product-law count.
- **EL** (finite probability, entropy inequalities) plus Input 11.2.

**§13 The contribution of a split prime (p. 75).** Goal: explain the exponent (n_i+1)/d in (12) and prove (19).
- 13.1 Rectangles: h_r = min{l : b(l) ≤ r}, with n_i rectangles at automorphism c and one, [I, J_i), at 1. D = n_i + 1. Ideal 𝔞 = (Δ, S) with Δ = Σ s^k P_k, s = U², S = s^D. Lemma 13.1: 𝔞 = Π 𝔮_k, N𝔞 = q^D, and every class mod N_0 has a representative with ‖b_z‖_∞ ≪ N_0 q^{D/d} (pigeonhole + CRT).
- 13.2 Lemma 13.2: recursive variables Ξ_k = [X_k + sΞ_{k+1}]_{M_k}; translations g_j by P_k V_j; independent uniforms A_j with Pr(g_j A ≠ A_j) ≪ D/U + N_0 q^{D/d}/M_0. Also a global permutation coupling.
- 13.3 Lemma 13.3: if dist(γ_x(t), γ_z(t)) = t·dist(x,z) on independent observations (42), the Busemann function is additive on independent sums. Prop. 13.4: ([A], B)_0 ≤ 1/(2T_0).
- 13.4 Return to the modulus M_i; this proves (19).
- 13.5 Input 13.5 (comparison on one rectangle): dist(ν(Q_{k+1}), ν(Q_k)) ≤ β/T_0'. Prop. 13.6 telescopes it. The strict margin v ≤ q(1 - 1/T_0') is used here.
- Mechanism: algebraic number theory (CRT, product ideal of norm q^D, d-th root of the norm by pigeonhole). **EL**, with the one-rectangle comparison as **TG-indirect** input.

**§14 Polynomial jets and loss of rank under reduction (p. 82).** Goal: study Input 13.5 through ranks of jets of binary forms.
- Saturated families B_e with l^{-1} B_{e+1} = B_e. Lemma 14.1: ρ = sup(b_{e+1} - b_e) = rk E_x; D(B) = sup(eρ - b_e); rk J_x(r) = rρ.
- Saturation after reduction keeps ρ and does not increase the defect.
- Lemma 14.2: D(B̄) + Σ_{x∈V} o_x(B, r) ≤ D(B), i.e. the total jet rank loss at residue points is bounded by the defect.
- 14.3 Lemma 14.3: filtered intersections of jets and integration.
- **EL** (linear algebra in a continuous rank lattice; the continuous-rank lattice itself is from Section 110).

**§15 The inequality at the endpoints of a rectangle (p. 86).** Lemma 15.A: cancellation at the two endpoints, L(h', 𝒜_1) - D_1 + λL(l, 𝒜_2) = h' M_tot. Input 15.1 (interpolation estimates: one decreasing filtration by saturated polynomial families with errors ≤ β² T_*^{30}). Prop. 15.2: 0 ≤ O_v(r) ≤ β² T_*^{40}. Mechanism: telescoping layer integrals at h' and l. TG-indirect.

**§16 Comparing two lifts of the same residue (p. 88).**
- Lemma 16.1: Σ_{i<r} λ_{u+ip}(B, a) ≤ 2r²ρ + a·o_x(B, r).
- Lemma 16.2: an integral filtration test ℓ(E_s° : L(z,w)) ≤ w(Rρ - I_t(B,z) + λ_s(B, 2R)).
- Prop. 16.3: dist(y_t, g(y_t))² ≤ 4(4R_0 + 8rR_0 + 4(R_0+1)O_v(r)/(rK)).
- Mechanism: lattice lengths along arithmetic progressions; valuation v(p) = 1. **EL** (local algebra).

**§17 Constructing the filtered polynomial family (p. 91).**
- 17.1 Taylor conditions at the interpolation points.
- 17.2 Lemma 17.A: lim(rk(𝒜_m ∩ W_m) - (m-R)ρ) = Σ I_{a_i}(𝒜, z_i) - D(𝒜).
- 17.3 Lower bound after reduction on a coefficient subspace.
- 17.4 Lemma 17.1 (J_m(b) ⊂ Π Y_{x_i}(b - (K-2))): multiplying divided derivatives by powers of a polynomial vanishing at the finite nodes. Lemma 17.2: I_x(z) = lim[(J_m, L_m(z))_0 - (J_m, L_m(0))_0]/m. Prop. 17.3 proves (65).
- Mechanism: coefficient calculation valid in every characteristic. **EL** (proofs not read in detail).

### Part III: Local comparisons and simultaneous approximation

**§18 Simultaneous approximation of the two arrays (p. 97).** Goal: height bounds (16) with the same r_α in both constructions. "Sampling twice" lets each sampling variable carry a different rounding.
- The arrays: A_i(d',u) = 1_{d'=0} 1_{E_α<u≤R_α}; B_i(d',u) = layer indicators of t_i(u) - t_i(vu); B^0 = the part below j_0.
- Ramps: ψ_α(x) = min(1, (Px - α)_+), with Σ_α ψ_α(x) = Px and Σ(ψ_α - 1_{Px>α})² ≤ 1.
- 18.1 Lemma 18.1: rounding two adjacent intervals on the log grid t(u) = ⌊δ^{-1} log(u/u_*)⌋ with offset law π, δ = m^{-40}. Squared errors ≪ 1 + Pη; PI ≤ Σ R_α + O(a).
- 18.2 Inner layers: iteration g_l with c_l = (l+5)/(l+1) and output D_{α,d'}. Prop. 18.2: ‖Ã - A‖²_log + ‖B̃ - B‖²_log ≪ Pmℓ + kmη = o(k/m^4).
- 18.3 Input 18.3 (bounds for three families, same height and same weighted set of primes, S = m^{40c}). Prop. 18.4: U_A = Σ R_i log Q(n_i) + O(kaℓ^c), U_B = O(kaℓ^c).
- 18.4 Lemma 18.5: global distance ≤ ε√k, via one good split prime and (79).
- Mechanism: ramp quantization, log-grid rounding with random offsets, and the "one good prime" Markov argument. **EL** (the C-property is TG-indirect).

**§19 One local estimate for many copies (p. 103).**
- Lemma 19.1 (addition in the second argument).
- Prop. 19.2 (metric on independent observations with unequal fibres).
- Input 19.3: one copy at one place, b_ι(J, j(T_ι ⊞ r_ι)) ≥ γ_ι = Σ L_i^j(p, s) - kβ/(2T_1), with a shared auxiliary r_ι(G).
- Prop. 19.4: a common approximation for all places. N copies are realized on pairwise disjoint blocks, so cross pairings vanish ((y_l, T_{ι,l'})_0 = (Πy_l, ΠT)_0 = 0). One auxiliary observation per place serves all copies; returning from ν' to ν costs only the norm of one auxiliary point.
- Liu stresses that zero projection is stronger than zero mean.
- Mechanism: orthogonality of disjoint supports (Section 49). TG-indirect.

**§20 The calculation at one place (p. 109).** The observations C_i(X_i, R'_i) = ([X_i]_σ mod 𝔫, [X_i/Ω_i], R'_i) (eq. (86)). Lemma 20.A: they induce the Section 8 digit partition. Lemma 20.1: change of variables with operator norms L_0, L_1 and λ = (N𝔫)^{1/d}. Lemma 20.B: opposite rays and local pairings. Lemma 20.2: passage to the coarse variable. Input 20.3 ⇒ Input 19.3 (Prop. 20.4). Mechanism: the quotient recovers high digits, the residue recovers low digits, and a shear of three independent variables (20.6). EL + geometric rules.

**§21 Comparisons at split auxiliary primes (p. 116).** At p' ∈ 𝒮 reduction preserves norms. Lemma 21.A: if Pr{[X']_σ ≠ [X]_σ + f(V)} ≤ θ = O(t^{-40}), then the positive correlation follows. Prop. 21.1 gives (92) and (95)-(98). EL.

**§22 Changing the polynomial data (p. 121).** Lemma 22.1 (variational inequality): 𝓛_z(𝒜) := Σ I_{a_i}(𝒜; z_i) - D_𝒜 ≤ [𝒜, ℬ], with 𝓛_z(ℬ) = ‖ℬ‖². Prop. 22.2: the change of interpolants is ≤ δ = Σ dist(z_i, z'_i), with second-order remainder δ². Mechanism: the interpolating family maximizes a concave jet functional, which yields first-variation stability. EL in form, TG-indirect in content.

**§23 Interpolation at a second prime (p. 124).**
- Input 23.1 (residue interpolation); Lemma 23.2 (norm and evaluation bounds).
- Lemma 23.3 (coupling Z to a uniform product with ≤ 2δ, 12δ failures).
- Lemma 23.4 (specialization off the nodes).
- Prop. 23.7: simultaneous estimates for the jets ⇒ Input 15.1.
- Prop. 23.8: (1 - λ/Q) Σ O_v(r) ≤ (5 + 3λ)E + h' KUT(√c_∞ + √c̄).
- Lemma 23.A: dist(J_1, J_2) ≪ T^{-100} + T√(h_2(α) + αT).
- Mechanism: compare two lifts at p by interpolating at a split prime P ∈ 𝒮, with conditional entropies averaged over finite lifts. EL + inputs. (Not read in detail.)

**§24 Translation at a prime of residue degree > 1 (p. 140).**
- Lemma 24.1: dist(r y_x, h_v)² ≤ 4R_0 + 2O_v(r)/K.
- **Prop. 24.2: Input 11.2 holds.**
- Lemma 24.3 (dyadic bound for evaluation loss): (1/m) Σ_{i<m} d_{j, v+pi}(L, 2^{h+1}) ≤ 2(h+1)δ.
- Lemma 24.A: c_j - c_{j-1} ∓ d_{j,u} brackets d_L(E_u).
- Lemma 24.4: b(𝒴; z_-) ≤ b(𝒴; z_Y).
- Mechanism: a complete set of lifts and a dyadic averaging of evaluation losses along progressions u + pi. EL (+ inputs).

**§25 The comparison of two changing weight functions (p. 148).** Goal: comparison (36) of Section 12.
- Sharp coefficient 2(K-2)/K² for an ordinary evaluation (Lemma 25.A: dist(H_v/K, r(Y_x/K))² ≤ (2(K-2)/K²) O_v(r)).
- Prop. 25.2 (simultaneous evaluations after specialization).
- Lemmas 25.3-25.6 (jet functional 𝓛(ξ) = Σ I_s(ξ; z_s) - D_ξ; addition of polynomial families; lower and upper bounds from residue points).
- "Missing point at infinity" (25.7); Frobenius power insertion (25.8) separates p^f from p^{f-1}.
- Prop. 25.7: (36) holds.
- EL + inputs (not read in detail).

**§26 Completing the observation comparison under the cone rules (p. 159).** Lemma 26.1: if f is nonexpanding into CAT(0) and isometric on coordinate lines, then D(f(x,a), f(y,b))² = D(f(x,0), f(y,0))² + |a-b|² (product splitting). Prop. 26.3 (atoms of Z mod 1 with masses). Lemma 26.4 (mass/norm estimates for the lists). 26.5: the **common point for the two heights**. EL/geometric.

**§27 The height of a single weight function and of its layers (p. 169).** Goal: the coefficient of log N_0 hinges on a sharp estimate for one bump e near 1.
- e_0(x) = ξ^{-1}(min(1 + ξ/2 - x, 2x - 2 + ξ/2))_+ with ξ = 1/20; iterate e_{i+1} = max(e_i - x/K, e_i/2); average to get e.
- Lemma 27.A: W ≈ C_δ^{-1} Σ e(u/x_j) on a geometric grid, with L²(du/u) error ≪ δ√G.
- Input 27.1 (operations): addition, grouping, scaling, and the **split** F ↦ (F∧z, (F-z)_+) onto twice as many *independent* variables. Liu warns that writing F = (F∧z) + (F-z)_+ on the old variable does not establish this.
- Lemma 27.2: ψ_0(F/Θ) by h_1 halvings of the cap.
- Prop. 27.4: Inputs 27.1 + 27.3 ⇒ Input 18.3.
- Mechanism: dyadic splitting of a weight function into capped layers on independent inputs. TG-indirect.

**§28 The coefficient of the auxiliary modulus (p. 173).**
- Lemma 28.1 (square-root coupling): Z mod D ↦ independent X mod rb_2 and Y' mod r', with r = ⌊√D⌋, and residues E, F mod p' with E - (r+j)F ≡ [X - j[Y']]_{D_0}.
- Lemma 28.A (exact increment): Σ_{0≤j≤K} (Z_j, KV_{-j})_0 - |KV_r|² = K² ∫(fg - g² - h²) du/u = K(2J(g) - J(f)), with g = max(f - u/K, f/2) and h = f - g.
- Input 28.2; Lemma 28.3: the height changes by (log r/ω)(2J(g) - J(f)) + O(xL_1²). Prop. 28.4.
- Mechanism: the change of log-modulus is paid exactly by the integral of the weight function. This gives the coefficient of log N_0 with no relative loss. EL identity + inputs.

**§29 Rational maps over a prime field and the starting weight function (p. 178).**
- Score σ_a(F) = Σ_v (2 min(a_v, r_v(F)) - a_v) - 2 deg F over nodes 𝒩 ⊂ P¹(F_p), with r_v = contact order. Lemma 29.1: two distinct maps have σ_a(F) + σ_a(G) ≤ 0 (determinant argument), so the maximizer is unique when the score is positive.
- Frobenius limit Δ_𝒩(ω) = lim p^{-e} s(a_e). The two weights (kω ± Δ)/2 = kω - 1 and 1 (eq. (162)).
- Riemann-Hurwitz bound (163). Prop. 29.2 gives the exact gap for three nodes, with the direction at 6 for 𝒩 = {0, 2, 3}, p ≥ 7, via the involution t ↦ (4t-12)/(t-4).
- Input 29.3 (residue interpolation in two directions); Lemma 29.A extracts the bump e_0 as (G_6 - θ)_+ = xξ e_0(u/x).
- Mechanism: classical algebraic geometry of P¹ over F_p. **EL** (the link to the metric space is an input).

**§30 A height inequality for evaluation (p. 183).** Lemma 30.1: 𝓛(T_r, W_e) ≥ (rk 𝒜_e - d_e) log r. Prop. 30.A: the remaining coefficient is bounded by the defect of the saturated family. Mechanism: Taylor-matrix index estimates. TG-indirect (degree rules).

**§31 The residue formulas from a single varying digit (p. 190).** Upper estimate (177) by removing carries. Admissible families for the reverse; Lemma 31.2 (𝓛_z(J) ≥ ...); Lemma 31.4 (I_s(J; z(b)) ≥ bℓ_U(m + 1 - 3ε - (2m+1)(1 - l/h))). This reduces Input 23.1 to one varying digit plus independent extensions. EL + inputs (not read in detail).

### Part IV: Height bounds for weight functions and interpolation

**§32 Construction of the arithmetic space (p. 197). [TG]**
- 32.1 Input 32.1 (tensor lower bound): sums of J ≤ 2^{δn} cycle contractions (eq. (182)) cannot approximate θX_n mod Z within 2^{-Cn}. Supplied by Thm 91.2 with C = 1106, δ = 2/5.
- 32.2 Tensor order S ≤_a T (asymptotic approximation by e^{ηm} signed dyadic contractions mod Z). Admissible valuations F(T; y): monotone, additive under ⊗, grouping-invariant, F(S+T) ≤ max + F(D_V(2)). Lemma 32.A: d(u,v) = F(D_{12}(2); u,v)/log 2 is a pseudometric and F(D_{12}(q)) = d log q.
- 32.3 Input 32.2 (tensor separation). Lemma 32.3: expansion of T^{⊗m} into four-cycle summands. **Prop. 32.4: there is an admissible F with d(0,2) + d(1,3) > max{d(0,1) + d(2,3), d(0,3) + d(1,2)}.** This is a strict crossing (non-tree, anti-four-point) inequality.
- 32.4 Prop. 32.5: on a geodesic a→b with convex distance functions, the gap g forces a point where some f_z exceeds both affine bounds by δ = g/2. This gives the planar data (-s, 0), (D-s, 0), f_z(s)(cos θ, sin θ).
- This is the OpenAI-style four-point/crossing obstruction.

**§33 Matrix degrees, observations and the source of entropy (p. 200). [TG-indirect; the conditions are stated as hypotheses]**
- 33.1 Partition filtrations: λ_x(h) = sup{t : h ≤ H(x(t))}. For one observation λ = 1_{(0, H(X)]}. Comparable chains are realized by centered jointly Gaussian G, G' with Cov = ∫ λ_x λ_{x'} dh and rk(Fx(s) ∩ Fx'(t)) = Pr{G ≥ s, G' ≥ t}. This *proves* |[X]|² = H(X), ([X],[Y])_0 = H(Y), dist² = H(X) - H(Y).
- 33.2 The global functional J(V, x, β) = ∫{rk(Σ_i v_i (Fx_i)(t - β_i)) - r 1_{t≤0}} dt. For V = (1,1): J = E max(G, G' + ϑ) = ϑ + E(‖λ_x - λ_{x'}‖_2 Z - ϑ)_+. The prime functionals J_p are invariant under (column × p, shift + 1), with J_p ≤ J and the **entropy bound (188)**: Σ_{p∈S} (log p)(J - J_p) ≤ Σ w_{ji} log(|v_{ji}|/w_{ji}) + ε, with the same weights w also controlling the shifts. Liu calls these "an important arithmetic condition".
- 33.3 Lemma 33.1 (graph of an integral matrix): h(U) + h(TV) + 𝓛(T,V) ≤ h(V) + rk(TV) log M + n log(2+2n). Also h(AV) ≥ h(V) + rk V log r for multiplication by X - r.
- 33.4 Lemma 33.A: ∫ h(Fx(t)) dt ≤ C_G σ with σ² = ∫λ² dh = H(X), C_G = ∫ b(Pr{Z ≥ u}) du with b the binary entropy. So an observation costs O(√H(X)) of height.
- The global-versus-local inequality (188) is the adelic product-formula comparison in Liu's language.

**§34 Interpolation about a common filtration (p. 205).** A finer Taylor-matrix bound when the inputs lie between two small translates of one filtration. Uses (191) and (190). This is the height estimate behind Z_{d'}(l,u). 34.1 relative heights under an injective map; 34.2 jet orders grouped. TG-indirect (not read in detail).

**§35 Averaging over projective directions (p. 208).**
- Random nodes v_1..v_k ∈ F_p with atom size ≤ ρ. Lemma 35.1: g = uΔ_𝒩(b/u) ≥ g_0 = (k(2 min(b,u) - b) - 2u)_+ on distinctness, with E 1_𝒟(g² - g_0²) ≤ t² + k² + kρ(1 + λ/2)λ², and Pr{g > max(h, rb)} ≤ η^r.
- Exceptional configuration: k-th roots of unity with H(X) = X((k-1)X^k + k + 1)/((k+1)X^k + k - 1), all contacts of order 3.
- 35.1-35.7 remove one observation, scalar calculation for a pair of lifts, test families from spare nodes, compensation, two lifts of one node, local error of one step.
- Mechanism: a random choice of interpolation nodes makes exceptional rational maps improbable. EL (algebraic geometry + probability).

**§36 The paired observations over the number field (p. 222).** The arithmetic construction for part one of Input 35.4, using the prime cluster of Prop. 7.2. Pairs at each prime agree mod p with separated lifts. Coupling with a product of uniforms, with finite error bounds. **EL** (counting with injectivity).

**§37 Heights of sums and reduction of distances (p. 228).** Goal: estimates for Lemma 18.5 and the global datum. Direct binary subdivision.
- 37.1 For subobjects U, V: δ_P(U,V) = rk(r_P U ∩ r_P V) - rk(U ∩ V) (the excess intersection after reduction). **(224)**: h(U+V) + h(U∩V) + (1/d) Σ_{P∈𝒮} log P δ_P(U,V) ≤ h(U) + h(V) + C_L.
  - D_P(x,y) = dist(x,y)² - dist(r_P x, r_P y)² = -2Σ M_{ij}(a_i - u)(b_j - v), which is invariant under separate translations.
  - (227): Σ log P · D_P ≤ dR(H(x) + H(y) + 2C_L R), i.e. reduction defects averaged over split primes are bounded by heights.
  - (228): dist(r_P(x ⊞ y), r_P x ⊞ r_P y)² ≤ D_P(x,y).
- 37.2 **Binary recursion**: split each integer weight a into ⌊a/2⌋, ⌈a/2⌉ (alternate steps). Then H(x_-) + H(x_+) = H(x) and (x⊞y)(2i) = U(i) + V(i+1), (x⊞y)(2i+1) = U(i) ∩ V(i+1). Summing (224) gives M(N) = M(⌊N/2⌋) + M(⌈N/2⌉) + C_L(N+1) ≪ N log 2N. Result **(229)**: H(x ⊞ y) ≤ H(x) + H(y) + O_L(R log(2R/δ)).
- 37.3 Prop. 37.1 (simultaneous height and reduction): H(X) + (1/2d) Σ log P · 𝔡(r_P X, X_P) ≤ Σ H(x_j) + C'_L Σ_v R_v log(2R_v/δ).
  - Potential E(U,A) = h(U) + (1/2d) Σ log P ∂(r_P U, A_P), with ∂(U,V) = rU + rV - 2r(U∩V).
  - The operation s(U,V) = (U+V, U∩V) contracts ∂, and reducing before or after the join differs by exactly 2δ_P.
  - Plane example: lines through (1,0) and (1,p) meet in 0 over Q but coincide mod p.
- 37.4 Lemma 37.A (quantization with random offset, H(x_b) ≤ H(x)). Finite sums: I_0 = kG + C_0 kF log(2F/e_0).
- 37.5 Adjoining a Gaussian observation and its opposite: clip at R_0 = 20σ(1 + log σG²).
- Mechanism: lattice modularity + dyadic halving. Mostly **EL given (224)**; (224) itself comes from the field form (1076) of the graph lemma (TG-indirect).

**§38 Height bounds under operations on weight functions (p. 234).** Goal: reduce Input 27.1 to two geometric rules.
- 38.1 Lemma 38.1: a refinement with uniform residues E_i, Pr{E_i ≠ g_i(X_i)} ≤ p^{n_i}/Q_i. Distance cost 4S Σ √(h_2(ε_i) + ε_i n_i log p) (eq. (234)).
- 38.2 Addition and removal: discard a group by averaging M ≈ S^{10} independent copies through binary midpoints. The discarded terms are pairwise orthogonal.
- 38.3 **Splitting identity (235)** (p. 237): with b_i = min(a_i, θ), c_i = (a_i - θ)_+ and independent E, F mod p^n, (Z_a(E+F) ⊞ θ[F]) ⊞ S[E] = (Z_b(E) ⊞ S[E]) ⊞ (Z_c(F) ⊞ θ[F]) (OCR partly garbled; reconstructed from the proof). The proof is a reassociation in the cone: pairings (x,y)_0 = θm(c), (x,z)_0 = Sm(b), (y,z)_0 = 0, with equality forced by norms. Input 38.2 (projection and opposite cancellation) is assumed.
- 38.4 Changing the modulus D → D' ≤ D/S^{20} via U + V and the four additions θ[V], S[U], S[U]^-, θ[V]^-.
- 38.5 Thm 38.3: all layers a_j = min{s_{j+1} - s_j, (a - s_j)_+} at once, by a chain U_{j+1} = U_j + V_j.
- Mechanism: weight splitting into capped layers is realized by sums of independent residues (E + F). Geometric inputs + EL probability.

**§39 The height of the iterative weight functions (p. 243).** Prop. 39.1: the Nth iterate of Lemma 5.1 (increment (2 min(1, u/t) - 1 - 2u/λ)_+, subtraction e = 1/(2B)) satisfies 𝒞_n with height O_L(Nλ(1 + log q_0)L_0^5) and error O_L(N/S).
- Mechanism: random interpolation nodes (Section 35) with K = S^{100} spare directions.
- Supersolution u_i = 2e(b - i)_+² bounds the support.
- **Midpoint rule (239)**: mid(Z(A,C; E_1, E_2), Z(A,C; E_1+E_2, -E_2)) = Z((A+C)/2, (A+C)/2; E_1, E_2). It is realized by swapping W ↔ W', so one step of the averaging iteration is one CAT(0) midpoint of a point and its image under an input permutation.
- Discarding by M copies.
- TG-indirect (interpolation inputs) + EL.

**§40 Constructing a rectangle from three iterates (p. 247).** Lemma 40.1: three cutoffs B^H, B^U, B^L combine to B^* ≈ 1_{(x,y]} on the first j layers, with error ≤ 3jδ.
- Mechanism: the differences d_j of the zero-subtraction iterate are **hitting probabilities of a lazy ±1 walk** (increment = sum of two fair bits minus one). By reflection, 1 - d_j ≤ 2j p_N(0) ≤ 2/√(N+1).
- **EL** (classical random walk).

**§41 From intervals to a point for each input (p. 251).** Approximation on a fixed grid. Projection onto the stabilizer and removal of the invariant part give an equivariant point. The same point works at coarser precisions. EL/geometric (not read in detail).

**§42 Specializing at a prescribed node (p. 254).** Ordinary evaluation can lose rank even in characteristic zero. Lemma 42.1 computes the specialized image by two linear systems. Prop. 42.2 gives the codimension of a common part of three jet spaces. EL (not read in detail).

**§43 Transfers for the sharp height bound (p. 261).** Clipping before interpolation using the Gaussian law (925); the step to a larger modulus (Lemma 28.1 + (254)); the three-node construction (one iteration, thirteen layers) for Input 29.4. Intermediate weights may depend on p, with one rational approximant. TG-indirect (not read in detail).

**§44 Real interpolation in characteristic p (p. 268).** Integral data → real weights. Multiplying data by a real scalar need not scale evaluation; the relevant rescalings are powers of p. Compatibility at levels p^e, completion (Prop. 44.A), translation of a test. EL-ish (Frobenius limit), not read in detail.

**§45 The two weights associated with a rational map (p. 271).**
- Modify the trivial rank-two bundle on P¹ at each node v by t^{-a_v/2} l_v[[t]] + t^{a_v/2} k²[[t]]. The saturated line of F has degree σ_a(F)/2, so 𝓔 ≅ O(d_0) ⊕ O(-d_0) with d_0 = s(a)/2 (via H¹(P¹, O(2d_0)) = 0).
- Prop. 45.1 passes to other SL_2 representations (flag with weights m/2 on V_m).
- 45.3-45.4 limits to measurable sets and arbitrary weight functions (distance formula (259)).
- **EL** (Grothendieck splitting on P¹).

**§46 From three flags to divided differences (p. 276).** How flags at 0, 1, ∞ constrain a change of basis; total rank loss in the triangular system; a repeated block of coefficients recovers divided differences. EL (not read in detail).

**§47 Constructing the action from the three flags (p. 280).** Triangular changes of basis and group relations. Finite calculations on the quotient reduce to Prop. 45.1. Approximation by bounded actions, atoms and ties. Prop. 47.A recovers the triple from one norm equality ‖B_{P¹(F_p)}‖ = (p-1)σ. EL + rank-metric estimates (not read in detail).

**§48 The logarithmic measure (p. 299).**
- 48.1 A direction X_γ = J(x ↦ γ(b(x))/x) with b folding [l, pl] into [1, p) gives (X_γ, X_γ')_0 = ∫ γγ' dm, X_1 = [E], and m([1,p)) = log p.
- Replication: one direction equals q^{-1/2} × (sum of q orthogonal copies with weight γ ∘ R_{√q}), where R_c(u) = cu p^{-⌊log_p(cu)⌋}.
- **Lemma 48.1: dm = du/u on [1,p).** Proof: push forward by log mod log p. The measure is invariant under rotation by log q, which has infinite order since q ≠ p (unique factorization). All nonconstant Fourier coefficients vanish, so it is Lebesgue measure on the circle of length log p. Liu: "there is no factor 1/log p in the integrals."
- 48.2 Lemma 48.A: E S^{2m} = (2m-1)!! (ES²)^m. The proof uses replication with q = p^{4N} and Stein-type identities E[Z_i S] = ..., so the rank law is Gaussian.
- **EL** (Fourier analysis + moment method).

**§49 The invariant directions and independence (p. 301).**
- 49.1 Galois rank formula (292): for rational U, V on disjoint coordinates, Σ_{g∈G} rk(U ∩ gV) = d rk U rk V (OCR garbled; reconstructed from its use). The flag version is (x, y)-sum = d mean(x) mean(y).
  - Lemma 49.1: a decomposition into Galois-conjugate minimal invariant atoms A_1..A_k (k ≤ d, rank ≥ 1/d), with U = ⊕(U ∩ A_i) for every U.
  - Then (Πx)_i = (x, e_i)_0/r_i (component means), |Πx|² = Σ r_i (Πx)_i², and Π(x ⊞ y) = Πx + Πy (eq. (293)).
  - Liu: replacing Πx = 0 by zero mean "would lose control of the sum of many copies".
- 49.2 Lemma 49.A: for disjoint finite supports, (x,y)_0 = (Πx, Πy)_0 (294). Reassociation (295): (S_1 ⊞ y) ⊞ f = S_1 ⊞ (y ⊞ f).
- 49.3 Correcting the invariant projection by a rational flag φ = Σ c_j e_{T_j} - 2dθ, using near-invariant words T_j and an almost-identity matrix M. Cost: range ≤ 8d²θ, height ≪ θ.
- 49.4 Prop. 49.2: H(S_1 ⊞ x) ≥ H(S_1) - O(1 + R log²(2R/δ)) for small-projection x. Proof: choose S_1 to minimize H(w) + s·dist(w, S_0), then halve |v_j|² by repeated midpoints with disjoint copies.
- 49.5 Modified mesh inequality: the local lattice correction b_{L'} and c_ι = ℓ((A+B)° : A° + B°) give the submodular bound for h_ν = h - Σ ω b with no local error. This proves (24).
- 49.6 Retaining reduction terms (298).
- 49.7-49.8 Range and height bounds; final exponent choices (C = 10^7 + ..., D = T_0^{2C}, β = D^{4C}, G = D^{8C²}).
- Mechanism: commuting Galois and permutation actions on a modular rank lattice. EL in proof, TG-indirect in the assumed density and realization.

---

## (c) Mechanisms that could have a cylinder reading (PROPOSALS)

All of these are proposals, not established correspondences. Each gives the Liu object, the cylinder object, the reason, and a test.

### P1. Entropy-time Brownian motion ↔ the cylinder's log axis with circumference log p
**Liu.** Section 33.1 realizes [X] by a Gaussian G with λ_X = 1_{(0, H(X)]}. For a chain X → f(X), Cov(G_X, G_{f(X)}) = H(f(X)). So [X] is Brownian motion read at "time" H(X), and dist² = H(X) - H(Y) is the variance of the increment. Section 48 adds that a uniform residue E mod p is the direction with weight 1 against the measure du/u on [1,p), whose mass is log p = H(E).

**Cylinder.** A uniform residue observation at p is the cylinder band of log-length log p: the log axis wound with circumference log p, weighted by du/u. Its entropy is its log-length. The normalization e^{-u/2} on dyadic windows is the √-scaling of a Gaussian of variance equal to log-length.

**Why.** Liu proves the identification m = du/u on [1,p) by irrational rotation of log q mod log p (Lemma 48.1). The cylinder's equidistribution of Frobenius-marked primes along log x is the same kind of statement on the same axis.

**Test.**
- (i) For a model residue (p = 7, d = 1), compute ‖[E]‖² = ∫_1^7 du/u = log 7 and compare with the cylinder band's mass.
- (ii) Check whether the cylinder's signed volume over a window of log-length log p has variance proportional to log p under random Frobenius marking. That would be a Brownian-in-log-length reading.
- (iii) In Lean, the statement "a measure on R/(log p)Z invariant under translation by log q (q ≠ p prime) with total mass log p is Lebesgue" is elementary and checkable.

### P2. The paint join ↔ the Gaussian max functional J and the excess-intersection fee δ_P
**Liu.** For coefficient vector (1,1), J = E max(G, G' + ϑ) = ϑ + E(‖λ_x - λ_{x'}‖_2 Z - ϑ)_+ (Section 33.2). This is max(a,b) = b + (a-b)_+ averaged over a Gaussian. At a join of two subobjects, (224) charges the excess intersection after reduction δ_P(U,V) = rk(r_P U ∩ r_P V) - rk(U ∩ V). Reducing before or after the join s(U,V) = (U+V, U∩V) differs by exactly 2δ_P (Prop. 37.1).

**Cylinder.** The paint identity max(x+y,0) + fee = max(x,0) + max(y,0), with fee = max(|x-y| - |x+y|, 0)/2, is the deterministic max identity at a join. Proposal: the paint fee at a join ↔ the excess intersection δ_P at that join of the binary tree. The accumulated fees 𝒜 = min(P,N) ↔ Σ_P log P · δ_P summed over internal vertices (the "local losses retained in the recursion", Section 37.3).

**Why.** Both are subadditivity defects of a rank/max functional at a binary join, and both sum along a dyadic tree to a total cancellation.

**Test.** On a toy lattice (lines in Q² as in Liu's plane example, through (1,0) and (1,p)), compute δ_P for leaf flags built from cylinder leaf readings (b-a)f(b). Check whether Σ fees over the dyadic tree matches Σ log P δ_P up to the factor 1/(2d).

### P3. Liu's binary recursion (Section 37.2) ↔ the quaternion paint's dyadic tree
**Liu.** Weights are split as a = ⌊a/2⌋ + ⌈a/2⌉. The steps of x ⊞ y interleave as U(i) + V(i+1) at even levels and U(i) ∩ V(i+1) at odd levels. The cost satisfies M(N) = M(⌊N/2⌋) + M(⌈N/2⌉) + C_L(N+1) ≪ N log 2N.

**Cylinder.** The paint builds a dyadic tree over windows x/2 ≤ p < x. The N log N cost is exactly a sum over log₂N depths of O(N) work.

**Why.** Each depth contributes O(N) in both, and both use halving.

**Test.**
- Formalize M(N) ≤ C(N+1)(1 + ⌈log₂N⌉) in Lean (pure arithmetic).
- Then ask whether the paint price P satisfies the analogous H(x ⊞ y) ≤ H(x) + H(y) + O(R log R/δ) bound when "height" is read as the price of a subtree.
- If the paint price is exactly additive except for fees, the cylinder version is sharper (zero error at joins except fees), and this deserves a precise statement.

### P4. Two heights on one dataset ↔ the cylinder's P and N on the same windows (the "exchange form")
**Liu.** After combining the two approximations, the digit entropies h_i cancel exactly (Prop. 8.2). What remains is one prime sum A_1 + B_1 - C = Σ λ_p Σ_i 𝓛_i(p) against the length term (1-η)(R-E) log N_0. The local term per copy has the shape -(L^A + L^B) - s h + s(log p + h).

**Cylinder.** "net = one interval prime sum - length·h" is the same shape:
- the prime sum ↔ A_1 + B_1 - C;
- "length" ↔ Σ s_i (number of copies times layer count);
- h ↔ the digit entropy h_i = log|D_i| per copy, which cancels between the two heights.

Liu's explanation for keeping both estimates together ("Estimating them separately would lose a logarithm") predicts that any cylinder proof bounding P and N separately on different windows loses a log factor. A proof working with net = P - N on one window family does not.

**Test.** In the GreenQuatGuardExchange setting, write the net as Σ over cells of (prime contribution) - (cell log-length)·h. Check that the h-terms enter with coefficients +s and -s from the two sides, exactly as Liu's D_1, D_2 cancel. A non-exact cancellation in the cylinder version would be a red flag.

### P5. Residue degree f and the compensating interval ↔ the spire clock of order |⟨g⟩|
**Liu.** At a place where Frobenius has order f, the uniform residue has entropy f log p. Liu removes (f-1) log p with a single layer on cells E_i e^η < μ ≤ E_i p^{f-1} e^{-η}, i.e. a window of log-length (f-1) log p. The net is log p (Section 10.2).

**Cylinder.** The spire projection reads fixed slots through a cyclic clock of order |⟨g⟩| = f. Proposal: the f - 1 nonidentity clock positions ↔ the compensating window of log length (f-1) log p. Only the identity position contributes the "log p" that the prime sum can pay for.

**Why.** In both, the order f of the class controls the excess, and the correction is a log-length proportional to f - 1.

**Test.** For S₃ (orders 1, 2, 3) and S₃ × (Z/12)^×, compute for each class a the cylinder reading at a prime of residue degree f = ord(a). Compare the "uniform residue cost" f log p with the Gram identity's 1/m_a weighting. Check whether (f-1) log p appears as the gap between the class reading and the trivial-class reading.

### P6. Random translation and the chain rule (F, C)_0 = |F|² - Σ f log p ↔ the cell Mellin decomposition
**Liu.** g translates inputs by W. F = [W] splits as D ⊞ C, i.e. residue part ⊞ fibre part, with (F, C)_0 = |F|² - Σ t_α f log p (Section 12, eq. (34)). This is the chain rule H(W) = H(ι(W)) + H(fibre index).

**Cylinder.** The cell Mellin identity turns a cylinder cell into -L'/L. That is: total cell = (Frobenius/residue part) + (the rest). Proposal: Liu's D ↔ the residue reading of a cell (what -L'/L at p sees), and C ↔ the fibre (the part of the cell invisible to Frobenius).

**Test.** For a single cell [p, p^f), decompose the cylinder's cell reading into a "Frobenius-visible" part of mass log p per prime ideal and a remainder. Check that the remainder pairs with the full cell exactly as (F,C)_0 = |F|² - f log p predicts.

### P7. Galois-invariant atoms and Π ↔ fixed slots and the character-orthogonality Gram identity
**Liu.** On disjoint coordinates, Σ_{g∈G} rk(U ∩ gV) = d rk U rk V. This forces a decomposition into Galois-conjugate atoms A_i of rank ≥ 1/d. Π is the projection to component means, and pairings on disjoint supports factor through Π (Section 49). Zero projection, not zero mean, is what makes N copies orthogonal.

**Cylinder.** The cross-section carries the regular action with fixed slots, and class readings return through character orthogonality (M Mᵀ/24 = diag(1/m_a)). Proposal: the rank formula is an orthogonality relation; the atoms A_i ↔ the isotypic/fixed-slot components; Π ↔ projection to invariant (trivial-character-type) components; "zero projection is stronger than zero mean" ↔ "vanishing of all nontrivial-character components, not just the trivial one".

**Test.** In the S₃ × (Z/12)^× model, take U, V as indicator subspaces of slot sets and compute Σ_g rk(U ∩ gV) as a slot count. Check whether it equals d·rk U·rk V exactly when the supports are disjoint, and whether the atoms correspond to orbits of the commuting actions.

### P8. Irrational rotation of log q mod log p ↔ the cylinder winding at two primes
**Liu.** Lemma 48.1 needs only that rotation by log q on R/(log p)Z has infinite order. Replication R_c(u) = cu p^{-⌊log_p(cu)⌋} folds dilation by c into [1, p).

**Cylinder.** The cylinder puts primes on the log axis. Reading it mod log p (circumference log p) and dilating by q is exactly R_√q. Proposal: Liu's replication invariance ↔ the cylinder's invariance under dilation of windows by a second prime (the window ratio v ≈ q).

**Test.** Numerically, push the cylinder's Frobenius-marked log p values mod log p₀ for a fixed p₀. Check uniformity (du/u on [1,p₀)) and invariance under shift by log q. This is a cheap Python check and a cheap Lean statement.

### P9. Many small replicated summands ⇒ Gaussian law ↔ the e^{-u/2} normalization and signed volumes
**Liu.** The rank law of a sum over many replicated copies has Gaussian moments, E S^{2m} = (2m-1)!!(ES²)^m (Section 48.2, using q^{-1/2} scaling). Gaussian clipping at 20σ(1 + log σG²) controls all observation heights (Section 37.5, Lemma 33.A: height O(√H)).

**Cylinder.** The window normalization e^{-u/2} is the q^{-1/2} replication scaling. Proposal: the signed volume of a window, normalized by e^{-u/2}, is a "rank law" in Liu's sense. Its Gaussian behaviour is what keeps the height cost of reading a window O(√(log-length)) rather than O(log-length).

**Test.** Compute the empirical 4th and 6th moments of normalized signed volumes over many dyadic windows. Compare with 3σ⁴ and 15σ⁶. Separately, read Liu's O(√H) height cost as "the paint price of a window is O(√ length)" and check it against the Lean price bound.

### P10. The split prime exponent (n_i+1)/d · log q ↔ the cap-test threshold log q/d per layer
**Liu.** n_i + 1 rectangles are translated by a product ideal of norm q^{n_i+1}. Pigeonhole gives representatives of size q^{(n_i+1)/d}, so each rectangle costs log q/d (Section 13.1). The strict margin v ≤ q(1 - 1/T) is used at the rectangle endpoints.

**Cylinder.** The cap test needs P small at windows of log length log q, with threshold log q/d + b/m. Proposal: each layer of the cylinder step function ↔ one Liu rectangle. The cap threshold log q/d ↔ the per-rectangle cost. The cylinder's b/m slack ↔ Liu's margin T^{-1}.

**Test.** Count layers in the cylinder's step-function model at scale X = m²b^{100}. Check that the total threshold is (layers) × log q/d, matching Liu's (n_i+1)/d log q exactly, including the "+1" for the identity rectangle [I, J_i).

### P11. Lattice index = prime sum ↔ Liu's graph lemma and the local length 𝓛
**Liu.** Lemma 33.1: h(U) + h(TV) + 𝓛(T,V) ≤ h(V) + rk(TV) log M + n log(2+2n). 𝓛(T,V) is a total logarithmic index Σ_p log p · ℓ_p, and the scalar case gives h(AV) ≥ h(V) + rk V log r. The global-versus-local condition (188) is Σ_p log p (J - J_p) ≤ entropy of the column weights.

**Cylinder.** The determinant reading log det T / N = Σ_{sampled p} I(p)(p-1) log p/(2p²) expresses a lattice index as a prime sum. Proposal: the cylinder determinant reading is an instance of Liu's 𝓛(T,V), and an entropy-type bound like (188) on it would be the cylinder's "height" inequality.

**Test.** For the cylinder's integer matrix T, compute h(V), h(TV), h(ker) with an explicit (e.g. covolume) height. Check whether the defect in Lemma 33.1 equals the determinant prime sum. If it does, the cylinder has its own version of Liu's height functional with no tensor input.

### P12. The averaging iteration as a lazy walk ↔ step-function layers as heat flow on the cylinder
**Liu.** The iterates of Lemma 5.1 with zero subtraction satisfy 4d^{s+1}_i = d^s_{i-1} + 2d^s_i + d^s_{i+1}. Their layer differences are hitting probabilities of a lazy ±1 walk, so 1 - d_j ≤ 2/√(N+1) (Section 40.1). Each iteration step is one CAT(0) midpoint of a point and its image under an input swap (midpoint rule (239), Section 39).

**Cylinder.** The integer-valued step functions t_i are produced by this iteration. Proposal: on the cylinder they are a discrete heat flow in the layer index, and the swap (E_1, E_2) → (E_1 + E_2, -E_2) is a shear on the cylinder's two-dimensional cross-section. That is a candidate for a quaternion-corner move.

**Test.** Implement the recurrence. Check that the cylinder's layer readings at fixed u reproduce d_j and the 2/√N bound. Separately, test whether the shear is realized by a pure-quaternion multiplication on the corner basis.

### Where the tensor geometry enters (so the cylinder knows what it would have to replace)
- **Directly** only in Section 32: the four-point crossing inequality d(0,2) + d(1,3) > max(...) for an admissible valuation. A tree metric satisfies the four-point condition with equality in two of the three sums. Liu needs a *strict* non-tree gap, which Prop. 32.5 turns into a planar point. The paint tree has fees only at joins (a tree structure). A cylinder replacement for Section 32 would need a join where a quaternion (non-commutative) product makes the "crossing" pair strictly larger. This is open and worth stating precisely.
- **Indirectly** in every "Arithmetic input": the height H, the degree rules (189)-(190), the prime functionals J_p with the entropy bound (188), (224), and the realizations. Sections 37-38 are elementary *given* (224) and the realization.

---

## (d) Open questions and unreadable OCR spots

### Unreadable or garbled formulas (with printed pages)
- p. 55, Input 8.1(1): the display for the two approximations (line "க.6)்சு...") is unreadable. Only U_A = U, U_B = V and the error 𝓔 ≪ Nk Σ ω(β/T_1 + C_0 ε s* √z) + β are legible.
- p. 55, Input 8.1(2), eq. (10): the right side of the joint lower bound for B_ν(Φ_1) + B_ν(Φ_2) is unreadable.
- p. 57, the display after "we obtain" in Prop. 8.2's proof (the M(P - 4q_*) ... line) is garbled. The conclusion P ≤ 4q_* + 2C'B'ℓ^b/m is legible.
- p. 58, the distance hypothesis in Section 8.5 ("dist((p4 ම (pp B 1)) 1 2, ව) < 50") is garbled.
- p. 59, the cone identities in Section 9.1 and the a, ρ statement of Lemma 9.1 (the content of (22)) are partially missing.
- p. 60, the key equality in Lemma 9.2's proof is unreadable (Malayalam-glyph OCR). Its content is presumably ([A], ⊞ s_j[X'_j])_0 = s_j H(A).
- p. 64, Lemma 10.1 hypotheses: the parenthesization identities are partly garbled.
- p. 65, Section 10.2: the modulus at position j and the replacement weight functions A_{i,j}, B_{i,j} for l ≥ L_i and j > n are partly unreadable.
- p. 66, Prop. 10.2(3): the second half of the hypotheses is unreadable.
- p. 72, the definition of C in Section 12 is unreadable.
- p. 72-73, the separation conditions (36) in Section 12.1 are unreadable. This is the hypothesis Lemma 12.2 rests on.
- p. 75, the statement of Lemma 13.1 (the ideal equality) is garbled. Its content is 𝔞 = Π_k 𝔮_k and N𝔞 = q^D.
- p. 77-78, the displays in Lemma 13.3 are garbled. The inferred content is b(x ⊞ z, v) ≥ b(x, v) + b(z, v) on independent observations.
- p. 97, the norm ‖·‖_log of arrays (Section 18 opening) is missing. It is presumably Σ ∫ |D|² du/u.
- p. 103-105, Prop. 19.2 and the Input 19.3 side conditions are partially unreadable.
- p. 180, Prop. 29.2, formula (165) for Δ_𝒩, and the direction formula φ_ω(6) are unreadable.
- p. 201, the Jensen consequence of (188) is unreadable.
- p. 229, (227) is partially garbled.
- p. 237, the splitting identity (235) is garbled. It was reconstructed from the proof.
- p. 240, the display (237) in Thm 38.3 and the update (238) are garbled.
- p. 299, Lemma 48.1's display (290) is unreadable. The proof makes clear it is dm = du/u on [1,p).
- p. 301, the Galois rank formula (292) is unreadable. It was reconstructed from its uses as Σ_{g∈G} rk(U ∩ gV) = d rk U rk V. **Verify this against the PDF before relying on it.**
- p. 304, the definition of the correction u = Σ c_j e_{T_j} and φ = u - 2dθ is partly garbled.

### Not read in detail
Proofs of Sections 14-17, 20-26, 30-31, 34-36 and 41-47 were not read; only openings and statements. Section 46-47 in particular (the SL_2 action from three flags, pp. 276-298) is long and was only skimmed by heading.

### Open questions for the bridge
1. **The positivity input.** Liu's lower bound (20) rests on Prop. 49.2: H(S_1 ⊞ x) ≥ H(S_1) - O(R log²), after perturbing an *independent* summand S to a near-minimizer of H + s·dist. What is the cylinder analogue of adding an independent generic summand and minimizing? Perhaps adding an independent random Frobenius marking.
2. **Is the paint price a height?** If P (paint price) satisfies an exact or submodular inequality like (224) at joins, with fees playing δ_P, then Section 37's binary recursion would transfer directly. Test whether price(x ⊞ y) ≤ price(x) + price(y) + fee holds with equality.
3. **The crossing obstruction.** Section 32 needs a strict four-point gap, i.e. a non-tree metric. The paint tree is a tree. Can quaternion contrast at joins produce a strict crossing inequality among four windows? If yes, that is a cylinder substitute for the OpenAI tensor lower bound. If no, the tensor input is unavoidable on this route.
4. **f log p vs log p.** Liu's correction for residue degree uses a compensating log-length window and a random translation (Sections 10-12, 24). Does the cylinder already avoid the excess, because classes are read through characters and the fixed-slot count automatically divides by f? Or does it hide the same (f-1) log p?
5. **Where is d?** Liu's 1/d comes from the d-th root of the norm of a product ideal (Section 13). The cylinder threshold log q/d presumably comes from the class main term |C|/|G|. Check that both give the same d in non-Galois intermediate fields (Liu averages over Galois conjugates throughout).
6. **Same data requirement.** Liu insists both height estimates use the same step functions, moduli, observations and weighted split-prime set (Input 8.1, Input 18.3). A cylinder proof must likewise fix the windows, the Frobenius marking and the split primes before reading P and N. Otherwise the h-type terms will not cancel exactly. This should be checked against GreenQuatGuardExchange's quantifier order.

---
## Verification against the page images (added by the main session, 2026-12-23)

- **(292), p. 301: confirmed.** Σ_{σ∈G} rk(U ∩ σV) = d·rk U·rk V for rational subobjects U, V
  on disjoint finite coordinates. It comes from the disjoint-coordinate formula (482) of §108 after
  restriction of scalars (Lemma 108.1).
- **(235), p. 238: confirmed and stated exactly.** For independent uniform residues E, F mod pⁿ,
  a bounded decreasing array a on (1,p), b = min(a,θ), c = (a−θ)₊, 0 ≤ θ ≤ S:
  (Z_a(E+F) ⊞ θ[F]) ⊞ S[E] = (Z_b(E) ⊞ S[E]) ⊞ (Z_c(F) ⊞ θ[F]),
  with Z_a(E) = Γ_p(a,E) and m(a) = Σ_{i<n} ∫_1^p a_i(u) du/u. The proof checks the reassociation
  through the flat pairings (x,y)_0 = θm(c), (y,z)_0 = 0, (x,z)_0 = S m(b) and the norm identity.
  It relies on Arithmetic input 38.2 (projection and opposite cancellation).
  Cylinder reading: the part of a weight above the threshold θ is moved onto an independent
  residue. That is the excess above the cap threshold, the positive volume P.
