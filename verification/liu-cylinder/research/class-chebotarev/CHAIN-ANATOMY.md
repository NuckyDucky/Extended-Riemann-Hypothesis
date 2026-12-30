# Anatomy of the rooted price chain, measured in Lean (24 December 2026)

**[OpenAI]** marks OpenAI's work. Everything below was measured with a dependency walker. Starting from a declaration, the walker follows every constant used in types and proofs through project and OpenAI modules, but not into Mathlib or core, and counts what it reaches. Audit files, not formalization: `lean/audit/ChainDeps.lean` and `lean/audit/NoCrossingDeps.lean` (their logs are kept locally, not published; rerun the files to reproduce them). The walker pattern comes from the clean-room reviewer's `#oai_deps`.

## 1. OpenAI theorems reached by each step of `RootedPrice`

| Step | OpenAI modules | OpenAI theorems | Main contents |
|---|---|---|---|
| `obstruction` (NoCrossing ⇒ Obstruction; NoCrossing is a hypothesis here) | 3 | 17 | definitions and conversion |
| `cannot_buy` | 13 | 178 | short-test duality (`Duality` 41, `Tensor` 45), layouts (55), price sums |
| `nonTree` | 17 | 380 | adds `Tropical.Separation` (50) and `Menu` (35) |
| `plane` | 31 | 1053 | adds `Shared.SpectralBooks` (370), `WireGeometry` (103), `Cube.Geodesic` (15) |
| `laws` (whole bundle) | 32 | 1067 | the union |
| **[OpenAI] `NoCrossing` itself**, assembled from its five ingredients and seven instances | **75** | **3110** | `Tensor.Diagonal` (74 modules, 2989 theorems) and `Shared.Batcher` (121) |

`noCrossing_assembled` checks with only `propext`, `Classical.choice` and `Quot.sound`. Its module count matches the 74-module interface in Nick's `AxisInterfaces`, plus `Final`.

## 2. The hard input is a diagonalization, not spectral geometry

The walk from OpenAI's `NoCrossing` proof reaches **no** spectral, Euclidean, price, tropical, CAT(0) or fermion module. It touches only `Tensor.Diagonal` and the bitonic sorting network `Shared.Batcher`, a port from OpenAI's VP/VNP release. The proof runs as follows (module docstrings):
1. **Crossing ⇒ patch.** A cheap modular crossing lets every bounded patch be written exactly as a short signed sum of planar *disk* patches (`PatchSpec`, `PatchFinish`).
2. **Patch ⇒ compression.** Disk maps compress through a grammar of open disk maps (`GrammarSpec`, `GrammarStep`). This is adapted from OpenAI's *Exponential approximate stabilizer rank and Pauli tests for product states*, with numerics from *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*.
3. **Two compression phases** shrink every fast host to a small soup (`PhaseA`, `PhaseBOutput`). They use locally certified sparse separators (`Separator*`) and disk routing (`Disk*`).
4. **Diagonal host.** A universal host simulates any small soup and adds one (`Host`, `HostSimulate`), which is the contradiction (`Final.diagonal_impossible`).

So in OpenAI's Lean the crossing obstruction is a **complexity-theoretic lower bound**: planarization, compression and diagonalization. The Euclidean prices are *derived* from it (§3).

**Correction to `LITERATURE-1224.md` §6.** That section said every exponential crossing bound rests on planar Euclidean spectral prices. That holds for the *sharp* rate √2−1 in the papers read (Bulgaru, Zhu–Ren–Liu, Chen). It does not hold for the bare obstruction: OpenAI's NoCrossing uses no spectral input at all.

## 3. Anatomy of `plane`: a construction plus metric geometry

`RootedPrice.plane` takes the non-tree rational price from `nonTree`. It builds a `Cube.Geodesic.Geometry` from `wirelaws`, `Price.compact` and `stretch`, applies **[OpenAI]** `Geodesic.plane`, and lifts the field with `extend_field`. Inside:
- **`Family.plane`** (`WireGeometry/Comparison.lean:304`, about 30 lines) is pure metric geometry. Take a family of finite pseudometrics that is closed, stable under pullback and scaling, and able to insert a point between any two sites at any fraction t. If it satisfies `WireLaws` and contains one non-tree member, it contains every finite Euclidean plane configuration. Proof: insert the tripod point at the Gromov-product position; the CAT(0)-type comparisons then contradict the four-point violation.
- **`WireLaws`** has exactly two laws:
  - **Busemann convexity**;
  - **the shifted-crossing inequality**: for t, u > 0 and |δ| < t² + u²,
    t·d(x,y) + u·d(z,w) ≤ max( t(d(x,p)+d(y,p′)) + u(d(z,p)+d(w,p′)) + √(t²+u²+δ)·d(p,p′), t(d(x,m)+d(y,m′)) + u(d(w,m)+d(z,m′)) + √(t²+u²−δ)·d(m,m′) ).
- **The crossing law comes from an explicit decomposition**, `WireGeometry.shifted` (`Crossing.lean:41`):

  [i=j][a=b] = Σ_r f_L(i,a,r)·f_R(j,b,r) + Σ_r′ g_L(i,b,r′)·g_R(j,a,r′),

  - |X| = 2^{xn}, |Y| = 2^{yn}, |R| = 2^{rn}, |R′| = 2^{r′n}, where x → t, y → u, r → √(t²+u²+δ) and r′ → √(t²+u²−δ);
  - the identity holds over ℤ (`exists_integral_factors`).

  This is the crossing written as one piece of low rank across the edge cut {i,a}|{j,b} plus one piece of low rank across {i,b}|{j,a}, with r² + r′² = 2(t² + u²). The fermion books (`Wick`, `Fermion`, `Kernel`, `Energy`, `Extraction`; 337 theorems) exist to build this identity from a Laurent identity of free fermions.
- **Rigidity** (`SpectralBooks.Rigidity`: two crossed placements force the dual parallelogram law, so every compatible norm is an inner product) and **Busemann sectors** (`Sector`) are metric geometry.

So `plane` uses **no lower bound** except the non-tree price it is given: the walk from `plane` reaches no `Tensor.Diagonal` proof. Its tensor input is a **construction**. My identification, not checked against their text: the construction is the existence side of Zhu–Ren–Liu's two-cut region.
- At t = u = 1, r² + r′² = 4 is exactly their boundary a² + b² = 4.
- For t ≠ u, P = t+u and P₀ = |t−u| give P² + P₀² = 2(t² + u²).
- Bulgaru's upper bound D_K(N) ≪ N^√2 (log N)^{√2+½}, built from Neveu–Schwarz free fermions, is the same kind of construction.

## 4. What an independent chain would need, piece by piece

| Piece | Kind | Status |
|---|---|---|
| Tropical duality (`iterates`, `extend`, `extend_image`, `le_of_amortized`) | classical (Strassen, Fritz) | **Clean-room, done** (`../cleanroom-tropical/`) |
| Short-test order calculus (`Composition`, `Duality`, `Tensor`; about 1,780 lines) | classical arithmetic | OpenAI; next clean-room candidate |
| Shifted decomposition (`WireGeometry.shifted`: the fermion books, 3,909 lines, plus `Crossing.lean`, 705 lines) | an explicit integer identity, a **construction** | OpenAI |
| Metric geometry (`Family.plane`, comparisons, `Rigidity`, `Sector`, `Realize`, Kirszbraun-type `MetricResults`) | classical metric geometry | OpenAI |
| **NoCrossing** (75 modules, 3110 theorems) | planarization, compression, diagonalization | OpenAI. Our alternative line: two-sided tests and reflexivity (`WITNESS-INTERFACE.md` §6–§9) |

None of these pieces is a spectral lower bound. The deep content is OpenAI's planarization-compression diagonal (NoCrossing) and OpenAI's fermion identity (`shifted`). Both are explicit, finite constructions or counting arguments. Each is a large but well-posed target for a clean-room re-proof.

## 4a. The frontier: what Nick's modules call directly

A second walker (`lean/audit/ChainFrontier.lean`) collects the OpenAI declarations that project declarations reference *directly*. It walks only through project modules. For `laws` this frontier has **101 declarations: 43 theorems, 47 definitions, 6 types, 3 constructors, 2 fields** (`lean/audit/ChainFrontier.tsv`). The frontier for `nonTree` has 77 declarations, 25 of them theorems; for `cannot_buy` 69, 21 theorems.

Theorems by module:
- `Cube.Geodesic`: `plane`.
- `TensorPrice.Extension`: `stretch`.
- `TensorPrice.Mask`: `extend_field`, `extended_d`, `wirelaws`, `AsymptoticSpan.mask`.
- `TensorPrice.Labels`: `AsymptoticOrder.of_prices`, `Price.compact`, `profile`, and price bookkeeping (`d_symm`, `edge`, `label`, `move`, `summation`, `cost`, `colocate`, `width_*`).
- `TensorPrice.Composition`: `AsymptoticOrder.buy`, `splice`.
- `TensorPrice.Duality`: `word_induction`, `words_mono`, `ShortEntry.int`.
- `TensorPrice.Tensor`, `Tensor.Layout`, `Layout.Restrictions`: representation and restriction bookkeeping.
- `WireGeometry.Crossing`: `PriceGeometry.assemblyStep`.

This list is the interface a clean-room specification for the rest of the chain would have to state.

## 5. Where the square root comes from, and where Nick's work could enter

**The mechanism (checked against `Energy.lean`'s statements).**
- Fermionic state counts grow like exp(c·√E): `tendsto_log_fermionCount_div_sqrt_of_partition`, with log #states ≤ E proportional to √E.
- `exists_scaled_dimensions` gives the wires energy cutoffs H and E, with bit rates t and u.
- It gives the two bridges the states at the *summed* energy E + H ± 2s, times a factor (H+1)³.

So bits behave like √energy and energies add, which makes bits add in quadrature: √(t² + u² ± δ). The "shift" δ moves energy between the two layouts. The Laurent identity (`Extraction.laurentCrossingIdentity`) and the Wick kernel's two tails assemble the integer decomposition on these graded spaces.

**Nick's work.** The quaternion units i and j anticommute, so (t·i + u·j)² = −(t² + u²): anticommuting paints add in quadrature. They generate the Clifford algebra of the plane, which after complexification is the algebra of one fermion mode, the algebra (CAR) of OpenAI's books. But the square root in `shifted` comes from **state counting** (energy additivity plus √E growth), not from a Clifford norm, so the quaternion identity is an analogy here, not the mechanism. **Refinement after a full reading (`STUDY-SHIFTED.md`):** the decomposition itself *is* the fermionic anticommutation relation, read as a tensor identity. The two operator orderings Ψ_iΨ_j and Ψ_jΨ_i are the two edge-cut layouts. So the anticommuting structure the quaternions share is how the *crossing splits*. The square-root *rates* come from counting states by energy.

The closer point of contact is the counting itself. Free-fermion partition functions are theta quotients (Jacobi triple product), and √E growth is their saddle point. The cylinder's theta machinery (`RayTheta`, the theta and gamma edges in `FieldPolynomial.growth`) works with the same kind of function. Whether it can supply graded state spaces of this kind is open. Neither route has been attempted.

What a clean-room specification would state, with no proof hint: for t, u > 0 and |δ| < t² + u², there exist finite X, Y, R, R′ of the bit sizes above, and integer arrays f_L, f_R, g_L, g_R, satisfying the identity of §3. (This section was written after reading OpenAI's module statements, so it cannot itself be handed to a clean-room agent as a hint.)
