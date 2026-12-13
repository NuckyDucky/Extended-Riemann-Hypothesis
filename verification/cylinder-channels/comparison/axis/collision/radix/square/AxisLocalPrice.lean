import AxisMesh
import AxisTables
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing

/-!
# A rational four-site price directly from the crossing obstruction

We use OpenAI math, Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
The two-element menu, comparison by prices, and the final passage from a
non-tree metric to a plane follow Schanuel/TensorPrice/Square.lean.
Between these steps we keep the actual integer columns, reduce their
coefficients modulo a common period, and appeal directly to NoCrossing.
-/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter
open scoped Classical Pointwise

namespace FieldTarget.AxisLocalPrice
open AxisTables

/-- Orthogonality on integral mask columns suffices for the rational price test. -/
theorem rational_test {I : Type} [Fintype I] {w A : ℕ}
    (W : Finset (I → ℚ)) (Y : I → ℤ) (Z : W → I → ℤ)
    (matchZ : ∀ j : W, ∀ i, j.val i = (Z j i : ℚ))
    (test : ∀ f : I → ℚ, (∀ i, ShortEntry (((2*A+8:ℕ):ℝ) * w) (f i)) →
      (∀ v ∈ W, ∑ i, f i * v i = 0) → ∑ i, f i * (Y i : ℚ) = 0) :
    ∀ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ 2 ^ ((2*A+8)*w)) →
      (∀ j, ∑ i, (f i : ℝ) * Z j i = 0) → ∑ i, (f i : ℝ) * Y i = 0 := by
  intro f hf h
  have short (i) : ShortEntry (((2*A+8:ℕ):ℝ) * w) (f i : ℚ) := by
    apply ShortEntry.int
    rw [← Nat.cast_mul, Real.rpow_natCast]
    exact hf i
  have ann (v) (hv : v ∈ W) : ∑ i, (f i : ℚ) * v i = 0 := by
    have e : v = fun i => (Z ⟨v,hv⟩ i : ℚ) := funext (matchZ ⟨v,hv⟩)
    rw [e]
    dsimp only
    exact_mod_cast h ⟨v,hv⟩
  exact_mod_cast test _ short ann

private lemma count {r w D : ℕ} (hD : 0 < D) (h : 2*D ≤ w)
    (hr : (r:ℝ) ≤ 2 ^ (((2*D:ℕ):ℝ)⁻¹ * w)) :
    r ≤ 2 ^ (w / D) := by
  have bound : w ≤ (w/D) * (2*D) := by
    have h₁ := Nat.mod_lt w hD
    have h₂ := Nat.mod_add_div w D
    rw [mul_left_comm, Nat.mul_comm (w / D)]
    omega
  have d : (0 : ℝ) < ((2*D:ℕ):ℝ) := by positivity
  have z : ((2*D:ℕ):ℝ)⁻¹ * w ≤ ((w / D : ℕ):ℝ) := by
    rw [inv_mul_le_iff₀ d, mul_comm]
    exact_mod_cast bound
  have hz := hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) z)
  rw [Real.rpow_natCast] at hz
  exact_mod_cast hz

/-- The bounded mask test yields the crossing approximation with the same
number of terms. There is one common dyadic scale for every term. -/
theorem direct (buy : AsymptoticSpan (cross 1).obj stock) : CrossingRule := by
  intro A D hD
  obtain ⟨B,_,hb,h⟩ := buy.mask live receives ((2*A+8:ℕ):ℝ) (by positivity)
    (((2*D:ℕ):ℝ)⁻¹) (by positivity)
  refine ⟨2*A+15, ?_⟩
  filter_upwards [eventually_ge_atTop (2*D), h] with w hw dual
  have hw' : 0 < w := by omega
  rw [one_mul, zero_add] at dual
  let I := (cross w).X
  obtain ⟨W,card,mem,test⟩ := dual I (cross w).lay (cross w).val (pair_pow _ _ _ _ _).symm
  choose t ht he using fun v : W => tables (words_mono hb (mem v v.2))
  let Y (x : I) : ℤ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0
  have ey : (cross w).val = fun x => (Y x : ℚ) := by
    funext x
    change wire _ ℚ x.1 * wire _ ℚ x.2 = _
    by_cases h : x.1.1 = x.1.2 <;> simp [wire,Y,h]
  rw [ey] at test
  have size : Fintype.card I = 2 ^ (4*w) := by
    change Fintype.card ((Label w × Label w) × Label w × Label w) = _
    simp only [Fintype.card_prod, Label, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  obtain ⟨c,hc,approx⟩ := AxisMesh.dyadic A w hw' size (fun v => column (t v)) Y
    (fun v => column_bound (ht v)) (rational_test W Y _ he test)
  let eq := (Fintype.equivFin (↥W)).symm
  let e := -(((A+15)*w : ℕ):ℤ)
  refine ⟨_,fun i => scale (t (eq i)) (c (eq i)) e, ?_,
    fun i => small (ht (eq i)) (hc (eq i)), fun a b d f => ?_⟩
  · rw [Fintype.card_coe]
    exact count hD hw card
  let x : I := ((a,d),(b,f))
  obtain ⟨z,hz⟩ := approx x
  refine ⟨z, ?_⟩
  have hs := eq.sum_comp (fun v => (2:ℝ)^e * ((c v * column (t v) x : ℤ) : ℝ))
  change |(if a = d ∧ b = f then (1:ℝ) else 0) -
    (∑ i, (2:ℝ)^e * (column (scale (t (eq i)) (c (eq i)) e) x : ℝ)) - _| ≤ _
  simp_rw [scale_contract]
  rw [hs]
  simpa only [Y, x, apply_ite Int.cast, Int.cast_one, Int.cast_zero] using hz

/-- A non-tree rational price forced by the two planar pairings. -/
theorem nonTree (nc : NoCrossing) : ∃ p : Price ℚ S, NonTree p.d := by
  by_contra! h
  apply nc.impossible
  apply direct
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {(cross 1).obj} stock
    (Set.finite_singleton _) ?_ ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨(cross 1).obj, rfl, by simp [cross,pair]⟩
  rintro p _ (rfl : _ = (cross 1).obj)
  have pairPrice (a b c d : S) : p (pair a b c d 1).obj = p.d a b + p.d c d :=
    p.mul (Raw.edge_ne ℚ a b (Label 1)) (Raw.edge_ne ℚ c d (Label 1))
  have g : p (cross 1).obj ≤ max (p (horiz 1).obj) (p (vert 1).obj) := by
    rw [pairPrice, pairPrice, pairPrice, p.d_symm 1 2, add_comm (p.d 2 1)]
    exact le_of_not_gt fun gt => h p ⟨0,2,1,3,gt⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨_, .inl rfl, g⟩
  · exact ⟨_, .inr rfl, g⟩

attribute [local instance] PriceGeometry.assemblyStep

theorem plane (nc : NoCrossing) (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := nonTree nc
  have : Schanuel.Cube.Geodesic.Geometry ℚ :=
    ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  obtain ⟨u,e⟩ := Schanuel.Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩

theorem laws (nc : NoCrossing) : Schanuel.TensorPrice.Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane nc K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move

end FieldTarget.AxisLocalPrice

#print axioms FieldTarget.AxisLocalPrice.rational_test
#print axioms FieldTarget.AxisLocalPrice.direct
#print axioms FieldTarget.AxisLocalPrice.nonTree
#print axioms FieldTarget.AxisLocalPrice.plane
#print axioms FieldTarget.AxisLocalPrice.laws
