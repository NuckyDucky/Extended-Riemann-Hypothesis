import AxisTables
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing

/-!
# Four sites suffice to state the geometric input

The menu is the one in AxisTables. The comparison and geodesic steps adapt
RootedPrice and OpenAI math, Schanuel/TensorPrice/Square, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We retain the full transaction, including spectators. The argument below
does not assume the cylinder matrix obstruction.
-/
noncomputable section
namespace PrimeOrb.Four
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter FieldTarget.AxisTables
open scoped Classical Pointwise
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

/-- Failure of the transaction for this one menu. -/
def Failure : Prop := ¬ AsymptoticOrder {(cross 1).obj} stock

/-- One log price at four labelled sites. -/
def Witness : Prop := ∃ p : Price ℚ S, NonTree p.d

/-- The same four sites can be normalized to the corners of a square. -/
def Square : Prop := ∃ p : Price ℚ S, p (cross 1).obj = 4 ∧
  p (horiz 1).obj = 2 * Real.sqrt 2 ∧ p (vert 1).obj = 2 * Real.sqrt 2

theorem pair_cost (p : Price ℚ S) (a b c d : S) :
    p (pair a b c d 1).obj = p.d a b + p.d c d :=
  p.mul (Raw.edge_ne ℚ a b (Label 1)) (Raw.edge_ne ℚ c d (Label 1))

theorem of_failure (h : Failure) : Witness := by
  unfold Witness
  by_contra! no
  apply h
  refine AsymptoticOrder.of_prices {(cross 1).obj} stock
    (Set.finite_singleton _) ?_ ((Set.finite_singleton _).insert _) live ?_
  · exact ⟨(cross 1).obj, rfl, mul_ne_zero (Raw.edge_ne ℚ (0:S) 2 (Label 1))
      (Raw.edge_ne ℚ (1:S) 3 (Label 1))⟩
  rintro p _ (rfl : _ = (cross 1).obj)
  have g : p (cross 1).obj ≤ max (p (horiz 1).obj) (p (vert 1).obj) := by
    rw [pair_cost, pair_cost, pair_cost, p.d_symm 1 2, add_comm (p.d 2 1)]
    exact le_of_not_gt fun gt => no p ⟨0,2,1,3,gt⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨_, .inl rfl, g⟩
  · exact ⟨_, .inr rfl, g⟩

/-- This direction uses the transaction axiom and relabelling only. -/
theorem failure_of_witness (w : Witness) : Failure := by
  obtain ⟨p,a,b,c,e,h⟩ := w
  let f : S → S := ![a,c,b,e]
  let q := p.pull f
  intro buy
  obtain ⟨z,hz,hz'⟩ := q.tx ((Set.finite_singleton _).insert _) live buy
  rcases hz with (rfl|rfl)
  · rw [pair_cost,pair_cost] at hz'
    simp only [q, Price.d_pull] at hz'
    exact (lt_of_le_of_lt (le_max_left _ _) h).not_ge hz'
  · rw [pair_cost,pair_cost,q.d_symm 1 2,add_comm (q.d 2 1)] at hz'
    simp only [q, Price.d_pull] at hz'
    exact (lt_of_le_of_lt (le_max_right _ _) h).not_ge hz'

theorem failure_iff_witness : Failure ↔ Witness := ⟨of_failure, failure_of_witness⟩

attribute [local instance] PriceGeometry.assemblyStep

theorem rational_plane (w : Witness) : ∃ p : Price ℚ Plane, p.d = dist := by
  obtain ⟨p,h⟩ := w
  have : Schanuel.Cube.Geodesic.Geometry ℚ :=
    ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  exact Schanuel.Cube.Geodesic.plane p h

/-- Normalization uses the geodesic theorem. Its conclusion is exact. -/
theorem normalized (u : ∃ p : Price ℚ Plane, p.d = dist) : Square := by
  obtain ⟨p,hp⟩ := u
  let a : Plane := WithLp.toLp 2 ![(1:ℝ),0]
  let b : Plane := WithLp.toLp 2 ![(0:ℝ),1]
  let f : S → Plane := ![a,b,-a,-b]
  have root : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨p.pull f, ?_, ?_, ?_⟩
  all_goals
    rw [pair_cost, Price.d_pull, Price.d_pull, hp]
    norm_num [f,a,b, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, two_mul, root]


theorem failure_of_square (s : Square) : Failure := by
  obtain ⟨p,h,h₁,h₂⟩ := s
  have sep : 2 * Real.sqrt 2 < 4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  intro buy
  obtain ⟨z,hz,hz'⟩ := p.tx ((Set.finite_singleton _).insert _) live buy
  rcases hz with (rfl|rfl)
  · rw [h,h₁] at hz'
    exact sep.not_ge hz'
  · rw [h,h₂] at hz'
    exact sep.not_ge hz'

theorem failure_iff_square : Failure ↔ Square :=
  ⟨fun h => normalized (rational_plane (of_failure h)), failure_of_square⟩

theorem plane (w : Witness) (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨u,e⟩ := rational_plane w
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩

theorem laws (w : Witness) : Schanuel.TensorPrice.Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane w K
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

end PrimeOrb.Four
end
#print axioms PrimeOrb.Four.failure_iff_witness
#print axioms PrimeOrb.Four.failure_iff_square
#print axioms PrimeOrb.Four.laws
