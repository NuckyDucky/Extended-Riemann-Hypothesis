import PrimeOrbColumn29

/-!
# Independent coefficient grids for four-site contractions

Use a common finite grid only inside the proof. For column j, multiply
the readings by the product of all the other denominators. Reduce the
resulting coefficient modulo Q Dⱼ and put the quotient into the error lift.
No coprimality or common power-of-two condition is needed.
-/
noncomputable section
namespace PrimeOrb.Column
open Finset FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {w r C Q : ℕ}

theorem independent {t : Fin r → Term w} (D : Fin r → ℕ)
    (hq : 0 < Q) (hd : ∀ j, 0 < D j)
    (short : (4*w+3)*Q^2 ≤ 2^(C*w))
    (small : ∀ j, (((4*w+3)*Q : ℕ) : ℤ) * charge (t j) < (D j:ℤ))
    (bad : ¬ Separates C t) :
    ∃ c : Fin r → ℤ, (∀ j, 0 ≤ c j ∧ c j < (Q:ℤ)*D j) ∧ ∀ x : Quad w, ∃ z : ℤ,
      |(target x : ℝ) - (∑ j, (D j:ℝ)⁻¹ * ((c j * read (t j) x : ℤ) : ℝ)) - Q * (z:ℝ)| ≤
        (Q:ℝ)⁻¹ := by
  let Z := ∏ j, D j
  let E := fun j => ∏ k ∈ univ.erase j, D k
  have hp : 0 < Z := prod_pos fun j _ => hd j
  have ep (j) : 0 < E j := prod_pos fun k _ => hd k
  have ez (j) : E j * D j = Z := prod_erase_mul _ _ (mem_univ j)
  let W := fun j x => (E j:ℤ) * read (t j) x
  have count : Fintype.card (Quad w) < 4^(2*w+1) := by
    rw [card_quad, show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have ok : Grid.Compatible W target Q Z ((2*(2*w+1)+1)*Q^2) := by
    rw [show 2*(2*w+1)+1 = 4*w+3 by omega]
    apply Grid.of_exact
    · intro j
      have h' := mul_le_mul_of_nonneg_left (sum_le (t j)) (Int.natCast_nonneg ((4*w+3)*Q))
      have g := mul_lt_mul_of_pos_left (h'.trans_lt (small j))
        (show (0:ℤ) < (Q:ℤ) * E j from mul_pos (by exact_mod_cast hq) (by exact_mod_cast ep j))
      simp only [W, abs_mul, abs_of_nonneg (Int.natCast_nonneg (E j)), ← mul_sum]
      rw [← ez j]
      convert g using 1 <;> push_cast <;> ring
    · intro f hf kill
      by_contra ne
      refine bad ⟨f,fun x => (hf x).trans (by exact_mod_cast short),fun j => ?_,ne⟩
      have h := kill j
      simp only [W, mul_left_comm (f _) (E j:ℤ), ← mul_sum] at h
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (ep j).ne')
  obtain ⟨c,_,hc⟩ := Grid.round_grid W target hq hp count ok
  let d := fun j => c j % ((Q:ℤ) * D j)
  let m := fun j => c j / ((Q:ℤ) * D j)
  refine ⟨d,fun j => ?_,fun x => ?_⟩
  · have pos : 0 < (Q:ℤ)*D j := mul_pos (by exact_mod_cast hq) (by exact_mod_cast hd j)
    exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  obtain ⟨z,hz⟩ := hc x
  refine ⟨z + ∑ j, m j * read (t j) x, ?_⟩
  have step (j) : (Z:ℝ)⁻¹ * ((c j * W j x : ℤ) : ℝ) =
      (D j:ℝ)⁻¹ * ((d j * read (t j) x : ℤ) : ℝ) +
      (Q:ℝ) * ((m j * read (t j) x : ℤ) : ℝ) := by
    have e : (Z:ℝ) = (E j:ℝ) * D j := by exact_mod_cast (ez j).symm
    have hD : (0:ℝ) < D j := by exact_mod_cast hd j
    have hE : (0:ℝ) < E j := by exact_mod_cast ep j
    rw [e]
    simp only [d, m, W, Int.emod_def]
    push_cast
    field_simp
    ring
  simp_rw [step] at hz
  rw [sum_add_distrib, ← mul_sum] at hz
  rw [Int.cast_add, Int.cast_sum, mul_add]
  convert hz using 2
  ring

#print axioms independent
end PrimeOrb.Column
end

/- Visit all used constants of the independent rounding theorem, including
type edges, in this check's kernel environment. A Term still carries
legality in its constructor. Avoiding the projection says nothing about
the existence of a legal family satisfying the test hypothesis. -/
open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let roots := #[``PrimeOrb.Column.independent]
  let forbidden : List Name := [
    `FieldTarget.AxisTables.column_bound, `FieldTarget.AxisTables.column_actual,
    `FieldTarget.AxisTables.column_by_budget, `FieldTarget.AxisTables.capacity,
    `FieldTarget.CylinderTest.fit, `FieldTarget.CylinderTest.read_bound,
    `FieldTarget.CylinderTest.read_bound_by_budget, `FieldTarget.CylinderShop.flip,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `OrbArithmetic.price_exists, `OrbArithmetic.price_pair,
    `FieldTarget.OrbPriceInput.local_product, `FieldTarget.OrbMatrixInput.matrix_obstruction,
    `FieldTarget.RootedPrice.direct, `FieldTarget.RootedPrice.cannot_buy,
    `FieldTarget.RootedPrice.nonTree, `FieldTarget.RootedPrice.obstruction,
    `PrimeOrb.Direct.pair, `PrimeOrb.Direct.pair_by_budget, `sorryAx]
  let required := [``PrimeOrb.Column.sum_le, ``PrimeOrb.Column.split,
    ``FieldTarget.CylinderShop.trace_split, ``PrimeOrb.Grid.of_exact, ``PrimeOrb.Grid.round_grid]
  let env := (← getEnv).toKernelEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  for root in roots do seen := seen.insert root
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some ci := env.find? n | throwError "Missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  for n in forbidden do
    if seen.contains n then throwError "Forbidden dependency {n}"
  for n in required do
    unless seen.contains n do throwError "Missing expected dependency {n}"
  logInfo m!"{roots} union with roots {seen.size}, missing 0, excluded {forbidden.length}, required {required.length}"

