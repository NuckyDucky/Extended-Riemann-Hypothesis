import PrimeOrbColumnGrid29

/-! # Per-column dyadic exponents at the original rounding threshold -/
noncomputable section
namespace PrimeOrb.Column
open Finset FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1400000

variable {w r A : ℕ}

/-- At the height used in Grid.rule, a charge bound 2^(n j) costs
(2A+1)w+n j coefficient bits, locally for each j. -/
theorem dyadic {t : Fin r → Term w} (n : Fin r → ℕ) (hw : 5 ≤ w)
    (small : ∀ j, charge (t j) ≤ 2^(n j)) (bad : ¬ Separates (2*A+1) t) :
    ∃ c : Fin r → ℤ, (∀ j, 0 ≤ c j ∧ c j < 2^((2*A+1)*w+n j)) ∧
    ∀ x : Quad w, ∃ z : ℤ,
      |(target x : ℝ) - (∑ j, (2:ℝ)^(-(((A+1)*w+n j:ℕ):ℤ)) *
          ((c j * read (t j) x : ℤ) : ℝ)) - 2^(A*w) * (z:ℝ)| ≤
        ((2:ℝ)^(A*w))⁻¹ := by
  let Q := (2:ℕ)^(A*w)
  let D := fun j => (2:ℕ)^((A+1)*w+n j)
  have h : 4*w+3 < 2^w := by simpa only [one_mul] using Grid.narrow hw
  have short : (4*w+3)*Q^2 ≤ 2^((2*A+1)*w) := by
    unfold Q
    rw [← pow_mul, show (2*A+1)*w = w + A*w*2 by ring, pow_add]
    exact Nat.mul_le_mul_right _ h.le
  have bound (j) : (((4*w+3)*Q : ℕ) : ℤ) * charge (t j) < (D j:ℤ) := by
    refine (mul_le_mul_of_nonneg_left (small j) (Int.natCast_nonneg _)).trans_lt ?_
    have h' : (4*w+3)*Q*2^(n j) < D j := by
      unfold Q D
      rw [show (A+1)*w+n j = (w+A*w)+n j by ring, pow_add _ (w+A*w), pow_add _ w]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h (by positivity))
        (by positivity)
    exact_mod_cast h'
  obtain ⟨c,hc,ok⟩ := independent D (show 0 < Q by unfold Q; positivity)
    (fun j => by unfold D; positivity) short bound bad
  refine ⟨c,fun j => ⟨(hc j).1, ?_⟩, fun x => ?_⟩
  · rw [show (2*A+1)*w+n j = A*w+((A+1)*w+n j) by ring,pow_add _ (A*w)]
    simpa only [Q,D,Nat.cast_pow,Nat.cast_ofNat] using (hc j).2
  · simpa only [Q,D,Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zpow_natCast] using ok x

#print axioms dyadic
end PrimeOrb.Column
end

/- Visit all used constants of the dyadic rounding theorem, including
type edges, in this check's kernel environment. A Term still carries
legality in its constructor. Avoiding the projection says nothing about
the existence of a legal family satisfying the test hypothesis. -/
open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let roots := #[``PrimeOrb.Column.dyadic]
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

