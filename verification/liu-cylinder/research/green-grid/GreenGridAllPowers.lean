import GreenGridCubic
import GreenGridPowers

/-! Historical tensor specialization. The matrices supply both tests
before applying the strip argument. Constants can depend on F, r and p. -/
namespace GreenGrid.Historical
open Filter FieldTarget GreenWordWeight Finset
open scoped Topology
variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]

theorem fixed_range {r : ℕ} (hr : 3 ≤ r) (hu : r ≤ 3923) :
    Decay F r (1/10000) := fixed_scale (matrix_pair F 100000) hr hu

theorem rate {r : ℕ} (hr : 3 ≤ r) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    Decay F r p := by
  obtain ⟨j,hj⟩ := exists_nat_gt (51*(r:ℝ)/(1-p))
  let J := max 100000 j
  have h : (j:ℝ) ≤ J := by exact_mod_cast (le_max_right 100000 j)
  refine rate_of_pair (le_max_left _ _) (matrix_pair F J) hr hp ?_
  have hp0 : 0 < 1-p := sub_pos.mpr hp'
  have h' := (div_lt_iff₀ hp0).mp hj
  exact h'.trans_le (by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hp0.le
    change (j:ℝ) ≤ 2*(J:ℝ)+100
    linarith [Nat.cast_nonneg (α := ℝ) J])

theorem power_limit {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n => tail F n r) atTop (𝓝 0) :=
  (half_rate hr (matrix_pair F _)).tends (by norm_num)

theorem power_one {r : ℕ} (hr : 3 ≤ r) : BoundedTail F r 1 :=
  (half_rate hr (matrix_pair F _)).one (by norm_num)

/-- Direct statement on j, including the square and excluding the upper endpoint. -/
theorem eventual_progression {r : ℕ} (hr : 3 ≤ r) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, (∑ j ∈ Ico n (n^(r-1)),
      width (n*j) * max (centeredSplitPrimeCellScore F (n*j)) 0) < B := by
  filter_upwards [(power_limit F hr).eventually (gt_mem_nhds hb),
    eventually_ge_atTop (1:ℕ)] with n h hn
  rwa [← progression F hn (by omega : 1 ≤ r)]

theorem all_powers : TailBudget F := fun _ hr => ⟨1,power_one F hr⟩

#print axioms fixed_range
#print axioms rate
#print axioms power_limit
#print axioms power_one
#print axioms eventual_progression
#print axioms all_powers
end GreenGrid.Historical
