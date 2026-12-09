import OrderedMassCore
namespace OrderedMass
open Finset
noncomputable section
def massPrefix (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, w i
theorem prefix_succ (w : ℕ → ℝ) (n : ℕ) :
    massPrefix w (n+1) = massPrefix w n + w n := by
  simp [massPrefix, sum_range_succ]
theorem prefix_mono (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) : Monotone (massPrefix w) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => hw k)
theorem block_mass {a b : ℝ} (hab : a ≤ b) (F : ℕ → ℝ) (hF : Monotone F)
    (m k : ℕ) :
    (∑ j ∈ range k, mass a b (F (m+j)) (F (m+j+1))) =
      mass a b (F m) (F (m+k)) := by
  induction k with
  | zero => simp [mass_eq_clamp_sub hab le_rfl]
  | succ k ih =>
    rw [sum_range_succ, ih]
    rw [mass_eq_clamp_sub hab (hF (show m ≤ m+k by omega)),
        mass_eq_clamp_sub hab (hF (Nat.le_succ (m+k))),
        mass_eq_clamp_sub hab (hF (show m ≤ m+(k+1) by omega))]
    change (clamp a b (F (m+k)) - clamp a b (F m)) +
        (clamp a b (F (m+k+1)) - clamp a b (F (m+k))) =
      clamp a b (F (m+k+1)) - clamp a b (F m)
    abel
theorem mass_le_width {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    mass a b c d ≤ b-a := by
  rw [mass_eq_clamp_sub hab hcd]
  linarith [(clamp_bounds hab c).1, (clamp_bounds hab d).2]
theorem row_capacity (w v : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (p N : ℕ) :
    (∑ q ∈ range N, mass (massPrefix w p) (massPrefix w (p+1))
      (massPrefix v q) (massPrefix v (q+1))) ≤ w p := by
  have h := block_mass ((prefix_mono w hw) (Nat.le_succ p)) (massPrefix v)
      (prefix_mono v hv) 0 N
  simp only [Nat.zero_add] at h
  rw [h]
  calc
    _ ≤ massPrefix w (p+1) - massPrefix w p :=
      mass_le_width ((prefix_mono w hw) (Nat.le_succ p))
        ((prefix_mono v hv) (Nat.zero_le N))
    _ = w p := by rw [prefix_succ]; ring
theorem col_capacity (w v : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (q N : ℕ) :
    (∑ p ∈ range N, mass (massPrefix w p) (massPrefix w (p+1))
      (massPrefix v q) (massPrefix v (q+1))) ≤ v q := by
  calc
    _ = ∑ p ∈ range N, mass (massPrefix v q) (massPrefix v (q+1))
      (massPrefix w p) (massPrefix w (p+1)) := sum_congr rfl fun p _ => mass_comm _ _ _ _
    _ ≤ v q := row_capacity v w hv hw q N
end
end OrderedMass
#print axioms OrderedMass.prefix_mono
#print axioms OrderedMass.block_mass
#print axioms OrderedMass.row_capacity
#print axioms OrderedMass.col_capacity
