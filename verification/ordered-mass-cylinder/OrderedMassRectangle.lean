import OrderedMassCapacity
namespace OrderedMass
open Finset
noncomputable section
theorem active_rectangle (C G : ℕ → ℝ) (hC : Monotone C) (hG : Monotone G)
    (i k j n : ℕ) :
    (∑ p ∈ range k, ∑ q ∈ range n,
      mass (C (i+p)) (C (i+p+1)) (G (j+q)) (G (j+q+1))) =
        mass (C i) (C (i+k)) (G j) (G (j+n)) := by
  calc
    _ = ∑ p ∈ range k, mass (C (i+p)) (C (i+p+1)) (G j) (G (j+n)) :=
      sum_congr rfl fun p _ => block_mass (hC (Nat.le_succ (i+p))) G hG j n
    _ = ∑ p ∈ range k, mass (G j) (G (j+n)) (C (i+p)) (C (i+p+1)) :=
      sum_congr rfl fun p _ => mass_comm _ _ _ _
    _ = mass (G j) (G (j+n)) (C i) (C (i+k)) :=
      block_mass (hG (show j ≤ j+n by omega)) C hC i k
    _ = _ := mass_comm _ _ _ _
theorem full_mass (w v : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (M N : ℕ) :
    (∑ p ∈ range M, ∑ q ∈ range N,
      mass (massPrefix w p) (massPrefix w (p+1)) (massPrefix v q) (massPrefix v (q+1))) =
      min (massPrefix w M) (massPrefix v N) := by
  have h := active_rectangle (massPrefix w) (massPrefix v) (prefix_mono w hw)
      (prefix_mono v hv) 0 M 0 N
  have h0w : massPrefix w 0 = 0 := by simp [massPrefix]
  have h0v : massPrefix v 0 = 0 := by simp [massPrefix]
  have hM := (prefix_mono w hw) (Nat.zero_le M)
  have hN := (prefix_mono v hv) (Nat.zero_le N)
  rw [h0w] at hM
  rw [h0v] at hN
  simpa [h0w, h0v, mass, max_eq_right (le_min hM hN)] using h
end
end OrderedMass
#print axioms OrderedMass.active_rectangle
#print axioms OrderedMass.full_mass
