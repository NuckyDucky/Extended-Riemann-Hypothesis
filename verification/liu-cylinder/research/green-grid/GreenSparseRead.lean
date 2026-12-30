import GreenSparseCylinder

/-! Collapse every repeated sample to a single signed reading.
Allow an additive price discrepancy linear in the left endpoint. -/
noncomputable section
namespace GreenSparseRead
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenPreviousSigns GreenSparseCylinder GreenReverseBudget

def times (g : ℕ → ℕ) (u v : ℝ) := (s u v).image g
def weight (g : ℕ → ℕ) (u v : ℝ) (j : ℕ) :=
  ∑ k ∈ (s u v).filter (fun k => g k = j), h u v k
def price (g : ℕ → ℕ) (u v : ℝ) :=
  GreenJoin.cost (times g u v) (fun j => weight g u v j * Y j)

theorem weight_nonneg (g : ℕ → ℕ) (u v : ℝ) (j : ℕ) : 0 ≤ weight g u v j :=
  sum_nonneg fun k _ => h_nonneg u v k

theorem collapse (g : ℕ → ℕ) (u v : ℝ) (f : ℕ → ℝ) :
    (∑ k ∈ s u v, h u v k * f (g k)) = ∑ j ∈ times g u v, weight g u v j * f j := by
  have hm : ∀ k ∈ s u v, g k ∈ times g u v := fun _ hk => mem_image_of_mem g hk
  rw [← sum_fiberwise_of_maps_to hm (fun k => h u v k * f (g k))]
  refine sum_congr rfl fun j _ => ?_
  rw [weight, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [(mem_filter.mp hk).2]

theorem exact_price (g : ℕ → ℕ) (u v : ℝ) : bill g u v = price g u v := by
  unfold bill price GreenJoin.cost
  have eh (k : ℕ) : |h u v k| = h u v k := abs_of_nonneg (h_nonneg u v k)
  have ew (j : ℕ) : |weight g u v j| = weight g u v j := abs_of_nonneg (weight_nonneg g u v j)
  simp only [abs_mul,eh,ew]
  rw [collapse g u v (fun j => |Y j|),collapse g u v Y]

theorem sampled_only (Q a : ℕ) (u v : ℝ) {j : ℕ} (hj : j ∈ times (grid Q a) u v) :
    j = 0 ∨ (j+a)%Q = 0 := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  exact grid_is_sampled Q a k

theorem wrong_le (P : PlaceChoices) (g : ℕ → ℕ) (u v : ℝ) :
    wrong u v (GreenSampleDrift.sample P g) ≤
    ∑ k ∈ s u v, h u v k * |X k - Y (g k)| := by
  unfold wrong
  refine sum_le_sum fun k _ => ?_
  have he : label (GreenSampleDrift.sample P g) k = label (paint P) (g k) := rfl
  rw [he,live_label, GreenPrimeTest.orient, GreenPrimeTest.m]
  simpa only [mul_ite, mul_zero] using
    mul_le_mul_of_nonneg_left (GreenSignPrice.mismatch (X k) (Y (g k))) (h_nonneg u v k)

theorem linear_error {f g : ℝ → ℝ → ℝ}
    (h : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → f u v ≤ g u v + 4*(u+3)) (hs : small g) :
    small f := by
  intro κ hk hk'
  have hp : 0 < κ/2 := by linarith
  have hq : 0 < (κ/4)^2 := by positivity
  obtain ⟨δ,hd,H⟩ := hs (κ/2) hp (by linarith)
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨u,hu,hr⟩ := H (max t (max 3 (8 / (κ/4)^2)))
  obtain ⟨ht,hb⟩ := max_le_iff.mp hu
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hb
  have hpos : 0 ≤ u := by linarith
  have hv : u ≤ (1+δ)*u := by linarith [mul_nonneg hd.le hpos]
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp h₁) hpos
  have he : 4*(u+3) ≤ Real.exp (κ/2*u) := by
    rw [show κ/2*u = κ/4*u + κ/4*u by ring,Real.exp_add]
    have ha : 0 ≤ κ/4*u := by positivity
    have hq' : κ/4*u ≤ Real.exp (κ/4*u) := by linarith only [Real.add_one_le_exp (κ/4*u)]
    linarith only [hm, h₀, mul_self_le_mul_self ha hq']
  have h₂ : 2 ≤ Real.exp (κ/2*u) := by linarith only [he,h₀]
  refine ⟨u,ht,(h hpos hv).trans ?_⟩
  rw [show κ*u = κ/2*u + κ/2*u by ring, Real.exp_add]
  linarith only [hr,he,mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (κ/2*u)).le]

#print axioms weight_nonneg
#print axioms collapse
#print axioms exact_price
#print axioms sampled_only
#print axioms wrong_le
#print axioms linear_error
end GreenSparseRead
