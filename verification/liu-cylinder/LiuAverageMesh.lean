import LiuAverageRectangle

/-!
The test at horizontal displacement 1/2 - 5δ/2. For the existing Gaussian
v = δ² T / 10¹², height 10⁶ / δ gives v H² = T.
No assumption is made about the continuation outside that finite rectangle.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Real Filter LiuPrime Finset NumberField Topology
open scoped Classical

def beta (δ : ℝ) := δ^2/10^12
def height (δ : ℝ) := 1000000/δ
def depth (δ : ℝ) := 1/2-5*δ/2
def rate (δ : ℝ) := 1/2-3*δ

theorem mesh_width {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) :
    0 < beta δ ∧ beta δ ≤ δ ∧ 0 < depth δ ∧ depth δ ≤ 1/2 ∧ 0 < rate δ := by
  unfold beta depth rate
  exact ⟨by positivity,by nlinarith,by linarith,by linarith,by linarith⟩

theorem height_exact {δ : ℝ} (hd : 0 < δ) (T : ℝ) :
    beta δ * T * height δ ^ 2 = T := by
  unfold beta height
  field_simp
  ring

/-- The left edge works already at the shallower displacement, uniformly
in all mesh positions. Both horizontal sides use the same bound. -/
theorem mesh_exponent {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 0 < T)
    (ht : height δ^2 ≤ δ*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) :
    let u := T-(i:ℝ)/T
    let v := beta δ*T
    let r := depth δ
    v*r ≤ u ∧
    -u*r + v/2*r^2 ≤ -(rate δ*T) ∧
    u*δ + v/2*δ^2 - (v/2-1)*height δ^2 ≤ -(rate δ*T) := by
  obtain ⟨hb,hb',hr,hr',_⟩ := mesh_width hd hδ
  have hv : beta δ*T ≤ δ*T := mul_le_mul_of_nonneg_right hb' hT.le
  have hx : 0 ≤ (i:ℝ)/T := by positivity
  have hh : δ*T ≤ T/16 := by linarith [mul_le_mul_of_nonneg_right hδ hT.le]
  have hrt := mul_le_mul_of_nonneg_left hr' (mul_pos hb hT).le
  have hrs : depth δ^2 ≤ 1/4 := by nlinarith
  have hsq := mul_le_mul_of_nonneg_left hrs (mul_pos hb hT).le
  have hmi := mul_le_mul_of_nonneg_right hi hr.le
  have hsmall : beta δ*T ≤ δ^2*T := mul_le_mul_of_nonneg_right
    (by unfold beta; linarith [sq_nonneg δ]) hT.le
  have he : -(T-(i:ℝ)/T)*depth δ =
      -T*(1/2-5*δ/2) + (i:ℝ)/T*depth δ := by unfold depth; ring
  dsimp only
  refine ⟨by linarith,?_,?_⟩
  · rw [he, rate]
    have hm : δ*T*depth δ = δ*T*(1/2-5*δ/2) := rfl
    linarith only [hmi,hsq,hsmall,hm,mul_pos hb hT]
  · rw [rate]
    have hh' := mul_le_mul_of_nonneg_left (show δ^2 ≤ 1 by nlinarith) (mul_pos hb hT).le
    linarith only [height_exact hd T,ht,hh',hv,mul_nonneg hx hd.le,mul_pos hd hT]

/-- At the central shift, moving left by at most 1/2 - 3δ falls short
for this edge estimate. This statement concerns the Gaussian exponent. -/
theorem shallow_edge {δ T r : ℝ} (hd : 0 < δ) (hT : 0 < T)
    (hr : 0 < r) (h : r ≤ rate δ) :
    -(rate δ*T) < -T*r + beta δ*T/2*r^2 := by
  have hx : 0 < beta δ*T/2*r^2 := by unfold beta; positivity
  linarith only [mul_le_mul_of_nonneg_left h hT.le,hx]

/-- For any nonnegative coefficients, the finite rectangle implies a simultaneous
estimate at all sufficiently large heights, with one C independent of i. -/
theorem at_target {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    {c : ℕ → ℝ} (hpos : ∀ m, 0 ≤ c m) (hc : Summable (lineMass c δ))
    (he : extendsOn c (depth δ) δ (height δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset ℕ, (∑ m ∈ P, c m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤
        1 + C*tolerance δ T := by
  obtain ⟨hb,_,hr,_,_⟩ := mesh_width hd hδ
  obtain ⟨B,hB,hf⟩ := rectangle_bound hr hd
    (show 0 < height δ by unfold height; positivity) hc he
  refine ⟨B/(2*π),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4/beta δ),eventually_ge_atTop (height δ^2/δ)] with T hT hH
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hv : 4 ≤ beta δ*T := by rwa [mul_comm,← div_le_iff₀ hb]
  intro i hi P
  obtain ⟨hu,hl,hh⟩ := mesh_exponent hd hδ ht ((div_le_iff₀ hd).mp hH |>.trans_eq (mul_comm T δ)) hi
  have hx := hf _ _ (rate δ*T) hv hu hl hh
  have ht' := finite_upper (T-(i:ℝ)/T) (mul_pos hb ht) hpos hd hc P
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*π by positivity)).mp
  refine ht'.trans ((add_le_add le_rfl hx).trans (le_of_eq ?_))
  rw [tolerance,rate,show -((1/2-3*δ)*T)=(-1/2+3*δ)*T by ring]
  field_simp

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.mesh_exponent
#print axioms FieldTarget.LiuAverage.at_target
#print axioms FieldTarget.LiuAverage.shallow_edge
