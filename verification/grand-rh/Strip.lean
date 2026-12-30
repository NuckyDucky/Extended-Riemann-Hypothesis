import Mathlib
/- Real part of (1-(z/(3/2))^2)^(-4) and a multiplicity test.
   The completed log derivative and the arithmetic enclosures are external. -/
noncomputable section
namespace DeltaStrip
def u (x y : ℝ) := (9-4*x^2+4*y^2)/9
def v (x y : ℝ) := -8*x*y/9
def formula (a b : ℝ) :=
  (1-6*(b/a)^2+(b/a)^4) / ((1+(b/a)^2)^4 * a^4)
def K (x y : ℝ) := formula (u x y) (v x y)

lemma basic {x : ℝ} (hx : |x| ≤ 1/2) (y : ℝ) :
    8/9 ≤ u x y ∧ 8 * v x y ^ 2 ≤ u x y ^ 2 := by
  have b : 0 ≤ 1-4*x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  constructor
  · unfold u; nlinarith [sq_nonneg y]
  · unfold v u
    have h : 0 ≤ (9-4*x^2-4*y^2)^2 + 144*y^2*(1-4*x^2) := by positivity
    linarith only [h]

theorem positive {x : ℝ} (hx : |x| ≤ 1/2) (y : ℝ) : 0 < K x y := by
  obtain ⟨ha,hb⟩ := basic hx y
  have hp : 0 < u x y := by linarith
  unfold K formula
  have m : (v x y / u x y)^2 ≤ 1/8 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  apply div_pos _ (by positivity)
  linarith [show 0 ≤ (v x y/u x y)^4 by positivity]

theorem near {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/10) :
    19/20 < K x y := by
  have h := (basic hx y).1
  have hp : 0 < u x y := by linarith
  have a : u x y ≤ 226/225 := by
    unfold u
    nlinarith [sq_nonneg x,sq_abs y,abs_nonneg y]
  have b : |v x y| ≤ 2/45 := by
    simp only [v,abs_div,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<8 by norm_num),
      abs_of_pos (show (0:ℝ)<9 by norm_num)]
    nlinarith [mul_le_mul hx hy (abs_nonneg y) (by norm_num)]
  have c : |v x y/u x y| ≤ 1/20 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; linarith
  have e : (v x y/u x y)^2 ≤ 1/400 := by
    nlinarith [sq_abs (v x y / u x y),abs_nonneg (v x y / u x y)]
  have f : (1+(v x y/u x y)^2)^4 * u x y^4 ≤
      (1+1/400)^4 * (226/225)^4 := by gcongr
  unfold K formula
  rw [lt_div_iff₀ (by positivity)]
  linarith [show 0 ≤ (v x y/u x y)^4 by positivity]

theorem realPart {x : ℝ} (hx : |x| ≤ 1/2) (y : ℝ) :
    ((1-(((x:ℂ)+y*Complex.I)/(3/2))^2)⁻¹ ^ 4).re = K x y := by
  let a := u x y
  let b := v x y
  have h : 0 < a := lt_of_lt_of_le (by norm_num) (basic hx y).1
  have e : 1-(((x:ℂ)+y*Complex.I)/(3/2))^2 = ⟨a,b⟩ := by
    rw [div_pow]
    norm_num [a,b,u,v,div_eq_mul_inv,Complex.ext_iff,Complex.inv_re,Complex.inv_im,
      Complex.normSq_apply,pow_two]
    constructor <;> ring
  rw [e]
  change ((⟨a,b⟩ : ℂ)⁻¹ ^ 4).re = formula a b
  have hp : 0 < a^2+b^2 := by positivity
  simp only [formula,show (4:ℕ)=2*2 from rfl,pow_mul,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  field_simp
  ring

theorem unique {ι : Type*} (x y : ι → ℝ) (hx : ∀ i, |x i| ≤ 1/2)
    (hs : Summable fun i => K (x i) (y i))
    (bound : (∑' i, K (x i) (y i)) < 19/10) {i j : ι}
    (hi : |y i| ≤ 1/10) (hj : |y j| ≤ 1/10) : i=j := by
  classical
  by_contra hij
  have h := hs.sum_le_tsum ({i,j} : Finset ι) (fun k _ => (positive (hx k) (y k)).le)
  rw [Finset.sum_pair hij] at h
  linarith [near (hx i) hi,near (hx j) hj]

#print axioms positive
#print axioms near
#print axioms realPart
#print axioms unique
end DeltaStrip
