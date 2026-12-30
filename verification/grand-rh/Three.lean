import Mathlib

/- The real parts of three Gaussian transforms at one nonreal mode.
   The phase is arbitrary. The useful margin depends on the height. -/
noncomputable section
namespace DeltaThree

def Q (r s x g h : ℝ) :=
  ((1+x)^2 - g^2 + h)*r - 2*(1+x)*g*s

private theorem pick (r s x g h : ℝ)
    (hg : 3 ≤ g) (hx : -1/2 ≤ x) (hy : x ≤ 1/2) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hs : s ≤ 0) (hr : r < 1) (unit : r^2 + s^2 = 16*g^2) :
    1 ≤ Q r s x g h := by
  have a : (1+x)^2 - g^2 + h ≤ -1 := by
    nlinarith
  have b : -g^2 ≤ (1+x)^2 - g^2 + h := by nlinarith [sq_nonneg (1+x)]
  have v : 0 ≤ -2*(1+x)*g*s := by
    have := mul_nonneg (show 0 ≤ 2*(1+x)*g by
      have : 0 ≤ 1+x := by linarith
      have : 0 ≤ g := by linarith
      positivity) (neg_nonneg.mpr hs)
    linarith
  unfold Q
  by_cases lo : r ≤ -1
  · have := mul_le_mul_of_nonpos_right a (show r ≤ 0 by linarith)
    linarith
  have sm : r^2 ≤ 1 := by nlinarith
  have big : s ≤ -2*g := by
    by_contra! lt
    nlinarith [mul_pos (show 0 < s + 2*g by linarith) (show 0 < 2*g-s by linarith)]
  have u : 2*g^2 ≤ -2*(1+x)*g*s := by
    have k := mul_le_mul_of_nonneg_left big (show 0 ≤ 2*(1+x)*g by
      have : 0 ≤ 1+x := by linarith
      have : 0 ≤ g := by linarith
      positivity)
    nlinarith [mul_nonneg (show 0 ≤ 2+4*x by linarith) (sq_nonneg g)]
  have w := mul_le_mul_of_nonpos_left hr.le (show (1+x)^2 - g^2 + h ≤ 0 by linarith)
  nlinarith

theorem three (r s x g h : ℝ)
    (hg : 3 ≤ g) (hx : -1/2 ≤ x) (hy : x ≤ 1/2) (hh : 0 ≤ h) (hu : h ≤ 1)
    (unit : r^2 + s^2 = 1) :
    1 ≤ 4*g*r ∨ 1 ≤ 4*g*Q r s x g h ∨ 1 ≤ 4*g*Q r (-s) (-x) g h := by
  by_cases c : 1 ≤ 4*g*r
  · exact Or.inl c
  right
  have pg : 0 < g := by linarith
  rcases le_total s 0 with hs|hs
  · left
    rw [show 4*g*Q r s x g h = Q (4*g*r) (4*g*s) x g h by unfold Q; ring]
    apply pick _ _ _ _ _ hg hx hy hh hu (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
      (lt_of_not_ge c)
    linear_combination 16*g^2 * unit
  · right
    rw [show 4*g*Q r (-s) (-x) g h = Q (4*g*r) (4*g*(-s)) (-x) g h by unfold Q; ring]
    apply pick _ _ _ _ _ hg (by linarith) (by linarith) hh hu
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hs)) (lt_of_not_ge c)
    linear_combination 16*g^2 * unit

def score (a x g : ℝ) := x + a*(x^2 - g^2)

theorem tie (a x y g k : ℝ) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (eq : score a x g = score a y k) (same : x^2-g^2 = y^2-k^2) :
    x = y ∧ g = k := by
  unfold score at eq
  rw [same] at eq
  have : x = y := by linarith
  subst y
  exact ⟨rfl, by nlinarith⟩

theorem wide (a x g : ℝ) (ha : 1/840 ≤ a) (hx : -1/2 ≤ x) (hy : x ≤ 1/2)
    (hg : 21 ≤ g) : score a x g ≤ -83/3360 := by
  have b : x^2-g^2 ≤ -1763/4 := by nlinarith
  have c := mul_le_mul_of_nonpos_right ha (show x^2-g^2 ≤ 0 by linarith)
  unfold score
  linarith

theorem width (d : ℝ) (l : 1/20 ≤ d) (_u : d ≤ 1/10) :
    1/840 ≤ d^2/(2+2*d) := by
  rw [le_div_iff₀ (by linarith : 0 < 2+2*d)]
  nlinarith

theorem endpoint (d t : ℝ) (hd : 0 < d) (ht : 1 < t) :
    let a := d^2/(2+2*d)
    let b := a*(t^2-t)
    (1+d)*t^2/2 - (d*t^2)^2/(4*b) = -(1+d)/2 * (t + 1 + 1/(t-1)) := by
  dsimp only
  have hn : 0 < t^2-t := by nlinarith
  have ht' : 0 < t-1 := by linarith
  field_simp
  ring

#print axioms three
#print axioms tie
#print axioms wide
#print axioms width
#print axioms endpoint
end DeltaThree
