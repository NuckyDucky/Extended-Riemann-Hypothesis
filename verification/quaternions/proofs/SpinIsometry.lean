import SpinCompression

namespace PrimeOrb.QuatPlane31
noncomputable section
open scoped Quaternion ComplexConjugate

/-- Coordinates are (x + iy, t), with t on the quaternion i-axis. -/
def embed3 (p : ℂ × ℝ) := H ((p.2 : ℂ) * Complex.I) p.1

def spin3 (a c : ℂ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (act (a^2) (c^2) p.1 - 2 * Complex.I * a * c * (p.2 : ℂ),
   height a c p.1 + (Complex.normSq a - Complex.normSq c) * p.2)

def dot3 (p r : ℂ × ℝ) : ℝ :=
  p.1.re * r.1.re + p.1.im * r.1.im + p.2 * r.2

theorem spin3_formula (a c : ℂ) (p : ℂ × ℝ) :
    H a c * embed3 p * star (H a c) = embed3 (spin3 a c p) := by
  ext <;> simp [embed3, spin3, height, H, act, pow_two, Complex.normSq_apply] <;> ring

theorem spin3_plane (a c : ℂ) (z : ℂ) :
    (spin3 a c (z, 0)).1 = act (a^2) (c^2) z := by simp [spin3]

theorem spin3_energy (a c : ℂ) (hu : Quaternion.normSq (H a c) = 1) (p : ℂ × ℝ) :
    dot3 (spin3 a c p) (spin3 a c p) = dot3 p p := by
  have h := congrArg Quaternion.normSq (spin3_formula a c p)
  rw [map_mul, map_mul, Quaternion.normSq_star, hu, one_mul, mul_one] at h
  have he (r : ℂ × ℝ) : Quaternion.normSq (embed3 r) = dot3 r r := by
    simp [dot3, embed3, H, Quaternion.normSq_def']
    ring
  rw [he, he] at h
  exact h.symm

theorem spin3_add (a c : ℂ) (p r : ℂ × ℝ) :
    spin3 a c (p + r) = spin3 a c p + spin3 a c r := by
  apply Prod.ext
  · simp [spin3, mul_add]
    ring
  · simp [spin3, height, mul_add, add_mul]
    ring

theorem spin3_dot (a c : ℂ) (hu : Quaternion.normSq (H a c) = 1) (p r : ℂ × ℝ) :
    dot3 (spin3 a c p) (spin3 a c r) = dot3 p r := by
  have pol (x y : ℂ × ℝ) :
      dot3 (x+y) (x+y) = dot3 x x + dot3 y y + 2 * dot3 x y := by
    simp [dot3]
    ring
  have h := spin3_energy a c hu (p+r)
  rw [spin3_add, pol, pol, spin3_energy a c hu p, spin3_energy a c hu r] at h
  linarith

/-- The same roots work for every input and every pair of inputs. -/
def admitsSpin (U V : ℂ) : Prop :=
  ∃ a c : ℂ, a^2 = U ∧ c^2 = V ∧ Quaternion.normSq (H a c) = 1 ∧
    (∀ z : ℂ, (spin3 a c (z, 0)).1 = act U V z) ∧
    ∀ p r, dot3 (spin3 a c p) (spin3 a c r) = dot3 p r

theorem unit_lift (U V : ℂ) (h : ‖U‖ + ‖V‖ = 1) : admitsSpin U V := by
  obtain ⟨a, rfl⟩ := complex_root U
  obtain ⟨c, rfl⟩ := complex_root V
  rw [norm_pow, norm_pow, Complex.sq_norm, Complex.sq_norm] at h
  have hu : Quaternion.normSq (H a c) = 1 := (norm a c).trans h
  exact ⟨a, c, rfl, rfl, hu, spin3_plane a c, spin3_dot a c hu⟩

theorem class_lifts (w : ℂ) (hw : ‖w‖ = 1) :
    admitsSpin w 0 ∧ admitsSpin 0 w ∧ admitsSpin (-1/2) (-w/2) := by
  refine ⟨unit_lift _ _ ?_, unit_lift _ _ ?_, unit_lift _ _ ?_⟩
  · simp [hw]
  · simp [hw]
  · norm_num [norm_div, hw]

def axisRoot : ℂ := (Real.sqrt 2 / 2 : ℝ) * Complex.I

theorem axis23 :
    axisRoot^2 = -1/2 ∧ Quaternion.normSq (H axisRoot axisRoot) = 1 ∧
    ∀ x y t : ℝ, spin3 axisRoot axisRoot (⟨x,y⟩,t) = (⟨-x,t⟩,y) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr : axisRoot^2 = -1/2 := by
    rw [axisRoot, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, hs]
    norm_num
  refine ⟨hr, ?_, ?_⟩
  · rw [norm, ← Complex.sq_norm, ← norm_pow, hr]
    norm_num [norm_div]
  · intro x y t
    have aux (r : ℝ) (h : r^2 = 1/2) :
        spin3 (r * Complex.I) (r * Complex.I) (⟨x,y⟩,t) = (⟨-x,t⟩,y) := by
      apply Prod.ext
      · apply Complex.ext <;> simp [spin3, act, pow_two] <;> ring_nf <;> rw [h] <;> ring
      · simp [spin3, height]
        ring_nf
        rw [h]
        ring
    apply aux (Real.sqrt 2 / 2)
    rw [div_pow, hs]
    norm_num

/-- Letters are applied left to right. No projection between letters. -/
def spinWord : List (ℂ × ℂ) → ℂ × ℝ → ℂ × ℝ
  | [], p => p
  | q :: qs, p => spinWord qs (spin3 q.1 q.2 p)

theorem spinWord_dot (qs : List (ℂ × ℂ))
    (hu : ∀ q ∈ qs, Quaternion.normSq (H q.1 q.2) = 1) (p r : ℂ × ℝ) :
    dot3 (spinWord qs p) (spinWord qs r) = dot3 p r := by
  induction qs generalizing p r with
  | nil => rfl
  | cons q qs ih =>
    rw [spinWord, spinWord, ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))]
    exact spin3_dot _ _ (hu q (by simp)) _ _

#print axioms spin3_formula
#print axioms spin3_plane
#print axioms spin3_energy
#print axioms spin3_add
#print axioms spin3_dot
#print axioms unit_lift
#print axioms class_lifts
#print axioms axis23
#print axioms spinWord_dot
end
end PrimeOrb.QuatPlane31
