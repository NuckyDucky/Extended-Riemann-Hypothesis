import PerrinMass

/-!
The inverse Frobenius input uses two residue homomorphisms out of the
same domain of integral roots. No cycle or sign is chosen in this input.
-/
namespace OrbWinding
open OrbCarry PF

variable {R : Type} [CommRing R] {x y z : R}

def orient (x y z : R) : R := -1 - (x^2*y + y^2*z + z^2*x)

theorem cyclic (x y z : R) : orient y z x = orient x y z := by
  unfold orient
  ring

theorem ordered (h : Triple x y z) :
    2 * orient x y z - 1 = (x-y)*(y-z)*(z-x) := by
  unfold orient
  linear_combination -(x*y+x*z+y*z)*h.sum + 3*h.prod

theorem simple (h : Triple x y z) :
    orient x y z = -1-x-(3*x^2-1)*y := by
  have t : y*z=x^2-1 := by linear_combination h.pairs - x*h.sum
  have s : z^2=1+x*y := by linear_combination z*h.sum - h.pairs
  unfold orient
  linear_combination -y*t - x*s

theorem rotateRoots (h : Triple x y z) : Triple y z x := by
  exact ⟨by linear_combination h.sum, by linear_combination h.pairs,
    by linear_combination h.prod⟩

theorem reduceRoots {F : Type} [Field F] (f : R →+* F) (h : Triple x y z) :
    Triple (f x) (f y) (f z) := by
  exact ⟨by simpa using congrArg f h.sum, by simpa using congrArg f h.pairs,
    by simpa using congrArg f h.prod⟩

theorem reduceOrient {F : Type} [Field F] (f : R →+* F) :
    f (orient x y z) = orient (f x) (f y) (f z) := by simp [orient]

section Two
variable {F : Type} [Field F] [CharP F 2]

theorem atTwo {a b c : F} (h : Triple a b c) (hw : orient a b c = 0) :
    a^2 ≠ a ∧ a^2 ≠ b := by
  have ha := h.roots.1
  constructor
  · intro e
    apply one_ne_zero (α := F)
    rw [pow_succ, e, ← pow_two, e] at ha
    linear_combination -ha
  · intro e
    apply one_ne_zero (α := F)
    rw [simple h, ← e] at hw
    have htwo : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
    linear_combination -hw - 3*a*ha - (2*a+a^2)*htwo

variable [IsDomain R] (i : R →+* F) (σ : R →+* R)

theorem calibrated (h : Triple x y z) (hw : i (orient x y z) = 0)
    (fr : ∀ t, i (σ t) = i t ^ 2) : σ x = z := by
  have hroot := congrArg σ h.roots.1
  rw [map_pow,map_add,map_one] at hroot
  have t := h.factor (σ x)
  rw [hroot] at t
  have zero : (σ x-x)*(σ x-y)*(σ x-z) = 0 := by linear_combination t
  simp only [mul_eq_zero,sub_eq_zero] at zero
  rw [reduceOrient] at hw
  obtain ⟨hn,hr⟩ := atTwo (reduceRoots i h) hw
  rcases zero with (e|e)|e
  · exact (hn ((fr x).symm.trans (congrArg i e))).elim
  · exact (hr ((fr x).symm.trans (congrArg i e))).elim
  · exact e

end Two

variable {F L : Type} [Field F] [CharP F 2] [Field L]
variable [IsDomain R] {p : ℕ} (i : R →+* F) (j : R →+* L) (σ : R →+* R)

/-- Only the inverse action modulo the second prime is required. -/
theorem residue_direction (hp : 0 < p) (h : Triple x y z)
    (hw : i (orient x y z) = 0) (fr : ∀ t, i (σ t) = i t ^ 2)
    (inv : ∀ t, j (σ t) ^ p = j t) :
    (delta p : L) = 1 - 2 * j (orient x y z) := by
  have ex := calibrated i σ h hw fr
  have ey := calibrated i σ (rotateRoots h) (by rw [cyclic]; exact hw) fr
  have ez := calibrated i σ (rotateRoots (rotateRoots h)) (by rw [cyclic,cyclic]; exact hw) fr
  have hx := inv y
  have hy := inv z
  have hz := inv x
  rw [ey] at hx
  rw [ez] at hy
  rw [ex] at hz
  have hj := reduceRoots j h
  rw [difference hj p hp,hx,hy,hz,reduceOrient]
  linear_combination ordered hj

/-- If (2a + wb) is the product of I and the selected prime,
    the two arithmetic Frobenius actions are inverse. -/
theorem congruence [CharP L p] [Fact p.Prime] (a b : ℤ)
    (h : Triple x y z) (hw : i (orient x y z) = 0)
    (hv : j (2*(a:R) + orient x y z * (b:R)) = 0)
    (fr : ∀ t, i (σ t) = i t ^ 2) (inv : ∀ t, j (σ t) ^ p = j t) :
    (delta p : ZMod p) * b = 4 * a + b := by
  let f := ZMod.castHom (dvd_refl p) L
  apply f.injective
  simp only [map_mul, map_intCast, map_add, map_ofNat]
  rw [residue_direction i j σ (Fact.out : p.Prime).pos h hw fr inv]
  rw [map_add, map_mul, map_ofNat, map_intCast, map_mul, map_intCast] at hv
  linear_combination -2*hv

#print axioms atTwo
#print axioms calibrated
#print axioms residue_direction
#print axioms congruence

end OrbWinding
