import HelixMinimum

/-!
Positive lattice levels have even mass. Conversely every positive even
residual mass is available away from a prescribed finite set of axes.
The final calculation separates all ordered factorizations of 54.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Set

theorem even_mass {n : ℤ} (hn : n ≠ 0) : ∃ u : ℕ, mass n = 2*(u:ℤ) := by
  let s : Set Grid := {v | A v = n ∧ (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2))}
  let f : Grid → Grid := fun v => (-v.1,-v.2)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [f] using h
  have hf : ∀ v, A (f v) = A v := by intro v; simp [f,A]
  have hs : s.Finite := (finA n).subset (fun _ h => h.1)
  have hd : Disjoint s (f '' s) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨v,hv,rfl⟩
    have h₁ := h.2
    have h₂ := hv.2
    simp only [f] at h₁
    omega
  have he : shell A n = s ∪ (f '' s) := by
    ext v
    constructor
    · intro h
      change A v = n at h
      by_cases hp : 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)
      · exact Or.inl ⟨h,hp⟩
      have hz : ¬ (v.1 = 0 ∧ v.2 = 0) := by
        rintro ⟨h₁,h₂⟩
        exact hn (h.symm.trans (by simp [A,h₁,h₂]))
      refine Or.inr ⟨f v,⟨(hf v).trans h,?_⟩,?_⟩
      · simp only [f]
        omega
      · simp [f]
    · rintro (h|⟨w,hw,rfl⟩)
      · exact h.1
      · exact (hf w).trans hw.1
  refine ⟨s.ncard + (shell B n).ncard,?_⟩
  rw [mass,reps,reps,he,Set.ncard_union_eq hd hs (hs.image f),Set.ncard_image_of_injective _ hi]
  push_cast
  ring

theorem every_even {ps : List ℕ} (hi : independent ps) (u : ℕ) (hu : 0 < u) :
    ∃ m : ℤ, 0 < m ∧ free ps m ∧ mass m = 2*(u:ℤ) := by
  obtain ⟨q,hq,ha,hb⟩ := unbounded_turns ps.prod
  have h := Nat.prime_iff_prime_int.mp ha
  refine ⟨(q:ℤ)^(u-1),pow_pos (by exact_mod_cast ha.pos) _,?_,?_⟩
  · intro p hp hd
    have hw := (member hi hp).1
    have hv := (Nat.prime_iff_prime_int.mp hw).dvd_of_dvd_pow hd
    have he := ((Nat.dvd_prime ha).mp (by exact_mod_cast hv : p ∣ q)).resolve_left hw.ne_one
    have := Nat.le_of_dvd (product_pos hi) (List.dvd_prod hp)
    omega
  · have he := mass_ray h.ne_zero hb h.not_dvd_one (u-1)
    have hx : mass 1 = 2 := by norm_num [mass,shell_one.1,shell_one.2]
    rw [mul_one,hx] at he
    omega

namespace Cube

abbrev Row := ℕ × ℕ × ℕ × ℕ

def divisors (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter (fun a => decide (0 < a ∧ a ∣ n))

def rows (n : ℕ) : List Row := (divisors n).flatMap fun x =>
  (divisors (n/x)).flatMap fun y => (divisors (n/x/y)).map fun z =>
    (x,y,z,n/x/y/z)

theorem divisor_mem {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a ∈ divisors (a*b) := by
  have he := Nat.le_mul_of_pos_right a hb
  simp [divisors,ha,Nat.lt_succ_of_le he]

theorem row_mem {x y z u n : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (h : x*y*z*u = n) : (x,y,z,u) ∈ rows n := by
  subst n
  rw [mul_assoc,mul_assoc]
  apply List.mem_flatMap.mpr
  refine ⟨x,divisor_mem hx (by positivity),?_⟩
  rw [Nat.mul_div_cancel_left _ hx]
  apply List.mem_flatMap.mpr
  refine ⟨y,divisor_mem hy (by positivity),?_⟩
  rw [Nat.mul_div_cancel_left _ hy]
  apply List.mem_map.mpr
  exact ⟨z,divisor_mem hz hu,by rw [Nat.mul_div_cancel_left _ hz]⟩

def tag (r : Row) : ℤ :=
  let (x,y,z,u) := r
  57 * ((2:ℤ)*u*(x+3)*(y+1)*z-108) - 23 * ((2:ℤ)*u*(x+1)*y*(z+1)-108)

theorem row_count : (rows 54).length = 80 := by decide +kernel

theorem separated : ((rows 54).map tag).Nodup := by decide +kernel

theorem unique {r s : Row} (hr : r ∈ rows 54) (hs : s ∈ rows 54)
    (he : tag r = tag s) : r = s :=
  List.inj_on_of_nodup_map separated hr hs he

theorem example_8328 {r : Row} (hr : r ∈ rows 54) (h : tag r = 8328) :
    r = (3,3,3,2) :=
  unique hr (row_mem (by decide) (by decide) (by decide) (by decide) (by decide))
    (h.trans (by decide))

#print axioms even_mass
#print axioms every_even
#print axioms row_mem
#print axioms row_count
#print axioms separated
#print axioms example_8328
end Cube
end FieldTarget.CylinderThesis.Ellipse.Corners
