import EllipseCycle
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Prime.Int

/-!
At an anisotropic prime the whole shell comes from the scalar overlap.
At 23, multiplication by √(-23) on each of the two lattices is surjective
onto the next shell. This includes every positive power of 23.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open Set

def Inert (p : ℤ) := ∀ t : ℤ, ¬p ∣ t^2 + 23

theorem anisotropic {p : ℤ} (hp : Prime p) (hi : Inert p) {x y : ℤ}
    (h : p ∣ x^2 + 23*y^2) : p ∣ x ∧ p ∣ y := by
  have hy : p ∣ y := by
    by_contra hny
    obtain ⟨a,b,he⟩ := hp.coprime_iff_not_dvd.mpr hny
    apply hi (x*b)
    rw [show (x*b)^2 + 23 = b^2*(x^2+23*y^2) + p*(23*a*(1+b*y)) by
      linear_combination (-23*(1+b*y))*he]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  have hx := dvd_sub h (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) 23)
  rw [add_sub_cancel_right] at hx
  exact ⟨hp.dvd_of_dvd_pow hx,hy⟩

theorem inert_grid {p : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (hi : Inert p)
    {x y : ℤ} (h : p ∣ A (x,y) ∨ p ∣ B (x,y)) : p ∣ x ∧ p ∣ y := by
  rcases h with ha|hb
  · have hq : p ∣ (2*x+y)^2 + 23*y^2 := by
      rw [show (2*x+y)^2 + 23*y^2 = 4*A (x,y) by simp only [A]; ring]
      exact dvd_mul_of_dvd_right ha _
    obtain ⟨hu,hy⟩ := anisotropic hp hi hq
    have hx := dvd_sub hu hy
    rw [add_sub_cancel_right] at hx
    exact ⟨(hp.dvd_or_dvd hx).resolve_left h2,hy⟩
  · have hq : p ∣ (4*x+y)^2 + 23*y^2 := by
      rw [show (4*x+y)^2 + 23*y^2 = 8*B (x,y) by simp only [B]; ring]
      exact dvd_mul_of_dvd_right hb _
    obtain ⟨hu,hy⟩ := anisotropic hp hi hq
    have hx := dvd_sub hu hy
    rw [add_sub_cancel_right] at hx
    have h4 : ¬p ∣ 4 := fun hh => h2 (hp.dvd_of_dvd_pow (n:=2) hh)
    exact ⟨(hp.dvd_or_dvd hx).resolve_left h4,hy⟩

theorem inert_counts {p : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (hi : Inert p) (n : ℤ) :
    reps A (p*n) = (common p A n).ncard ∧ reps B (p*n) = (common p B n).ncard := by
  have hA : shell A (p*n) = common p A n := by
    ext v
    change A v = p*n ↔ A v = p*n ∧ p ∣ v.1 ∧ p ∣ v.2
    exact ⟨fun h => ⟨h,inert_grid hp h2 hi (Or.inl ⟨n,h⟩)⟩,And.left⟩
  have hB : shell B (p*n) = common p B n := by
    ext v
    change B v = p*n ↔ B v = p*n ∧ p ∣ v.1 ∧ p ∣ v.2
    exact ⟨fun h => ⟨h,inert_grid hp h2 hi (Or.inr ⟨n,h⟩)⟩,And.left⟩
  simp only [reps,hA,hB,and_self]

def rootA (v : Grid) : Grid := (-v.1-12*v.2,2*v.1+v.2)
def rootB (v : Grid) : Grid := (-v.1-6*v.2,4*v.1+v.2)
theorem normA23 (v : Grid) : A (rootA v) = 23*A v := by simp only [rootA,A]; ring
theorem normB23 (v : Grid) : B (rootB v) = 23*B v := by simp only [rootB,B]; ring
theorem inj_rootA : Function.Injective rootA := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [rootA] at h ⊢
  omega
theorem inj_rootB : Function.Injective rootB := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [rootB] at h ⊢
  omega

theorem prime23 : Prime (23:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23)

theorem imageA23 (n : ℤ) : rootA '' shell A n = shell A (23*n) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨v,(e : A v = n),he⟩
    change A (x,y) = 23*n
    rw [← he,normA23,e]
  · intro he
    change A (x,y) = 23*n at he
    have hd : (23:ℤ) ∣ (2*x+y)^2 := by
      refine ⟨4*n-y^2,?_⟩
      simp only [A] at he
      linear_combination 4*he
    obtain ⟨t,ht⟩ := prime23.dvd_of_dvd_pow hd
    have hf : rootA (12*t-x,-t) = (x,y) := by
      apply Prod.ext <;> simp only [rootA] <;> omega
    refine ⟨_,?_,hf⟩
    have hz := normA23 (12*t-x,-t)
    rw [hf,he] at hz
    exact (mul_left_cancel₀ prime23.ne_zero hz).symm

theorem imageB23 (n : ℤ) : rootB '' shell B n = shell B (23*n) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨v,(e : B v = n),he⟩
    change B (x,y) = 23*n
    rw [← he,normB23,e]
  · intro he
    change B (x,y) = 23*n at he
    have hd : (23:ℤ) ∣ (4*x+y)^2 := by
      refine ⟨8*n-y^2,?_⟩
      simp only [B] at he
      linear_combination 8*he
    obtain ⟨t,ht⟩ := prime23.dvd_of_dvd_pow hd
    have hf : rootB (6*t-x,-t) = (x,y) := by
      apply Prod.ext <;> simp only [rootB] <;> omega
    refine ⟨_,?_,hf⟩
    have hz := normB23 (6*t-x,-t)
    rw [hf,he] at hz
    exact (mul_left_cancel₀ prime23.ne_zero hz).symm

theorem counts23 (n : ℤ) :
    reps A (23*n) = reps A n ∧ reps B (23*n) = reps B n := by
  rw [reps,reps,reps,reps,←imageA23,←imageB23,ncard_image_of_injective _ inj_rootA,
    ncard_image_of_injective _ inj_rootB]
  exact ⟨rfl,rfl⟩

theorem shell_one : reps A 1 = 2 ∧ reps B 1 = 0 := by
  have hA : shell A 1 = {((1:ℤ),(0:ℤ)),(-1,0)} := by
    ext ⟨x,y⟩
    simp only [shell,mem_ofPred_eq,A,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
    constructor
    · intro h
      have hy : y^2 ≤ 0 := by nlinarith [sq_nonneg (2*x+y)]
      have hy' : y = 0 := by nlinarith
      rw [hy'] at h
      have hx : (x-1)*(x+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hx with he | he <;> omega
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  have hB : shell B 1 = ∅ := by
    ext ⟨x,y⟩
    simp only [shell,mem_ofPred_eq,B,mem_empty_iff_false,iff_false]
    intro h
    have hy : y^2 ≤ 0 := by nlinarith [sq_nonneg (4*x+y)]
    have hy' : y = 0 := by nlinarith
    rw [hy'] at h
    simp at h
    omega
  simp [reps,hA,hB]

#print axioms inert_counts
#print axioms counts23
#print axioms shell_one
end FieldTarget.CylinderThesis.Ellipse
