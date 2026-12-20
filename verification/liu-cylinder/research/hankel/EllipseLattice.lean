import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The two reduced discriminant -23 forms. At an even level the lattice of each
ellipse is the union of two index-two images. The common part is a dilation.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open Set

abbrev Grid := ℤ × ℤ
def A (v : Grid) := v.1^2 + v.1*v.2 + 6*v.2^2
def B (v : Grid) := 2*v.1^2 + v.1*v.2 + 3*v.2^2
def shell (Q : Grid → ℤ) (n : ℤ) := {v | Q v = n}
def inner (Q : Grid → ℤ) (n : ℤ) := {v | Q v = 2*n ∧ 2 ∣ v.1 ∧ 2 ∣ v.2}
def L (v : Grid) : Grid := (2*v.1,v.2)
def R (v : Grid) : Grid := (-2*v.1-v.2,v.2)
def V (v : Grid) : Grid := (v.1,2*v.2)
def U (v : Grid) : Grid := (v.1-v.2,-v.1-v.2)
def D (v : Grid) : Grid := (2*v.1,2*v.2)

theorem AL (p : Grid) : A (L p) = 2 * B p := by simp [A,B,L];ring
theorem AR (p : Grid) : A (R p) = 2 * B p := by simp [A,B,R];ring
theorem BV (p : Grid) : B (V p) = 2 * A p := by simp [A,B,V];ring
theorem BU (p : Grid) : B (U p) = 2 * B p := by simp [U,B];ring
theorem AD (p : Grid) : A (D p) = 4 * A p := by simp [A,D];ring
theorem BD (p : Grid) : B (D p) = 4 * B p := by simp [B,D];ring

theorem injL : Function.Injective L := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [L] at h ⊢
  omega
theorem injR : Function.Injective R := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [R] at h ⊢
  omega
theorem injV : Function.Injective V := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [V] at h ⊢
  omega
theorem injU : Function.Injective U := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [U] at h ⊢
  omega
theorem injD : Function.Injective D := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [D] at h ⊢
  omega

theorem finite_shell {Q : Grid → ℤ}
    (hq : ∀ x y : ℤ, x^2+y^2 ≤ 2*Q (x,y)) (n : ℤ) : (shell Q n).Finite := by
  apply ((finite_Icc (-2*n) (2*n)).prod (finite_Icc (-2*n) (2*n))).subset
  rintro ⟨x,y⟩ (e : Q (x,y) = n)
  have h := hq x y
  rw [e] at h
  have hx : x^2 ≤ 2*n := by linarith [sq_nonneg y]
  have hy : y^2 ≤ 2*n := by linarith [sq_nonneg x]
  change (-2*n ≤ x ∧ x ≤ 2*n) ∧ -2*n ≤ y ∧ y ≤ 2*n
  have f (u : ℤ) (hu : u^2 ≤ 2*n) : -2*n ≤ u ∧ u ≤ 2*n := by
    rcases le_or_gt 0 u with h0|h0
    · have : 0 ≤ u*(u-1) := by
        by_cases e : u = 0
        · simp [e]
        exact mul_nonneg h0 (by omega)
      constructor <;> nlinarith
    · have : 0 ≤ (-u)*(-u-1) := mul_nonneg (by omega) (by omega)
      constructor <;> nlinarith
  exact ⟨f x hx,f y hy⟩

theorem finA (n : ℤ) : (shell A n).Finite := by
  apply finite_shell
  intro x y
  simp only [A]
  nlinarith [sq_nonneg (x+y),sq_nonneg y]

theorem finB (n : ℤ) : (shell B n).Finite := by
  apply finite_shell
  intro x y
  simp only [B]
  nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem leftA (v : Grid) (n : ℤ) :
    v ∈ L '' shell B n ↔ A v = 2*n ∧ 2 ∣ v.1 := by
  constructor
  · rintro ⟨p,(e : B p = n),rfl⟩
    exact ⟨by rw [AL,e],⟨p.1,rfl⟩⟩
  · rintro ⟨he,⟨x,hx⟩⟩
    have h : L (x,v.2) = v := Prod.ext hx.symm rfl
    refine ⟨(x,v.2),?_,h⟩
    change B (x,v.2) = n
    have hh := AL (x,v.2)
    rw [h,he] at hh
    omega

theorem rightA (v : Grid) (n : ℤ) :
    v ∈ R '' shell B n ↔ A v = 2*n ∧ 2 ∣ v.1 + v.2 := by
  constructor
  · rintro ⟨p,(e : B p = n),rfl⟩
    exact ⟨by rw [AR,e],⟨-p.1,by simp [R]⟩⟩
  · rintro ⟨he,⟨x,hx⟩⟩
    have h : R (-x,v.2) = v := Prod.ext (by simp only [R]; omega) rfl
    refine ⟨(-x,v.2),?_,h⟩
    change B (-x,v.2) = n
    have hh := AR (-x,v.2)
    rw [h,he] at hh
    omega

theorem leftB (v : Grid) (n : ℤ) :
    v ∈ V '' shell A n ↔ B v = 2*n ∧ 2 ∣ v.2 := by
  constructor
  · rintro ⟨p,(e : A p = n),rfl⟩
    exact ⟨by rw [BV,e],⟨p.2,rfl⟩⟩
  · rintro ⟨he,⟨y,hy⟩⟩
    have h : V (v.1,y) = v := Prod.ext rfl hy.symm
    refine ⟨(v.1,y),?_,h⟩
    change A (v.1,y) = n
    have hh := BV (v.1,y)
    rw [h,he] at hh
    omega

theorem rightB (v : Grid) (n : ℤ) :
    v ∈ U '' shell B n ↔ B v = 2*n ∧ 2 ∣ v.1 + v.2 := by
  constructor
  · rintro ⟨p,(e : B p = n),rfl⟩
    exact ⟨by rw [BU,e],⟨-p.2,by simp [U];ring⟩⟩
  · rintro ⟨he,⟨y,hy⟩⟩
    have h : U (v.1-y,-y) = v := by
      apply Prod.ext <;> simp only [U] <;> omega
    refine ⟨(v.1-y,-y),?_,h⟩
    change B (v.1-y,-y) = n
    have hh := BU (v.1-y,-y)
    rw [h,he] at hh
    omega

private theorem two_mul {a b : ℤ} (h : 2 ∣ a*b) : 2 ∣ a ∨ 2 ∣ b := by
  by_contra h'
  have ha : a % 2 = 1 := by omega
  have hb : b % 2 = 1 := by omega
  have he := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod,ha,hb] at he
  contradiction

theorem coverA (n : ℤ) : (L '' shell B n) ∪ (R '' shell B n) = shell A (2*n) := by
  ext v
  rw [mem_union,leftA,rightA]
  change _ ↔ A v = 2*n
  refine ⟨by tauto,fun h => ?_⟩
  have hd : (2:ℤ) ∣ v.1*(v.1+v.2) := by
    refine ⟨n-3*v.2^2,?_⟩
    unfold A at h
    linear_combination h
  exact (two_mul hd).imp (And.intro h) (And.intro h)

theorem coverB (n : ℤ) : (V '' shell A n) ∪ (U '' shell B n) = shell B (2*n) := by
  ext v
  rw [mem_union,leftB,rightB]
  change _ ↔ B v = 2*n
  refine ⟨by tauto,fun h => ?_⟩
  have hd : (2:ℤ) ∣ v.2*(v.1+v.2) := by
    refine ⟨n-v.1^2-v.2^2,?_⟩
    unfold B at h
    linear_combination h
  exact (two_mul hd).imp (And.intro h) (And.intro h)

theorem overlapA (n : ℤ) : (L '' shell B n) ∩ (R '' shell B n) = inner A n := by
  ext v
  rw [mem_inter_iff,leftA,rightA]
  simp only [inner,mem_ofPred_eq]
  omega

theorem overlapB (n : ℤ) : (V '' shell A n) ∩ (U '' shell B n) = inner B n := by
  ext v
  rw [mem_inter_iff,leftB,rightB]
  simp only [inner,mem_ofPred_eq]
  omega

#print axioms coverA
#print axioms coverB
#print axioms overlapA
#print axioms overlapB
end FieldTarget.CylinderThesis.Ellipse
