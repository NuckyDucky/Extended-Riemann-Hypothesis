import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The six directed root differences of x³ - x - 1. One sextic root
specifies an ordered triple. Only characteristic 2, 3 and 23 have
been excluded. No density or analytic input occurs.
-/
namespace FieldTarget.CylinderThesis.Differences
variable {K : Type*} [Field K]

def cubic (x : K) := x^3 - x - 1
def sextic (t : K) := (t^3 - 3*t)^2 + 23
def third (t : K) := 3 / (1-t^2)
def left (t : K) := (-third t + t)/2
def right (t : K) := (-third t - t)/2

def triple (a b c : K) : Prop :=
  cubic a = 0 ∧ cubic b = 0 ∧ cubic c = 0 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a

def vieta (a b c : K) : Prop := a+b+c = 0 ∧ a*b+b*c+c*a = -1 ∧ a*b*c = 1

private theorem quadratic {a b : K} (ha : cubic a = 0) (hb : cubic b = 0) (h : a ≠ b) :
    a^2+a*b+b^2 = 1 := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2-1)=0 by
    unfold cubic at ha hb
    linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr h)

theorem coeffs {a b c : K} (h : triple a b c) : vieta a b c := by
  obtain ⟨ha,hb,hc,hab,hbc,hca⟩ := h
  have h₁ := quadratic ha hb hab
  have h₂ := quadratic ha hc hca.symm
  have he := (mul_eq_zero.mp (show (b-c)*(a+b+c)=0 by
    linear_combination h₁ - h₂)).resolve_left (sub_ne_zero.mpr hbc)
  have hf : a*b + b*c + c*a = -1 := by linear_combination (a+b)*he - h₁
  refine ⟨he,hf,?_⟩
  unfold cubic at hc
  linear_combination c*hf - c^2*he + hc

theorem cycle {a b c : K} (h : vieta a b c) : vieta b c a := by
  obtain ⟨he,hf,hg⟩ := h
  constructor
  · linear_combination he
  constructor
  · linear_combination hf
  · linear_combination hg

theorem point {a b c : K} (h : vieta a b c) : cubic c = 0 := by
  obtain ⟨he,hf,hg⟩ := h
  unfold cubic
  linear_combination c^2*he - c*hf + hg

theorem distance {a b c : K} (h : vieta a b c) : (a-b)^2 = 4-3*c^2 := by
  obtain ⟨he,hf,_⟩ := h
  linear_combination (a+b+3*c)*he - 4*hf

theorem difference {a b c : K} (h : vieta a b c) : sextic (a-b) = 0 := by
  have hc := point h
  unfold cubic at hc
  rw [show sextic (a-b) = (a-b)^2*((a-b)^2-3)^2+23 by unfold sextic; ring,
    distance h]
  linear_combination -27*(c^3-c+1)*hc

theorem distinct (h23 : (23:K) ≠ 0) {a b c : K} (h : vieta a b c) : a ≠ b := by
  rintro rfl
  have he := difference h
  simp [sextic] at he
  exact h23 he

theorem roots (h23 : (23:K) ≠ 0) {a b c : K} (h : vieta a b c) : triple a b c :=
  ⟨point (cycle h),point (cycle (cycle h)),point h,
    distinct h23 h,distinct h23 (cycle h),distinct h23 (cycle (cycle h))⟩

theorem denominator (h3 : (3:K) ≠ 0) {t : K} (ht : sextic t = 0) : 1-t^2 ≠ 0 := by
  have hp : (4-t^2)*(1-t^2)^2 = (3:K)^3 := by
    unfold sextic at ht
    linear_combination -ht
  intro h
  rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero] at hp
  exact pow_ne_zero 3 h3 hp.symm

theorem reconstruct (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) {t : K} (ht : sextic t = 0) :
    vieta (left t) (right t) (third t) ∧ left t - right t = t := by
  have hd := denominator h3 ht
  have he : third t * (1-t^2) = 3 := div_mul_cancel₀ _ hd
  have hf : 3 * third t ^ 2 = 4-t^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    unfold sextic at ht
    linear_combination 3 * (third t * (1-t^2)+3) * he + ht
  have hc : (third t)^3 - third t = 1 := by
    apply mul_left_cancel₀ h3
    linear_combination (third t)*hf + he
  unfold left right
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination -hf
  · field_simp
    linear_combination 4*hc - third t*hf
  · field_simp
    ring

theorem recover (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) {a b c : K} (h : triple a b c) :
    left (a-b) = a ∧ right (a-b) = b ∧ third (a-b) = c := by
  have hv := coeffs h
  have hc : third (a-b) = c := by
    apply (div_eq_iff (denominator h3 (difference hv))).mpr
    rw [distance hv]
    have h₀ := point hv
    unfold cubic at h₀
    linear_combination -3*h₀
  unfold left right
  rw [hc]
  refine ⟨?_,?_,rfl⟩
  · exact (div_eq_iff h2).mpr (by linear_combination -hv.1)
  · exact (div_eq_iff h2).mpr (by linear_combination -hv.1)

theorem one_root (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h23 : (23:K) ≠ 0) :
    (∃ t : K, sextic t = 0) ↔ ∃ a b c : K, triple a b c := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,_,_,roots h23 (reconstruct h2 h3 ht).1⟩
  · rintro ⟨a,b,c,h⟩
    exact ⟨_,difference (coeffs h)⟩

private theorem cast_pos {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (h : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro he
  have h₀ := ZMod.val_natCast_of_lt h
  rw [he,ZMod.val_zero] at h₀
  omega

theorem prime (p : ℕ) [Fact p.Prime] (hp : 23 < p) :
    (∃ t : ZMod p, sextic t = 0) ↔ ∃ a b c : ZMod p, triple a b c := by
  apply one_root
  · simpa using cast_pos (n:=2) (p:=p) (by decide) (by omega)
  · simpa using cast_pos (n:=3) (p:=p) (by decide) (by omega)
  · simpa using cast_pos (n:=23) (p:=p) (by decide) hp

#print axioms difference
#print axioms reconstruct
#print axioms recover
#print axioms prime
end FieldTarget.CylinderThesis.Differences
