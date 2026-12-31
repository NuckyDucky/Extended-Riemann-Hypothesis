import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace SuperZeta.Hasse

def quartic {R : Type*} [CommRing R] (x v : R) : R :=
  961000*x^4-1039740*x^3*v-1810543*x^2*v^2+644010*x*v^3+1813853*v^4

end SuperZeta.Hasse
namespace PrimeOrb.QuarticLift31
open SuperZeta.Hasse

def remQ {R : Type*} [CommRing R] (t : R) : R :=
  (127+1901*t+23*310*t^2)^2+(526+7074*t+23*930*t^2)^2

theorem expansion (t : ℤ) :
    quartic (4+23*t) 1=23^2*remQ t := by
  unfold quartic remQ
  ring

lemma base : ∀ a : ZMod 23, quartic a 1=0 ↔ a=4 := by decide
lemma residual : ∀ a : ZMod 23, remQ a ≠ 0 := by decide

lemma red (a : ℤ) : 23 ∣ a ↔ (a:ZMod 23)=0 := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 23).symm

lemma base_int (x : ℤ) : 23 ∣ quartic x 1 ↔ 23 ∣ x-4 := by
  rw [red,red]
  unfold quartic
  push_cast
  rw [sub_eq_zero]
  exact base _

lemma residual_int (t : ℤ) : ¬23 ∣ remQ t := by
  rw [red]
  unfold remQ
  push_cast
  exact residual _

theorem lift (x : ℤ) :
    (23 ∣ quartic x 1 ↔ 23 ∣ x-4) ∧
    (23^2 ∣ quartic x 1 ↔ 23 ∣ x-4) ∧
    ¬23^3 ∣ quartic x 1 := by
  refine ⟨base_int x,?_,?_⟩
  · constructor
    · intro h
      exact (base_int x).mp (dvd_trans (by norm_num : (23:ℤ) ∣ 23^2) h)
    · rintro ⟨t,ht⟩
      rw [show x=4+23*t by rw [← ht]; ring,expansion]
      exact dvd_mul_right _ _
  · intro h
    obtain ⟨t,ht⟩ := (base_int x).mp (dvd_trans (by norm_num : (23:ℤ) ∣ 23^3) h)
    rw [show x=4+23*t by rw [← ht]; ring,expansion,show (23:ℤ)^3=23^2*23 by ring] at h
    obtain ⟨u,hu⟩ := h
    rw [mul_assoc] at hu
    exact residual_int t ⟨u,mul_left_cancel₀ (by norm_num : (23:ℤ)^2 ≠ 0) hu⟩

theorem mod529 (x : ZMod 529) :
    quartic x 1 = 0 ↔ ZMod.castHom (by decide : 23 ∣ 529) (ZMod 23) x = 4 := by
  let π := ZMod.castHom (by decide : 23 ∣ 529) (ZMod 23)
  have h := (lift (x.val:ℤ)).2.1
  rw [red ((x.val:ℤ)-4),show (23:ℤ)^2=((529:ℕ):ℤ) by norm_num,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have e : (x.val:ZMod 23) = π x := by
    exact (map_natCast π x.val).symm.trans (congrArg π (ZMod.natCast_zmod_val x))
  unfold quartic at h
  push_cast at h
  rw [ZMod.natCast_zmod_val,e,sub_eq_zero] at h
  exact h

#print axioms expansion
#print axioms residual_int
#print axioms lift
#print axioms mod529

end PrimeOrb.QuarticLift31
