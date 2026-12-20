import EllipsePrimeLaw
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Basic.Real.Basic

/-!
The two multiplicative readings from the discriminant −23 ellipses.
The convention is full signed representation counts, divided by two.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
namespace Product

def raw (c : Bool) (m : ℤ) : ℤ := if c then diff m else mass m

theorem initial (c : Bool) : raw c 1 = 2 := by
  cases c <;> simp [raw,one_read.1,one_read.2]

theorem ramified (c : Bool) (j : ℕ) (m : ℤ) :
    raw c (23^j*m) = raw c m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact Eq.trans (by simp only [raw,mass,diff,(counts23 (23^j*m)).1,
      (counts23 (23^j*m)).2] : raw c (23*(23^j*m)) = raw c (23^j*m)) ih

theorem scale (c : Bool) {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (j : ℕ) :
    2 * raw c ((p:ℤ)^j*m) = raw c ((p:ℤ)^j) * raw c m := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  by_cases h23 : p = 23
  · subst p
    norm_num only [Nat.cast_ofNat]
    rw [ramified,show raw c (23^j) = 2 from by simpa [initial] using ramified c j 1]
  have hd : ¬ (p:ℤ) ∣ 23 := by
    intro h
    have h' : p ∣ 23 := by exact_mod_cast h
    exact h23 ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp h' |>.resolve_left hp.ne_one)
  obtain ⟨g,hg⟩ := exists_rule hp' (by exact_mod_cast hp.pos) hd
  have h := rays hp'.ne_zero hg (mt Int.natCast_dvd_natCast.mp hm) j
  have h' := rays_one hp' hg j
  cases c
  · simp only [raw,Bool.false_eq_true,ite_false,h.2,h'.2,mul_assoc]
  · simp only [raw,ite_true,h.1,h'.1,mul_assoc]

def coeff (c : Bool) : ArithmeticFunction ℝ :=
  ⟨fun m => if m = 0 then 0 else (raw c m : ℝ) / 2, by simp⟩

theorem coeff_at (c : Bool) {m : ℕ} (hm : m ≠ 0) :
    coeff c m = (raw c m : ℝ) / 2 := ite_eq_right hm

theorem coeff_unit (c : Bool) : coeff c 1 = 1 := by
  norm_num [coeff_at c one_ne_zero,initial]

theorem coeff_power (c : Bool) {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (j : ℕ) :
    coeff c (p^j*m) = coeff c (p^j) * coeff c m := by
  have hm' : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have hj := pow_ne_zero j hp.ne_zero
  rw [coeff_at c (mul_ne_zero hj hm'),coeff_at c hj,coeff_at c hm',Nat.cast_mul,Nat.cast_pow]
  have h : 2 * (raw c ((p:ℤ)^j*m) : ℝ) = raw c ((p:ℤ)^j) * (raw c m : ℝ) := by
    exact_mod_cast scale c hp hm j
  linarith only [h]

theorem multiplicative (c : Bool) : (coeff c).IsMultiplicative := by
  refine ⟨coeff_unit c,?_⟩
  intro a
  induction a using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [coeff_unit]
  | prime_pow p j hp hj =>
    intro m h
    have hc : p.Coprime m := h.of_dvd_left (dvd_pow_self p hj.ne')
    exact coeff_power c hp (hp.coprime_iff_not_dvd.mp hc) j
  | coprime a b _ _ hab ia ib =>
    intro m hm
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp hm
    rw [mul_assoc,ia (Nat.coprime_mul_iff_right.mpr ⟨hab,ha⟩),ia hab,ib hb,mul_assoc]

theorem same_forms {b k : ℕ} (hb : b ≠ 0) (hk : k ≠ 0) :
    4 * (coeff false b * coeff false k + 2 * coeff true b * coeff true k) =
      3 * ((reps A b : ℝ) * reps A k + 2 * (reps B b : ℝ) * reps B k) := by
  simp only [coeff_at _ hb,coeff_at _ hk,raw,Bool.false_eq_true,ite_false,ite_true,mass,diff]
  push_cast
  ring

theorem principal {p : ℕ} (hp : p ≠ 0) :
    coeff false p + 2 * coeff true p = 3 / 2 * (reps A p : ℝ) := by
  simp only [coeff_at _ hp,raw,Bool.false_eq_true,ite_false,ite_true,mass,diff]
  push_cast
  ring

#print axioms ramified
#print axioms scale
#print axioms multiplicative
#print axioms same_forms
#print axioms principal
end Product
end FieldTarget.CylinderThesis.Ellipse
