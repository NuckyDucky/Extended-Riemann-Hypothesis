import Double31
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Extracting the marked primes by a Boolean convolution

The marks can be any collection of rational primes with positive mass.
Count exponents, including those of repeated primes. The proof only
factors off a marked prime when the residual cofactor has no marks.
-/
noncomputable section
namespace E31.Exclusive
open ArithmeticFunction Finset

variable (R : ℕ → Prop) [DecidablePred R]

def hits (n : ℕ) : ℕ :=
  n.factorization.sum (fun p k => if R p then k else 0)

def marker : ArithmeticFunction ℝ :=
  ⟨fun p => if p.Prime ∧ R p then 1 else 0, by simp [Nat.not_prime_zero]⟩

theorem marker_apply (p : ℕ) : marker R p = if p.Prime ∧ R p then 1 else 0 := rfl

theorem hits_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    hits R (x*y) = hits R x + hits R y := by
  rw [hits, Nat.factorization_mul hx hy, Finsupp.sum_add_index']
  · rfl
  · intro p; simp
  intro p i j
  split <;> simp

theorem hits_prime {p : ℕ} (hp : p.Prime) (hr : R p) : hits R p = 1 := by
  rw [hits, hp.factorization, Finsupp.sum_single_index]
  · simp [hr]
  · simp

theorem hits_zero_iff {n : ℕ} (hn : n ≠ 0) :
    hits R n = 0 ↔ ∀ p : ℕ, p.Prime → R p → ¬p ∣ n := by
  constructor
  · intro hz p hp hr hd
    obtain ⟨y,hy⟩ := hd
    rw [hy] at hz hn
    rw [hits_mul R hp.ne_zero (right_ne_zero_of_mul hn), hits_prime R hp hr] at hz
    omega
  intro hall
  unfold hits Finsupp.sum
  refine sum_eq_zero fun p hmem => ?_
  have hp := Nat.mem_primeFactors.mp (show p ∈ n.primeFactors from hmem)
  exact ite_eq_right (fun h => hall p hp.1 h hp.2.1)

/-- Exact criterion for a single occurrence, equivalent to a unique
factorization into a mark-free part and a marked prime. -/
theorem one_hit {n : ℕ} (hn : n ≠ 0) :
    hits R n = 1 ↔ ∃ d p : ℕ, d*p = n ∧ hits R d = 0 ∧ p.Prime ∧ R p := by
  constructor
  · intro h
    have he : ∃ p : ℕ, p.Prime ∧ R p ∧ p ∣ n := by
      by_contra! hnone
      have := (hits_zero_iff R hn).mpr hnone
      omega
    obtain ⟨p,hp,hr,d,hd⟩ := he
    rw [hd, mul_comm] at h hn
    rw [hits_mul R (left_ne_zero_of_mul hn) hp.ne_zero, hits_prime R hp hr] at h
    exact ⟨d,p,by rw [mul_comm, ← hd],by omega,hp,hr⟩
  rintro ⟨d,p,rfl,hd,hp,hr⟩
  rw [hits_mul R (left_ne_zero_of_mul hn) hp.ne_zero, hd, hits_prime R hp hr]

theorem unique_hit {d p d' p' : ℕ} (hd : d ≠ 0) (ht : hits R d = 0)
    (hp : p.Prime) (hp' : p'.Prime) (hr' : R p') (he : d'*p' = d*p) :
    (d',p') = (d,p) := by
  have hv : p' ∣ d*p := he ▸ dvd_mul_left p' d'
  have heq := (Nat.prime_dvd_prime_iff_eq hp' hp).mp
    ((hp'.dvd_mul.mp hv).resolve_left ((hits_zero_iff R hd).mp ht p' hp' hr'))
  subst p'
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos he) rfl

theorem mass_step {m : ArithmeticFunction ℝ} (hm : m.IsMultiplicative)
    (hpos : ∀ p : ℕ, p.Prime → R p → 0 < m p)
    {d p : ℕ} (hd : d ≠ 0) (ht : hits R d = 0) (hp : p.Prime) (hr : R p) :
    0 < m (d*p) ↔ 0 < m d := by
  have hc := hp.coprime_iff_not_dvd.mpr ((hits_zero_iff R hd).mp ht p hp hr)
  rw [hm.map_mul_of_coprime hc.symm, mul_pos_iff_of_pos_right (hpos p hp hr)]

theorem single_hit {m X Y : ArithmeticFunction ℝ}
    (hm : m.IsMultiplicative) (hpos : ∀ p : ℕ, p.Prime → R p → 0 < m p)
    (hx : ∀ n : ℕ, n ≠ 0 → X n = if 0 < m n ∧ hits R n = 0 then 1 else 0)
    (hy : ∀ n : ℕ, n ≠ 0 → Y n = if 0 < m n ∧ hits R n = 1 then 1 else 0) :
    X * marker R = Y := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.mul_apply, hy n hn]
  by_cases h : 0 < m n ∧ hits R n = 1
  · obtain ⟨d,p,he,ht,hp,hr⟩ := (one_hit R hn).mp h.2
    subst n
    have hd := left_ne_zero_of_mul hn
    have hm' := (mass_step R hm hpos hd ht hp hr).mp h.1
    rw [sum_eq_single_of_mem (d,p) (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hn⟩)]
    · simp only [hx d hd, marker_apply, ite_eq_left h, ite_eq_left (And.intro hm' ht),
        ite_eq_left (And.intro hp hr), mul_one]
    · rintro ⟨e,q⟩ hmem hne
      have hq : ¬(q.Prime ∧ R q) := fun hq =>
        hne (unique_hit R hd ht hp hq.1 hq.2 (Nat.mem_divisorsAntidiagonal.mp hmem).1)
      simp [marker_apply,hq]
  rw [ite_eq_right h]
  refine sum_eq_zero ?_
  rintro ⟨d,p⟩ hmem
  have he : d*p = n := (Nat.mem_divisorsAntidiagonal.mp hmem).1
  subst n
  have hd := left_ne_zero_of_mul hn
  change X d * marker R p = 0
  rw [hx d hd, marker_apply]
  by_cases hX : 0 < m d ∧ hits R d = 0
  · have hp : ¬(p.Prime ∧ R p) := fun hp => h
      ⟨(mass_step R hm hpos hd hX.2 hp.1 hp.2).mpr hX.1,
       (one_hit R hn).mpr ⟨d,p,rfl,hX.2,hp⟩⟩
    rw [ite_eq_right hp, mul_zero]
  rw [ite_eq_right hX, zero_mul]

theorem extract {m X Y : ArithmeticFunction ℝ}
    (hm : m.IsMultiplicative) (hpos : ∀ p : ℕ, p.Prime → R p → 0 < m p)
    (hx : ∀ n : ℕ, n ≠ 0 → X n = if 0 < m n ∧ hits R n = 0 then 1 else 0)
    (hy : ∀ n : ℕ, n ≠ 0 → Y n = if 0 < m n ∧ hits R n = 1 then 1 else 0) :
    ∃ Z : ArithmeticFunction ℝ, Z * X = 1 ∧ Z * Y = marker R := by
  have hu : X 1 = 1 := by simp [hx 1 one_ne_zero, hm.map_one, hits]
  have hv : IsUnit X := isUnit_iff_isUnit_apply_one.mpr (hu.symm ▸ isUnit_one)
  obtain ⟨u, rfl⟩ := hv
  refine ⟨↑u⁻¹,u.inv_mul,?_⟩
  rw [← single_hit R hm hpos hx hy, ← mul_assoc, u.inv_mul, one_mul]

#print axioms hits_mul
#print axioms hits_zero_iff
#print axioms one_hit
#print axioms unique_hit
#print axioms mass_step
#print axioms single_hit
#print axioms extract

end E31.Exclusive

namespace E31.Exclusive
open ArithmeticFunction
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product

/-- The two exclusive supports use the full ordered signed representation counts.
The origin is excluded from both. -/
def X : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ 0 < reps A n ∧ reps B n = 0 then 1 else 0, by simp⟩

def Y : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ 0 < reps B n ∧ reps A n = 0 then 1 else 0, by simp⟩

def P : ArithmeticFunction ℝ :=
  marker (fun p => coeff false p = 2 ∧ coeff true p = -1)

theorem P_apply (p : ℕ) : P p =
    if p.Prime ∧ coeff false p = 2 ∧ coeff true p = -1 then 1 else 0 := rfl

theorem mass_at_turn {p : ℕ} (hp : p.Prime) (ht : coeff true p = -1) :
    coeff false p = 2 := by
  have h := Double.turns_prime hp ht
  rcases Double.classify p with ⟨he,_⟩|⟨_,ha⟩|⟨he,_⟩
  · omega
  · linarith
  · omega

theorem P_marker : P = marker (fun p => coeff true p = -1) := by
  ext p
  rw [P_apply,marker_apply]
  by_cases hp : p.Prime
  · by_cases ht : coeff true p = -1
    · simp [hp,ht,mass_at_turn hp ht]
    · simp [ht]
  · simp [hp]

theorem X_apply (n : ℕ) (hn : n ≠ 0) :
    X n = if 0 < coeff false n ∧ Double.turns n = 0 then 1 else 0 := by
  simp only [X, ArithmeticFunction.coe_mk, hn, ne_eq, not_false_eq_true, true_and, Double.only_A hn]

theorem Y_apply (n : ℕ) (hn : n ≠ 0) :
    Y n = if 0 < coeff false n ∧ Double.turns n = 1 then 1 else 0 := by
  simp only [Y, ArithmeticFunction.coe_mk, hn, ne_eq, not_false_eq_true, true_and, Double.only_B hn]

theorem boolean_product : X * P = Y := by
  rw [P_marker]
  apply single_hit (fun p => coeff true p = -1) (multiplicative false) _ X_apply Y_apply
  intro p hp ht
  rw [mass_at_turn hp ht]
  norm_num

theorem X_one : X 1 = 1 := by
  simp [X_apply 1 one_ne_zero, (multiplicative false).map_one, Double.turns]

theorem boolean_extract : ∃ Z : ArithmeticFunction ℝ, Z * X = 1 ∧ Z * Y = P := by
  rw [P_marker]
  apply extract (fun p => coeff true p = -1) (multiplicative false) _ X_apply Y_apply
  intro p hp ht
  rw [mass_at_turn hp ht]
  norm_num

theorem unique_quotient (Q : ArithmeticFunction ℝ) : X * Q = Y ↔ Q = P := by
  obtain ⟨Z,hx,hy⟩ := boolean_extract
  constructor
  · intro h
    rw [← hy, ← h, ← mul_assoc, hx, one_mul]
  · rintro rfl
    exact boolean_product

theorem only_B_split {n : ℕ} (hn : n ≠ 0) :
    (0 < reps B n ∧ reps A n = 0) ↔
      ∃ d p : ℕ, d*p = n ∧ (0 < reps A d ∧ reps B d = 0) ∧
        p.Prime ∧ coeff false p = 2 ∧ coeff true p = -1 := by
  rw [Double.only_B hn]
  let R := fun p => coeff true p = -1
  have hp0 (p : ℕ) (hp : p.Prime) (hr : R p) : 0 < coeff false p := by
    rw [mass_at_turn hp hr]; norm_num
  constructor
  · rintro ⟨hm,ht⟩
    obtain ⟨d,p,he,hd,hp,hr⟩ := (one_hit R hn).mp ht
    subst n
    have hd0 := left_ne_zero_of_mul hn
    exact ⟨d,p,rfl,(Double.only_A hd0).mpr
      ⟨(mass_step R (multiplicative false) hp0 hd0 hd hp hr).mp hm,hd⟩,
      hp,mass_at_turn hp hr,hr⟩
  rintro ⟨d,p,rfl,hx,hp,_,hr⟩
  have hd0 := left_ne_zero_of_mul hn
  obtain ⟨hm,hd⟩ := (Double.only_A hd0).mp hx
  exact ⟨(mass_step R (multiplicative false) hp0 hd0 hd hp hr).mpr hm,
    (one_hit R hn).mpr ⟨d,p,rfl,hd,hp,hr⟩⟩

#print axioms P_apply
#print axioms mass_at_turn
#print axioms P_marker
#print axioms X_apply
#print axioms Y_apply
#print axioms X_one
#print axioms boolean_product
#print axioms boolean_extract
#print axioms unique_quotient
#print axioms only_B_split
end E31.Exclusive
