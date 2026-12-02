import PrimeHornRankArrivals

namespace PrimeHorn

/-- A zero norm exposes a root of the sextic's defining cubic and a square
root of its discriminant in the same residue field. -/
theorem norm_exposes_root {K : Type*} [Field K] (y : K)
    (hb : 3*y^2-24 ≠ 0)
    (hn : (y^3-70*y-1)^2+23*(3*y^2-24)^2=0) :
    ∃ s : K, s^2 = -23 ∧ (y+s)^3-(y+s)-1=0 := by
  let a := y^3-70*y-1
  let b := 3*y^2-24
  let s := -a/b
  have hb' : b ≠ 0 := hb
  have hn' : a^2+23*b^2=0 := hn
  have h : s^2 = -23 := by
    change (-a/b)^2 = -23
    rw [div_pow, neg_sq, div_eq_iff (pow_ne_zero 2 hb')]
    linear_combination hn'
  have hm : s*b = -a := div_mul_cancel₀ _ hb'
  refine ⟨s,h,?_⟩
  calc
    _ = a+s*b+(3*y+s)*(s^2+23) := by dsimp [a,b]; ring
    _ = 0 := by rw [hm,h]; ring

theorem other_root_discriminant {K : Type*} [Field K] {r s : K}
    (hr : r^3-r-1=0) (hs : s^2 = -23) (hd : 3*r^2-1 ≠ 0) :
    (s/(3*r^2-1))^2 = 4-3*r^2 := by
  field_simp [hd]
  linear_combination hs + 27*(r^3-r+1)*hr

/-- Bounds for distinct prime divisors of coprime norm cofactors. The
factorial filter supplies freshness using only the original cutoff. -/
theorem fresh_divisors_by_deadline {j m D : ℕ} (d : Fin j → ℕ)
    (large : ∀ i, 1 < d i) (size : ∀ i, d i ≤ D)
    (fresh : ∀ i, Nat.Coprime (d i) m.factorial)
    (apart : ∀ i k, i ≠ k → Nat.Coprime (d i) (d k)) :
    ∃ p : Fin j → ℕ, Function.Injective p ∧
      ∀ i, (p i).Prime ∧ p i ∣ d i ∧ m < p i ∧ p i ≤ D := by
  let p := fun i => (d i).minFac
  have hp (i) : (p i).Prime := Nat.minFac_prime (by have := large i; omega)
  have hd (i) : p i ∣ d i := Nat.minFac_dvd _
  refine ⟨p,?_,?_⟩
  · intro i k heq
    by_contra h
    have hdiv := Nat.dvd_gcd (hd i) (heq ▸ hd k : p i ∣ d k)
    rw [(apart i k h).gcd_eq_one] at hdiv
    exact (hp i).not_dvd_one hdiv
  · intro i
    refine ⟨hp i,hd i,?_,(Nat.le_of_dvd (by have := large i; omega) (hd i)).trans (size i)⟩
    by_contra! h
    have hdiv := Nat.dvd_gcd (hd i) (Nat.dvd_factorial (hp i).pos h)
    rw [(fresh i).gcd_eq_one] at hdiv
    exact (hp i).not_dvd_one hdiv

end PrimeHorn
#print axioms PrimeHorn.norm_exposes_root
#print axioms PrimeHorn.other_root_discriminant
#print axioms PrimeHorn.fresh_divisors_by_deadline
