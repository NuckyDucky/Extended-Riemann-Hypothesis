import EllipseTower
import Mathlib.Tactic

/-!
The whole sequence of signed counts survives inside a sparser sequence.
For each independent prime direction, squaring its multiplier inserts
zeros off that prime's multiples. Only the simultaneous step reveals the seed.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Delay

theorem keep {ps : List ℕ} (hi : independent ps) (m : ℤ) :
    diff ((ps.prod:ℤ)^3*m) = diff m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,hb,_,hr⟩ := hi
    have h₀ : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [List.prod_cons,Nat.cast_mul,mul_pow,mul_assoc,returns h₀ hb,ih hr]

theorem vanish {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬ (p:ℤ) ∣ n) {t : ℤ} (ht : ¬ (ps.prod:ℤ) ∣ t) :
    diff ((ps.prod:ℤ)^2 * (n*t)) = 0 := by
  induction ps generalizing t with
  | nil => simp at ht
  | cons p ps ih =>
    obtain ⟨hp,hb,hu,hr⟩ := hi
    have hq := Nat.prime_iff_prime_int.mp hp
    have hn := hf p (List.mem_cons_self ..)
    have hs : ¬ (p:ℤ) ∣ (ps.prod:ℤ) := by exact_mod_cast hu
    rw [List.prod_cons,Nat.cast_mul] at ht ⊢
    by_cases hd : (p:ℤ) ∣ t
    · obtain ⟨k,rfl⟩ := hd
      have hk : ¬ (ps.prod:ℤ) ∣ k := fun h => ht (mul_dvd_mul_left _ h)
      rw [show ((p:ℤ) * (ps.prod:ℤ))^2 * (n*(p*k)) =
        (p:ℤ)^3 * ((ps.prod:ℤ)^2*(n*k)) by ring,returns hq.ne_zero hb]
      exact ih hr (fun q h => hf q (List.mem_cons_of_mem _ h)) hk
    · rw [mul_pow,mul_assoc]
      apply neutral hq.ne_zero hb
      intro h
      rcases hq.dvd_or_dvd h with h|h
      · exact hs (hq.dvd_of_dvd_pow h)
      · exact (hq.dvd_or_dvd h).elim hn hd

theorem exact_copy {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬ (p:ℤ) ∣ n) (t : ℤ) :
    diff ((ps.prod:ℤ)^2 * (n*t)) =
      if (ps.prod:ℤ) ∣ t then diff (n*(t/(ps.prod:ℤ))) else 0 := by
  by_cases hd : (ps.prod:ℤ) ∣ t
  · rw [ite_eq_left hd]
    obtain ⟨k,rfl⟩ := hd
    have h₀ : (ps.prod:ℤ) ≠ 0 := by exact_mod_cast (product_pos hi).ne'
    rw [Int.mul_ediv_cancel_left _ h₀,
      show (ps.prod:ℤ)^2 * (n*((ps.prod:ℤ)*k)) = (ps.prod:ℤ)^3*(n*k) by ring,
      keep hi]
  · rw [ite_eq_right hd,vanish hi hf hd]

theorem six {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) (t : ℤ) :
    diff (36*n*t) = if 6 ∣ t then diff (n*(t/6)) else 0 := by
  have hi : independent [2,3] :=
    ⟨by decide,two_balance,by decide,by decide,three_balance,by decide,trivial⟩
  have hf : ∀ p ∈ ([2,3] : List ℕ), ¬ (p:ℤ) ∣ n := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact h₂
    · exact h₃
  simpa [mul_assoc] using exact_copy hi hf t

/-- The number of independent directions and the initial delay may both
be prescribed in advance. No distribution theorem enters this assertion. -/
theorem arbitrary (n : ℕ) (hn : 0 < n) (d K : ℕ) :
    ∃ ps : List ℕ, ps.length = d+1 ∧ independent ps ∧ K < ps.prod ∧
    ∀ t : ℤ, diff ((ps.prod:ℤ)^2 * (n*t)) =
      if (ps.prod:ℤ) ∣ t then diff ((n:ℤ)*(t/(ps.prod:ℤ))) else 0 := by
  obtain ⟨ps,hlen,hi,hk⟩ := supply (d+1) (max n K)
  have hf : ∀ p ∈ ps, ¬ (p:ℤ) ∣ (n:ℤ) := by
    intro p hp hd
    have h := hk p hp
    have h' := Nat.le_of_dvd hn (show p ∣ n by exact_mod_cast hd)
    omega
  refine ⟨ps,hlen,hi,?_,exact_copy hi hf⟩
  rcases ps with _|⟨p,ps⟩
  · simp at hlen
  · have h := hk p (List.mem_cons_self ..)
    have hp := product_pos hi
    have he : p ∣ (p::ps).prod := by rw [List.prod_cons];exact dvd_mul_right _ _
    have := Nat.le_of_dvd hp he
    omega

#print axioms keep
#print axioms vanish
#print axioms exact_copy
#print axioms six
#print axioms arbitrary
end FieldTarget.CylinderThesis.Ellipse.Delay
