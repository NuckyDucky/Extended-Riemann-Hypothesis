import PrimeOrbEquivalent29
import PrimeOrbNear29
import PrimeOrbCofinal29

/- §§10.2–10.3. Real width exponents must precede the integral list length comparison. -/
noncomputable section
namespace Orb30
open Filter Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb PrimeOrb.IntegerWalk
open scoped Classical
set_option maxHeartbeats 1000000

def Dual : Prop :=
  ∀ C D : ℕ, 0 < D → ∀ᶠ w : ℕ in atTop, ∃ (r : ℕ) (t : Fin r → Term w),
    (r:ℝ) ≤ (2:ℝ) ^ ((w:ℝ) / (2*D)) ∧ (∀ j, Binary (t j)) ∧
    Blind (lists t) target (2^((C+1)*w))

/-- The integral lower envelope at 2D suffices to extract tests from failure. -/
theorem separation_of_failure (h : ¬ Dual) : Separation := by
  by_contra no
  apply h
  intro C D hD
  have late : ∀ᶠ w in atTop, ¬ Tests (C+1) (2*D) w := by
    by_contra hl
    exact no ⟨C+1,2*D,by omega,hl⟩
  filter_upwards [late] with w bad
  unfold Tests at bad
  push Not at bad
  obtain ⟨r,t,hr,ht,hn⟩ := bad
  refine ⟨r,t,?_,ht,?_⟩
  · have le : ((w/(2*D):ℕ):ℝ) ≤ w / (2*(D:ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self w (2*D)
    have step := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le
    rw [Real.rpow_natCast] at step
    exact le_trans (by exact_mod_cast hr) step
  · intro f hf hz
    by_contra pos
    exact hn ⟨f,fun i => by simpa using hf i,hz,pos⟩

/-- The large-width comparison in the other direction uses D and the same C. -/
theorem failure_of_separation (h : Separation) : ¬ Dual := by
  obtain ⟨C,D,hD,h⟩ := h
  intro dual
  obtain ⟨w,ok,hw,r,t,hr,ht,blind⟩ :=
    (h.and_eventually ((eventually_ge_atTop (2*D)).and (dual C D hD))).exists
  have bound : w ≤ (w/D)*(2*D) := by
    have h1 := Nat.mod_lt w hD
    have h2 := Nat.mod_add_div w D
    rw [mul_left_comm, Nat.mul_comm (w / D)]
    omega
  have le : (w:ℝ)/(2*D) ≤ ((w/D:ℕ):ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast bound
  have bound' := hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le)
  rw [Real.rpow_natCast] at bound'
  obtain ⟨f,hf,hz,hn⟩ := ok r t (by exact_mod_cast bound') ht
  refine hn (blind f (fun i => (hf i).trans ?_) hz)
  push_cast
  exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem dualprice (h : ¬ Dual) : type_of% (@OrbArithmetic.price_pair) :=
  PrimeOrb.Cofinal.from_tests (separation_of_failure h)

theorem price (h : Separation ∨ Outside ∨ NoWalk ∨ HardWeb ∨ LooseWeb ∨ Square.Uniform) :
    type_of% (@OrbArithmetic.price_pair) := by
  apply dualprice
  apply failure_of_separation
  rcases h with s|o|n|f|l|u
  · exact s
  · exact outside_iff.mp o
  · exact no_walk_iff.mp n
  · exact Square.hard_iff.mp f
  · exact Square.loose_iff.mp l
  · exact Square.uniform_iff.mp u

#print axioms separation_of_failure
#print axioms failure_of_separation
#print axioms dualprice
#print axioms price
#print axioms PrimeOrb.Four.universal
#print axioms PrimeOrb.Direct.denied
#print axioms PrimeOrb.Direct.cannot_buy
#print axioms PrimeOrb.Cofinal.order
#check PrimeOrb.Four.universal
end Orb30
end


