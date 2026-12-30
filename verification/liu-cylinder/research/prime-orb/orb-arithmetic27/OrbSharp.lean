import OrbSketch

/-!
## The same admissible carrier makes every Prime Orb reader expensive.
This uses the lower half of the prior SignWord bridge and its fiber theorem.
-/
namespace OrbArithmetic
open Filter Real NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction DigitSum
open FieldTarget FieldTarget.WordTrial
open FieldTarget.AxisLedger (carryOverhead)
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
  {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

lemma sketch_loss (m n : ℕ) (large : 610 ≤ extra m) :
    log (↑(2^((7*(extra m/61)+extra m%61)*n) : ℕ)) ≤
      (n:ℝ)*(1-4/5)*extra m*log 2 := by
  have hnat : 5 * (7 * (extra m / 61) + extra m % 61) ≤ extra m := by omega
  have hreal : (5 : ℝ) * ↑(7 * (extra m / 61) + extra m % 61) ≤ extra m := by
    exact_mod_cast hnat
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul]
  have l2 : 0 < log 2 := log_pos (by norm_num)
  linear_combination (n : ℝ) * log 2 / 5 * hreal

/-- One configuration works simultaneously for all 35-coordinate readers. -/
theorem expensive_sketch (h : HasDigitCircuits Q sa H J) :
    ∃ C : ℕ, ∀ B : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V a y ∧ allWords Q s.m y ∧
      ∀ A : Sketch.Reader, B ≤ observedGain H J V a y (Sketch.sketch (m := s.m) A) := by
  obtain ⟨C,D,lower⟩ := sharp h
  refine ⟨C,fun B => ?_⟩
  have hΔ := apertureMass_pos
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have ev : ∀ᶠ m : ℕ in atTop, (610 : ℝ) + 0 * slack m ≤ 1 * extra m :=
    OrbitSurplus.reserve _ _ one_pos
  have hres : ∀ᶠ m : ℕ in atTop,
      B + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3) +
        Module.finrank ℚ K * slack m ≤ 4/5 * apertureMass * log 2 / 100 * extra m :=
    OrbitSurplus.reserve _ _ (by positivity)
  filter_upwards [lower 0, Scale.tendsto_m.eventually ev,
    Scale.tendsto_m.eventually hres] with s hs hm budget
  obtain ⟨E,_,_,ι,_,n,_,V,a,y,r,hr,_,ha,rich,hx,hg⟩ := hs
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,V,a,y,ha,rich,?_⟩
  intro A
  simp only [zero_mul,add_zero,one_mul] at hm
  have large : 610 ≤ extra s.m := by exact_mod_cast hm
  have loss := sketch_loss s.m n large
  have hpos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hrate : 0 ≤ rate r := (by positivity : 0 ≤ apertureMass / 100).trans (rate_lower hr)
  have step := (fiber_bound (H := H) (J := J) (a := a) hx
    (Sketch.sketch (m := s.m) A) (Sketch.ambiguity A)).1
  refine le_trans ?_ step
  have lost : rate r * log (↑(2^((7*(extra s.m/61)+extra s.m%61)*n) : ℕ)) / n ≤
      rate r * (1-4/5) * extra s.m * log 2 := by
    rw [div_le_iff₀ hpos]
    linear_combination rate r * loss
  unfold floorPrice err at hg
  linear_combination budget + (4/5) * (extra s.m : ℝ) * log 2 * rate_lower hr + hg + lost

#print axioms expensive_sketch
end OrbArithmetic
