import RayClose

/-! ## Closing the estimate on successive strips of length one -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points

variable {K : Type} [Field K] [NumberField K]
variable {h Z X : ℝ} {M : ℕ}

lemma center_nonneg (K : Type) [Field K] [NumberField K] (hh : 0 ≤ h) :
    0 ≤ center K h := div_nonneg hh (Nat.cast_nonneg _)

lemma start_rate (K : Type) [Field K] [NumberField K] (hh : 0 ≤ h) (M : ℕ) (X : ℝ) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ t ≤ X, windowRate K M h Z t := by
  let B := cut (pooled K) (X+h) + center K h
  have c := center_nonneg K hh
  have b : 0 ≤ B := add_nonneg (cut_nonneg (pooled_nonneg K) _) c
  have f := scale_pos X
  refine ⟨B*floorScale X + 1,le_add_of_nonneg_left (mul_nonneg b f.le),?_⟩
  intro t le g
  have h1 : cut (ordinary g) (t+h) ≤ cut (pooled K) (X+h) := by
    refine le_trans ?_ (cut_mono (pooled_nonneg K) (add_le_add le le_rfl))
    exact sum_le_sum fun p _ => single_le_sum (fun i _ => ordinary_nonneg i p) (mem_univ g)
  have h2 := cut_nonneg (ordinary_nonneg g) t
  have h3 := cut_mono (ordinary_nonneg g) (show t ≤ t+h from le_add_of_nonneg_right hh)
  have cap : |inc (ordinary g) t h - center K h| ≤ B := by
    unfold inc B
    rw [abs_le]
    constructor <;> linarith only [c,h1,h2,h3,cut_nonneg (pooled_nonneg K) (X+h)]
  refine cap.trans ?_
  rw [envelope,← mul_div_assoc,le_div_iff₀ (scale_pos t)]
  have lb : (1:ℝ) ≤ max 1 t := le_max_left ..
  exact ((mul_le_mul_of_nonneg_left (scale_mono le) b).trans
    (le_add_of_nonneg_right zero_le_one)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lb))

lemma propagate (base : ∀ t ≤ X, windowRate K M h Z t)
    (step : ∀ t ≥ X, earlier K M h Z t → windowRate K M h Z t) :
    ∀ t, windowRate K M h Z t := by
  have all (n : ℕ) : ∀ t ≤ X+(n:ℝ), windowRate K M h Z t := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      intro t ht
      rcases le_total t X with u|u
      · exact base t u
      apply step t u
      intro y hy g
      push_cast at ht
      exact (le_abs_self _).trans (ih y (by linarith only [ht,hy]) g)
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (t-X)
  exact all n t (by linarith only [hn])

theorem sharp_window [IsGalois ℚ K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (M : ℕ) (Z : ℝ), 100 ≤ M ∧ 1 ≤ Z ∧
      ∀ t : ℝ, windowRate K M (log Q.q) Z t := by
  obtain ⟨M,m,bound⟩ := delayed Q hq
  obtain ⟨X,hX⟩ := eventually_atTop.mp bound
  obtain ⟨Z,z,base⟩ := start_rate K (zero_le_one.trans (h_one Q hq)) M X
  exact ⟨M,Z,m,z,propagate base (fun t ht => hX t ht Z z)⟩

#print axioms start_rate
#print axioms propagate
#print axioms sharp_window
end OrbArithmetic.Sharp
