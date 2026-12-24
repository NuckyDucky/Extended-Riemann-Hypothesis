import GreenGridScale

/-! Arithmetic exchange for the two scale tests. Integrating the excess
over one interval of the dilation band transposes every rational prime
into an ordinary moving interval. No complexity bound on L is needed. -/
noncomputable section
namespace GreenQuatGuard
open MeasureTheory Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

def box (a b w t : ℝ) := (Set.Icc a b).indicator (fun _ => w) t

theorem box_int (a b w l h : ℝ) : IntegrableOn (box a b w) (Set.Icc l h) := by
  exact (integrableOn_const (s := Set.Icc l h) (μ := volume) (by simp) (C := w)).indicator measurableSet_Icc

theorem box_of_mem {t a b : ℝ} (w : ℝ) (h : t ∈ Set.Icc a b) : box a b w t = w :=
  Set.indicator_of_mem h _

theorem box_nn {w : ℝ} (hw : 0 ≤ w) (t a b : ℝ) : 0 ≤ box a b w t := by
  unfold box
  rw [Set.indicator_apply]
  split <;> simp [hw]

theorem box_value (a b w l h : ℝ) :
    (∫ t in Set.Icc l h, box a b w t) = max (min h b - max l a) 0 * w := by
  unfold box
  rw [setIntegral_indicator measurableSet_Icc,Set.Icc_inter_Icc,setIntegral_const,
    Real.volume_real_Icc,smul_eq_mul]

theorem exchange (a b l h z w : ℝ) :
    (∫ t in Set.Icc a b, box (l-z) (h-z) w t) =
      ∫ t in Set.Icc l h, box (a+z) (b+z) w t := by
  rw [box_value,box_value]
  congr 2
  simp only [min_def,max_def]
  split_ifs <;> linarith

variable (L : Band) (I : Finset Nat.Primes) (w z : Nat.Primes → ℝ)

def forward (t : ℝ) := ∑ p ∈ I, ∑ i ∈ L.intervals,
  box (log i.1-z p) (log i.2-z p) (w p) t

def back (a b t : ℝ) := ∑ p ∈ I, box (a+z p) (b+z p) (w p) t

theorem bridge (a b : ℝ) :
    (∫ t in Set.Icc a b, forward L I w z t) =
      ∑ i ∈ L.intervals, ∫ t in Set.Icc (log i.1) (log i.2), back I w z a b t := by
  unfold forward back
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun _ _ => box_int _ _ _ _ _),exchange]
    rw [sum_comm]
  · exact fun _ _ => integrable_finsetSum _ fun _ _ => box_int _ _ _ _ _

theorem bound {a b C D : ℝ} (hab : a ≤ b)
    (hL : ∀ t ∈ Set.Icc a b, C ≤ forward L I w z t)
    (hD : ∀ i ∈ L.intervals, ∀ t ∈ Set.Icc (log i.1) (log i.2), back I w z a b t ≤ D) :
    (b-a)*C ≤ L.logLength*D := by
  have h1 : (∫ _t in Set.Icc a b, C) ≤ ∫ t in Set.Icc a b, forward L I w z t := by
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => box_int _ _ _ _ _)
      measurableSet_Icc hL
  rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul,bridge] at h1
  apply h1.trans
  rw [Band.logLength,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have he := setIntegral_mono_on (μ := volume)
    (f := back I w z a b) (g := fun _ => D)
    (integrable_finsetSum _ fun _ _ => box_int _ _ _ _ _)
    (integrableOn_const (by simp)) measurableSet_Icc (hD i hi)
  rwa [setIntegral_const,Real.volume_real_Icc_of_le (log_le_log (L.pos i hi) (L.lt i hi).le),
      smul_eq_mul] at he

#print axioms bridge
#print axioms bound
#print axioms box_int
#print axioms box_value
#print axioms exchange
end GreenQuatGuard
