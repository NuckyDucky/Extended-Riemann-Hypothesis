import WidthLower

/-! ## What any one position forces on the fundamental band -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

variable {x : ℝ}

theorem Good.discrepancy (h : Good K s) (T : Band)
    (sub : T.carrier ⊆ Set.Icc (1 / (s.b:ℝ)) (s.b:ℝ))
    (hx : 0 < x) (hi : x ≤ s.b / s.X) (g : Gal(K/ℚ)) :
    |T.weight x (ordinary g) - T.logLength / Module.finrank ℚ K| ≤
      T.card / ((s.m:ℝ)*s.b^48) := by
  have a := h.upper T sub hx hi g
  have b := h.lower T sub hx hi g
  rw [show (T.card:ℝ) / ((s.m:ℝ)*s.b^48) = (T.card:ℝ)*toll s by rw [toll,mul_one_div]]
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩

lemma outer (s : Scale q sa) (g : Gal(K/ℚ)) (x : ℝ) :
    s.core.weight x (primeWeight g) ≤ s.L.weight x (ordinary g) := by
  refine (sum_le_sum (s := s.core.primes x) (fun p _ => ordinary_ge g p)).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => ordinary_nonneg g p))
  exact fun _ hp => s.L.mem_primes.mpr (s.regL.core_subset (s.core.mem_primes.mp hp))

theorem Good.fragmentation (h : Good K s) (hx : 0 < x) (hi : x ≤ s.b / s.X)
    (g : Gal(K/ℚ)) {F : ℝ} (spike : log q / Module.finrank ℚ K + F / s.m ≤
      s.core.weight x (primeWeight g)) :
    F * (s.b:ℝ)^48 ≤ s.L.card := by
  have e := (abs_le.mp (h.discrepancy _ s.regL.subset hx hi g)).2
  rw [s.regL.fundamental.length] at e
  have cap := spike.trans (outer s g x)
  have m : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have u : F / s.m ≤ s.L.card / ((s.m:ℝ)*s.b^48) := by linarith only [e,cap]
  field_simp at u
  linarith only [u]

theorem Good.ceiling (h : Good K s) (T : Band)
    (sub : T.carrier ⊆ Set.Icc (1 / (s.b:ℝ)) (s.b:ℝ))
    (hx : 0 < x) (hi : x ≤ s.b / s.X) (g : Gal(K/ℚ)) :
    T.weight x (ordinary g) ≤ 2*log s.b / Module.finrank ℚ K + toll s := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have b1 : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have low : 1/(s.b:ℝ) ≤ s.b := (one_div_le_one_div_of_le zero_lt_one b1).trans (by simpa using b1)
  have l := base_le hx hi (le_refl (1/(s.b:ℝ)))
  have u := div_le_div_of_nonneg_right low hx.le
  have inc : T.primes x ⊆ segment (log ((1/(s.b:ℝ))/x)) (log (s.b/x)) := by
    intro p hp
    obtain ⟨a,c⟩ := sub (T.mem_primes.mp hp)
    exact mem_segment.mpr ⟨log_le_log ((base_pos s).trans_le l) ((div_le_iff₀' hx).mpr a),
      log_le_log (ppos p) ((le_div_iff₀' hx).mpr c)⟩
  refine (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => ordinary_nonneg g p)).trans
    ((h.closed l u g).trans_eq ?_)
  rw [log_div b.ne' hx.ne',log_div (by positivity) hx.ne',log_div one_ne_zero b.ne',log_one]
  ring

theorem uniform (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (q : ℕ) :
    ∃ B D : ℕ, ∀ {sa : ScaleParams} (s : Scale q sa), B ≤ s.b →
      (log s.m)^D ≤ s.b → Good K s :=
  cutoff (good K q)

#print axioms Good.discrepancy
#print axioms Good.fragmentation
#print axioms Good.ceiling
#print axioms uniform
end OrbArithmetic.Peak
