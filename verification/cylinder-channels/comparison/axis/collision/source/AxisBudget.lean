import AxisCollision

/-!
# Sparse reciprocal tests for covering cores

The scale and admissibility definitions are from OpenAI math,
Primes/Scale and Comparison/{Gain,TagTest}, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisBudget

open Real Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes OrbitPrices AxisCollision

variable {K : Type} [Field K] [NumberField K]

private theorem cheaper (K : Type) [Field K] [NumberField K] {P P' : ScaleParams}
    (hc : P.c ≤ P'.c) : ceiling K P' ≤ ceiling K P := by
  have pos : 0 < min 1 P.c := lt_min zero_lt_one P.c_pos
  have h3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have nonneg : 0 ≤ 1 + (Module.finrank ℚ K : ℝ) * (1 + log 3) := by positivity
  unfold ceiling
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_left (by norm_num) pos
      (min_le_min le_rfl hc)) le_rfl) nonneg)

/-- The same arrays work at a smaller core, larger c and larger budget.
The two dilation bands may be unrelated. -/
theorem transport {Q : DigitPrime K} {P P' : ScaleParams}
    {s : Scale Q.q P} {t : Scale Q.q P'} {C C' : ℕ}
    (hb : s.b = t.b) (hm : s.m = t.m) (hc : P.c ≤ P'.c)
    (hcore : t.core.carrier ⊆ s.core.carrier) (hC : C ≤ C')
    (hit : Hit Q C s) : Hit Q C' t := by
  have one : (1:ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  rcases s with ⟨b,m,u,bg,me,mp,L,R,D,rL,rD⟩
  rcases t with ⟨b',m',u',bg',me',mp',L',R',D',rL',rD'⟩
  change b = b' at hb
  change m = m' at hm
  cases hb
  cases hm
  obtain ⟨A,_,_,H,i,J,hf,hJ,E,_,_,ι,_,n,_,V,lows,y,adm,above⟩ := hit
  refine ⟨A,inferInstance,inferInstance,H,i,J,hf,hJ,E,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,lows,y,?_,(cheaper K hc).trans_lt above⟩
  refine ⟨adm.low.mono le_rfl (pow_le_pow_right₀ one hC), ?_, ?_⟩
  · intro j x
    exact (adm.height j x).mono (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (sqrt_nonneg _)))
  · intro k _ B test good j p hp
    exact adm.tag (k := k) (A := B) ⟨test.toCoreTest, test.q_ne, test.l, hcore test.mem⟩
      ⟨good.available, good.low⟩ j p hp

/-- Denominators are positive even at d = 0. -/
noncomputable def sample (J : ℕ) (hj : 100000 ≤ J) (d : ℕ) : ScaleParams :=
  ⟨J, hj, 1 / ((d:ℝ) + 1), by positivity⟩

/-- For each exponent the denominators can be arbitrarily sparse.
The winning powers can in turn depend on the denominator. Each realizable
core carrier requires just one covering witness, on a dilation band of
the witness's choice. Its budget may be any integer up to the common C. -/
def Tests (Q : DigitPrime K) : Prop :=
  ∀ (J : ℕ) (hj : 100000 ≤ J), ∃ᶠ d : ℕ in atTop,
    ∃ C : ℕ, ∃ᶠ k : ℕ in atTop, ∀ U : Set ℝ,
      (∃ t : Scale Q.q (sample J hj d), t.b = Q.q ^ k ∧ t.core.carrier = U) →
      ∃ s : Scale Q.q (sample J hj d), s.b = Q.q ^ k ∧ U ⊆ s.core.carrier ∧
        ∃ D : ℕ, D ≤ C ∧ Hit Q D s

private theorem weaken {q : ℕ} {P P' : ScaleParams} (t : Scale q P')
    (hc : P.c ≤ P'.c) : RegularH t.b t.m P.c t.H := by
  have hn := log_nonneg (show (1:ℝ) ≤ t.m by exact_mod_cast t.m_pos)
  exact ⟨t.regH.subset, (mul_le_mul_of_nonneg_right hc hn).trans t.regH.le_card,
    t.regH.card_le.trans (mul_le_mul_of_nonneg_right (inv_anti₀ P.c_pos hc) hn),
    fun i hi => hc.trans (t.regH.length i hi)⟩

theorem promote (Q : DigitPrime K) (h : Tests Q) (P : ScaleParams) :
    ∃ C : ℕ, ∃ᶠ k : ℕ in atTop, ∀ s : Scale Q.q P, s.b = Q.q ^ k → Hit Q C s := by
  have small : ∀ᶠ d : ℕ in atTop, (sample P.J P.J_large d).c ≤ P.c :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds P.c_pos)
  obtain ⟨d,⟨C,wins⟩,hc⟩ := ((h P.J P.J_large).and_eventually small).exists
  refine ⟨C,wins.mono ?_⟩
  intro k win t ht
  let r : Scale Q.q (sample P.J P.J_large d) :=
    ⟨t.b,t.m,t.u,t.b_ge,t.m_eq,t.m_pow,t.L,t.core,t.H,t.regL,weaken (P := sample P.J P.J_large d) t hc⟩
  obtain ⟨s,hs,hsub,D,hD,hit⟩ := win t.core.carrier ⟨r,ht,rfl⟩
  have hb := hs.trans ht.symm
  have hm : s.m = t.m :=
    s.m_eq.trans ((congrArg (fun b : ℕ => b ^ P.J) hb).trans t.m_eq.symm)
  exact transport hb hm hc hsub hD hit

theorem of_full (Q : DigitPrime K)
    (h : ∀ P : ScaleParams, ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q P, Hit Q C s) :
    Tests Q := by
  intro J hj
  apply Eventually.frequently
  apply Eventually.of_forall
  intro d
  obtain ⟨C, large⟩ := h (sample J hj d)
  rw [Scale.large, eventually_comap] at large
  have all : ∀ᶠ k : ℕ in atTop, ∀ s : Scale Q.q (sample J hj d),
      s.b = Q.q ^ k → Hit Q C s :=
    (tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually large
  refine ⟨C, all.frequently.mono ?_⟩
  rintro k hk U ⟨s,hs,rfl⟩
  exact ⟨s,hs,Set.Subset.rfl,C,le_rfl,hk s hs⟩

end FieldTarget.AxisBudget

#print axioms FieldTarget.AxisBudget.transport
#print axioms FieldTarget.AxisBudget.sample
#print axioms FieldTarget.AxisBudget.Tests
#print axioms FieldTarget.AxisBudget.promote
#print axioms FieldTarget.AxisBudget.of_full
