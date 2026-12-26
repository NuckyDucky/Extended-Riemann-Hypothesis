import Goals
import Disk

/-! All degrees and all fields use the same disk price. The basic input
is the ordinary Dirichlet series. The prime-power specialization uses
the finite convolution identity, without assuming a logarithmic derivative
identity. The edge hypotheses are explicit, as is catalogue membership. -/

noncomputable section
namespace GrandRH.Standard
open Filter Metric Topology
open scoped LSeries.notation
open GrandRH.Disk
variable {d : ℕ} (f : Standard d)

/-- P removes the right poles. R is the corresponding regularized completion.
No hypothesis restricts zeros in the open strip. -/
structure Edge where
  P : ℂ → ℂ
  R : ℂ → ℂ
  pole_diff : Differentiable ℂ P
  away : ∀ s : ℂ, 1 / 2 < s.re → s.re ≠ 1 → P s ≠ 0
  formula : ∀ s : ℂ, 1 / 2 < s.re → s.re ≠ 1 → R s = P s * f.Λ s
  holo : ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ R s
  safe : ∀ s : ℂ, 1 ≤ s.re → R s ≠ 0

/-- Prime powers can be checked using only finite equations at each index.
This auxiliary class only requires convergence in a neighborhood of 2. -/
structure LogData where
  c : ℕ → ℂ
  powers : ∀ n : ℕ, c n ≠ 0 → IsPrimePow n
  convolution : ∀ n : ℕ, n ≠ 0 → (f.coeff ⍟ c) n = LSeries.logMul f.coeff n
  sums : ∀ s : ℂ, 3/2 < s.re → LSeriesSummable c s

def arch (s : ℂ) := (f.conductor : ℂ) ^ (s / 2) *
    (∏ i : Fin d, Complex.Gammaℝ (s + f.shift i))

theorem arch_ne {s : ℂ} (hs : 1 / 2 < s.re) : f.arch s ≠ 0 := by
  have hc : (f.conductor : ℂ) ≠ 0 := by exact_mod_cast f.positive.ne'
  apply mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hc))
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  rw [Complex.add_re]
  linarith [f.shift_bound i]

theorem arch_inv : Differentiable ℂ (fun s => (f.arch s)⁻¹) := by
  have hc : (f.conductor : ℂ) ≠ 0 := by exact_mod_cast f.positive.ne'
  have h : Differentiable ℂ (fun s : ℂ => ((f.conductor : ℂ) ^ (s/2))⁻¹) := by
    apply Differentiable.inv
    · exact (differentiable_id.div_const (2:ℂ)).const_cpow (by simp [hc])
    · intro s
      exact Complex.cpow_ne_zero_iff.mpr (.inl hc)
  simp only [arch, mul_inv, ← Finset.prod_inv_distrib]
  apply h.mul
  apply Differentiable.fun_finsetProd (f := fun i s => (Complex.Gammaℝ (s + f.shift i))⁻¹)
  intro i _
  exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)

theorem series_eq {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f.coeff s ∧ f.Λ s = f.arch s * LSeries f.coeff s := by
  obtain ⟨v,hv,eq⟩ := f.series s hs
  exact ⟨hv.LSeriesSummable, by rw [hv.LSeries_eq]; exact eq⟩

theorem right_abs {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv f.coeff < s.re := by
  obtain ⟨x,hx,hx'⟩ := exists_between hs
  have h := (f.series_eq (s := (x:ℂ)) (by simpa using hx)).1.abscissaOfAbsConv_le
  exact h.trans_lt (by simpa using hx')

variable {f} (e : Edge f)
def finite (s : ℂ) := e.R s * (f.arch s)⁻¹

theorem finite_holo (s : ℂ) (hs : 1/2 < s.re) : AnalyticAt ℂ (finite e) s :=
  (e.holo s hs).mul (f.arch_inv.analyticAt s)

theorem finite_safe (s : ℂ) (hs : 1 ≤ s.re) : finite e s ≠ 0 :=
  mul_ne_zero (e.safe s hs) (inv_ne_zero (f.arch_ne (by linarith)))

theorem finite_zeros (s : ℂ) (hs : 1/2 < s.re) (hu : s.re < 1) :
    finite e s = 0 ↔ f.Λ s = 0 := by
  simp [finite,e.formula s hs hu.ne, f.arch_ne hs, e.away s hs hu.ne]

theorem finite_eq {s : ℂ} (hs : 1 < s.re) :
    finite e s = e.P s * LSeries f.coeff s := by
  have ht : 1/2 < s.re := by linarith
  rw [finite, e.formula s ht hs.ne', (f.series_eq hs).2]
  have := f.arch_ne ht
  field_simp

theorem finite_log {s : ℂ} (hs : 1 < s.re) :
    logDeriv (finite e) s = logDeriv e.P s -
      LSeries (LSeries.logMul f.coeff) s / LSeries f.coeff s := by
  have eq : finite e =ᶠ[𝓝 s] fun y => e.P y * LSeries f.coeff y := by
    filter_upwards [Complex.continuous_re.continuousAt (Ioi_mem_nhds hs)] with y hy
    exact finite_eq e hy
  have hn : e.P s * LSeries f.coeff s ≠ 0 := by
    rw [← finite_eq e hs]
    exact finite_safe e s hs.le
  have ha := f.right_abs hs
  rw [(logDeriv_congr_nhds eq).eq_of_nhds, logDeriv_fun_mul s
    (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) (e.pole_diff s)
    (LSeries_hasDerivAt ha).differentiableAt]
  rw [logDeriv_apply (f := LSeries f.coeff), LSeries_deriv ha, neg_div, sub_eq_add_neg]

theorem reflect (s : ℂ) (a : 0 < s.re) (b : s.re < 1/2) (z : f.Λ s = 0) :
    ∃ t : ℂ, 1/2 < t.re ∧ t.re < 1 ∧ f.Λ t = 0 := by
  refine ⟨1 - starRingEnd ℂ s, by simp; linarith, by simp; linarith, ?_⟩
  have he : f.ε ≠ 0 := by
    intro h
    simpa [h] using f.unit
  rw [f.equation s a (by linarith)] at z
  simpa using (mul_eq_zero.mp z).resolve_left he

def ratioGerm (z : ℂ) : ℂ :=
  (logDeriv e.P (φ z) -
   LSeries (LSeries.logMul f.coeff) (φ z) / LSeries f.coeff (φ z)) * deriv φ z

def primeGerm (p : LogData f) (z : ℂ) : ℂ :=
  (logDeriv e.P (φ z) - LSeries p.c (φ z)) * deriv φ z

theorem at_two : ∀ᶠ z : ℂ in 𝓝 0, 3/2 < (φ z).re := by
  have hφ : ContinuousAt (fun z ↦ (φ z).re) 0 :=
    (φ_analytic 0 (mem_ball_self zero_lt_one)).continuousAt.re
  exact hφ (Ioi_mem_nhds (by norm_num : (3/2 : ℝ) < (φ 0).re))

theorem ratio_eq : ratioGerm e =ᶠ[𝓝 0] fun z => logDeriv (finite e) (φ z) * deriv φ z := by
  filter_upwards [at_two] with z hz
  rw [ratioGerm, finite_log e (by linarith : 1 < (φ z).re)]

theorem primes_eq (p : LogData f) : primeGerm e p =ᶠ[𝓝 0] ratioGerm e := by
  filter_upwards [at_two] with z hz
  have hs : 1 < (φ z).re := by linarith
  have hn : LSeries f.coeff (φ z) ≠ 0 := by
    have h := finite_safe e (φ z) hs.le
    rw [finite_eq e hs] at h
    exact right_ne_zero_of_mul h
  have eq := LSeries_congr (f := f.coeff ⍟ p.c) (g := LSeries.logMul f.coeff)
    (fun {n} h => p.convolution n h) (φ z)
  rw [LSeries_convolution' (f.series_eq hs).1 (p.sums _ hz)] at eq
  rw [primeGerm, ratioGerm, ← eq, mul_div_cancel_left₀ _ hn]

theorem ratio_iff : OnLine f.Λ ↔ Bounded (Disk.coeff (ratioGerm e)) :=
  strip_test (finite_holo e) (finite_safe e) (ratio_eq e) (finite_zeros e) reflect

theorem prime_iff (p : LogData f) : OnLine f.Λ ↔ Bounded (Disk.coeff (primeGerm e p)) :=
  strip_test (finite_holo e) (finite_safe e) ((primes_eq e p).trans (ratio_eq e))
    (finite_zeros e) reflect

theorem family_iff (S : Set (Standard d)) (E : ∀ f : S, Edge f.val)
    (C : ∀ f : S, LogData f.val) :
    StandardRH S ↔ ∀ f : S, Bounded (Disk.coeff (primeGerm (E f) (C f))) :=
  forall_congr' fun f => prime_iff (E f) (C f)

#print axioms arch_ne
#print axioms arch_inv
#print axioms series_eq
#print axioms right_abs
#print axioms finite_holo
#print axioms finite_safe
#print axioms finite_zeros
#print axioms finite_eq
#print axioms finite_log
#print axioms reflect
#print axioms at_two
#print axioms ratio_eq
#print axioms primes_eq
#print axioms ratio_iff
#print axioms prime_iff
#print axioms family_iff
end GrandRH.Standard
