import GreenQuatGuardExchange

/-! A regular excess produces an excess in an ordinary interval of
any prescribed log length up to the dilation interval length. -/
noncomputable section
namespace GreenQuatGuard
open MeasureTheory Real Finset Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- All rational primes that can meet the core under the allowed dilations. -/
def pool : Finset Nat.Primes :=
  let H : {p : Nat.Primes | p.val ≤ ⌊s.X*(s.b:ℝ)^2⌋₊}.Finite :=
    (Set.finite_Iic _).preimage Nat.Primes.coe_nat_injective.injOn
  H.toFinset

def center (p : Nat.Primes) := log p.val - log s.X

set_option maxRecDepth 4096 in
theorem support {t : ℝ} (ht : exp t ∈ s.H.carrier) {p : Nat.Primes}
    (hp : p ∈ s.core.primes (exp t/s.X)) :
    p ∈ pool s ∧ ∃ i ∈ s.L.intervals, t ∈ Set.Icc (log i.1-center s p) (log i.2-center s p) := by
  have hm := s.regL.core_subset (s.core.mem_primes.mp hp)
  have h₁ := (s.regH.subset ht).1
  have h₂ := (s.regL.subset hm).2
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hx : 0 < s.X := Scale.X_pos s
  have hpp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  constructor
  · have he : 1 ≤ exp t * s.b := (div_le_iff₀ hb).mp h₁
    have hv : exp t * p.val ≤ (s.b:ℝ) * s.X := by
      rw [div_mul_eq_mul_div] at h₂
      exact (div_le_iff₀ hx).mp h₂
    have hh : (p.val:ℝ) ≤ s.X*s.b^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right he hpp.le,mul_le_mul_of_nonneg_right hv hb.le]
    let H : {p : Nat.Primes | p.val ≤ ⌊s.X*(s.b:ℝ)^2⌋₊}.Finite :=
      (Set.finite_Iic _).preimage Nat.Primes.coe_nat_injective.injOn
    exact H.mem_toFinset.mpr (Nat.le_floor hh)
  · obtain ⟨i,hi,h⟩ := s.L.mem_carrier.mp hm
    have ha := log_le_log (s.L.pos i hi) h.1
    have hb' := log_le_log ((s.L.pos i hi).trans_le h.1) h.2
    rw [log_mul (by positivity) hpp.ne',log_div (exp_pos _).ne' hx.ne',log_exp] at ha hb'
    refine ⟨i,hi,?_⟩
    unfold center
    constructor <;> linarith

variable {K : Type} [Field K] [NumberField K] (g : Gal(K/ℚ))

theorem from_core {t : ℝ} (ht : exp t ∈ s.H.carrier) :
    s.core.weight (exp t/s.X) (primeWeight g⁻¹) ≤
    forward s.L (pool s) (primeWeight g⁻¹) (center s) t := by
  unfold Band.weight forward
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s := s.core.primes (exp t/s.X)) (fun p hp => (support s ht hp).1)
    (fun _ _ _ => sum_nonneg fun _ _ => box_nn (primeWeight_nonneg _ _) _ _ _))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨i,hi,hm⟩ := (support s ht hp).2
  exact (box_of_mem _ hm).ge.trans (single_le_sum (fun _ _ => box_nn (primeWeight_nonneg _ _) _ _ _) hi)

/-- A sharp, fixed log-width excess at some translated position. -/
theorem window (hq : 1 < q) (hex : s.Excess g)
    {a b : ℝ} (hab : a < b) (hH : ∀ t ∈ Set.Icc a b, exp t ∈ s.H.carrier) :
    ∃ t ∈ Set.Icc (-log s.b) (log s.b),
      (b-a)/(Module.finrank ℚ K) + (b-a)*s.b/(2*s.m*log q) <
        back (pool s) (primeWeight g⁻¹) (center s) a b t := by
  by_contra! h
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  let D := (b-a)/(Module.finrank ℚ K) + (b-a)*s.b/(2*s.m*log q)
  have hx := bound s.L (pool s) (primeWeight g⁻¹) (center s) hab.le
    (C := log q/(Module.finrank ℚ K)+(s.b:ℝ)/s.m) (D := D)
    (fun t ht => (hex _ (hH t ht)).trans (from_core s g (hH t ht))) (by
      intro i hi t ht
      have h1 := (s.regL.subset (s.L.interval_subset hi ⟨le_rfl,(s.L.lt i hi).le⟩)).1
      have h2 := (s.regL.subset (s.L.interval_subset hi ⟨(s.L.lt i hi).le,le_rfl⟩)).2
      have hlo : -log s.b ≤ log i.1 := by
        simpa [one_div] using log_le_log (by positivity) h1
      exact h t ⟨hlo.trans ht.1,ht.2.trans (log_le_log ((s.L.pos i hi).trans (s.L.lt i hi)) h2)⟩)
  rw [s.regL.fundamental.length] at hx
  have hD : log q*D = (b-a)*(log q/(Module.finrank ℚ K)) + (b-a)*(s.b/s.m)/2 := by
    unfold D
    rw [mul_add]
    congr 1
    · ring
    · field_simp
  rw [hD] at hx
  linarith only [hx,mul_pos (sub_pos.mpr hab) (div_pos hb hm)]

/-- One regular interval already gives a pointwise test. -/
theorem fixed (hq : 1 < q) (hex : s.Excess g) :
    ∃ a ∈ Set.Icc (-log s.b) (log s.b), ∃ t ∈ Set.Icc (-log s.b) (log s.b),
      P.c/(Module.finrank ℚ K) + P.c*s.b/(2*s.m*log q) <
        back (pool s) (primeWeight g⁻¹) (center s) a (a+P.c) t := by
  have hm : 1 < (s.m:ℝ) := by exact_mod_cast s.m_ge
  have hcard := (mul_pos P.c_pos (log_pos hm)).trans_le s.regH.le_card
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.H.intervals.card from Nat.cast_pos.mp hcard)
  have hh : ∀ t ∈ Set.Icc (log i.1) (log i.1+P.c), exp t ∈ s.H.carrier := by
    intro t ht
    apply s.H.interval_subset hi
    refine ⟨(log_le_iff_le_exp (s.H.pos i hi)).mp ht.1,?_⟩
    apply (le_log_iff_exp_le ((s.H.pos i hi).trans (s.H.lt i hi))).mp
    linarith only [ht.2,s.regH.length i hi]
  have ha : log i.1 ∈ Set.Icc (-log s.b) (log s.b) := by
    have h := s.regH.subset (s.H.interval_subset hi ⟨le_rfl,(s.H.lt i hi).le⟩)
    have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
    exact ⟨by simpa [one_div] using log_le_log (by positivity) h.1,log_le_log (s.H.pos i hi) h.2⟩
  refine ⟨_,ha,?_⟩
  simpa only [add_sub_cancel_left] using window s g hq hex (lt_add_of_pos_right _ P.c_pos) hh

#print axioms fixed
#print axioms support
#print axioms from_core
#print axioms window
end GreenQuatGuard
