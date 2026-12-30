import OrbCutoff
import RateLength
import WidthPartition
import ArcRegular
import EnvelopeScale

/-!
## Exact parameter range for regular scales

The continuous endpoint is excluded by the integer number of
intervals. Below it, every sufficiently large power works.
This concerns the space of inputs only and is independent of any
lower prime-excess assumption. We use the pinned OpenAI math scale
definitions and the Orb band and partition lemmas.
-/
noncomputable section
namespace OrbArithmetic.Feasible
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

variable {q b u r n : ℕ} {P : ScaleParams}

lemma base (s : Scale q P) : 1 < q := by
  have h := s.m_ge
  rw [s.m_pow] at h
  by_contra! small
  have := Nat.pow_le_pow_left small s.u
  rw [one_pow] at this
  omega

lemma room (s : Scale q P) : P.c * s.H.card ≤ 2 * log s.b := by
  calc
    _ = ∑ _ ∈ s.H.intervals, P.c := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ ≤ s.H.logLength := Finset.sum_le_sum s.regH.length
    _ ≤ _ := length_upper s

lemma fundamental (s : Scale q P) : q ≤ s.b^2 := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have qb : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (base s))
  have l : 0 ≤ log (s.b:ℝ) := log_nonneg (by exact_mod_cast s.b_pos)
  have sub : logs s.L ⊆ Set.Icc (-log s.b) (log s.b) := by
    intro z hz
    obtain ⟨a,c⟩ := s.regL.subset (show exp z ∈ s.L.carrier from hz)
    rw [one_div,← exp_log bp,← exp_neg] at a
    exact ⟨exp_le_exp.mp a,(le_log_iff_exp_le bp).mpr c⟩
  have vol := measure_mono (μ := volume) sub
  rw [volume_logs,Real.volume_Icc,show log s.b - -log s.b = 2 * log s.b by ring,
    ENNReal.ofReal_le_ofReal_iff (by positivity),s.regL.fundamental.length] at vol
  have h : (q:ℝ) ≤ (s.b:ℝ)^2 := by
    rw [← log_le_log_iff qb (by positivity),log_pow]
    norm_num
    exact vol
  exact_mod_cast h

lemma strict (s : Scale q P) : P.c^2 * P.J < 2 := by
  apply PrimeOrb.Cutoff.strict s.m_ge P.c_pos s.regH.le_card
  rw [s.m_eq,Nat.cast_pow,log_pow]
  exact (mul_le_mul_of_nonneg_right (room s)
    (show (0:ℝ) ≤ P.J by positivity)).trans_eq (by ring)

/-- Every integral number of components in this interval is realized. -/
def Fits (P : ScaleParams) (b r : ℕ) : Prop :=
  P.c * ((P.J:ℝ) * log b) ≤ r ∧ P.c * r ≤ 2*log b

theorem permitted (s : Scale q P) : Fits P s.b s.H.card := by
  refine ⟨?_,room s⟩
  have t := s.regH.le_card
  rwa [s.m_eq,Nat.cast_pow,log_pow] at t

theorem partition (hb : 2 ≤ b) (fit : Fits P b r) :
    ∃ H : Band, RegularH b (b^P.J) P.c H ∧ H.card = r ∧
      H.carrier = Set.Icc (1/(b:ℝ)) b := by
  have b1 : 1 < (b:ℝ) := by exact_mod_cast hb
  have b0 := zero_lt_one.trans b1
  have x := log_pos b1
  have c := P.c_pos
  have big := P.J_large
  have j2 : 2 ≤ (P.J:ℝ) := by exact_mod_cast (show 2 ≤ P.J by omega)
  have j : 0 < (P.J:ℝ) := by linarith
  have hr : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) fit.1
  have n : 0 < r := by exact_mod_cast hr
  let w := 2 * log b / (r:ℝ)
  have hw : 0 < w := by unfold w; positivity
  have full : (r:ℝ)*w = 2 * log b := by unfold w; field_simp
  obtain ⟨H,sz,carrier,len⟩ := Sampling.partition (-log b) w hw r n
  rw [full,show -log b + 2*log b = log b by ring,exp_neg,exp_log b0,← one_div] at carrier
  refine ⟨H,⟨carrier.subset,?_,?_,?_⟩,sz,carrier⟩
  · rw [sz,Nat.cast_pow,log_pow]
    exact fit.1
  · rw [sz,Nat.cast_pow,log_pow,le_inv_mul_iff₀ c]
    exact fit.2.trans (mul_le_mul_of_nonneg_right j2 x.le)
  · intro i hi
    rw [len i hi]
    exact (le_div_iff₀ hr).mpr fit.2

theorem build (hq : 1 < q) (hb : 2 ≤ b) (pow : b^P.J = q^u) (cover : q ≤ b^2)
    (fit : Fits P b r) :
    ∃ s : Scale q P, s.b = b ∧ s.u = u ∧ s.H.card = r ∧
      s.H.carrier = Set.Icc (1 / (b:ℝ)) b := by
  have big := P.J_large
  have bp : 0 < b := by omega
  have b0 : 0 < (b:ℝ) := by positivity
  have q1 : 1 < (q:ℝ) := by exact_mod_cast hq
  have m8 : 8 ≤ b^P.J :=
    (Nat.pow_le_pow_left hb 3).trans (Nat.pow_le_pow_right bp (by omega : 3 ≤ P.J))
  have bm : b ≤ b^P.J := by
    simpa using Nat.pow_le_pow_right bp (by omega : 1 ≤ P.J)
  have left : 0 < 1/(b:ℝ) := by positivity
  have right := (one_mul (1/(b:ℝ))).symm.trans_lt (mul_lt_mul_of_pos_right q1 left)
  let L := Band.single left right
  have fund : L.Fundamental q := Band.fundamental_single _ _ q1 rfl
  have dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b := by
    unfold L
    rw [Band.carrier_single]
    apply Set.Icc_subset_Icc le_rfl
    rw [← mul_div_assoc,mul_one,div_le_iff₀ b0,← pow_two]
    exact_mod_cast cover
  obtain ⟨C,reg⟩ := Varying.regular hb m8 bm L fund dom
    (by unfold L;rw [Band.card_single]; exact pow_pos (pow_pos bp _) _)
  obtain ⟨H,hH,card,carr⟩ := partition hb fit
  exact ⟨⟨b,b^P.J,u,hb,rfl,pow,L,C,H,reg,hH⟩,rfl,rfl,card,carr⟩

theorem finite_iff :
    (∃ s : Scale q P, s.b = b ∧ s.u = u ∧ s.H.card = r) ↔
    1 < q ∧ 2 ≤ b ∧ b^P.J = q^u ∧ q ≤ b^2 ∧ Fits P b r := by
  constructor
  · rintro ⟨s,rfl,rfl,rfl⟩
    exact ⟨base s,s.b_ge,s.m_eq.symm.trans s.m_pow,fundamental s,permitted s⟩
  · rintro ⟨hq,hb,pow,cover,fit⟩
    obtain ⟨s,sz,su,sr,_⟩ := build hq hb pow cover fit
    exact ⟨s,sz,su,sr⟩

def start (q : ℕ) (P : ScaleParams) :=
  max 1 ⌈P.c / ((2 - P.c^2 * P.J) * log q)⌉₊

theorem powers (hq : 1 < q) (h : P.c^2 * P.J < 2) (hn : start q P ≤ n) :
    ∃ s : Scale q P, s.b = q^n ∧ s.u = n*P.J ∧
      s.H.card = ⌈P.c * (P.J * log ((q^n:ℕ):ℝ))⌉₊ ∧
      s.H.carrier = Set.Icc (1 / ((q^n:ℕ):ℝ)) ((q^n:ℕ):ℝ) := by
  have n1 : 1 ≤ n := (le_max_left _ _).trans hn
  have b : 1 < q^n := one_lt_pow₀ hq (by omega)
  have qb : q ≤ q^n := by simpa using Nat.pow_le_pow_right (by omega : 0 < q) n1
  have cover := qb.trans (show q^n ≤ (q^n)^2 by
    simpa using Nat.pow_le_pow_right (by omega : 0 < q^n) (show 1 ≤ 2 by decide))
  refine build hq b (pow_mul q n P.J).symm cover ⟨Nat.le_ceil _,?_⟩
  apply PrimeOrb.Cutoff.rounding P.c_pos
    (log_nonneg (by exact_mod_cast (show 1 ≤ q^n by omega)))
  have x : 0 < log q := log_pos (by exact_mod_cast hq)
  have g := sub_pos.mpr h
  have n' : P.c / ((2 - P.c^2 * P.J) * log q) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  rw [Nat.cast_pow,log_pow]
  exact ((div_le_iff₀ (mul_pos g x)).mp n').trans_eq (by ring)

lemma unbounded (h : ∀ᶠ n : ℕ in atTop, ∃ s : Scale q P, s.b = q^n)
    (hq : 1 < q) : (Scale.large q P).NeBot := by
  rw [Filter.neBot_iff]
  intro bad
  have empty : ∀ᶠ _s in Scale.large q P, False := by rw [bad];simp
  rw [Scale.large,eventually_comap] at empty
  obtain ⟨n,⟨s,e⟩,no⟩ := (h.and ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually empty)).exists
  exact no s e

theorem exact_range :
    (Scale.large q P).NeBot ↔ 1 < q ∧ P.c^2 * P.J < 2 := by
  constructor
  · intro h
    obtain ⟨s,_⟩ := (Filter.Eventually.of_forall (f:=Scale.large q P) (fun _ => trivial)).exists
    exact ⟨base s,strict s⟩
  · rintro ⟨hq,h⟩
    apply unbounded _ hq
    filter_upwards [eventually_ge_atTop (start q P)] with n hn
    obtain ⟨s,b,_⟩ := powers hq h hn
    exact ⟨s,b⟩

theorem inhabited :
    Nonempty (Scale q P) ↔ 1 < q ∧ P.c^2 * P.J < 2 := by
  constructor
  · rintro ⟨s⟩
    exact ⟨base s,strict s⟩
  · rintro ⟨hq,h⟩
    obtain ⟨s,_⟩ := powers hq h (le_refl (start q P))
    exact ⟨s⟩

#print axioms strict
#print axioms finite_iff
#print axioms powers
#print axioms exact_range
#print axioms inhabited
end OrbArithmetic.Feasible
