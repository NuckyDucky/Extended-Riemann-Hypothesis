import TurnFront
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import OrbSextic
import DedekindGaloisSplitCells
import Discriminant23CubicRootTrace
import Discriminant23RamifiedPrime
import DedekindRationalLogDerivative
import GaussianShortPerronBounds
import MellinDirichletKernel
import Mathlib.Analysis.Analytic.IsolatedZeros
import DedekindDiscriminant23DottieReading
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import AxisMean
import OrbitAny
import OrbitRescale
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FieldTarget
import GaussianLogDerivativeDisk
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import DedekindMixedThetaTail
import DedekindMixedTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax
import OrbitDenseRates
import OrbitDenseRound
import OrbitPacking
import OrbitGaussBox
import OrbitGaussRead
import OrbitLeader
import OrbitSignal

/-!
# Sharp prime intervals with a fixed exponent

Theorems 21.1 and 21.2 of the continuous edition. This proof uses the
Gaussian contour and cubic Frobenius infrastructure already present in
the pinned project, with new arguments for the continued quotient,
the shifted Gaussian and the sampling parameters. Component sources,
attributions and hypotheses accompany this file.
-/
/- I. Prefix sum and transfer to the original regular scales. -/
/- First component at a real scale -/
/-!
The actual regular scales and the prime reading of Sections 21 and 27.
The first component is chosen on the given scale. The point in its
interior is then chosen after the core, with no loss in the constant.
-/
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter MeasureTheory FieldTarget AggregateReceiver
open OrbArithmetic.Points
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnFront
open scoped Topology
set_option maxHeartbeats 1200000
local notation "K₀" => Discriminant23GaloisField

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- The point condition at a single scale, in the logarithmic coordinate. -/
def dip (δ : ℝ) : Prop :=
  ∃ v ∈ logs s.H, Paper.turnMass s (exp v) < log q + δ

def meanAt (l : ℝ) : ℝ :=
  (∫ v in Set.Ioc l (l+P.c), Paper.turnMass s (exp v)) / P.c

def front (δ : ℝ) : Prop :=
  ∃ i, First s i ∧ meanAt s (log i.1) < log q + δ

def test (q J : ℕ) (Δ : ℕ → ℝ) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∀ᶠ s in Scale.large q P, dip s (Δ s.b)

def firstTest (q J : ℕ) (Δ : ℕ → ℝ) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∀ᶠ s in Scale.large q P, front s (Δ s.b)

theorem mean_difference {i : ℝ × ℝ} (fi : First s i) :
    meanAt s (log i.1) - s.core.logLength =
      TurnMean.discrepancy s (log i.1) (log i.1+P.c) / P.c := by
  rw [meanAt, TurnMean.signed_identity s (le_add_of_nonneg_right P.c_pos.le) (inside s fi.1),
    add_sub_cancel_left, sub_div, mul_div_cancel_right₀ _ P.c_pos.ne']

theorem interior_of_mean {i : ℝ × ℝ} (fi : First s i) {δ : ℝ}
    (m : meanAt s (log i.1) < log q + δ) :
    ∃ y ∈ Set.Ioo (log i.1) (log i.1+P.c),
         Paper.turnMass s (exp y) < log q + δ := by
  apply TurnMean.signed_dip s (lt_add_of_pos_right _ P.c_pos) (inside s fi.1)
  rw [add_sub_cancel_left,mul_comm P.c,← div_lt_iff₀ P.c_pos,← mean_difference s fi]
  exact sub_lt_sub_right m _

theorem dip_of_front {δ : ℝ} (hm : front s δ) : dip s δ := by
  obtain ⟨i, fi, m⟩ := hm
  obtain ⟨y, hy, low⟩ := interior_of_mean s fi m
  exact ⟨y, inside s fi.1 ⟨hy.1,hy.2.le⟩,low⟩

theorem dip_mono {δ η : ℝ} (h : δ ≤ η) (hδ : dip s δ) : dip s η := by
  obtain ⟨v,hv,lt⟩ := hδ
  exact ⟨v,hv,lt.trans_le (add_le_add_right h _)⟩

/-- Part (iii) implies (iv) of Theorem 21.1, with the same function Δ. -/
theorem test_of_first {J : ℕ} {Δ : ℕ → ℝ}
    (h : firstTest q J Δ) : test q J Δ := by
  intro P e
  filter_upwards [h P e] with s hs using dip_of_front s hs

theorem all_to_one {J : ℕ} {Δ : ℕ → ℝ}
    (h : ∀ q : ℕ, 1 < q → test q J Δ) : ∃ q : ℕ, 1 < q ∧ test q J Δ :=
  ⟨2,by decide,h 2 (by decide)⟩

/-- Same sixfold weight at every prime in the core. -/
theorem dip_iff :
    dip s (6*(s.b:ℝ)/s.m) ↔
      ¬ BandExcess s.b s.m q s.H s.core 6 (derivedAverage K₀) := by
  constructor
  · rintro ⟨y,hy,lt⟩ bad
    have hm : exp y ∈ s.H.carrier := hy
    rw [Paper.turn_band _ _ hm,mul_div_assoc] at lt
    have contra := bad _ hm
    rw [show Xval s.b s.m = s.X from rfl] at contra
    norm_num at contra
    linarith only [lt,contra]
  · intro good
    unfold BandExcess at good
    push Not at good
    obtain ⟨x,hx,lt⟩ := good
    have pos : 0 < x := lt_of_lt_of_le (by have := s.b_pos; positivity) (s.regH.subset hx).1
    refine ⟨log x,show exp (log x) ∈ s.H.carrier by rwa [exp_log pos],?_⟩
    rw [exp_log pos,Paper.turn_band _ _ hx,mul_div_assoc]
    rw [show Xval s.b s.m = s.X from rfl] at lt
    norm_num at lt
    linarith only [lt]

def original (J b : ℕ) : ℝ := 6*(b:ℝ)/((b:ℝ)^J)
def reduced (J : ℕ) (ε : ℝ) (b : ℕ) : ℝ := ε/((b:ℝ)^J*(b:ℝ)^49)

/-- The full quantifiers in Corollary 21.2 coincide with those of the receiver. -/
theorem all_exponents_iff :
    (∃ q : ℕ, 1 < q ∧ ∀ J : ℕ, 100000 ≤ J → test q J (original J)) ↔
    AggregateNoExcess K₀ := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    intro P
    filter_upwards [h P.J P.J_large P rfl] with s low
    apply (dip_iff s).mp
    rw [s.m_eq,Nat.cast_pow]
    exact low
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    intro J _ P hp
    filter_upwards [h P] with s low
    have d := (dip_iff s).mpr low
    rw [s.m_eq,Nat.cast_pow,hp] at d
    exact d

theorem reduced_le (J b : ℕ) (hb : 1 ≤ b) : reduced J 6 b ≤ original J b := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hpos : 0 < (b:ℝ) := zero_lt_one.trans_le h
  unfold reduced original
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 6 * (b:ℝ)^J * ((b:ℝ)^50) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)
    _ = _ := by ring

/-- Converse of 21.2. One base, the stated constant 6 and all fixed J suffice. -/
theorem converse_allJ {q : ℕ} (hq : 1 < q)
    (h : ∀ J : ℕ, 100000 ≤ J → firstTest q J (reduced J 6)) :
    AggregateNoExcess K₀ := by
  apply all_exponents_iff.mp
  refine ⟨q,hq,?_⟩
  intro J hj P e
  filter_upwards [test_of_first (h J hj) P e] with s hs
  exact dip_mono s (reduced_le J s.b s.b_pos) hs


open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Sharp
open scoped Classical

/-- Lower half of the condition Δ(b) = b^(-θ+o(1)). Only this half
is used for the upper estimate. -/
def LowerPower (θ : ℝ) (Δ : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop, exp ((-θ-ε)*log b) ≤ Δ b

def UpperPower (θ : ℝ) (Δ : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop, Δ b ≤ exp ((-θ+ε)*log b)

/-- Only the upper side of a sharp interval estimate is needed here.
The width is fixed before the cutoff. The interval is left closed. -/
def sharpUpper (c κ : ℝ) :=
  ∀ t : ℝ, 0 < t → t < κ → ∀ᶠ y : ℝ in atTop,
    cut TurnMean.turn (y+c) - cut TurnMean.turn y ≤ c + exp (-t*y)

def span (P : ScaleParams) : ℝ := 2*P.J + 98 + P.c^2*P.J

theorem span_pos (P : ScaleParams) : 0 < span P := by
  unfold span
  positivity

theorem first_start {i : ℝ × ℝ} (fi : First s i) {v : ℝ} (hv : v ∈ logs s.core) :
    span P * log s.b - P.c ≤ v - (log i.1 + P.c - log s.X) := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have f := left_endpoint s fi
  have eq : log s.m = (P.J:ℝ) * log s.b := by rw [s.m_eq,Nat.cast_pow,log_pow]
  rw [eq] at f
  rw [span,s.X_eq,log_mul (by positivity) (by positivity),log_pow,log_pow,eq]
  push_cast
  linarith only [f,(TurnSquare.core_subset s hv).1]

theorem first_upper {i : ℝ × ℝ} (fi : First s i) {E : ℝ} (eh : 0 ≤ E)
    (h : ∀ y : ℝ, span P * log s.b - P.c ≤ y →
      cut TurnMean.turn (y+P.c) - cut TurnMean.turn y ≤ P.c + E) :
    meanAt s (log i.1) ≤ log q + log q / P.c * E := by
  let l := log i.1
  let x := l-log s.X
  let z := l+P.c-log s.X
  have xz : x ≤ z := sub_le_sub_right (le_add_of_nonneg_right P.c_pos.le) _
  obtain ⟨_,intg,eq⟩ := interchange (s.regL.core_subset.trans s.regL.subset) x z TurnMean.turn
  have aux : ∀ v ∈ logs s.core, slice TurnMean.turn x z v ≤ P.c + E := by
    intro v hv
    rw [Peak.slice,between_sum _ (exp_pos _) (exp_le_exp.mpr (sub_le_sub_left xz _)),
      log_exp,log_exp,show v-x = v-z+P.c by unfold x z; ring]
    exact h _ (first_start s fi hv)
  have hi := setIntegral_mono_on intg (integrableOn_const (C := P.c+E)
    (finite_logs s.core)) (logs_measurable s.core) aux
  rw [setIntegral_const,real_logs,smul_eq_mul] at hi
  have h' := hi.trans (mul_le_mul_of_nonneg_right (TurnMean.core_le s)
    (add_nonneg P.c_pos.le eh))
  rw [meanAt,(TurnMean.area_eq s (le_add_of_nonneg_right P.c_pos.le) (inside s fi.1)).2,
    eq,div_le_iff₀ P.c_pos]
  convert h' using 1
  have := P.c_pos
  field_simp

theorem first_of_upper (hq : 1 < q) {θ t κ : ℝ} {Δ : ℕ → ℝ}
    (hΔ : LowerPower θ Δ) (bound : sharpUpper P.c κ)
    (ht : 0 < t) (tk : t < κ) (gap : θ < t * span P) :
    ∀ᶠ u in Scale.large q P, front u (Δ u.b) := by
  let ε := (t*span P-θ)/2
  have ep : 0 < ε := half_pos (sub_pos.mpr gap)
  have qpos : 0 < log q := log_pos (by exact_mod_cast hq)
  have rpos := div_pos qpos P.c_pos
  have grow : Tendsto (fun u : Scale q P => log u.b) (Scale.large q P) atTop :=
    tendsto_log_atTop.comp Scale.tendsto_b_real
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (bound t ht tk)
  filter_upwards [Scale.tendsto_b.eventually (hΔ ε ep),
    (grow.const_mul_atTop (span_pos P)).eventually (eventually_ge_atTop (Y+P.c)),
    (grow.const_mul_atTop ep).eventually
      (eventually_gt_atTop (log (log q/P.c)+t*P.c))] with u hp hy hz
  obtain ⟨i,fi⟩ := first_exists u
  refine ⟨i,fi,?_⟩
  have start : Y ≤ span P * log u.b - P.c := by linarith only [hy]
  let E := exp (-t*(span P * log u.b - P.c))
  have h : ∀ y : ℝ, span P * log u.b - P.c ≤ y →
      cut TurnMean.turn (y+P.c) - cut TurnMean.turn y ≤ P.c + E := by
    intro y ry
    exact (hY y (start.trans ry)).trans (add_le_add_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ry (neg_nonpos.mpr ht.le))) _)
  apply lt_of_le_of_lt (first_upper u fi (exp_pos _).le h)
  apply add_lt_add_right
  refine lt_of_lt_of_le ?_ hp
  rw [← log_lt_log_iff (mul_pos rpos (exp_pos _)) (exp_pos _),
    log_mul rpos.ne' (exp_pos _).ne',log_exp]
  rw [log_exp]
  dsimp only [ε] at hz ⊢
  linarith only [hz]

/-- This version pays any strict exponent margin, even one depending on c. -/
theorem first_with_margin (hq : 1 < q) {θ κ : ℝ} {Δ : ℕ → ℝ} (hθ : 0 < θ)
    (hΔ : LowerPower θ Δ) (bound : sharpUpper P.c κ) (gap : θ < κ * span P) :
    ∀ᶠ u in Scale.large q P, front u (Δ u.b) := by
  have sp := span_pos P
  obtain ⟨t,lo,hi⟩ := exists_between ((div_lt_iff₀ sp).mpr gap)
  exact first_of_upper hq hΔ bound ((div_pos hθ sp).trans lo) hi ((div_lt_iff₀ sp).mp lo)

/-- Exact implication to the first interval in 21.1 from a sharp cut
estimate of exponent θ/(2J+98). This is where c²J gives strictness. -/
theorem first_for_all_bases {J : ℕ} {θ : ℝ} {Δ : ℕ → ℝ}
    (hθ : 0 < θ) (hΔ : LowerPower θ Δ)
    (h : ∀ c : ℝ, 0 < c → sharpUpper c (θ/(2*J+98))) :
    ∀ q : ℕ, 1 < q → firstTest q J Δ := by
  intro q hq P hj
  have p := P.c_pos
  have j : 0 < P.J := lt_of_lt_of_le (by decide) P.J_large
  apply first_with_margin hq hθ hΔ (h P.c p)
  rw [← hj,span,div_mul_eq_mul_div,lt_div_iff₀ (by positivity : (0:ℝ)<2*P.J+98)]
  apply mul_lt_mul_of_pos_left _ hθ
  exact lt_add_of_pos_right _ (by positivity)


theorem reduced_lower (J : ℕ) {a : ℝ} (ha : 0 < a) :
    LowerPower ((J:ℝ)+49) (reduced J a) := by
  intro ε he
  have grow : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    (grow.const_mul_atTop he).eventually (eventually_ge_atTop (-log a))] with b hb hx
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [reduced, ← log_le_log_iff (exp_pos _) (by positivity),log_exp, log_div ha.ne'
      (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [hx]

theorem reduced_at_half (h : ∀ c : ℝ, 0 < c → sharpUpper c (1/2)) :
    ∀ (J : ℕ) (a : ℝ), 0 < a → ∀ q : ℕ, 1 < q → firstTest q J (reduced J a) := by
  intro J a ha
  apply first_for_all_bases (by positivity) (reduced_lower J ha)
  have id : ((J:ℝ)+49) / (2*J+98) = 1/2 := by
    have : 0 < (2:ℝ)*J+98 := by positivity
    field_simp
    ring
  rw [id]
  exact h

/-- In particular the same sharp cut estimate supplies the full aggregate. -/
theorem aggregate_at_half (h : ∀ c : ℝ, 0 < c → sharpUpper c (1/2)) :
    AggregateNoExcess K₀ := by
  apply converse_allJ (q := 2) (by decide)
  exact fun J _ => reduced_at_half h J 6 (by norm_num) 2 (by decide)

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.mean_difference
#print axioms PrimeOrb.Continuous.interior_of_mean
#print axioms PrimeOrb.Continuous.dip_of_front
#print axioms PrimeOrb.Continuous.dip_mono
#print axioms PrimeOrb.Continuous.test_of_first
#print axioms PrimeOrb.Continuous.all_to_one
#print axioms PrimeOrb.Continuous.dip_iff
#print axioms PrimeOrb.Continuous.all_exponents_iff
#print axioms PrimeOrb.Continuous.reduced_le
#print axioms PrimeOrb.Continuous.converse_allJ
#print axioms PrimeOrb.Continuous.span_pos
#print axioms PrimeOrb.Continuous.first_start
#print axioms PrimeOrb.Continuous.first_upper
#print axioms PrimeOrb.Continuous.first_of_upper
#print axioms PrimeOrb.Continuous.first_with_margin
#print axioms PrimeOrb.Continuous.first_for_all_bases
#print axioms PrimeOrb.Continuous.reduced_lower
#print axioms PrimeOrb.Continuous.reduced_at_half
#print axioms PrimeOrb.Continuous.aggregate_at_half

end

/- The combined series -/
/- The regular primes -/
/-!
The actual rational-prime-power coefficients for Lemma 25.1 away from 23.
The construction of the three prime ideals and the split tests in
unramified_mass follow discriminant23CubicRootCount_eq_split_indicators
in Discriminant23CubicRootTrace.lean. We retain every positive exponent
and work with the residue-degree masses before multiplying by log p.
-/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget Finset IsDedekindDomain NumberField
open SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField
attribute [local instance 3000] instDecidableEqFin
open private inertiaDegIn_rat_eq sexticSplit_iff_inertiaDegIn from Discriminant23FactorialTwoCutoff
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private perm_cube_eq_one_iff_sign from S3QuadraticSign
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
set_option maxHeartbeats 2300000
set_option maxRecDepth 7300

theorem fixes_iff (σ : Gal(L23/ℚ)) :
    σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ σ^3 = 1 := by
  rw [← discriminant23_sign_eq_one_iff_fixes_quadratic,discriminant23PermutationSign]
  have h := perm_cube_eq_one_iff_sign (discriminant23GaloisPermutation σ)
  rw [← map_pow, ← map_one discriminant23GaloisPermutation,
    discriminant23GaloisPermutation.injective.eq_iff] at h
  exact (h.trans (by rw [Units.ext_iff]; rfl)).symm

theorem two_or_three (σ : Gal(L23/ℚ)) : σ^3 = 1 ∨ σ^2 = 1 := by
  have all : ∀ g : Equiv.Perm (Fin 3), g^3 = 1 ∨ g^2 = 1 := by decide +kernel
  have h := all (discriminant23GaloisPermutation σ)
  rw [← map_pow,← map_pow,← map_one discriminant23GaloisPermutation,
      discriminant23GaloisPermutation.injective.eq_iff,
      discriminant23GaloisPermutation.injective.eq_iff] at h
  exact h

open scoped Classical

theorem six_power (σ : Gal(L23/ℚ)) (k : ℕ) :
    (if σ^k = 1 then 6 else 0) +
      (if (σ ≠ 1 ∧ σ^3 = 1) ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * (if (σ^k)^3 = 1 then 2 else 0) := by
  by_cases h : σ = 1
  · simp [h]
  by_cases hc : σ^3 = 1
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr hc
    have ho : orderOf σ = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
        (fun e => h (orderOf_eq_one_iff.mp e))
    have cond : σ^k = 1 ↔ 3 ∣ k := by rw [← orderOf_dvd_iff_pow_eq_one,ho]
    have he : (σ^k)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hc,one_pow]
    by_cases h3 : 3 ∣ k <;> simp [he,cond,h,hc,h3]
  · have h2 := (two_or_three σ).resolve_left hc
    have he : (σ^k)^3 = σ^k := by
      rw [pow_succ,← pow_mul,mul_comm k,pow_mul,h2,one_pow,one_mul]
    by_cases e : σ^k = 1 <;> simp [he,hc,e]

theorem unramified_mass {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) (k : ℕ) :
    residueDegreeMass L23 p k + (if Sextic.tag23 p = 2 ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * residueDegreeMass F23 p k := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let q := cutoffRationalPrime hp
  have hNorm : q.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  let : q.asIdeal.IsMaximal := q.isMaximal
  obtain ⟨Q₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 ℚ) (S := 𝓞 F23) q.asIdeal
  let Q : HeightOneSpectrum (𝓞 F23) :=
    ⟨Q₀.val, Q₀.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q₀.property⟩
  let hQ : Q.asIdeal.LiesOver q.asIdeal := Q₀.property.2
  let : Q.asIdeal.LiesOver q.asIdeal := hQ
  let : Q.asIdeal.IsMaximal := Q.isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 L23) Q.asIdeal
  let P : HeightOneSpectrum (𝓞 L23) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver Q.ne_bot P₀.property⟩
  let hP : P.asIdeal.LiesOver Q.asIdeal := P₀.property.2
  let : P.asIdeal.LiesOver Q.asIdeal := hP
  let hOver : P.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
  let : P.asIdeal.LiesOver q.asIdeal := hOver
  let σ := discriminant23RationalFrobenius P
  have hσ := discriminant23RationalFrobenius_isArith P
  have hDisc := discriminant23_not_dvd_discr hp h23
  have hOrder := orderOf_isArithFrobAt_eq_inertiaDeg q P hOver
    (discriminant23_galois_unramified_at_rat_prime q (hNorm.trans_ne h23) P hOver) σ hσ
  have hTop : σ = 1 ↔ rationalPrimeSplitsCompletely L23 p := by
    rw [sexticSplit_iff_inertiaDegIn hp hDisc.2, ← orderOf_eq_one_iff, hOrder]
    change _ ↔ q.asIdeal.inertiaDegIn (𝓞 L23) = 1
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)]
  have hBot : σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ rationalPrimeSplitsCompletely F23 p := by
    have hFix := discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23) Q P hQ hP σ hσ 1
    simp only [pow_one, Nat.dvd_one] at hFix
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hCount := galois_unramified_prime_count F23 hp hDisc.1
    have hf : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [hFix, ← hf]
    change I.inertiaDegIn (𝓞 F23) = 1 ↔ _
    change (I.primesOver (𝓞 F23)).ncard * I.inertiaDegIn (𝓞 F23) = Module.finrank ℚ F23 at hCount
    constructor
    · intro h
      exact (mul_one _).symm.trans (h ▸ hCount)
    · intro h
      change (I.primesOver (𝓞 F23)).ncard = Module.finrank ℚ F23 at h
      rw [h] at hCount
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hCount.trans (mul_one _).symm)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have top : I.inertiaDegIn (𝓞 L23) ∣ k ↔ σ ^ k = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,hOrder]
    have f : I.inertiaDegIn (𝓞 L23) = P.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq L23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)
    rw [f]
  have bot : I.inertiaDegIn (𝓞 F23) ∣ k ↔ (σ ^ k)^3 = 1 := by
    have f : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [f, ← fixes_iff]
    exact (discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23)
      Q P hQ hP σ hσ k).symm
  have tag : Sextic.tag23 p = 2 ↔ σ ≠ 1 ∧ σ^3 = 1 := by
    rw [← fixes_iff,hBot,Ne,hTop,Sextic.tag23]
    by_cases h : rationalPrimeSplitsCompletely L23 p
    · simp [h]
    by_cases g : rationalPrimeSplitsCompletely F23 p
    · simp [h,g]
    · simp [h,g]
  rw [residueDegreeMass_of_unramified_galois_prime L23 hp hDisc.2,
      residueDegreeMass_of_unramified_galois_prime F23 hp hDisc.1,
      discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank]
  dsimp only [I] at top bot
  simp only [tag,top,bot]
  exact six_power σ k

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.fixes_iff
#print axioms PrimeOrb.Continuous.two_or_three
#print axioms PrimeOrb.Continuous.six_power
#print axioms PrimeOrb.Continuous.unramified_mass

end

/- The prime 23. From the checked Ramified/Ramified.lean supplied for this proof. -/
/-! Masses over the integer ideal (23). The sextic argument adapts the
checked IdentityField.lean:125–196 from work/lean-night/proofs.
The quadratic calculation works directly over ℤ, avoiding a base change
from the earlier calculation over the integers of ℚ. -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget SuperZetaResearch.Discriminant23SplitMass IsDedekindDomain
open NumberField Finset
open scoped NumberField Classical
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "W" => Discriminant23GaloisField
local notation "v23" => discriminant23RamifiedPrime
local notation "I23" => (Ideal.span {((23 : ℕ) : ℤ)})
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

private theorem over_23 : (v23).asIdeal.LiesOver I23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  refine ⟨Ideal.IsMaximal.eq_of_le (inferInstance : (I23).IsMaximal)
    (Ideal.comap_ne_top _ (v23).isPrime.ne_top) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem]
  change algebraMap ℤ (𝓞 F23) (23 : ℤ) ∈ (v23).asIdeal
  simpa only [map_ofNat, discriminant23_ramifiedPrime_absNorm, Nat.cast_ofNat] using
    Ideal.absNorm_mem (v23).asIdeal

private theorem lower_primes_23 : primesOverFinset I23 (𝓞 F23) = {(v23).asIdeal} := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext q
  rw [mem_primesOverFinset_iff hI, Finset.mem_singleton]
  constructor
  · rintro ⟨hq,ho⟩
    let : q.LiesOver I23 := ho
    have h23 : (23 : 𝓞 F23) ∈ q := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver q I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    apply Eq.symm
    apply (v23).isMaximal.eq_of_le hq.ne_top
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    apply hq.mem_of_pow_mem 2
    rw [discriminant23_ramifiedGenerator_sq]
    exact q.neg_mem h23
  · rintro rfl
    exact ⟨(v23).isPrime, over_23⟩

theorem lower_23_mass (k : ℕ) :
    FieldTarget.residueDegreeMass (FieldTarget.discriminant23QuadraticSubfield : Type) 23 k = 1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (v23).asIdeal.LiesOver I23 := over_23
  let : (v23).asIdeal.IsPrime := (v23).isPrime
  have hf : (v23).asIdeal.inertiaDeg ℤ = 1 := by
    apply Nat.pow_right_injective (by decide : 1 < 23)
    change 23 ^ (v23).asIdeal.inertiaDeg ℤ = (23:ℕ)^1
    rw [Ideal.pow_inertiaDeg 23 (v23).asIdeal, discriminant23_ramifiedPrime_absNorm, pow_one]
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter, lower_primes_23, Finset.sum_singleton]
  simp [hf]

/-- The principal ideal above 23 has relative residue degree one. -/
private theorem relative_23 (P : HeightOneSpectrum (𝓞 W)) (ho : P.asIdeal.LiesOver (v23).asIdeal) :
    P.asIdeal.inertiaDeg (𝓞 F23) = 1 := by
  have h := discriminant23_pairedClassLogWeight_eq v23 P ho 1
  rw [discriminant23PairedClassLogWeight, discriminant23_classWeight_at_ramifiedPrime,
    discriminant23_classWeight_at_ramifiedPrime] at h
  by_contra hn
  norm_num [Nat.dvd_one,hn] at h

/-- Over 23, containing 23 and containing the ramified generator are equivalent. -/
private theorem primes_23 :
    primesOverFinset I23 (𝓞 W) = primesOverFinset (v23).asIdeal (𝓞 W) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext P
  rw [mem_primesOverFinset_iff hI, mem_primesOverFinset_iff (v23).ne_bot]
  constructor
  · rintro ⟨hP, ho⟩
    let : P.LiesOver I23 := ho
    have h23 : (23 : 𝓞 W) ∈ P := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver P I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    refine ⟨hP, ⟨(v23).isMaximal.eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_⟩⟩
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    change algebraMap (𝓞 F23) (𝓞 W) discriminant23RamifiedGenerator ∈ P
    apply hP.mem_of_pow_mem 2
    rw [← map_pow, discriminant23_ramifiedGenerator_sq, map_neg, map_ofNat]
    exact P.neg_mem h23
  · rintro ⟨hP, ho⟩
    let : P.LiesOver (v23).asIdeal := ho
    let : (v23).asIdeal.LiesOver I23 := over_23
    exact ⟨hP, Ideal.LiesOver.trans _ (v23).asIdeal _⟩

theorem upper_23_mass (k : ℕ) : residueDegreeMass W 23 k = 3 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  let : (v23).asIdeal.IsMaximal := (v23).isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 W) (v23).asIdeal
  let P : HeightOneSpectrum (𝓞 W) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver (v23).ne_bot P₀.property⟩
  have card := discriminant23_relative_prime_count_mul_residue_degree v23 P P₀.property.2
  rw [relative_23 P P₀.property.2, mul_one] at card
  have hI : I23 ≠ ⊥ := by simp
  have one (Q : Ideal (𝓞 W)) (hQ : Q ∈ primesOverFinset I23 (𝓞 W)) :
      Q.inertiaDeg ℤ = 1 := by
    obtain ⟨hp,ho⟩ := (mem_primesOverFinset_iff hI (𝓞 W)).mp hQ
    let : Q.IsPrime := hp
    let : Q.LiesOver I23 := ho
    rw [primes_23] at hQ
    have hv := (mem_primesOverFinset_iff (v23).ne_bot (𝓞 W)).mp hQ
    let : Q.LiesOver (v23).asIdeal := hv.2
    let Z : HeightOneSpectrum (𝓞 W) := ⟨Q,hp,Ideal.ne_bot_of_mem_primesOver (v23).ne_bot hv⟩
    have hf : Q.inertiaDeg (𝓞 F23) = 1 := relative_23 Z hv.2
    have hn := Ideal.absNorm_pow_inertiaDeg (v23).asIdeal Q
    rw [discriminant23_ramifiedPrime_absNorm,hf] at hn
    exact Nat.pow_right_injective (by decide : 1 < 23) ((Ideal.pow_inertiaDeg 23 Q).trans hn.symm)
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter]
  calc
    _ = ∑ _Q ∈ primesOverFinset I23 (𝓞 W), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      simp only [one Q hQ, one_dvd, ite_true]
    _ = 3 := by rw [primes_23]; simpa using card

#print axioms lower_23_mass
#print axioms upper_23_mass
end PrimeOrb.Continuous
end

/- The coefficient majorant -/
/-!
An upper estimate on closed integer intervals with a fixed nonnegative majorant.
The prefix identity and the induction for partial_sum follow PhaseAbel29.lean
in work/phase-abel29 (lines 10–48). The following transfer uses
left-closed prime windows and permits every exponent 0 < κ ≤ 1.
-/
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter Finset OrbArithmetic.Sharp
open scoped Classical Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
def D (d : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.Icc 1 n, d i) - n

lemma D_step (d : ℕ → ℝ) (n : ℕ) :
    d (n+1) = 1 + D d (n+1) - D d n := by
  unfold D
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
  ring

theorem partial_sum (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {e : ℝ} (he : 0 ≤ e) (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ e*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤
      (1+e)*(Real.log b-Real.log a)+1/a+e+D d b/b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast ha
    have lo := (abs_le.mp (hd (a-1) le_rfl (by omega))).1
    have step := D_step d (a-1)
    rw [Nat.sub_add_cancel ha] at step
    rw [Nat.cast_sub ha,Nat.cast_one] at lo
    rw [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_zero, zero_add]
    field_simp
    linarith
  | succ b hab ih =>
    have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
    have hh := (abs_le.mp (hd b (by omega) (by omega))).2
    have hl := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (b:ℝ)+1))
    rw [Real.log_div hp.ne' (by positivity)] at hl
    have hlog : 1/((b:ℝ)+1) ≤ Real.log ((b:ℝ)+1) - Real.log b := by
      rw [show 1/((b:ℝ)+1) = 1 - b/((b:ℝ)+1) by field_simp;ring]
      linarith
    have inc : D d b / b + d (b+1) / ((b:ℝ)+1) ≤
        (1+e)*(Real.log ((b:ℝ)+1) - Real.log b) + D d (b+1)/((b:ℝ)+1) := by
      apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ 1+e)) _)
      rw [D_step d b]
      field_simp
      linarith
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one]
    linarith only [inc,ih (fun k hk h => hd k hk (by omega))]


/-- This condition may be imposed after any fixed finite exceptional set. -/
def covers (d : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ n : ℕ, N ≤ n → 0 ≤ d n) ∧
    ∀ p : Nat.Primes, N ≤ p.val → TurnMean.turn p ≤ d p.val / p.val

def prefixRate (d : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < κ → ∀ᶠ k : ℕ in atTop,
    |D d k| ≤ exp (-t*log k) * k

theorem primes_below_closed {d : ℕ → ℝ} {N : ℕ} (hd : covers d N)
    {y c : ℝ} (hc : 0 ≤ c) (hn : N ≤ ⌈exp y⌉₊) :
    cut TurnMean.turn (y+c) - cut TurnMean.turn y ≤
      ∑ n ∈ Finset.Icc ⌈exp y⌉₊ ⌊exp (y+c)⌋₊, d n / n := by
  let A := lower (y+c) \ lower y
  have eq : ∑ p ∈ A, TurnMean.turn p = cut TurnMean.turn (y+c) - cut TurnMean.turn y :=
    sum_sdiff_eq_sub fun _ hp => mem_lower.mpr
      ((mem_lower.mp hp).trans_le (le_add_of_nonneg_right hc))
  have sub (p : Nat.Primes) (hp : p ∈ A) :
      p.val ∈ Finset.Icc ⌈exp y⌉₊ ⌊exp (y+c)⌋₊ := by
    unfold A at hp
    rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt] at hp
    rw [Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (exp_pos _).le]
    exact ⟨(le_log_iff_exp_le (ppos p)).mp hp.2, (log_le_iff_le_exp (ppos p)).mp hp.1.le⟩
  rw [← eq]
  calc
    _ ≤ ∑ p ∈ A, d p.val / p.val :=
      sum_le_sum fun p hp => hd.2 p (hn.trans (Finset.mem_Icc.mp (sub p hp)).1)
    _ = ∑ n ∈ A.image (fun p => p.val), d n / n :=
      by
        symm
        apply Finset.sum_image
        intro p _ q _ h
        exact Subtype.ext h
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr sub
      · intro n h _
        exact div_nonneg (hd.1 n (hn.trans (Finset.mem_Icc.mp h).1)) (by positivity)

theorem closed_upper (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {y c E : ℝ} (lo : exp y ≤ a) (hi : (b:ℝ) ≤ exp (y+c))
    (hh : 1/(a:ℝ) ≤ E) (he : 0 ≤ E)
    (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ E*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤ c + (c+3)*E := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
  have w : log b-log a ≤ c := by
    linarith only [(le_log_iff_exp_le ap).mpr lo,(log_le_iff_le_exp bp).mpr hi]
  have e : D d b/b ≤ E := (div_le_iff₀ bp).mpr (abs_le.mp (hd b (by omega) le_rfl)).2
  apply (partial_sum d ha hab he hd).trans
  linarith only [e, hh, mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ 1+E)]

theorem below_ceil {y : ℝ} (hy : 1 ≤ y) :
    exp (y-1) ≤ ((⌈exp y⌉₊-1:ℕ):ℝ) := by
  have hp : 1 ≤ ⌈exp y⌉₊ := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have h : 1 ≤ exp (y-1) := one_le_exp_iff.mpr (sub_nonneg.mpr hy)
  have e : 2 * exp (y-1) ≤ exp y := by
    calc
      _ ≤ exp 1 * exp (y-1) := mul_le_mul_of_nonneg_right
        (by linarith only [add_one_le_exp (1:ℝ)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  rw [Nat.cast_sub hp,Nat.cast_one]
  linarith only [e,h,Nat.le_ceil (exp y)]

/-- A signed summatory bound with its exact integer endpoint k = ceil(exp y)-1
is sufficient for every positive fixed width c. -/
theorem upper_of_prefix {d : ℕ → ℝ} {N : ℕ} {κ c t : ℝ} (hc : 0 < c)
    (hd : covers d N) (hk : κ ≤ 1) (rate : prefixRate d κ) (ht : 0 < t) (tk : t < κ) :
    ∀ᶠ y : ℝ in atTop,
      cut TurnMean.turn (y+c) - cut TurnMean.turn y ≤ c + exp (-t*y) := by
  obtain ⟨r,tr,rk⟩ := exists_between tk
  have rp := ht.trans tr
  obtain ⟨K,hK⟩ := eventually_atTop.mp (rate r rp rk)
  have lim : Tendsto (fun y : ℝ => exp (y-1)) atTop atTop :=
    by
      apply tendsto_exp_atTop.comp
      apply tendsto_atTop.2
      intro z
      filter_upwards [eventually_ge_atTop (z+1)] with y hy
      linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    lim.eventually (eventually_ge_atTop ((max K N:ℕ):ℝ)),
    (tendsto_id.const_mul_atTop (sub_pos.mpr tr)).eventually
       (eventually_ge_atTop (log (c+3)+r))] with y hy hl hcost
  let a := ⌈exp y⌉₊
  let b := ⌊exp (y+c)⌋₊
  have ha : 1 ≤ a := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have hn : max K N ≤ a-1 := Nat.cast_le.mp (hl.trans (below_ceil hy))
  refine (primes_below_closed hd hc.le ((le_max_right K N).trans (hn.trans
    (Nat.sub_le _ _)))).trans ?_
  by_cases hab : a ≤ b
  · let E := exp (-r*(y-1))
    have hE : 1/(a:ℝ) ≤ E := by
      rw [one_div]
      calc
        _ ≤ (exp y)⁻¹ := inv_anti₀ (exp_pos _) (Nat.le_ceil _)
        _ ≤ E := by
          rw [← exp_neg]
          apply exp_le_exp.mpr
          linarith only [mul_le_mul_of_nonneg_right (rk.le.trans hk) (sub_nonneg.mpr hy)]
    have hh (k : ℕ) (ka : a-1 ≤ k) (_ : k ≤ b) : |D d k| ≤ E*k := by
      have ey := (below_ceil hy).trans (Nat.cast_le.mpr ka)
      have kp := (exp_pos _).trans_le ey
      exact (hK k (((le_max_left K N).trans hn).trans ka)).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          ((le_log_iff_exp_le kp).mpr ey) (neg_nonpos.mpr rp.le))) (Nat.cast_nonneg _))
    refine (closed_upper d ha hab (Nat.le_ceil _) (Nat.floor_le (exp_pos _).le)
      hE (exp_pos _).le hh).trans (add_le_add_right ?_ _)
    rw [← log_le_log_iff (mul_pos (by positivity) (exp_pos _)) (exp_pos _),
      log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp]
    change log (c+3) + r ≤ (r-t)*y at hcost
    linarith only [hcost]
  · rw [Finset.Icc_eq_empty hab,Finset.sum_empty]
    positivity

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The nonnegative *prescribed* coefficients of Lemma 25.1. The identification
of their series with the logarithmic derivative is a separate assertion. -/
def presents (n : ℕ) (u : ℕ × ℕ) :=
  Nat.Prime u.1 ∧ 0 < u.2 ∧ n = u.1 ^ u.2

def localValue (p j : ℕ) : ℝ :=
  if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ j then 3 * log p else 0

def coeff (n : ℕ) : ℝ :=
  if h : ∃ u, presents n u then localValue h.choose.1 h.choose.2 else 0

theorem coeff_power {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    coeff (p^j) = localValue p j := by
  have h : ∃ u, presents (p^j) u := ⟨(p,j),hp,hj,rfl⟩
  rw [coeff,dite_eq_left h]
  obtain ⟨hr,hs,he⟩ := h.choose_spec
  obtain ⟨e,f⟩ := hp.pow_inj' hr hj.ne' hs.ne' he
  rw [← e,← f]

theorem coeff_off {n : ℕ} (h : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j) :
    coeff n = 0 := by
  refine dite_eq_right ?_
  exact fun ⟨u,hu⟩ => h ⟨u.1,u.2,hu⟩

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  split
  · rename_i h
    have hp := log_pos (show 1 < (h.choose.1:ℝ) by exact_mod_cast h.choose_spec.1.one_lt)
    unfold localValue
    split <;> positivity
  · exact le_rfl

theorem prime_identity (p : Nat.Primes) (hne : p.val ≠ 23) :
    TurnMean.turn p = (1-1/(p.val:ℝ)) * (coeff p.val / p.val) := by
  have ep : coeff p.val = localValue p.val 1 := by
    simpa only [pow_one] using coeff_power p.property (by decide : 0 < 1)
  have hp := ppos p
  rw [ep,TurnMean.turn,Sextic.average p hne,ClassRows.turn,dLog,localValue]
  by_cases tag : Sextic.tag23 p.val = 2
  · rw [ite_eq_left tag, ite_eq_left ⟨hne,tag,by decide⟩]
    field_simp
    ring
  · rw [ite_eq_right tag, ite_eq_right (fun h => tag h.2.1)]
    ring

theorem coeff_covers : covers coeff 24 := by
  refine ⟨fun n _ => coeff_nonneg n, ?_⟩
  intro p h
  rw [prime_identity p (by omega)]
  exact mul_le_of_le_one_left (div_nonneg (coeff_nonneg p.val) (ppos p).le)
    (sub_le_self _ (by positivity))

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.D_step
#print axioms PrimeOrb.Continuous.partial_sum
#print axioms PrimeOrb.Continuous.primes_below_closed
#print axioms PrimeOrb.Continuous.closed_upper
#print axioms PrimeOrb.Continuous.below_ceil
#print axioms PrimeOrb.Continuous.upper_of_prefix
#print axioms PrimeOrb.Continuous.coeff_power
#print axioms PrimeOrb.Continuous.coeff_off
#print axioms PrimeOrb.Continuous.coeff_nonneg
#print axioms PrimeOrb.Continuous.prime_identity
#print axioms PrimeOrb.Continuous.coeff_covers

end

/- Combined series -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget NumberField
open scoped Classical
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

/-- All rational primes, including 23. The exponents start at one. -/
theorem power_mass {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residueDegreeMass L23 p k + (if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ k then 6 else 0)
      = 3 * residueDegreeMass F23 p k := by
  by_cases h : p = 23
  · subst p
    simp [lower_23_mass,upper_23_mass]
  · have he := unramified_mass hp h k
    by_cases ht : Sextic.tag23 p = 2 ∧ ¬3 ∣ k
    · rw [ite_eq_left ⟨h,ht⟩]
      rw [ite_eq_left ht] at he
      exact he
    · rw [ite_eq_right (fun e => ht e.2)]
      rw [ite_eq_right ht] at he
      exact he

/-- The prescribed coefficients are the actual combined Mangoldt coefficients. -/
theorem coefficient_identity (n : ℕ) :
    coeff n = (3/2:ℝ)*numberFieldMangoldt F23 n - (1/2:ℝ)*numberFieldMangoldt L23 n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [coeff_power hp hk,numberFieldMangoldt_primePower _ hp hk,
        numberFieldMangoldt_primePower _ hp hk,localValue]
    have e := power_mass hp k
    split_ifs at e ⊢ with hg
    · have eq : (residueDegreeMass L23 p k:ℝ)+6 = 3*(residueDegreeMass F23 p k:ℝ) := by
        exact_mod_cast e
      linear_combination (Real.log p/2) * eq
    · have eq : (residueDegreeMass L23 p k:ℝ)+0 = 3*(residueDegreeMass F23 p k:ℝ) := by
        exact_mod_cast e
      linear_combination (Real.log p/2) * eq
  · have no : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j := by
      rintro ⟨p,j,hp,hj,e⟩
      exact h ((isPrimePow_nat_iff n).mpr ⟨p,j,hp,hj,e.symm⟩)
    rw [coeff_off no,numberFieldMangoldt_off_primePowers _ h,
        numberFieldMangoldt_off_primePowers _ h]
    ring

def row : ArithmeticFunction ℂ where
  toFun n := coeff n
  map_zero' := by
    rw [coeff_off (n := 0) (by
      rintro ⟨p,k,hp,_,hpk⟩
      exact (pow_ne_zero k hp.ne_zero) hpk.symm)]
    simp

@[simp] theorem row_eval (n : ℕ) : row n = (coeff n : ℂ) := rfl

/-- The series in §25, normalized as (1/2)ζ'_K/ζ_K − (3/2)ζ'_F/ζ_F. -/
theorem orderrow {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum row s
      ((1/2:ℂ) * logDeriv (dedekindZeta L23) s -
       (3/2:ℂ) * logDeriv (dedekindZeta F23) s) := by
  have h := ((numberFieldMangoldt_hasSum F23 hs).smul (3/2:ℂ)).sub
    ((numberFieldMangoldt_hasSum L23 hs).smul (1/2:ℂ))
  have e : (fun n : ℕ => row n) =
      (3/2:ℂ) • (fun n => (numberFieldMangoldt F23 n:ℂ)) -
      (1/2:ℂ) • (fun n => (numberFieldMangoldt L23 n:ℂ)) := by
    funext n
    rw [row_eval,coefficient_identity]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  rw [← e] at h
  convert h using 1
  ring

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.power_mass
#print axioms PrimeOrb.Continuous.coefficient_identity
#print axioms PrimeOrb.Continuous.row_eval
#print axioms PrimeOrb.Continuous.orderrow

/- Perron estimates -/
/-! Sharp strict-prefix estimates from a simple pole and logarithmic
growth of the pole-removed series. This generalizes the contour in
GaussianSharpRationalMainTerm and GaussianSharpRationalPrefix. -/

/- The contour and constants below adapt RationalShortPerron.lean,
L37/revision-work/verification/cylinder-channels/source,
SHA-256 810cf1b9dbe9e1c95c40da915e51bb817b847aac49cfc72f53d4059dab9b1f06.
The change allows a boundary β anywhere in [1/2,1), leaving the
standard kernel estimates on their original strip. -/
namespace PrimeOrb.Continuous.Perron
set_option maxHeartbeats 1700000

open SuperZetaResearch
open AlpogeSuperZeta MellinDirichletKernel ArithmeticFunction Complex Filter Finset MeasureTheory Set
open scoped Classical Topology

noncomputable section

/-- Inputs for a Dirichlet series with unit residue at one. -/
structure PerronPole (β : ℝ) (coeff : ArithmeticFunction ℂ) (regular : ℂ → ℂ) : Prop where
  half : (1:ℝ)/2 ≤ β
  summable : ∀ ⦃z : ℂ⦄, 1 < z.re → LSeriesSummable coeff z
  series_eq : ∀ ⦃z : ℂ⦄, 1 < z.re → LSeries coeff z = regular z + 1 / (z - 1)
  analytic : ∀ ⦃z : ℂ⦄, β < z.re → AnalyticAt ℂ regular z
  logBound : ∀ ⦃a : ℝ⦄, β < a → a ≤ 1 →
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ 3 / 2 →
      ‖regular z‖ ≤ C * (1 + Real.log (1 + |z.im|))

variable {β : ℝ} {coeff : ArithmeticFunction ℂ} {R : ℂ → ℂ}

private abbrev M := shortPerronMultiplier

private def reference (v : ℝ) : ℂ := (v : ℂ) ^ (-1 : ℂ) • perronTent 1 v

private theorem reference_hasMellin {z : ℂ} (hz : 1 < z.re) :
    HasMellin reference z (1 / ((z - 1) * z)) := by
  have h := perronTent_hasMellin one_pos (z := z - 1) (by rw [sub_re, one_re]; linarith)
  have he : z + (-1) = z - 1 := by ring
  refine ⟨(MellinConvergent.cpow_smul (a := (-1 : ℂ))).mpr (he ▸ h.1), ?_⟩
  unfold reference
  rw [mellin_cpow_smul, he, h.2, ofReal_one, one_cpow, sub_add_cancel]

private def principalNumerator (d : ℝ) (z : ℂ) : ℂ := M d z - M d 1 / z

private def remainder (d : ℝ) := dslope (principalNumerator d) 1

private def residualMellin (R : ℂ → ℂ) (d : ℝ) (z : ℂ) : ℂ := M d z * R z + remainder d z

private theorem principalNumerator_one (d : ℝ) : principalNumerator d 1 = 0 := by
  simp [principalNumerator]

private theorem principalNumerator_analytic {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ (principalNumerator d) z :=
  (shortPerronMultiplier_analytic d hd hz).sub
    (analyticAt_const.div analyticAt_id (fun h => by simp [h] at hz))

private theorem remainder_analytic {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (remainder d) z := by
  by_cases h : z = 1
  · subst z
    obtain ⟨p, hp⟩ := principalNumerator_analytic hd hz
    exact ⟨_, hp.dslope_fslope⟩
  have he : remainder d =ᶠ[𝓝 z] fun w => principalNumerator d w / (w - 1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({1} : Set ℂ)ᶜ from h)] with w hw
    rw [remainder, dslope_of_ne _ hw, slope_def_field, principalNumerator_one, sub_zero, div_eq_inv_mul]
  exact ((principalNumerator_analytic hd hz).div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr h)).congr he.symm

private theorem residualMellin_analytic (hData : PerronPole β coeff R)
    {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : β < z.re) :
    AnalyticAt ℂ (residualMellin R d) z :=
  ((shortPerronMultiplier_analytic d hd (by linarith [hData.half])).mul
    (hData.analytic hz)).add
    (remainder_analytic hd (by linarith [hData.half]))

def sharpPerron (a : ArithmeticFunction ℂ) (d v : ℝ) : ℂ :=
  dirichletKernelSum a (shortPerronKernel d) v

private theorem residual_hasMellin (hData : PerronPole β coeff R) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : 1 < z.re) :
    HasMellin (fun v => sharpPerron coeff d v - M d 1 * reference v)
      z (residualMellin R d z) := by
  have hR : HasMellin (sharpPerron coeff d) z
      (M d z * LSeries coeff z) :=
    dirichletKernelSum_hasMellin coeff
      (shortPerronKernel_hasMellin hd (one_pos.trans hz))
      (hData.summable (by simpa using hz))
  have hE := reference_hasMellin hz
  have he := hasMellin_const_smul hE.1 (M d 1)
  have hf := hasMellin_sub hR.1 he.1
  refine ⟨hf.1, ?_⟩
  rw [show (fun v => sharpPerron coeff d v - M d 1 * reference v) =
      (fun v => sharpPerron coeff d v - M d 1 • reference v) from rfl,
    hf.2, he.2, hR.2, hE.2]
  have hz₁ : z ≠ 1 := by rintro rfl; norm_num at hz
  rw [hData.series_eq hz, residualMellin, remainder, dslope_of_ne _ hz₁,
    slope_def_field, principalNumerator_one, sub_zero, principalNumerator]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem logarithmic_part_bound (hData : PerronPole β coeff R) {a e : ℝ}
    (ha : β < a) (ha₁ : a ≤ 1) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ C ≥ 0, ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ z : ℂ, a ≤ z.re → z.re ≤ 3 / 2 →
      ‖M d z * R z‖ ≤ C * d ^ (-e) / (1 + |z.im|) ^ (1 + e / 2) := by
  have hhalf := hData.half
  obtain ⟨A, hA, hS⟩ := hData.logBound ha ha₁
  let B := A * (1 + (e / 2)⁻¹)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨81 * B, by positivity, fun d hd hd₁ z hl hr => ?_⟩
  let U := 1 + |z.im|
  have hU₁ : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg z.im]
  have hU : 0 < U := one_pos.trans_le hU₁
  have hS' : ‖R z‖ ≤ B * U ^ (e / 2) := by
    calc
      _ ≤ A * (1 + Real.log U) := hS z hl hr
      _ ≤ A * ((1 + (e / 2)⁻¹) * U ^ (e / 2)) :=
        mul_le_mul_of_nonneg_left (one_add_log_le_power hU₁ (by linarith)) hA.le
      _ = _ := by dsimp [B]; ring
  rw [norm_mul]
  calc
    _ ≤ ((81 * d ^ (-e)) / U ^ (1 + e)) * (B * U ^ (e / 2)) :=
      mul_le_mul (shortPerronMultiplier_norm_le hd hd₁ he he₁ (hhalf.trans (ha.le.trans hl)) hr)
        hS' (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (1 + e : ℝ) = (1 + e / 2) + e / 2 by ring, Real.rpow_add hU]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hU (e / 2)),
        ne_of_gt (Real.rpow_pos_of_pos hU (1 + e / 2))]
      ring

private theorem remainder_height_bound {d B : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {z : ℂ} (hL : 1 / 2 ≤ z.re) (hR : z.re ≤ 3 / 2)
    (hDist : 1 + |z.im| ≤ B * ‖z - 1‖) :
    ‖remainder d z‖ ≤ (18 * B) / (1 + |z.im|) ^ 2 := by
  let U := 1 + |z.im|
  have hU : 0 < U := by dsimp [U]; positivity
  have hZ := one_add_abs_im_le_three_norm hL
  have hz : 0 < ‖z‖ := by change U ≤ 3 * ‖z‖ at hZ; linarith
  have hz₁ : z ≠ 1 := by
    rintro rfl
    rw [sub_self, norm_zero, mul_zero] at hDist
    exact (not_le_of_gt hU) hDist
  have hz₁' : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁)
  have hM₁ : ‖M d 1‖ ≤ 2 := by
    change ‖shortPerronMultiplier d 1‖ ≤ 2
    rw [shortPerronMultiplier_one hd, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hN : ‖principalNumerator d z‖ ≤ 18 / U := by
    calc
      _ ≤ ‖M d z‖ + ‖M d 1 / z‖ := norm_sub_le _ _
      _ ≤ 12 / U + 6 / U := by
        refine add_le_add (shortPerronMultiplier_two_bounds hd hd₁ hL hR).1 ?_
        rw [norm_div]
        exact (div_le_div_of_nonneg_right hM₁ hz.le).trans
          ((div_le_div_iff₀ hz hU).mpr (by linarith [show U ≤ 3 * ‖z‖ from hZ]))
      _ = _ := by ring
  rw [remainder, dslope_of_ne _ hz₁, slope_def_field, principalNumerator_one,
    sub_zero, norm_div]
  calc
    _ ≤ (18 / U) / ‖z - 1‖ := div_le_div_of_nonneg_right hN hz₁'.le
    _ = 18 / (U * ‖z - 1‖) := div_div _ _ _
    _ ≤ _ := by
      change _ ≤ (18 * B) / U ^ 2
      exact (div_le_div_iff₀ (mul_pos hU hz₁') (pow_pos hU 2)).mpr (by
        nlinarith [mul_le_mul_of_nonneg_left (show U ≤ B * ‖z - 1‖ from hDist)
          (show 0 ≤ 18 * U by positivity)])

private theorem remainder_strip_bound {a d : ℝ} (ha : 1 / 2 < a)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ 3 / 2 →
      ‖remainder d z‖ ≤ C / (1 + |z.im|) ^ 2 := by
  let Q := reProdIm (Icc a (3 / 2 : ℝ)) (Icc (-1 : ℝ) 1)
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hCont : ContinuousOn (fun z => ‖remainder d z‖) Q := by
    intro z hz
    have h := remainder_analytic (z := z) hd (by linarith [(mem_reProdIm.mp hz).1.1])
    exact h.continuousAt.norm.continuousWithinAt
  obtain ⟨D, hD⟩ := hQ.bddAbove_image hCont
  let C := max 36 (4 * max 0 D)
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 36).trans (le_max_left _ _)
  refine ⟨C, hC, fun z hl hr => ?_⟩
  let U := 1 + |z.im|
  have hU : 0 < U := by dsimp [U]; positivity
  by_cases ht : 1 ≤ |z.im|
  · have hI := abs_im_le_norm (z - 1)
    rw [sub_im, one_im, sub_zero] at hI
    have hDist : U ≤ 2 * ‖z - 1‖ := by dsimp [U]; linarith
    exact (remainder_height_bound hd hd₁ (ha.le.trans hl) hr hDist).trans
      (div_le_div_of_nonneg_right (by norm_num; exact le_max_left _ _) (pow_nonneg hU.le 2))
  · have hz : z ∈ Q := mem_reProdIm.mpr ⟨⟨hl, hr⟩, abs_le.mp (le_of_not_ge ht)⟩
    have hB := hD (mem_image_of_mem _ hz)
    have h₂ : U ≤ 2 := by dsimp [U]; linarith
    have hS : 0 ≤ 2 + U := by positivity
    have h₄ : U ^ 2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) hS]
    apply (le_div_iff₀ (pow_pos hU 2)).mpr
    calc
      _ ≤ (max 0 D) * 4 :=
        mul_le_mul (hB.trans (le_max_right _ _)) h₄ (pow_nonneg hU.le 2) (le_max_left _ _)
      _ ≤ C := by rw [mul_comm]; exact le_max_right _ _

private theorem residual_continuousAt (hData : PerronPole β coeff R) {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 < v) :
    ContinuousAt (fun u => sharpPerron coeff d u - M d 1 * reference u) v := by
  have hS : ContinuousAt (sharpPerron coeff d) v :=
    dirichletKernelSum_continuousAt_of_power (s := 2) (by norm_num) (by norm_num) hv
      (shortPerronKernel_continuous d).continuousOn (shortPerronKernel_norm_le_power hd hd₁)
      (hData.summable (by norm_num))
  have hcp : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) v :=
    (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hv)).comp continuous_ofReal.continuousAt
  have hT : Continuous (perronTent 1) := by unfold perronTent; fun_prop
  exact hS.sub (continuousAt_const.mul (hcp.mul hT.continuousAt))

theorem sharpPerron_main_term (hData : PerronPole β coeff R) {a e : ℝ}
    (ha : β < a) (ha₁ : a < 1) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ A ≥ 0, ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ v > (0 : ℝ),
      ‖sharpPerron coeff d v - M d 1 * reference v‖ ≤ A * d ^ (-e) * v ^ (-a) := by
  have hhalf := hData.half
  obtain ⟨C, hC, hB⟩ := logarithmic_part_bound hData ha ha₁.le he he₁
  let r := 1 + e / 2
  have hr : 1 < r := by dsimp [r]; linarith
  let B := 1 + (1 - a)⁻¹
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  let J := ∫ t : ℝ, ((1 + |t|) ^ r)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun t => by positivity
  let A := (1 / (2 * Real.pi)) * ((C + 18 * B) * J)
  refine ⟨A, by dsimp [A]; positivity, fun d hd hd₁ v hv => ?_⟩
  obtain ⟨D, hD, hRem⟩ := remainder_strip_bound (lt_of_le_of_lt hhalf ha) hd hd₁
  let b : ℝ := 3 / 2
  have hab : a ≤ b := by dsimp [b]; linarith
  have hA (z : ℂ) (hl : a ≤ z.re) (_ : z.re ≤ b) : DifferentiableAt ℂ (residualMellin R d) z :=
    (residualMellin_analytic hData hd (ha.trans_le hl)).differentiableAt
  have hWeaken (z : ℂ) (L : ℝ) (hL : 0 ≤ L) :
      L / (1 + |z.im|) ^ 2 ≤ L * d ^ (-e) / (1 + |z.im|) ^ r := by
    let U := 1 + |z.im|
    have hU₁ : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg z.im]
    have hU : 0 < U := one_pos.trans_le hU₁
    have hd' : 1 ≤ d ^ (-e) := by
      rw [← Real.rpow_zero d]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
    have hP : U ^ r ≤ U ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hU₁ (by dsimp [r]; linarith)
    calc
      _ ≤ L / U ^ r := div_le_div_of_nonneg_left hL (Real.rpow_pos_of_pos hU r) hP
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hL hd') (by positivity)
  have hDecay (z : ℂ) (hl : a ≤ z.re) (hu : z.re ≤ b) :
      ‖residualMellin R d z‖ ≤ ((C + D) * d ^ (-e)) / (1 + |z.im|) ^ r := by
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (hB d hd hd₁ z hl hu)
      ((hRem z hl hu).trans (hWeaken z D hD))).trans_eq (by rw [← add_div, ← add_mul])
  have hI := verticalIntegrable_of_power_decay hr le_rfl hab hA hDecay
  have hRight := verticalIntegrable_of_power_decay hr hab le_rfl hA hDecay
  let f := fun u => sharpPerron coeff d u - M d 1 * reference u
  have hconv : MellinConvergent f (b : ℂ) := (residual_hasMellin hData hd (by norm_num [b])).1
  have hEq (t : ℝ) : mellin f ((b : ℂ) + (t : ℂ) * I) =
      residualMellin R d ((b : ℂ) + (t : ℂ) * I) :=
    (residual_hasMellin hData hd (by norm_num [b, mul_re])).2
  have hInt : VerticalIntegrable (mellin f) b := hRight.congr (Eventually.of_forall fun t => (hEq t).symm)
  change ‖f v‖ ≤ _
  rw [← mellinInv_mellin_eq _ _ hv hconv hInt (residual_continuousAt hData hd hd₁ hv),
    show mellinInv b (mellin f) v = mellinInv b (residualMellin R d) v by simp only [mellinInv, hEq],
    ← mellinInv_eq_of_power_decay hr hv hab hA hDecay]
  have hLine (t : ℝ) :
      ‖residualMellin R d ((a : ℂ) + (t : ℂ) * I)‖ ≤
        ((C + 18 * B) * d ^ (-e)) * ((1 + |t|) ^ r)⁻¹ := by
    let z := (a : ℂ) + (t : ℂ) * I
    have hz : z.re = a := by simp [z, mul_re]
    have hi : z.im = t := by simp [z, mul_im]
    have hR : z.re ≤ 3 / 2 := by rw [hz]; linarith
    have hI := abs_im_le_norm (z - 1)
    rw [sub_im, one_im, sub_zero] at hI
    have hRe : 1 - a ≤ ‖z - 1‖ := by
      have h := abs_re_le_norm (z - 1)
      rw [sub_re, one_re, hz, abs_of_neg (by linarith : a - 1 < 0)] at h
      linarith
    have hUI : 1 ≤ (1 - a)⁻¹ * ‖z - 1‖ := by
      rw [← div_eq_inv_mul]
      exact (one_le_div (by linarith : 0 < 1 - a)).mpr hRe
    have hDist : 1 + |z.im| ≤ B * ‖z - 1‖ := by dsimp [B]; rw [add_mul, one_mul]; linarith
    change ‖residualMellin R d z‖ ≤ _
    have h := (norm_add_le _ _).trans
      (add_le_add (hB d hd hd₁ z hz.ge hR)
        ((remainder_height_bound hd hd₁ (by rw [hz]; linarith) hR hDist).trans
          (hWeaken z (18 * B) (by positivity))))
    rw [← add_div, ← add_mul, hi, div_eq_mul_inv] at h
    exact h
  have hDom := (integrable_inverse_add_abs_rpow hr).const_mul ((C + 18 * B) * d ^ (-e))
  have hJ' := integral_mono hI.norm hDom hLine
  rw [integral_const_mul] at hJ'
  calc
    _ ≤ ((1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖residualMellin R d ((a : ℂ) + (t : ℂ) * I)‖) * v ^ (-a) :=
      norm_mellinInv_le hv hI
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' (by positivity))
        (Real.rpow_nonneg hv.le _)).trans_eq ?_
      dsimp only [A, J]
      ring

theorem sharpPerron_scaled (hData : PerronPole β coeff R) {a e : ℝ}
    (ha : β < a) (ha₁ : a < 1) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ C ≥ 0, ∀ y ≥ (1 : ℝ),
      ‖sharpPerron coeff (1 / (2 * y)) y⁻¹ - (y : ℂ)‖ ≤ C * y ^ (a + e) := by
  have hhalf := hData.half
  obtain ⟨A, hA, hE⟩ := sharpPerron_main_term hData ha ha₁ he he₁
  refine ⟨A * (2 : ℝ) ^ e + 1, by positivity, fun y hy => ?_⟩
  have hy₀ := one_pos.trans_le hy
  let d := 1 / (2 * y)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := (div_le_one (by positivity : 0 < 2 * y)).mpr (by linarith)
  have hv : 0 < y⁻¹ := inv_pos.mpr hy₀
  have hM := hE d hd hd₁ y⁻¹ hv
  have hRef : reference y⁻¹ = ((y - 1 : ℝ) : ℂ) := by
    have h : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
    rw [reference, perronTent, max_eq_left (sub_nonneg.mpr h), cpow_neg_one, ofReal_inv,
      inv_inv, smul_eq_mul, ← ofReal_mul]
    suffices y * (1 - y⁻¹) = y - 1 by exact_mod_cast this
    rw [mul_sub, mul_one, mul_inv_cancel₀ hy₀.ne']
  have hE' : ‖M d 1 * reference y⁻¹ - (y : ℂ)‖ ≤ 1 := by
    change ‖shortPerronMultiplier d 1 * reference y⁻¹ - (y : ℂ)‖ ≤ 1
    rw [shortPerronMultiplier_one hd, hRef, ← ofReal_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [abs_le]
    have hD : d * y = 1 / 2 := by dsimp [d]; field_simp
    constructor <;> nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hy)]
  have hdPow : d ^ (-e) = (2 : ℝ) ^ e * y ^ e := by
    dsimp [d]
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by norm_num) hy₀.le]
  rw [Real.inv_rpow hy₀.le, Real.rpow_neg hy₀.le, inv_inv, hdPow] at hM
  calc
    _ ≤ ‖sharpPerron coeff d y⁻¹ - M d 1 * reference y⁻¹‖ +
        ‖M d 1 * reference y⁻¹ - (y : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ A * ((2 : ℝ) ^ e * y ^ e) * y ^ a + 1 := add_le_add hM hE'
    _ ≤ _ := by
      rw [Real.rpow_add hy₀, add_mul, one_mul]
      have h := Real.one_le_rpow hy (show 0 ≤ a + e by linarith)
      rw [Real.rpow_add hy₀] at h
      nlinarith only [h]

def rationalStrictPrefix (a : ArithmeticFunction ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ range ⌈x⌉₊, a n

theorem perron_eq_rationalStrictPrefix (a : ArithmeticFunction ℂ) {x : ℝ}
    (hx : 2 ≤ x) :
    let y : ℝ := (⌈x⌉₊ : ℝ) - 1
    dirichletKernelSum a (shortPerronKernel (1 / (2 * y))) y⁻¹ = rationalStrictPrefix a x := by
  let y : ℝ := (⌈x⌉₊ : ℝ) - 1
  let d : ℝ := 1 / (2 * y)
  have hy : 0 < y := by dsimp [y]; linarith [Nat.le_ceil x]
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : (1 + d) * y = y + 1 / 2 := by
    have h : d * y = 1 / 2 := by dsimp [d]; field_simp
    linarith
  change (∑' n : ℕ, a n * shortPerronKernel d (n * y⁻¹)) = _
  rw [rationalStrictPrefix, tsum_eq_sum (s := range ⌈x⌉₊)]
  · apply sum_congr rfl
    intro n hn
    have h : (n : ℝ) + 1 ≤ (⌈x⌉₊ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hn)
    have h₁ : (n : ℝ) * y⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hy]
      dsimp [y]
      linarith
    rw [shortPerronKernel_eq_one hd h₁, mul_one]
  · intro n hn
    have h : (⌈x⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_not_gt (fun h => hn (mem_range.mpr h))
    have h₀ : 1 + d ≤ (n : ℝ) * y⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hy, hd']
      dsimp [y]
      linarith
    rw [shortPerronKernel_eq_zero hd h₀, mul_zero]

theorem strictPrefix_main_term (hData : PerronPole β coeff R)
    {t : ℝ} (ht : β < t) (ht₁ : t < 1) :
    ∃ C ≥ 0, ∀ x ≥ (2 : ℝ),
      ‖rationalStrictPrefix coeff x - (x : ℂ)‖ ≤ C * x ^ t := by
  have hhalf := hData.half
  let r := (β + t) / 2
  let e := t - r
  have hr : β < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have he : 0 < e := by dsimp [r, e]; linarith
  have he₁ : e ≤ 1 := by dsimp [r, e]; linarith
  obtain ⟨C, hC, hB⟩ := sharpPerron_scaled hData hr hr₁ he he₁
  refine ⟨C + 1, by positivity, fun x hx => ?_⟩
  let y : ℝ := (⌈x⌉₊ : ℝ) - 1
  have hy : 1 ≤ y := by dsimp [y]; linarith [Nat.le_ceil x]
  have hL : x - 1 ≤ y := by dsimp [y]; linarith [Nat.le_ceil x]
  have hR : y ≤ x := by dsimp [y]; linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hE := hB y hy
  rw [show r + e = t by dsimp [e]; ring] at hE
  change ‖dirichletKernelSum coeff (shortPerronKernel (1 / (2 * y))) y⁻¹ -
    (y : ℂ)‖ ≤ C * y ^ t at hE
  rw [perron_eq_rationalStrictPrefix coeff hx] at hE
  have hClose : ‖(y : ℂ) - (x : ℂ)‖ ≤ 1 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc
    _ ≤ ‖rationalStrictPrefix coeff x - (y : ℂ)‖ +
        ‖(y : ℂ) - (x : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ C * y ^ t + 1 := add_le_add hE hClose
    _ ≤ C * x ^ t + x ^ t := add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hR (by linarith)) hC)
      (Real.one_le_rpow (by linarith) (by linarith))
    _ = _ := by ring

#print axioms PrimeOrb.Continuous.Perron.sharpPerron_main_term
#print axioms PrimeOrb.Continuous.Perron.sharpPerron_scaled
#print axioms PrimeOrb.Continuous.Perron.perron_eq_rationalStrictPrefix
#print axioms PrimeOrb.Continuous.Perron.strictPrefix_main_term

end
end PrimeOrb.Continuous.Perron

/- From the pole to the first interval -/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Real
open Perron
set_option maxHeartbeats 1000000
variable {κ : ℝ} {R : ℂ → ℂ}

/-- The integral contour ends before m+1. Thus no boundary prime is lost. -/
theorem prefix_identity (m : ℕ) :
    rationalStrictPrefix row ((m+1 : ℕ) : ℝ) =
      ((∑ n ∈ Finset.Icc 1 m, coeff n : ℝ) : ℂ) := by
  have e : Finset.range (m+1) = insert 0 (Finset.Icc 1 m) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [rationalStrictPrefix,Nat.ceil_natCast,e,Finset.sum_insert (by simp),
    ArithmeticFunction.map_zero,zero_add,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n _ => row_eval n

/-- The conversion from a strict prefix to a closed prefix follows
the proof of prefix_bound in SplitPrefix.lean. -/
theorem closed_bound (h : PerronPole (1-κ) row R) {t : ℝ} (ht : 1-κ < t) (ht₁ : t < 1) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m → |D coeff m| ≤ C * (m : ℝ)^t := by
  obtain ⟨C,hC,hpre⟩ := strictPrefix_main_term h ht ht₁
  refine ⟨C * 2^t + 1, by positivity, fun m hm => ?_⟩
  have hx := hpre ((m+1 : ℕ) : ℝ) (by exact_mod_cast (show 2 ≤ m+1 by omega))
  rw [prefix_identity, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx
  have ht₀ : 0 ≤ t := by linarith [h.half]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hle : ((m+1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show m+1 ≤ 2*m by omega)
  have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle ht₀) hC
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
  rw [abs_le] at hx
  rw [D,abs_le]
  push_cast at hx hp
  constructor <;> linarith [Real.one_le_rpow hm' ht₀]


theorem prefix_of_pole (h : PerronPole (1-κ) row R) : prefixRate coeff κ := by
  intro t ht hk
  obtain ⟨u,hu,ut⟩ := exists_between (show 1-κ < 1-t by linarith)
  obtain ⟨C,hC,hb⟩ := closed_bound h hu (by linarith)
  have l : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have le : Tendsto (fun m : ℕ => exp ((1-t-u)*log m)) atTop atTop :=
    tendsto_exp_atTop.comp (l.const_mul_atTop (by linarith : 0 < 1-t-u))
  filter_upwards [le.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with m hm hm1
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine (hb m hm1).trans ((mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (m:ℝ)^u)).trans ?_)
  rw [Real.rpow_def_of_pos pos,← exp_add]
  have eq : (1-t-u)*log m + log m*u = -t*log m + log m := by ring
  rw [eq,exp_add,exp_log pos]

theorem sharp_of_pole (h : PerronPole (1-κ) row R) :
    ∀ c : ℝ, 0 < c → sharpUpper c κ :=
  fun _ hc _ ht hk => upper_of_prefix hc coeff_covers (by linarith [h.half])
    (prefix_of_pole h) ht hk

theorem first_of_pole {J : ℕ} {θ : ℝ} {Δ : ℕ → ℝ} (hθ : 0 < θ)
    (hΔ : LowerPower θ Δ) (h : PerronPole (1-θ/(2*J+98)) row R) :
    ∀ q : ℕ, 1 < q → firstTest q J Δ :=
  first_for_all_bases hθ hΔ (sharp_of_pole h)

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.prefix_identity
#print axioms PrimeOrb.Continuous.closed_bound
#print axioms PrimeOrb.Continuous.prefix_of_pole
#print axioms PrimeOrb.Continuous.sharp_of_pole
#print axioms PrimeOrb.Continuous.first_of_pole

/- II. Cofinal selection and real sign. -/
/- Quadratic strip, from Quadratic/Quadratic30.lean -/
namespace PrimeOrb.Continuous
open FieldTarget ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

local notation "Kquad" => (FieldTarget.discriminant23QuadraticSubfield : Type)

/-- A quadratic zero would force the completed signed base reading to
vanish. Its real part is at most −3/13 on the entire low strip. -/
theorem quadratic_band {g : ℂ → ℂ} (hg : IsContinuation Kquad g)
    {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) (hi : |z.im| ≤ 7 / 6) :
    g z ≠ 0 := by
  have hone : z ≠ 1 := by rintro rfl; norm_num at hu
  have hG : IsDedekindZeta Kquad (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  intro hz
  have hzero : mixedThetaContinuation Kquad z = 0 := by
    rw [continuation_eq_off_one (mixedThetaContinuation_isDedekind Kquad) hG hone,
      meromorphicZeta, hz, zero_div]
  have bound := re_discriminant23_signed_base_le_on_wide_strip hl hu hi
  rw [(mixedThetaSignedReading_zero_iff Kquad z hl hu).mpr hzero] at bound
  norm_num at bound

/-- WindowChoice.tex:224–234. The low-strip certificate in fact covers
every real point of the open strip. -/
theorem quadratic_nonzero {g : ℂ → ℂ}
    (hg : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation
      (FieldTarget.discriminant23QuadraticSubfield : Type) g)
    {x : ℝ} (hx : 1/2 < x) (hu : x < 1) : g x ≠ 0 :=
  quadratic_band hg (by simpa using (show 0 < x by linarith)) (by simpa using hu) (by norm_num)

#print axioms quadratic_band
#print axioms quadratic_nonzero

end PrimeOrb.Continuous

/- Cofinal order criterion -/
/-!
The necessity of order cancellation from the original inequalities on
an unbounded set of fixed exponents. The selected-interval lemma
cofinal_obstruction is the proof of PrimeOrb.Single.dense in OrbSingle.lean.
It uses the earlier boundary, which suffices in this cofinal argument.
This file does not use a fixed-J optimal boundary.
-/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Real FieldTarget AggregateReceiver NumberField
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
variable {d : ℕ} {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {z : ℂ}

theorem cofinal_obstruction (h : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {J : ℕ} (hj : 100000 ≤ J)
    (hit : 1/2 + 51 / (2*(J:ℝ)+100) < z.re) (hu : z.re < 1) (hne : r z ≠ 0) :
    ∃ P : ScaleParams, P.J = J ∧ ∀ q : ℕ, 1 < q →
      ∀ᶠ k : ℕ in atTop, ∃ s : Scale q P, s.b = q^k ∧
        BandExcess s.b s.m q s.H s.core d w := by
  obtain ⟨c,hc,late⟩ := AxisMean.select (w := fun _ : Unit => w)
    (fun _ => h.nonneg) (fun _ => h.le) (r := r) (d := d) (by simpa using h) sign
    (by omega : 0 < J) hit hu hne
  let P : ScaleParams := ⟨J,hj,c,hc⟩
  refine ⟨P,rfl,fun q hq => ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (eventually_ge_atTop 2),ht.eventually (late q hq),
    ht.eventually (OrbitAny.rounded q J hq)] with k hb hs hround
  obtain ⟨_,H,hH,hsm⟩ := hs
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset h.nonneg h.le hsm
  exact ⟨⟨q^k,(q^k)^J,k*J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩,rfl,hex⟩

/-- The threshold in the hypothesis depends on the selected J, q and c.
One may even choose q after c in this formulation. -/
def cofinalTests : Prop :=
  ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
    ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧
      ∀ᶠ s in Scale.large q P, ¬ BandExcess s.b s.m q s.H s.core 6 (derivedAverage L23)

theorem cofinal_of_receiver (ha : AggregateNoExcess L23) : cofinalTests := by
  unfold AggregateNoExcess at ha
  rw [discriminant23_galois_field_finrank] at ha
  obtain ⟨q,hq,late⟩ := ha
  intro N
  exact ⟨max N 100000, le_max_left _ _, le_max_right _ _, fun P _ => ⟨q,hq,late P⟩⟩

theorem cofinal_zero {r : ℂ → ℂ}
    (h : PrimeAnalytic (derivedAverage L23) r 6)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    (test : cofinalTests)
    (hl : 1/2 < z.re) (hu : z.re < 1) : r z = 0 := by
  by_contra hn
  have gap : 0 < z.re - 1/2 := sub_pos.mpr hl
  obtain ⟨N,hN⟩ := exists_nat_gt (51/(z.re-1/2))
  obtain ⟨J,hJ,hj,good⟩ := test N
  have hj' : (N:ℝ) ≤ J := by exact_mod_cast hJ
  have hit : 1/2 + 51/(2*(J:ℝ)+100) < z.re := by
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity),mul_comm,
      ← div_lt_iff₀ gap]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  obtain ⟨P,e,bad⟩ := cofinal_obstruction h sign hj hit hu hn
  obtain ⟨q,hq,ok⟩ := good P e
  rw [Scale.large,eventually_comap] at ok
  have late := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually ok
  obtain ⟨k,hk,s,sk,contra⟩ := (late.and (bad q hq)).exists
  exact hk s sk contra

/-- The pole at one is excluded. -/
def orderMatch (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 →
    meromorphicOrderAt f z = 3 * meromorphicOrderAt F z

theorem remove_one {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsContinuation K f) {s : ℂ} (hs : s ≠ 1) :
    meromorphicOrderAt (meromorphicZeta f) s = meromorphicOrderAt f s := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z-1) s := analyticAt_id.sub analyticAt_const
  change meromorphicOrderAt (f / (fun z : ℂ => z-1)) s = _
  rw [meromorphicOrderAt_div (hf.entire.analyticAt _).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (sub_ne_zero.mpr hs),sub_zero]

theorem match_of_cofinal {f F : ℂ → ℂ} (hf : IsContinuation L23 f)
    (hF : IsContinuation F23 F)
    (tests : cofinalTests) : orderMatch f F (1/2) := by
  have nz : Nonempty (Layer Sextic.inc) := Fintype.card_pos_iff.mp (by
    rw [Sextic.count]; decide)
  have an := AxisLayer.analytic Sextic.inc hf hF nz
  rw [← Sextic.mean23,discriminant23_galois_field_finrank] at an
  have sign (x : ℝ) (hx : 1/2 < x) (hu : x < 1) :
      0 ≤ (AxisLayer.residue Sextic.inc f F x).re := by
    have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hu.ne
    have hn : meromorphicZeta F x ≠ 0 := mt (meromorphicZeta_zero_iff h1).mp
      (quadratic_nonzero hF hx hu)
    have h0 : orderPerDegree F23 F x = 0 := by
      simp [orderPerDegree, WithTop.untop₀_eq_zero, hF.order_ne_top,
        (hF.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, hn]
    rw [AxisLayer.residue,h0,sub_zero,Sextic.count]
    norm_num
    exact div_nonneg (order_nonneg hf (show (x:ℂ).re < 1 from hu)) (by norm_num)
  intro z hl hu
  have z1 : z ≠ 1 := by rintro rfl; simp at hu
  have zero := cofinal_zero an sign tests hl hu
  rw [AxisLayer.residue,Sextic.count,orderPerDegree,orderPerDegree,
    discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at zero
  have e : (meromorphicOrderAt (meromorphicZeta f) z).untop₀ =
      3 * (meromorphicOrderAt (meromorphicZeta F) z).untop₀ := by
    apply (Int.cast_injective (α := ℂ))
    push_cast at zero ⊢
    linear_combination 12 * zero
  rw [← remove_one hf z1, ← remove_one hF z1]
  have e' := congrArg (fun n : ℤ => (n : WithTop ℤ)) e
  simpa [WithTop.coe_untop₀_of_ne_top (hf.order_ne_top z),
    WithTop.coe_untop₀_of_ne_top (hF.order_ne_top z)] using e'

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.cofinal_obstruction
#print axioms PrimeOrb.Continuous.cofinal_of_receiver
#print axioms PrimeOrb.Continuous.cofinal_zero
#print axioms PrimeOrb.Continuous.remove_one
#print axioms PrimeOrb.Continuous.match_of_cofinal

end

/- III. Pole order of the combined series. -/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Complex
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
variable {K23 L23 : Type} [Field K23] [NumberField K23] [Field L23] [NumberField L23]
variable {f g F q : ℂ → ℂ} {β : ℝ}


/-- The meromorphic function of §26. Its order depends only on the punctured germ. -/
def combined (f F : ℂ → ℂ) (s : ℂ) :=
  (1/2:ℂ)*logDeriv (meromorphicZeta f) s - (3/2:ℂ)*logDeriv (meromorphicZeta F) s

def noPole (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 → 0 ≤ meromorphicOrderAt (combined f F) z

theorem joint_order {z : ℂ} (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (hz : z ≠ 1) :
    0 ≤ meromorphicOrderAt (combined f F) z ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
  let u := meromorphicZeta f
  let v := meromorphicZeta F
  have a : AnalyticAt ℂ u z := hf.analyticAt hz
  have b : AnalyticAt ℂ v z := hF.analyticAt hz
  have hu : meromorphicOrderAt u z ≠ ⊤ := hf.order_ne_top z
  have hv : meromorphicOrderAt v z ≠ ⊤ := hF.order_ne_top z
  have nz {g : ℂ → ℂ} (ag : AnalyticAt ℂ g z) (ng : meromorphicOrderAt g z ≠ ⊤) :
      ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
    ag.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => ng (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds)))
  let Q := u / v^3
  have hm : MeromorphicAt Q z := a.meromorphicAt.div (b.pow 3).meromorphicAt
  have hr : MeromorphicAt (logDeriv Q) z := hm.deriv.div hm
  have eq : combined f F =ᶠ[𝓝[≠] z] ((fun _ => (1/2:ℂ)) * logDeriv Q) := by
    filter_upwards [nz a hu,nz b hv, a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      b.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y au bv ay by'
    have eqv : v^3 = (fun s => v s ^ 3) := funext fun x => Pi.pow_apply v 3 x
    rw [Pi.mul_apply]
    unfold Q
    rw [eqv, logDeriv_div (f := u) (g := fun s => v s ^ 3) y au (pow_ne_zero 3 bv)
      ay.differentiableAt (by'.differentiableAt.pow 3), logDeriv_fun_pow by'.differentiableAt]
    simp only [combined, u, v]
    push_cast
    ring
  have ho : meromorphicOrderAt Q z = meromorphicOrderAt f z - 3 * meromorphicOrderAt F z := by
    rw [← remove_one hf hz,← remove_one hF hz]
    unfold Q
    rw [meromorphicOrderAt_div a.meromorphicAt (b.pow 3).meromorphicAt,
      meromorphicOrderAt_pow b.meromorphicAt]
    norm_num [u,v]
  have hn : meromorphicOrderAt Q z ≠ ⊤ := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z ≠ ⊤
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    exact (show (↑(i-3*j) : WithTop ℤ) ≠ ⊤ from WithTop.coe_ne_top)
  have iff : meromorphicOrderAt Q z = 0 ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z = 0 ↔
      meromorphicOrderAt u z = 3 * meromorphicOrderAt v z
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    change ((↑(i-3*j) : WithTop ℤ) = ↑(0:ℤ)) ↔ ((i:WithTop ℤ) = ↑(3*j))
    rw [WithTop.coe_inj,WithTop.coe_inj,sub_eq_zero]
  rw [← iff,meromorphicOrderAt_congr eq,meromorphicOrderAt_mul (f := fun _ : ℂ => (1/2:ℂ)) analyticAt_const.meromorphicAt hr,
    meromorphicOrderAt_const,ite_eq_right (by norm_num),zero_add]
  constructor
  · intro h
    by_contra bad
    rw [meromorphicOrderAt_logDeriv_eq_neg_one bad hn] at h
    have impossible : (0:ℤ) ≤ -1 := WithTop.coe_le_coe.mp (show ((0:ℤ):WithTop ℤ) ≤ ↑(-1:ℤ) from h)
    norm_num at impossible
  · exact meromorphicOrderAt_logDeriv_nonneg hm

theorem no_pole_iff (hf : IsContinuation L23 f) (hF : IsContinuation K23 F) :
    noPole f F β ↔ orderMatch f F β := by
  constructor
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mp (h z a b)
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mpr (h z a b)

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.joint_order
#print axioms PrimeOrb.Continuous.no_pole_iff

/- IV. Growth of the continued quotient. -/
/- Local order equivalence -/


/- Polynomial bounds and central values -/
/-!
The growth and center estimates from L37/revision-work/verification/cylinder-channels/comparison/source.
The six comparison modules are compiled together at their original definitions.
The FieldGrowth component retains center_lower and the right-edge argument from
right_nonzero, with the domain restricted to Re(s) ≥ 1. No individual zero
condition is required.
-/
/- FieldGrowth.lean at SHA-256 75a5ffb3bc55825d5fb40c1a87c1082bda0b8321b5082ec36cee4a826016dde9 -/
namespace FieldTarget.PrimePairs.FieldGrowth

open ArtinPrimitiveRootsConjecture Complex Metric Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open scoped Topology
attribute [local instance] Thesis.assemblyStepLTheory

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

theorem nonzero_closed_right (hg : IsContinuation K g)
    {s : ℂ} (hs : 1 ≤ s.re) : g s ≠ 0 := by
  by_cases h : s = 1
  · exact h.symm ▸ hg.one_ne_zero
  have ho := Primes.hecke_residue (1 : CFT.Hecke K) hs
  rw [← hg.meromorphicZeta_eq_L] at ho
  have he : meromorphicOrderAt (meromorphicZeta g) s = 0 := by
    simpa [h, WithTop.untop₀_eq_zero, hg.order_ne_top] using ho
  intro hz
  exact (ne_of_gt (hg.order_pos_iff.mpr hz)) he

theorem center_lower (hg : IsContinuation K g) :
    ∃ b > 0, ∀ c : ℂ, c.re = 2 → b ≤ ‖g c‖ := by
  let M := ∑' I : Ideal (𝓞 K), ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K 2 I‖
  have hm := (weight_sum K (s := 2) (by norm_num)).summable.norm
  refine ⟨(Real.exp M)⁻¹, by positivity, fun c hc => ?_⟩
  have hc' : 1 < c.re := by linarith
  rw [hg.eqOn c hc', norm_mul]
  have h1 : 1 ≤ ‖c - 1‖ := by
    have h := re_le_norm (c - 1)
    rw [sub_re, hc, one_re] at h
    linarith
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) h1)
  have hp := (euler K hc').norm
  apply ge_of_tendsto hp
  refine Eventually.of_forall fun S => ?_
  simp only [norm_inv, Finset.prod_inv_distrib]
  have hn (v : FinPlace K) : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hn' (v : FinPlace K) : ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K c v.asIdeal‖ < 1 := by
    rw [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hn v)), neg_re, hc]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn v) (by norm_num)
  refine inv_anti₀ (by
    refine Finset.prod_pos fun v _ => norm_pos_iff.mpr (sub_ne_zero.mpr fun he => ?_)
    have hh := hn' v
    rw [← he, norm_one] at hh
    exact lt_irrefl _ hh) ?_
  let e : FinPlace K ↪ Ideal (𝓞 K) := ⟨fun v => v.asIdeal,
    fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h⟩
  have hsum := hm.sum_le_tsum (S.map e) (fun _ _ => norm_nonneg _)
  rw [Finset.sum_map] at hsum
  refine le_trans ?_ (Real.exp_le_exp.mpr hsum)
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  have hw : ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K c v.asIdeal‖ = ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K 2 (e v)‖ := by
    change ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K c v.asIdeal‖ = ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K 2 v.asIdeal‖
    simp only [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight,
      norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hn v)), neg_re, hc, re_ofNat]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, hw, add_comm]
  exact Real.add_one_le_exp _


end FieldTarget.PrimePairs.FieldGrowth
#print axioms FieldTarget.PrimePairs.FieldGrowth.nonzero_closed_right
#print axioms FieldTarget.PrimePairs.FieldGrowth.center_lower

/- ThetaStrip.lean at SHA-256 013b7b92d4804cbda42a571c2cce00b987d4457deec3f3677fd824266fa5963a -/
namespace FieldTarget.PrimePairs.ThetaStrip
open ArtinPrimitiveRootsConjecture Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

/-- Recover the same completed mixed theta integral on either side of the strip.
This is the global off-pole form of the project's mixed theta continuation. -/
theorem uncomplete (hg : IsContinuation K g) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    meromorphicZeta g z = zetaGammaReciprocal K z * (Theta.mixedThetaPair K).Λ z := by
  let P : WeakFEPair ℂ := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  obtain ⟨u, hu, hqu⟩ :=
    entire_division_at_zero (zetaGammaReciprocal K)
      (zetaGammaReciprocal_differentiable K) (zetaGammaReciprocal_zero K)
  let Z : ℂ → ℂ := fun w => zetaGammaReciprocal K w * P.Λ₀ w - u w * P.f₀
    - zetaGammaReciprocal K w * (P.ε / (1 - w)) * P.g₀
  have hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 → Z w = zetaGammaReciprocal K w * P.Λ w :=
    weakFE_uncompletion P hk (zetaGammaReciprocal K) u
      (zetaGammaReciprocal_differentiable K) hu hqu
  have hD : IsDedekindZeta K Z := by
    refine ⟨hZ.1, ?_⟩
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
    have hm : P.Λ w = zetaGammaFactor K w * NumberField.dedekindZeta K w :=
      (P.hasMellin (s := w) (by rwa [hk])).2.symm.trans
        (Theta.hasMellin_mixedThetaPair K hw).2
    rw [hZ.2 w hw0 hw1, hm, ← mul_assoc, zetaGammaReciprocal_mul_factor K w hw, one_mul]
  have hG : IsDedekindZeta K (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  exact (continuation_eq_off_one hG hD h1).trans (hZ.2 z h0 h1)

end FieldTarget.PrimePairs.ThetaStrip
#print axioms FieldTarget.PrimePairs.ThetaStrip.uncomplete

/- GammaEdges.lean at SHA-256 ba8abae5e4e60afb5a6a51051b601f4f908bf0537d6da66e9f891f86de3bad3c -/
namespace FieldTarget
open DedekindZetaZeroFree.AbelianQuotient NumberField.InfinitePlace
open scoped ComplexConjugate
-- Euler integral and reflection estimates adapted from GaussianVaughanGammaStrip.
open Complex MeasureTheory Set

private theorem gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp

private theorem norm_sin_le_exp_abs_im (s : ℂ) :
    ‖Complex.sin s‖ ≤ Real.exp |s.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  have h₁ : ‖Complex.exp (-s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (le_abs_self s.im)
  have h₂ : ‖Complex.exp (s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (neg_le_abs s.im)
  linarith [norm_sub_le (Complex.exp (-s * I)) (Complex.exp (s * I))]

/-- Reflected Gamma gives an exponential growth envelope for the reciprocal
across the strip used to control the entire uncompleted Gaussian factor. -/
private theorem inv_gamma_bound_on_strip :
    ∃ C > 0, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  let B := max (Real.Gamma 2) (Real.Gamma 5)
  have hB : 0 < B := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2)).trans_le (le_max_left _ _)
  refine ⟨B / Real.pi, div_pos hB Real.pi_pos, fun s hs₁ hs₂ ht => ?_⟩
  let u := s - 3
  let g := Complex.Gamma (4 - s)
  let S := Complex.sin ((Real.pi : ℂ) * u)
  have him : s.im ≠ 0 := by intro h; rw [h, abs_zero] at ht; norm_num at ht
  have hnon (r : ℝ) : s - (r : ℂ) ≠ 0 := by
    intro h
    apply him
    simpa using congrArg Complex.im h
  have hγ : Complex.Gamma u ≠ 0 :=
    Complex.Gamma_ne_zero (fun n h => him (by simpa [u, sub_im] using congrArg Complex.im h))
  have hg : ‖g‖ ≤ B := by
    have hre : (4 - s).re = 4 - s.re := by simp [sub_re]
    apply (gamma_norm_le_real (by rw [hre]; linarith)).trans
    exact Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num) (by norm_num)
      ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hgn : g ≠ 0 := Complex.Gamma_ne_zero fun n h => by
    have he := congrArg Complex.re h
    simp [sub_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hreflect : Complex.Gamma u * g = (Real.pi : ℂ) / S := by
    have hu : 1 - u = 4 - s := by dsimp [u]; ring
    simpa only [g, S, hu] using Complex.Gamma_mul_Gamma_one_sub u
  have hS : S ≠ 0 := by
    intro h
    rw [h, div_zero] at hreflect
    exact mul_ne_zero hγ hgn hreflect
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hinv : (Complex.Gamma u)⁻¹ = g * S / (Real.pi : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_div_assoc, ← mul_assoc, hreflect, div_mul_cancel₀ _ hS, div_self hπ]
  have hSbd : ‖S‖ ≤ Real.exp (Real.pi * |s.im|) := by
    dsimp only [S]
    have he : |((Real.pi : ℂ) * u).im| = Real.pi * |s.im| := by
      simp [mul_im, u, sub_im, abs_mul, abs_of_pos Real.pi_pos]
    simpa only [he] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) * u)
  have huBd : ‖(Complex.Gamma u)⁻¹‖ ≤ B / Real.pi * Real.exp (Real.pi * |s.im|) := by
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      _ ≤ B * Real.exp (Real.pi * |s.im|) / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul hg hSbd (norm_nonneg S) hB.le) Real.pi_pos.le
      _ = _ := by ring
  have hstep (r : ℝ) : Complex.Gamma (s - (r : ℂ) + 1) =
      (s - (r : ℂ)) * Complex.Gamma (s - (r : ℂ)) :=
    Complex.Gamma_add_one _ (hnon r)
  have h₁ : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using hstep 1
  have h₂ : Complex.Gamma (s - 1) = (s - 2) * Complex.Gamma (s - 2) := by
    simpa only [Complex.ofReal_ofNat, show s - 2 + 1 = s - 1 by ring] using hstep 2
  have h₃ : Complex.Gamma (s - 2) = (s - 3) * Complex.Gamma u := by
    simpa only [Complex.ofReal_ofNat, show s - 3 + 1 = s - 2 by ring, u] using hstep 3
  have hlow (r : ℝ) : 1 ≤ ‖s - (r : ℂ)‖ := ht.trans (by
    simpa only [sub_im, ofReal_im, sub_zero] using Complex.abs_im_le_norm (s - (r : ℂ)))
  rw [h₁, h₂, h₃]
  simp only [mul_inv, norm_mul]
  refine le_trans ?_ huBd
  have h₁' : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 1)
  have h₂' : ‖(s - 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 2)
  have h₃' : ‖(s - 3)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 3)
  calc
    _ ≤ 1 * (1 * (1 * ‖(Complex.Gamma u)⁻¹‖)) := by gcongr
    _ = _ := by simp
variable (K : Type) [Field K] [NumberField K]

private theorem discr_pow_norm (u : ℂ) :
    ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ u)‖ =
      ((|NumberField.discr K| : ℤ) : ℝ) ^ u.re := by
  have h : (0 : ℝ) < ((|NumberField.discr K| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  simpa only [Complex.ofReal_intCast] using Complex.norm_cpow_eq_rpow_re_of_pos h u

private theorem step_norm (a w : ℂ) :
    ‖a * w / 2 / (Real.pi : ℂ)‖ ≤ ‖a‖ * ‖w‖ := by
  rw [norm_div, norm_div, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)).trans
    (div_le_self (by positivity) (by norm_num))

private theorem cancel_norm (a b : ℂ) (x : ℝ) (hx : 0 ≤ x)
    (h : ‖b‖ ≤ ‖a‖ * x) : ‖a⁻¹‖ * ‖b‖ ≤ x := by
  rw [norm_inv]
  by_cases ha : a = 0
  · simpa [ha] using hx
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖a‖⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha) _)

theorem gamma_ratio_left_edge :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ z : ℂ, z.re = -1 / 2 →
      ‖zetaGammaReciprocal K z * dedekindGammaFactor K (1 - z)‖ ≤ A * ‖z + 2‖ ^ d := by
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 0 < D := by
    unfold D
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  refine ⟨D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ), by positivity,
    nrRealPlaces K + 2 * nrComplexPlaces K, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by intro h; simp [h] at hz; norm_num at hz
  have h1 : z + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [hz] at he
  have he : 1 - z = conj (z + 2) := by apply Complex.ext <;> norm_num [hz]
  have ha : ‖z‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hb : ‖z + 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hr : ‖(Gammaℝ z)⁻¹‖ * ‖Gammaℝ (1 - z)‖ ≤ ‖z + 2‖ := by
    apply cancel_norm _ _ _ (norm_nonneg _)
    rw [he, Gammaℝ_conj, norm_conj, Gammaℝ_add_two h0]
    exact (step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hc : ‖(Gammaℂ z)⁻¹‖ * ‖Gammaℂ (1 - z)‖ ≤ ‖z + 2‖ ^ 2 := by
    apply cancel_norm _ _ _ (by positivity)
    rw [he, Gammaℂ_conj, norm_conj, show z + 2 = z + 1 + 1 by ring,
      Gammaℂ_add_one h1, Gammaℂ_add_one h0]
    refine (step_norm _ _).trans ?_
    rw [show z + 1 + 1 = z + 2 by ring, sq, ← mul_assoc]
    exact mul_le_mul ((step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
      hb (norm_nonneg _) (by positivity)
  simp only [zetaGammaReciprocal, dedekindGammaFactor, norm_mul, norm_pow, discr_pow_norm,
    show (-z / 2).re = 1 / 4 by rw [div_ofNat_re, neg_re, hz]; norm_num,
    show ((1 - z) / 2).re = 3 / 4 by rw [div_ofNat_re, sub_re, one_re, hz]; norm_num]
  rw [pow_add, pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hr (nrRealPlaces K))
      (pow_le_pow_left₀ (by positivity) hc (nrComplexPlaces K)) (by positivity) (by positivity))
    (by positivity))
  unfold D
  simp only [mul_pow]
  ac_rfl


theorem gamma_reciprocal_strip :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
      -1 / 2 ≤ z.re → z.re ≤ 3 / 2 → 2 ≤ |z.im| →
      ‖zetaGammaReciprocal K z‖ ≤ A * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, h⟩ := inv_gamma_bound_on_strip
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr (NumberField.discr_ne_zero K))
  have hp := (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  let P := 2 * Real.pi
  have hP : 1 ≤ P := by unfold P; linarith
  have hP' : 0 < P := by linarith
  have hD' : 0 < D := by linarith
  refine ⟨D * (Real.pi * C) ^ nrRealPlaces K *
    (P ^ 2 * C) ^ nrComplexPlaces K, by positivity,
    ((nrRealPlaces K : ℝ) + nrComplexPlaces K) * Real.pi, by positivity,
    fun z hl hu ht => ?_⟩
  let E := Real.exp (Real.pi * |z.im|)
  have hd : ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ (-z / 2))‖ ≤ D := by
    rw [discr_pow_norm]
    exact (Real.rpow_le_rpow_of_exponent_le hD
      (show (-z / 2).re ≤ 1 by rw [div_ofNat_re, neg_re]; linarith)).trans_eq (Real.rpow_one _)
  have hr : ‖(Gammaℝ z)⁻¹‖ ≤ Real.pi * C * E := by
    have he : |(z / 2).im| = |z.im| / 2 := by rw [div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hg := h (z / 2) (by rw [div_ofNat_re]; linarith) (by rw [div_ofNat_re]; linarith)
      (by rw [he]; linarith)
    have hg' : ‖(Gamma (z / 2))⁻¹‖ ≤ C * E := by
      apply hg.trans
      unfold E
      rw [he]
      gcongr
      linarith
    rw [Gammaℝ, mul_inv, norm_mul, ← cpow_neg, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      mul_assoc Real.pi C E]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hp
      (show (-(-z / 2)).re ≤ 1 by rw [neg_re, div_ofNat_re, neg_re]; linarith)).trans_eq
      (Real.rpow_one _)) hg' (norm_nonneg _) Real.pi_pos.le
  have hc : ‖(Gammaℂ z)⁻¹‖ ≤ P ^ 2 * C * E := by
    have hg : ‖(Gamma z)⁻¹‖ ≤ C * E := h z (by linarith) (by linarith) (by linarith)
    rw [Gammaℂ, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, norm_ofNat,
      ← cpow_neg, neg_neg, show (2 : ℂ) * Real.pi = (P : ℂ) by simp [P],
      norm_cpow_eq_rpow_re_of_pos hP', mul_assoc (P ^ 2) C E]
    have hx : P ^ z.re ≤ P ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hP (show z.re ≤ (2 : ℕ) by norm_num; linarith)).trans_eq
        (Real.rpow_natCast _ _)
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)).trans hx)
      hg (norm_nonneg _) (by positivity)
  rw [zetaGammaReciprocal, norm_mul, norm_mul, norm_pow, norm_pow]
  refine le_trans (mul_le_mul (mul_le_mul hd
    (pow_le_pow_left₀ (norm_nonneg _) hr (nrRealPlaces K)) (by positivity) hD'.le)
    (pow_le_pow_left₀ (norm_nonneg _) hc (nrComplexPlaces K)) (by positivity) (by positivity)) ?_
  unfold E
  rw [mul_assoc _ Real.pi |z.im|, add_mul, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
  simp only [mul_pow]
  exact le_of_eq (by ring)

#print axioms FieldTarget.gamma_ratio_left_edge
#print axioms FieldTarget.gamma_reciprocal_strip
end FieldTarget

/- ThetaEdges.lean at SHA-256 6f6abeca04b569d4f7332bded91787591cf58c2fa1b564732fba1acb4d0368f2 -/
namespace FieldTarget.PrimePairs.ThetaEdges

open Complex NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open DedekindZetaZeroFree.AbelianQuotient

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

private theorem zeta_bound (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ M := by
  have hm := (weight_sum K (s := 3 / 2) (by norm_num)).summable.norm
  refine ⟨∑' I : Ideal (𝓞 K), ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K (3 / 2) I‖,
    tsum_nonneg (fun _ => norm_nonneg _), fun z hz => ?_⟩
  have hs := weight_sum K (s := z) (by linarith)
  rw [← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  refine hs.summable.norm.tsum_le_tsum (fun I => ?_) hm
  by_cases h : I.absNorm = 0
  · have hn : -z ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hz)
    rw [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, h, Nat.cast_zero, zero_cpow hn, norm_zero]
    exact norm_nonneg _
  have hp := Nat.pos_of_ne_zero h
  rw [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, norm_natCast_cpow_of_pos hp, norm_natCast_cpow_of_pos hp, neg_re,
    neg_re, div_ofNat_re, re_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt hp)
    (neg_le_neg hz)

theorem right (hg : IsContinuation K g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖g z‖ ≤ A * ‖z + 2‖ := by
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨M, hM, fun z hz => ?_⟩
  have hn : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  rw [hg.eqOn z (by linarith), norm_mul, mul_comm]
  exact mul_le_mul (hζ z hz) hn (norm_nonneg _) hM

theorem left (hg : IsContinuation K g) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ z : ℂ, z.re = -1 / 2 →
      ‖g z‖ ≤ A * ‖z + 2‖ ^ d := by
  obtain ⟨A, hA, d, hratio⟩ := gamma_ratio_left_edge K
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨A * M, d + 1, by positivity, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hr : 3 / 2 ≤ (1 - z).re := by norm_num [hz]
  have hr' : 1 < (1 - z).re := by linarith
  let P := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  have he : P.Λ z = P.Λ (1 - z) :=
    DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection P hk
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) z h0 h1
  have hm : P.Λ (1 - z) = dedekindGammaFactor K (1 - z) * dedekindZeta K (1 - z) :=
    (P.hasMellin (s := 1 - z) (by rwa [hk])).2.symm.trans
      (Theta.hasMellin_mixedThetaPair K hr').2
  have hu : meromorphicZeta g z = zetaGammaReciprocal K z * P.Λ z :=
    ThetaStrip.uncomplete hg h0 h1
  rw [he, hm, ← mul_assoc] at hu
  have hn : ‖z - 1‖ = ‖z + 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hg' : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [hg', hu, norm_mul, norm_mul, hn, pow_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (hratio z hz) (hζ _ hr)
    (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq (by ring)

end FieldTarget.PrimePairs.ThetaEdges

#print axioms FieldTarget.PrimePairs.ThetaEdges.right
#print axioms FieldTarget.PrimePairs.ThetaEdges.left

/- VerticalTransfer.lean at SHA-256 658e550292d5f3e5fafdf33e2254db8db53479a54f70d0c2d512470a0cc2aefb -/
namespace FieldTarget.PrimePairs

open Asymptotics Complex Filter Set
open scoped Topology

/-- Normalize by a power of the shifted coordinate and transfer the edge bounds
through the strip. The growth hypothesis only concerns the two unbounded ends. -/
theorem polynomial_of_edges {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (left : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ z : ℂ, z.re = -1/2 → ‖g z‖ ≤ A * ‖z+2‖ ^ d)
    (right : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 3/2 ≤ z.re → ‖g z‖ ≤ A * ‖z+2‖)
    (strip : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 →
      2 ≤ |z.im| → ‖g z‖ ≤ A * Real.exp (B * |z.im|) * ‖z+2‖) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n := by
  obtain ⟨L, d, hL, hleft⟩ := left
  obtain ⟨R, hR, hright⟩ := right
  obtain ⟨A, B, hA, hB, hstrip⟩ := strip
  let C := L + R + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let f := fun z : ℂ => g z / (z + 2) ^ (d + 1)
  have hone (z : ℂ) (hz : -1/2 ≤ z.re) : 1 ≤ ‖z + 2‖ := by
    have h := Complex.re_le_norm (z + 2)
    norm_num [add_re] at h
    linarith
  have hpow (z : ℂ) (hz : -1/2 ≤ z.re) : ‖z + 2‖ ≤ ‖z + 2‖ ^ (d + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hone z hz))
  have hiff (z : ℂ) (hz : -1/2 ≤ z.re) (M : ℝ) :
      ‖f z‖ ≤ M ↔ ‖g z‖ ≤ M * ‖z + 2‖ ^ (d + 1) := by
    dsimp [f]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hone z hz]) _)]
  have hdiff : DiffContOnCl ℂ f (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hclosure : closure (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) ⊆ re ⁻¹' Icc (-1/2 : ℝ) (3/2) :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    have hden : (z + 2 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [hone z (hclosure hz).1])
    have hlin : DifferentiableAt ℂ (fun w : ℂ => w + 2) z := differentiableAt_id.add_const 2
    exact ((hg z).div (hlin.pow (d + 1)) (pow_ne_zero _ hden)).differentiableWithinAt
  have hgrowth : ∃ c < Real.pi / (3/2 - (-1/2 : ℝ)), ∃ D,
      f =O[comap (|·.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1/2 : ℝ) (3/2))]
        (fun z => Real.exp (D * Real.exp (c * |z.im|))) := by
    refine ⟨1 / 2, by linarith [Real.pi_gt_three], 2 * B, ?_⟩
    apply IsBigO.of_bound A
    have hLate : ∀ᶠ z : ℂ in comap (|·.im|) atTop, 2 ≤ |z.im| :=
      (eventually_ge_atTop (2 : ℝ)).comap _
    have hInside : ∀ᶠ z : ℂ in comap (|·.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)),
        z ∈ re ⁻¹' Ioo (-1/2 : ℝ) (3/2) :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
    filter_upwards [hLate.filter_mono inf_le_left, hInside] with z ht hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hiff z hz.1.le]
    refine (hstrip z hz.1.le hz.2.le ht).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
        (hpow z hz.1.le) (norm_nonneg _) (by positivity))
    have hle : |z.im| ≤ 2 * Real.exp (1 / 2 * |z.im|) := by
      linarith [Real.add_one_le_exp (1 / 2 * |z.im|)]
    linarith [mul_le_mul_of_nonneg_left hle hB]
  have hLeft (z : ℂ) (hz : z.re = -1/2) : ‖f z‖ ≤ C := by
    rw [hiff z hz.ge, pow_succ]
    refine (hleft z hz).trans (mul_le_mul (by dsimp [C]; linarith) ?_ (by positivity) hC.le)
    exact le_mul_of_one_le_right (by positivity) (hone z hz.ge)
  have hRight (z : ℂ) (hz : 3/2 ≤ z.re) : ‖g z‖ ≤ C * ‖z + 2‖ ^ (d + 1) :=
    (hright z hz).trans (mul_le_mul (by dsimp [C]; linarith) (hpow z (by linarith))
      (norm_nonneg _) hC.le)
  have hedge (z : ℂ) (hz : z.re = 3/2) : ‖f z‖ ≤ C :=
    (hiff z (by linarith) C).mpr (hRight z hz.ge)
  refine ⟨C * 2 ^ (d + 1), d + 1, by positivity, fun z hz _ => ?_⟩
  have hlo : -1/2 ≤ z.re := by linarith
  have hmain : ‖g z‖ ≤ C * ‖z + 2‖ ^ (d + 1) := by
    rcases le_total z.re (3/2) with hi | hi
    · exact (hiff z hlo C).mp (PhragmenLindelof.vertical_strip hdiff hgrowth hLeft hedge hlo hi)
    · exact hRight z hi
  have hnorm : ‖z + 2‖ ≤ 2 * (1 + ‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    norm_num
    linarith [norm_nonneg z]
  rw [mul_assoc, ← mul_pow]
  exact hmain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hC.le)

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.polynomial_of_edges

/- FieldPolynomial.lean at SHA-256 b4a628534bb6b2df0e589ee8f55279db6c1c856ba2ecb31d3281f1ce69af7459 -/
namespace FieldTarget.PrimePairs.FieldPolynomial
open Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable (K : Type) [Field K] [NumberField K]

/-- Both folded Mellin powers are bounded by t on the expanded strip.
One convergent real moment controls every height. -/
theorem bounded_regular :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖(Theta.mixedThetaPair K).Λ₀ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  let q := fun t : ℝ => ‖(t : ℂ) ^ ((2 : ℂ) - 1) * (P.f t - P.f₀)‖
  have hq : IntegrableOn q (Ioi 1) :=
    (DedekindZetaZeroFree.Hecke.mellinSplitRemainder_f_integrable
      P (Theta.mixedThetaPair_k K) 2).norm
  refine ⟨∫ t in Ioi (1 : ℝ), 2 * q t,
    integral_nonneg (fun t => mul_nonneg (by norm_num) (norm_nonneg _)), fun z ha hb => ?_⟩
  rw [mixedTheta_mellin_eq_integral]
  apply norm_integral_le_of_norm_le (hq.const_mul 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  change ‖((t : ℂ) ^ (z - 1) + (t : ℂ) ^ (-z)) * (P.f t - P.f₀)‖ ≤ 2 * q t
  dsimp only [q]
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  simp only [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, neg_re, re_ofNat]
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

/-- Away from both poles the two elementary fractions each cost at most the
norm of the constant term. -/
theorem bounded_completed :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      2 ≤ |z.im| → ‖(Theta.mixedThetaPair K).Λ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  obtain ⟨A, hA, H⟩ := bounded_regular K
  refine ⟨A + ‖P.f₀‖ + ‖P.g₀‖, by positivity, fun z ha hb ht => ?_⟩
  have h0 : 1 ≤ ‖z‖ := by linarith [abs_im_le_norm z]
  have h1 : 1 ≤ ‖1 - z‖ := by
    have h := abs_im_le_norm (1 - z)
    rw [sub_im, one_im, zero_sub, abs_neg] at h
    linarith
  have hq {w c : ℂ} (hw : 1 ≤ ‖w‖) : ‖(1 / w) • c‖ ≤ ‖c‖ := by
    rw [norm_smul, norm_div, norm_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hw (norm_nonneg _))
  change ‖P.Λ z‖ ≤ _
  rw [WeakFEPair.Λ, show P.k = 1 from Theta.mixedThetaPair_k K, ofReal_one,
    show P.ε = 1 from DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (H z ha hb) (hq h0))) (hq h1))

variable {K} {g : ℂ → ℂ}

/-- Polynomial vertical growth of the pole-removed function. No zero
hypothesis is used. -/
theorem growth (hg : IsContinuation K g) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n := by
  apply polynomial_of_edges hg.entire (ThetaEdges.left hg) (ThetaEdges.right hg)
  obtain ⟨C,hC,H⟩ := bounded_completed K
  obtain ⟨A,hA,B,hB,F⟩ := gamma_reciprocal_strip K
  refine ⟨A * C, B, by positivity, hB, fun z ha hb ht => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at ht
  have h1 : z ≠ 1 := by rintro rfl; norm_num at ht
  have hden : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  have he : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [he, ThetaStrip.uncomplete hg h0 h1, norm_mul, norm_mul]
  apply mul_le_mul _ hden (norm_nonneg _) (by positivity)
  exact (mul_le_mul (F z ha hb ht) (H z ha hb ht) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

end FieldTarget.PrimePairs.FieldPolynomial
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_regular
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_completed
#print axioms FieldTarget.PrimePairs.FieldPolynomial.growth

/- Removing common zeros -/
/-!
A disk estimate used to treat cancellation before applying the
logarithmic derivative bound. Common zeros are allowed. We use
Mathlib's finite canonical decomposition (S. Kebekus).
-/
noncomputable section
namespace PrimeOrb.Continuous.Disk
open Complex Function MeromorphicOn Metric Set Filter
open scoped Topology ComplexConjugate Classical
set_option maxHeartbeats 1300000
variable {f g : ℂ → ℂ} {R : ℝ}

theorem reciprocal_analytic {w : ℂ} (hw : w ∈ ball (0:ℂ) R) :
    AnalyticOnNhd ℂ (canonicalFactor R w)⁻¹ (closedBall (0:ℂ) R) := by
  intro z hz
  rw [mem_ball_zero_iff] at hw
  rw [mem_closedBall_zero_iff] at hz
  have hr := lt_of_le_of_lt (norm_nonneg _) hw
  have ne : (R:ℂ)^2 - conj w * z ≠ 0 := by
    apply sub_ne_zero.mpr
    apply ne_of_apply_ne norm
    rw [norm_mul,norm_conj,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,sq]
    exact ne_of_gt ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hw hr))
  have e : (canonicalFactor R w)⁻¹ =
      (fun z : ℂ => (R:ℂ)*(z-w)/((R:ℂ)^2-conj w*z)) := by
    ext u
    simp only [Pi.inv_apply,canonicalFactor_apply,inv_div]
  rw [e]
  exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ne

def correction (f : ℂ → ℂ) (R : ℝ) : ℂ → ℂ :=
  ∏ᶠ u, (canonicalFactor R u) ^ (-divisor f (ball (0:ℂ) R) u)

theorem correction_analytic (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    AnalyticOnNhd ℂ (correction f R) (closedBall 0 R) := by
  intro z hz
  refine finprod_induction (fun h : ℂ → ℂ => AnalyticAt ℂ h z)
    analyticAt_const (fun _ _ ha hb => ha.mul hb) fun u => ?_
  by_cases hu : u ∈ ball (0:ℂ) R
  · have h : 0 ≤ divisor f (ball 0 R) u := (hf.mono ball_subset_closedBall).divisor_nonneg u
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn,zpow_neg,zpow_natCast,← inv_pow]
    exact (reciprocal_analytic hu z hz).pow n
  · simp only [(divisor f (ball 0 R)).apply_eq_zero_of_notMem hu,neg_zero,zpow_zero]
    exact analyticAt_const

theorem correction_norm {z : ℂ} (hz : z ∈ sphere (0:ℂ) R) :
    ‖correction f R z‖ = 1 := by
  apply norm_finprod_canonicalFactor_zpow_eq_one _ hz
  intro u hu
  by_contra h
  exact hu (by simp [(divisor f (ball 0 R)).apply_eq_zero_of_notMem h])

theorem bound {B : ℝ} (hr : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hB : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ B := by
  have h : DiffContOnCl ℂ f (ball (0:ℂ) R) := by
    refine ⟨(hf.mono ball_subset_closedBall).differentiableOn,?_⟩
    rw [closure_ball 0 hr.ne']
    exact hf.continuousOn
  rw [← frontier_ball (0:ℂ) hr.ne'] at hB
  rw [← closure_ball (0:ℂ) hr.ne']
  exact fun _ hx => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h hB hx

theorem deflate (hr : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 R) ∧
      (∀ u ∈ ball (0:ℂ) R, g u ≠ 0) ∧ ‖f 0‖ ≤ ‖g 0‖ ∧
      ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ = ‖f z‖ := by
  have h0r := mem_closedBall_self (x := (0:ℂ)) hr.le
  have hn : meromorphicOrderAt f 0 ≠ ⊤ := by
    rw [((hf 0 h0r).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr h0]
    simp
  obtain ⟨g,D⟩ := hf.meromorphicOn.exists_canonicalDecomp fun z =>
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0:ℂ) R).isPreconnected h0r z.2 hn
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    apply D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp
    intro z
    rw [D.divisor_eq_divisor hr]
    exact (hf.mono sphere_subset_closedBall).divisor_nonneg z
  have hc := correction_analytic hf
  have hfg (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : f z = correction f R z * g z := by
    have hU : Preperfect (closedBall (0:ℂ) R) := by
      rw [← closure_ball 0 hr.ne']
      exact isOpen_ball.perfect_closure.preperfect
    have ha := (hc z hz).mul (hg z hz)
    have he : f =ᶠ[𝓝[≠] z] (correction f R * g) :=
      (hf z hz).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        ha.meromorphicAt hz hU D.eventuallyEq
    exact ((hf z hz).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt |>.mp he).eq_of_nhds
  refine ⟨g,hg,D.ne_zero,?_,?_⟩
  · have hc0 : ‖correction f R 0‖ ≤ 1 :=
      bound hr hc (fun _ h => (correction_norm h).le) _ h0r
    rw [hfg 0 h0r,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc0
  · intro z hz
    rw [hfg z (sphere_subset_closedBall hz),norm_mul,correction_norm hz,one_mul]


/-- Assume that f = qg, with q analytic and zero-free. Both f and g
may vanish. Only g is deflated. On the boundary the new functions
have exactly the old moduli, while neither value at the center shrinks. -/
theorem quotient_disk {q : ℂ → ℂ} {r d b B b' B' : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (hrd : r+d < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hq : AnalyticOnNhd ℂ q (closedBall 0 R))
    (qn : ∀ z ∈ ball (0:ℂ) R, q z ≠ 0)
    (eq : ∀ z ∈ closedBall (0:ℂ) R, q z * g z = f z)
    (hb : 0 < b) (h0 : b ≤ ‖g 0‖) (hb' : 0 < b') (h0' : b' ≤ ‖f 0‖)
    (hB : ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ ≤ B)
    (hB' : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B')
    {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖logDeriv q u‖ ≤ (2*(r+d)/(R-(r+d))/d) *
      ((Real.log B'-Real.log b'+1)+(Real.log B-Real.log b+1)) := by
  have hR : 0 < R := by linarith
  have zero : (0:ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  obtain ⟨G,hG,hn,hc,hs⟩ := deflate hR hg (norm_pos_iff.mp (hb.trans_le h0))
  let H := q * G
  have hH : AnalyticOnNhd ℂ H (closedBall 0 R) := fun z hz => (hq z hz).mul (hG z hz)
  have hH0 : b' ≤ ‖H 0‖ := by
    rw [← eq 0 zero,norm_mul] at h0'
    rw [show H 0 = q 0 * G 0 from rfl, norm_mul]
    exact h0'.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have hHn : ∀ z ∈ ball (0:ℂ) R, H z ≠ 0 := fun z hz => mul_ne_zero (qn z hz) (hn z hz)
  have hhB := bound hR hH (B := B') (by
    intro z hz
    change ‖q z * G z‖ ≤ _
    rw [norm_mul,hs z hz,← norm_mul,eq _ (sphere_subset_closedBall hz)]
    exact hB' _ hz)
  have hgB := bound hR hG (B := B) (fun z hz => (hs z hz).le.trans (hB z hz))
  have gh := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb (h0.trans hc)
    (hG.mono ball_subset_closedBall).differentiableOn hn
    (fun z hz => hgB z (ball_subset_closedBall hz)) hu
  have fh := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb' hH0
    (hH.mono ball_subset_closedBall).differentiableOn hHn
    (fun z hz => hhB z (ball_subset_closedBall hz)) hu
  have hu' := mem_ball_zero_iff.mpr (show ‖u‖ < R by linarith)
  have hu'' := ball_subset_closedBall hu'
  have id : logDeriv q u = logDeriv H u - logDeriv G u := by
    rw [show H = q * G from rfl,logDeriv_mul u (qn u hu') (hn u hu')
      (hq u hu'').differentiableAt (hG u hu'').differentiableAt,add_sub_cancel_right]
  rw [id, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add fh gh)

end PrimeOrb.Continuous.Disk
#print axioms PrimeOrb.Continuous.Disk.reciprocal_analytic
#print axioms PrimeOrb.Continuous.Disk.correction_analytic
#print axioms PrimeOrb.Continuous.Disk.correction_norm
#print axioms PrimeOrb.Continuous.Disk.bound
#print axioms PrimeOrb.Continuous.Disk.deflate
#print axioms PrimeOrb.Continuous.Disk.quotient_disk

end

/- Logarithmic derivative of the continued quotient -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget FieldTarget.PrimePairs Filter Metric Complex
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
variable {K23 L23 : Type} [Field K23] [NumberField K23] [Field L23] [NumberField L23]
variable {f g F q : ℂ → ℂ} {β : ℝ}

/-- Analytic division on any region where the two orders agree and are finite.
The values at common zeros are defined by continuation. -/
theorem divide {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hm : ∀ z ∈ U, meromorphicOrderAt f z = meromorphicOrderAt g z)
    (hn : ∀ z ∈ U, meromorphicOrderAt g z ≠ ⊤) :
    ∃ q : ℂ → ℂ, ∀ z ∈ U, AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ q z * g z = f z := by
  let q := toMeromorphicNFOn (f/g) U
  have me : MeromorphicOn (f/g) U :=
    fun z hz => (hf z hz).meromorphicAt.div (hg z hz).meromorphicAt
  refine ⟨q,fun z hz => ?_⟩
  have n := hn z hz
  have e : q =ᶠ[𝓝[≠] z] (f/g) := me.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hq : MeromorphicNFAt q z := meromorphicNFOn_toMeromorphicNFOn _ _ hz
  have ord : meromorphicOrderAt q z = 0 := by
    rw [meromorphicOrderAt_congr e,meromorphicOrderAt_div
      (hf z hz).meromorphicAt (hg z hz).meromorphicAt,hm z hz]
    rw [← WithTop.coe_untop₀_of_ne_top n, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self]
    rfl
  have ha := hq.meromorphicOrderAt_nonneg_iff_analyticAt.mp ord.symm.le
  refine ⟨ha,hq.meromorphicOrderAt_eq_zero_iff.mp ord,?_⟩
  have hnz : ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
    (hg z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => n (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds)))
  have ee : (q*g) =ᶠ[𝓝[≠] z] f := by
    filter_upwards [e,hnz] with y ey ny
    rw [Pi.mul_apply,ey,Pi.div_apply,div_mul_cancel₀ _ ny]
  exact ((ha.mul (hg z hz)).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hf z hz).meromorphicNFAt |>.mp ee).eq_of_nhds


/-- Cancellation in the open strip gives an analytic nonvanishing quotient. -/
theorem continued_quotient (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (ho : orderMatch f F β) :
    ∃ q : ℂ → ℂ, ∀ z : ℂ, β < z.re →
      AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ q z * (F z)^3 = f z := by
  let U := {z : ℂ | β < z.re}
  have hg : AnalyticOnNhd ℂ (F^3) U := fun z _ => (hF.entire.analyticAt z).pow 3
  have he (z : ℂ) (hz : z ∈ U) : meromorphicOrderAt f z = meromorphicOrderAt (F^3) z := by
    by_cases h1 : z.re < 1
    · rw [ho z hz h1, meromorphicOrderAt_pow (hF.entire.analyticAt z).meromorphicAt]
      norm_num
    · have r := le_of_not_gt h1
      rw [(hf.entire.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
          (FieldGrowth.nonzero_closed_right hf r),
        (hg z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
          (pow_ne_zero 3 (FieldGrowth.nonzero_closed_right hF r))]
  have hn (z : ℂ) (hz : z ∈ U) : meromorphicOrderAt (F^3) z ≠ ⊤ := by
    rw [← he z hz]
    by_cases h : z = 1
    · subst z
      rw [(hf.entire.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        hf.one_ne_zero]
      simp
    rw [← remove_one hf h]
    exact hf.order_ne_top z
  exact divide (fun z _ => hf.entire.analyticAt z) hg he hn


/-- Uniform boundary data. The polynomial growth and the center estimate
come from the historical theta and Dirichlet series arguments. -/
theorem disk_data {K : Type} [Field K] [NumberField K] (hg : IsContinuation K g) :
    ∃ C > 0, ∀ w : ℂ, ∀ R : ℝ, R < 3/2 →
      let c : ℂ := 2 + (w.im : ℂ) * I
      ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ b ≤ ‖g (c+0)‖ ∧
        (∀ v ∈ sphere (0:ℂ) R, ‖g (c+v)‖ ≤ B) ∧
        Real.log B - Real.log b + 1 ≤ C*(1+Real.log (1+|w.im|)) := by
  obtain ⟨A,n,hA,hgrowth⟩ := FieldPolynomial.growth hg
  obtain ⟨b,hb,hcenter'⟩ := FieldGrowth.center_lower hg
  let L := |Real.log (A * 5 ^ n) - Real.log b| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L+n,by positivity,fun w R hR => ?_⟩
  let c : ℂ := 2 + (w.im : ℂ) * I
  let B := A * 5 ^ n * (1 + |w.im|) ^ n
  have hc : c.re = 2 := by simp [c, mul_re]
  refine ⟨b,B,hb,by unfold B; positivity,by simpa using hcenter' c hc,?_,?_⟩
  · have hhalf (v : ℂ) (hv : v ∈ sphere (0 : ℂ) R) : 1 / 2 < (c + v).re := by
      have hvn : ‖v‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
      have hvr := (abs_le.mp (Complex.abs_re_le_norm v)).1
      rw [add_re, hc]
      linarith
    have hupper (v : ℂ) (hv : v ∈ sphere (0 : ℂ) R) : ‖g (c+v)‖ ≤ B := by
      have hvn : ‖v‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
      have hcn : ‖c‖ ≤ 2 + |w.im| := by
        refine (norm_add_le _ _).trans ?_
        simp [Complex.norm_real, Real.norm_eq_abs]
      have hn := norm_add_le c v
      have hcomp : 1 + ‖c + v‖ ≤ 5 * (1 + |w.im|) := by
        linarith [abs_nonneg w.im]
      have hsq : (1 + ‖c + v‖) ^ n ≤ (5 * (1 + |w.im|)) ^ n :=
        pow_le_pow_left₀ (by positivity) hcomp _
      calc
        _ ≤ A * (1 + ‖c + v‖) ^ n := hgrowth _ (hhalf v hv) (by
          rw [add_re, hc]; linarith [Complex.re_le_norm v])
        _ ≤ A * (5 * (1 + |w.im|)) ^ n := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = B := by dsimp [B]; rw [mul_pow]; ring
    exact hupper
  · have hlog : Real.log B = Real.log (A * 5 ^ n) + n * Real.log (1 + |w.im|) := by
      dsimp [B]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog₀ := Real.log_nonneg (show 1 ≤ 1 + |w.im| by linarith [abs_nonneg w.im])
    rw [hlog]
    have hconst : Real.log (A * 5 ^ n) - Real.log b + 1 ≤ L :=
      add_le_add_left (le_abs_self _) _
    nlinarith [mul_nonneg hL.le hlog₀, Nat.cast_nonneg (α := ℝ) n]

/-- A logarithmic derivative bound for the quotient after cancellation.
The choice of disks follows FieldGrowth.logDeriv_strip. The estimate
is for the joint quotient, so zeros of either original function are allowed. -/
theorem joint_growth (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (hβ : 1/2 ≤ β)
    (hq : ∀ z : ℂ, β < z.re → AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ q z * F z^3 = f z)
    {a : ℝ} (ha : β < a) (ha₁ : a ≤ 1) :
    ∃ C > 0, ∀ w : ℂ, a ≤ w.re → w.re ≤ 3/2 →
      ‖logDeriv q w‖ ≤ C * (1 + Real.log (1 + |w.im|)) := by
  obtain ⟨A,hA,sa⟩ := disk_data hf
  obtain ⟨B,hB,sb⟩ := disk_data hF
  let r := 2 - a
  let R := 2 - (a+β)/2
  let d := (R - r) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hR : R < 3 / 2 := by dsimp [R]; linarith
  have hd : 0 < d := by dsimp [d, R, r]; linarith
  have hrd : r + d < R := by dsimp [d, R, r]; linarith
  let K := 2 * (r + d) / (R - (r + d)) / d
  have hK : 0 < K :=
    div_pos (div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hr hd))
      (sub_pos.mpr hrd)) hd
  refine ⟨K * (A + 3*B), by positivity, fun w hw₁ hw₂ => ?_⟩
  let c : ℂ := 2 + (w.im : ℂ) * I
  let u := w-c
  have hc : c.re = 2 := by simp [c, mul_re]
  have hci : c.im = w.im := by simp [c, mul_im]
  have hcu : c + u = w := by dsimp [u]; ring
  have hu : ‖u‖ ≤ r := by
    have hue : u = ((w.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [u, hc]
      · simp [u, hci]
    rw [hue, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp only [r]
    constructor <;> linarith
  have left (v : ℂ) (hv : v ∈ closedBall (0:ℂ) R) : β < (c+v).re := by
    have hvn := mem_closedBall_zero_iff.mp hv
    have hvr := (abs_le.mp (Complex.abs_re_le_norm v)).1
    rw [add_re, hc]
    dsimp [R] at hvn
    linarith
  obtain ⟨b₁,M₁,hb₁,_,hl₁,hu₁,he₁⟩ := sa w R hR
  obtain ⟨b₂,M₂,hb₂,_,hl₂,hu₂,he₂⟩ := sb w R hR
  let G : ℂ → ℂ := fun v => F (c+v)^3
  let Q : ℂ → ℂ := fun v => q (c+v)
  have cg (v : ℂ) : AnalyticAt ℂ (fun z => c+z) v :=
    analyticAt_const.add analyticAt_id
  have ga : AnalyticOnNhd ℂ G (closedBall 0 R) := fun v _ =>
    ((hF.entire.analyticAt (c+v)).comp (cg v)).pow 3
  have qa : AnalyticOnNhd ℂ Q (closedBall 0 R) := fun v hv =>
    (hq _ (left v hv)).1.comp (cg v)
  have gl : b₂^3 ≤ ‖G 0‖ := by
    rw [show G 0 = (F (c+0))^3 from rfl,norm_pow]
    exact pow_le_pow_left₀ hb₂.le hl₂ _
  have gu (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : ‖G z‖ ≤ M₂^3 := by
    rw [show G z = (F (c+z))^3 from rfl,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu₂ z hz) _
  have hh := Disk.quotient_disk (f := fun v => f (c+v)) hd hr hrd ga qa
    (fun z hz => (hq _ (left z (ball_subset_closedBall hz))).2.1)
    (fun z hz => (hq _ (left z hz)).2.2) (by positivity) gl hb₁ hl₁ gu hu₁ hu
  have hshift : logDeriv Q u = logDeriv q w := by
    have lt : β < (c+u).re := by rw [hcu]; linarith
    have hcomp := (hq _ lt).1.differentiableAt.hasDerivAt.comp u ((hasDerivAt_id u).const_add c)
    rw [logDeriv_apply, logDeriv_apply]
    change deriv Q u / q (c + u) = _
    rw [hcu, show deriv Q u = deriv q (c + u) * 1 from hcomp.deriv, hcu, mul_one]
  rw [hshift, Real.log_pow, Real.log_pow] at hh
  refine hh.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  push_cast
  linarith

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.divide
#print axioms PrimeOrb.Continuous.continued_quotient
#print axioms PrimeOrb.Continuous.disk_data
#print axioms PrimeOrb.Continuous.joint_growth

/- V. Upper bound and Corollary 21.2. -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget FieldTarget.PrimePairs AggregateReceiver Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence Arith
open scoped Topology
attribute [local instance] Thesis.assemblyStepLTheory
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
variable {f g F q : ℂ → ℂ} {β : ℝ}

/-- The contribution of the removed pole. Cf. SplitPrefix.pole. -/
theorem removed_log {K : Type} [Field K] [NumberField K] (hg : IsContinuation K g)
    {z : ℂ} (hz : 1 < z.re) :
    logDeriv (NumberField.dedekindZeta K) z = logDeriv g z - 1 / (z - 1) := by
  have he : NumberField.dedekindZeta K =ᶠ[𝓝 z] meromorphicZeta g := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz)]
      with w hw using (hg.meromorphicZeta_eq hw).symm
  have hne : z ≠ 1 := by rintro rfl; simp at hz
  have hlin : HasDerivAt (fun w : ℂ => w - 1) 1 z := (hasDerivAt_id z).sub_const 1
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply]
  change logDeriv (g / (fun w : ℂ => w - 1)) z = _
  rw [logDeriv_div (g := fun w : ℂ => w - 1) z
    (FieldGrowth.nonzero_closed_right hg hz.le) (sub_ne_zero.mpr hne)
    (hg.entire z) hlin.differentiableAt, logDeriv_apply (fun w : ℂ => w - 1), hlin.deriv]

/-- No separate hypotheses on the zeros of either factor occur here. -/
theorem pole_of_orders (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (hβ : 1/2 ≤ β) (hb : β < 1) (ho : orderMatch f F β) :
    ∃ R : ℂ → ℂ, Perron.PerronPole β row R := by
  obtain ⟨q,hq⟩ := continued_quotient hf hF ho
  let R := fun z => (1/2:ℂ) * logDeriv q z
  refine ⟨R,hβ,fun _ hz => (orderrow hz).LSeriesSummable,?_,?_,?_⟩
  · intro z hz
    have he : q =ᶠ[𝓝 z] (f / (fun x => F x ^ 3)) := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz)]
        with w hw
      exact (eq_div_iff (pow_ne_zero 3 (FieldGrowth.nonzero_closed_right hF hw.le))).mpr
        (hq w (hb.trans hw)).2.2
    have hlog : logDeriv q z = logDeriv f z - 3*logDeriv F z := by
      rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply,
        logDeriv_div (g := fun x => F x ^ 3) z
          (FieldGrowth.nonzero_closed_right hf hz.le)
          (pow_ne_zero 3 (FieldGrowth.nonzero_closed_right hF hz.le))
          (hf.entire z) ((hF.entire z).pow 3), logDeriv_fun_pow (hF.entire z)]
      norm_num
    rw [(orderrow hz).LSeries_eq,removed_log hf hz,removed_log hF hz]
    dsimp only [R]
    rw [hlog]
    ring
  · intro z hz
    obtain ⟨a,n,_⟩ := hq _ hz
    exact analyticAt_const.mul (a.deriv.div a n)
  · intro a ha ha₁
    obtain ⟨C,hC,hh⟩ := joint_growth hf hF hβ hq ha ha₁
    refine ⟨C, hC, fun z hl hr => ?_⟩
    dsimp only [R]
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hh z hl hr)
    norm_num

/-- Theorem 21.1, (ii) to (iii), with only the lower estimate on Δ. -/
theorem all_first_of_orders {J : ℕ} {θ : ℝ} {Δ : ℕ → ℝ}
    (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (hθ : 0 < θ) (ht : θ ≤ (J:ℝ)+49) (hΔ : LowerPower θ Δ)
    (ho : orderMatch f F (1-θ/(2*J+98))) :
    ∀ q : ℕ, 1 < q → firstTest q J Δ := by
  have hp : 0 < (2:ℝ)*J+98 := by positivity
  have hh : (1:ℝ)/2 ≤ 1-θ/(2*J+98) := by
    rw [le_sub_comm,div_le_iff₀ hp]
    linarith
  obtain ⟨R,hR⟩ := pole_of_orders hf hF hh (sub_lt_self _ (div_pos hθ hp)) ho
  exact first_of_pole hθ hΔ hR

/-- Only a cofinal set of J is needed. In that set, q may even depend on c. -/
theorem cofinal_gain (h : cofinalTests) :
    ∀ J : ℕ, ∀ a : ℝ, 0 < a → ∀ q : ℕ, 1 < q → firstTest q J (reduced J a) := by
  obtain ⟨f,hf⟩ := exists_of_trivialL L23
  obtain ⟨F,hF⟩ := exists_of_trivialL F23
  obtain ⟨R,hR⟩ := pole_of_orders hf hF le_rfl (by norm_num) (match_of_cofinal hf hF h)
  have hp : Perron.PerronPole (1-1/2) row R := by
    rw [show (1:ℝ)-1/2=1/2 by norm_num]
    exact hR
  exact reduced_at_half (sharp_of_pole hp)

/-- Corollary 21.2. The base, the exponent and the positive constant in
the conclusion may all be prescribed independently of the original base. -/
theorem all_bases {q : ℕ} (hq : 1 < q)
    (h : ∀ J : ℕ, 100000 ≤ J → test q J (original J)) :
    ∀ q' : ℕ, 1 < q' → ∀ J : ℕ, 100000 ≤ J →
      ∀ a : ℝ, 0 < a → firstTest q' J (reduced J a) := by
  have co := cofinal_of_receiver (all_exponents_iff.mp ⟨q,hq,h⟩)
  exact fun q' hq' J _ a ha => cofinal_gain co J a ha q' hq'

theorem same_base {q : ℕ} (hq : 1 < q) :
    (∀ J : ℕ, 100000 ≤ J → test q J (original J)) ↔
    (∀ J : ℕ, 100000 ≤ J → firstTest q J (reduced J 6)) := by
  constructor
  · exact fun h J hj => all_bases hq h q hq J hj 6 (by norm_num)
  · intro h J hj P e
    filter_upwards [test_of_first (h J hj) P e] with s hs
    exact dip_mono s (reduced_le J s.b s.b_pos) hs

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.removed_log
#print axioms PrimeOrb.Continuous.pole_of_orders
#print axioms PrimeOrb.Continuous.all_first_of_orders
#print axioms PrimeOrb.Continuous.cofinal_gain
#print axioms PrimeOrb.Continuous.all_bases
#print axioms PrimeOrb.Continuous.same_base

/- VI. Necessity at the sharp exponent. -/
/- Quantitative parameters from Round/OrbDenseSharp30.lean -/
/-!
# Numeric parameters at the lower endpoint of the prime band

I use m³ cells. The trim m⁻³² gives one contact. Taking the tilt
to be √(L log m) / log U gives a total price 2ε of order
√(log m) log U / √L. The construction works for real q > 1.
-/
namespace FieldTarget.OrbitDenseSharp
open Real Filter OrbitDenseRates
open private log_budget from OrbitRates

private theorem parameters {q b m L U n δ θ ε : ℝ}
    (hq : 1 < q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hlo : 128 * log b ≤ log m) (hhi : log m ≤ b)
    (blo : -log b ≤ log (log q))
    (hL : L = m^2*b^100 / b^2) (hU : U = m^2*b^100*b^2)
    (hn : n = m^3) (hd : δ = 1/m^32)
    (ht : θ = m*b^49 * exp (log (log m)/2) / log U)
    (he : ε = 8*log m/θ) :
    Bounds q b m L U n δ θ ε ∧ contacts q b U n δ = 1 := by
  have b0 := zero_lt_one.trans hb
  have q0 := zero_lt_one.trans hq
  have L0 : 0 < L := hL.symm ▸ by positivity
  have U0 : 0 < U := hU.symm ▸ by positivity
  have n0 : 0 < n := hn.symm ▸ by positivity
  have d0 : 0 < δ := hd.symm ▸ by positivity
  have m1 : 1 ≤ log m := by linarith
  have m2 : 0 < log m := by linarith
  have B0 := log_pos hq
  have bhi := log_le_self B0.le
  have b1 := log_pos hb
  have b2 := log_le_self b1.le
  have zl : log L = 2*log m + 98*log b := by
    rw [hL,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zu : log U = 2*log m + 102*log b := by
    rw [hU,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zn : log n = 3*log m := by rw [hn, log_pow]; norm_num
  have zd : log δ = -(32*log m) := by rw [hd, one_div, log_inv, log_pow]; norm_num
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have ε0 : 0 < ε := he.symm ▸ by positivity
  have lower := log_nonneg (by linarith : 1 ≤ log U)
  have upper := log_le_log Z (by linarith : log U ≤ 3*b)
  rw [log_mul (by norm_num) b0.ne'] at upper
  have lowm := log_nonneg m1
  have upm := log_le_log m2 hhi
  have zt : log θ = log m + 49 * log b + log (log m)/2 - log (log U) := by
    rw [ht,log_div (by positivity) Z.ne', log_mul (by positivity) (by positivity),
      log_exp,log_mul hm.ne' (by positivity),log_pow]
    norm_num
  have ze : log ε = log 8 + log (log m) - log θ := by
    rw [he,log_div (by positivity) θ0.ne', log_mul (by positivity) m2.ne']
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h3 := log_le_self (by norm_num : (0:ℝ) ≤ 3)
  have h8 := log_le_self (by norm_num : (0:ℝ) ≤ 8)
  have h8' := log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  have h9 := log_le_self (by norm_num : (0:ℝ) ≤ 9)
  have gap : 2*δ < 1 / (U * (9*n*q)^2 * b^2) := by
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  have one : contacts q b U n δ = 1 := ite_eq_left gap
  have henergy : θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L)) ≤ 2*log m := by
    rw [add_mul,one_mul,mul_add,two_mul (log m)]
    refine add_le_add ?_ ?_
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_pow]
      push_cast
      linarith
  have hread : θ*ε = 8*log m := by rw [he]; field_simp
  have hcard : 2 * (n * (2*log b/log q) * U) + 1 ≤
      exp (θ*ε - θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L))) := by
    rw [hread]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_exp,log_one]
      linarith
  have herr : contacts q b U n δ * (log U/L) + U * (log U/L * (log q / n)) ≤ ε := by
    rw [one,one_mul]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul]
      linarith
  refine ⟨⟨hb,hm,L0,Z,n0,d0,θ0,?_,hw,hcard,herr,?_,?_,?_,?_,?_⟩,one⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    try simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

/-- No integrality condition on q or b is needed for the finite inequalities. -/
theorem of_size {q b : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 128 ≤ J)
    (hb : 1 < b) (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (blo : -log b ≤ log (log q)) (hj : (2 * (J:ℝ))^2 ≤ b) :
    let m := b^J
    let X := m^2 * b^100
    let θ := m * b^49 * exp (log (log m)/2) / log (X*b^2)
    Bounds q b m (X/b^2) (X*b^2) (m^3) (1/m^32) θ (8*log m/θ) ∧
    contacts q b (X*b^2) (m^3) (1/m^32) = 1 := by
  have h : 128 ≤ (J:ℝ) := by exact_mod_cast hJ
  have b0 := zero_lt_one.trans hb
  refine parameters hq hb (by positivity) hw hbig ?_ ?_ blo rfl rfl rfl rfl rfl rfl
  · rw [log_pow]
    exact mul_le_mul_of_nonneg_right h (log_pos hb).le
  · rw [log_pow]
    exact log_budget (by linarith) hj

/-- Both copies of the rounding price fit the requested saving. -/
private theorem cost {b m U θ ξ : ℝ} {J : ℕ}
    (hJ : 128 ≤ J) (hb : 1 < b) (hξ : 0 < ξ)
    (hbig : 10 ≤ log b) (hj : (2 * (4 / ξ))^2 ≤ log b)
    (hfix : (10 + 2*log (2*(J:ℝ)+102))*2/ξ ≤ log b)
    (hm : m = b^J) (hu : U = m^2*b^100*b^2)
    (ht : θ = m * b^49 * exp (log (log m)/2) / log U) :
    2*(8*log m/θ) ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  have b0 := zero_lt_one.trans hb
  have b1 := log_pos hb
  have m0 : 0 < m := hm.symm ▸ by positivity
  have h : 128 ≤ (J:ℝ) := by exact_mod_cast hJ
  have zm : log m = (J:ℝ)*log b := by rw [hm, log_pow]
  have hlo : 128*log b ≤ log m := by
    rw [zm]
    exact mul_le_mul_of_nonneg_right h b1.le
  have m1 : 1 ≤ log m := by linarith
  have m2 : 0 < log m := by linarith
  have zu : log U = 2*log m + 102*log b := by
    rw [hu,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have zt : log θ = log m + 49 * log b + log (log m)/2 - log (log U) := by
    rw [ht,log_div (by positivity) Z.ne',log_mul (by positivity) (by positivity),log_exp,
      log_mul m0.ne' (by positivity),log_pow]
    norm_num
  have zzu : log (log U) = log (2*(J:ℝ)+102) + log (log b) := by
    rw [show log U = (2*(J:ℝ)+102)*log b by rw [zu,zm]; ring,
        log_mul (by positivity) b1.ne']
  have hlog := log_budget (by positivity : 0 < 4 / ξ) hj
  rw [div_mul_eq_mul_div] at hlog
  have hlog' := (div_le_iff₀ hξ).mp hlog
  have hfix' := (div_le_iff₀ hξ).mp hfix
  have lowm := log_nonneg m1
  have highm := log_le_log m2 (by linarith : log m ≤ log U)
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h8 := log_le_self (by norm_num : (0:ℝ) ≤ 8)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_div,log_mul,log_exp]
  linarith

/-- The construction holds for every sufficiently large integer b.
No extra condition b^J = q^u is required. -/
theorem eventual {q ξ : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 128 ≤ J) (hξ : 0 < ξ) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      let θ := (m:ℝ) * b^49 * exp (log (log m)/2) / log (X*b^2)
      let ε := 8*log m/θ
      Bounds q b m (X/b^2) (X*b^2) ((m^3:ℕ):ℝ) (1/(m:ℝ)^32) θ ε ∧
      contacts q b (X*b^2) ((m^3:ℕ):ℝ) (1/(m:ℝ)^32) = 1 ∧
      0 < ε ∧ 2*ε ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log q)),
    hlog.eventually (eventually_ge_atTop 10),
    hlog.eventually (eventually_ge_atTop (-log (log q))),
    hcast.eventually (eventually_ge_atTop ((2*(J:ℝ))^2)),
    hlog.eventually (eventually_ge_atTop ((2*(4/ξ))^2)),
    hlog.eventually (eventually_ge_atTop ((10+2*log (2*(J:ℝ)+102))*2/ξ))]
    with b hb hw hbig hlo hj hvar hfix
  change 1 < (b:ℝ) at hb
  change -log (log q) ≤ log b at hlo
  have blo : -log b ≤ log (log q) := by linarith
  dsimp
  push_cast
  obtain ⟨h,one⟩ := of_size hq hJ hb hw hbig blo hj
  refine ⟨h,one,div_pos (mul_pos (by norm_num) ?_) h.angle,?_⟩
  · rw [log_pow]
    exact mul_pos (by exact_mod_cast (by omega : 0 < J)) (log_pos hb)
  · exact cost hJ hb hξ hbig hvar hfix rfl rfl rfl

/-- Parameters in the order required by the simultaneous capture lemma. -/
theorem exists_bounds {q ξ : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 100000 ≤ J) (hξ : 0 < ξ) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      ∃ (n : ℕ) (δ θ ε : ℝ),
        Bounds q b m (X/b^2) (X*b^2) n δ θ ε ∧
          ε ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  filter_upwards [eventual hq (show 128 ≤ J from by omega) hξ] with b hb
  obtain ⟨h,_,hp,he⟩ := hb
  exact ⟨(b^J)^3,_,_,_,h,le_trans (by linarith only [hp]) he⟩

end FieldTarget.OrbitDenseSharp

#print axioms FieldTarget.OrbitDenseSharp.of_size
#print axioms FieldTarget.OrbitDenseSharp.eventual
#print axioms FieldTarget.OrbitDenseSharp.exists_bounds

/- Widened sampling window and translation -/
/-!
The sampling estimate with a full logarithmic window up to two periods at
either end. The midpoint proof, finite exposure and simultaneous choice
are adapted from the Orbit sources in L37/port-source/grid435/src.
They use the OpenAI math mesh and period interface in Primes/Round.
-/
namespace PrimeOrb.Continuous.Rounding
open FieldTarget Real Finset Filter
open FieldTarget.OrbitExposure (center)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200
variable {ι : Type*} {B R U V M δ θ ε : ℝ} {N : ℕ}

/- Adapted from OrbitExposure.lean, SHA-256 5b240a0151efb2b03a4520f19d0742eb019b29844cefc1f8fc9553f3305a50dc -/
theorem locate (g : Mesh B N) (_hR : 4*B ≤ R)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    {y : ℝ} (hy : |y| ≤ R-2*B)
    (away : ¬∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |y - g.left i k| ≤ δ) :
    ∃ (i : Fin N) (k : ℤ), k ∈ K ∧
      (g.left i k + δ ≤ y ∧ y ≤ g.right i k - δ) ∧
      |y - (center g i + (k:ℝ)*B)| ≤ B/N := by
  obtain ⟨i,k,hl,hr⟩ := g.cover y
  obtain ⟨ha,hb⟩ := g.bounds i k
  obtain ⟨h₀,h₁⟩ := abs_le.mp hy
  have hB := g.period_pos
  have hk : k ∈ K := (hK k).mpr (by constructor <;> linarith)
  have left : δ < |y - g.left i k| :=
    lt_of_not_ge fun h => away ⟨i,k,abs_le.mpr (by constructor <;> linarith),h⟩
  have right : δ < |y - g.right i k| := by
    obtain ⟨j,l,h,he⟩ := g.right_eq_left i k
    have hl' : |(l:ℝ)*B| ≤ R := by
      rcases h with rfl|rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    rw [he]
    exact lt_of_not_ge fun h => away ⟨j,l,hl',h⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at left
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at right
  refine ⟨i,k,hk,⟨by linarith,by linarith⟩,?_⟩
  have eq : center g i + (k:ℝ)*B = (g.left i k + g.right i k)/2 := by
    unfold center Mesh.left Mesh.right
    ring
  rw [eq,abs_le]
  constructor <;> linarith only [hl,hr,(g.length i k).2]

/- Adapted from OrbitDenseExposure.lean, SHA-256 e12ee14ad15bd553432e009b4e01fc991edc122f7393d85f01cba91ae9ad5a5d -/
theorem bound (g : Mesh B N) (P : Finset ι) (x w W' : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    (t : ℝ) (hread : ∀ p ∈ P, W' p = if |x p + t| ≤ R-2*B then W (x p+t) else 0) :
    (∑ p ∈ P, w p * W' p) ≤
      (∑ i, ∑ k ∈ K, W (center g i + (k:ℝ)*B) * g.score P x w δ i k t) +
      (C*M + (∑ p ∈ P, w p)*(B/N)) := by
  classical
  let bad (p : ι) := ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p + t - g.left i k| ≤ δ
  let S := P.filter bad
  have hcount : (S.card : ℝ) ≤ C := hbulk t S (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2)
  have hbad : (∑ p ∈ P, if bad p then w p else 0) ≤ C*M := by
    rw [← sum_filter]
    have h := sum_le_card_nsmul S w M (fun p hp => (hw p (mem_filter.mp hp).1).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcount hM)
  let A (p : ι) (i : Fin N) (k : ℤ) :=
    W (center g i + (k:ℝ)*B) * if g.left i k + δ ≤ x p+t ∧ x p+t ≤ g.right i k-δ then w p else 0
  have hB := g.period_pos
  have hstep (p : ι) (hp : p ∈ P) :
      w p * W' p ≤ (∑ i, ∑ k ∈ K, A p i k) +
        ((if bad p then w p else 0) + w p * (B/N)) := by
    have h0 := (hw p hp).1
    have hA (i : Fin N) (k : ℤ) : 0 ≤ A p i k :=
      mul_nonneg (hW _) (by split <;> [exact h0; exact le_rfl])
    have ha : 0 ≤ ∑ i, ∑ k ∈ K, A p i k :=
      sum_nonneg fun i _ => sum_nonneg fun k _ => hA i k
    have ht : 0 ≤ w p * (B/N) := by positivity
    rw [hread p hp]
    by_cases h : bad p
    · rw [ite_eq_left h]
      refine le_trans (mul_le_of_le_one_right h0 ?_) (by linarith only [ha,ht])
      split <;> [apply hW'; exact zero_le_one]
    rw [ite_eq_right h]
    split
    · rename_i hy
      obtain ⟨i,k,hk,hit,hd⟩ := locate g hR K hK hy h
      have row : A p i k ≤ ∑ j, ∑ l ∈ K, A p j l :=
        (single_le_sum (f := A p i) (fun l _ => hA i l) hk).trans
          (single_le_sum (f := fun j => ∑ l ∈ K, A p j l)
            (fun j _ => sum_nonneg fun l _ => hA j l) (mem_univ i))
      unfold A at row
      rw [ite_eq_left hit,mul_comm] at row
      have step := (hlip (x p+t) (center g i + (k:ℝ)*B)).trans (add_le_add le_rfl hd)
      have hwstep := mul_le_mul_of_nonneg_left step h0
      rw [mul_add] at hwstep
      linarith only [hwstep,row]
    · rw [mul_zero]
      exact add_nonneg ha (add_nonneg le_rfl ht)
  have htotal := sum_le_sum hstep
  simp only [sum_add_distrib, ← sum_mul] at htotal
  refine htotal.trans (add_le_add ?_ (add_le_add hbad le_rfl))
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  unfold A Mesh.score
  rw [mul_sum]

/- Adapted from OrbitDenseSample.lean, SHA-256 4a9cd49967f23995d2db55b169b18350c42cae45627edf0abdd0863631d284b5 -/
theorem simultaneous (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*B) ≤ 1)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (hδ : 0 < δ) (hθ : 0 < θ) (hU : 0 < U)
    (hspace : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|)
    (hv : (2*(B/N)*U+1) * (∑ p ∈ P, (w p)^2) ≤ V) (hP : (P.card:ℝ) ≤ U)
    (hc : 2*((N:ℝ)*(2*R/B)*U)+1 ≤ exp (θ*ε - θ^2/2*V)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, (∑ p ∈ P, w p * if |x p+t| ≤ R-2*B then W (x p+t) else 0) ≤
        ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (C*M + (∑ p ∈ P, w p) * (B/N)) := by
  have hB := g.period_pos
  obtain ⟨K,hK,hsize,hmem⟩ := OrbitPeriods.choose hB hR
  let u (i : Fin N) (k : ℤ) := W (OrbitExposure.center g i + k*B)
  have hcount := (OrbitPeriods.event_bound (N := N) hB (by linarith : 0 ≤ R) hsize hP).trans hc
  obtain ⟨a,ha,h⟩ := OrbitDenseSample.all_shifts g P x w K hK u (fun _ _ _ => hW _) (fun _ => hprob _ _)
    (fun p hp => (hw p hp).1) hδ hθ hU hspace hv hcount
  refine ⟨a,fun i => ?_,fun t => ?_⟩
  · obtain ⟨hl,hr⟩ := (hmem _).mp (ha i)
    exact ⟨hl.trans (g.bounds _ _).1,(g.bounds _ _).2.trans hr⟩
  · have h1 (z : ℝ) : W z ≤ 1 := by simpa using hprob z {0}
    exact (bound g P x w (fun p => if |x p+t| ≤ R-2*B then W (x p+t) else 0)
      W hW h1 hlip hM hw hR hbulk K hmem t (fun _ _ => rfl)).trans (add_le_add (h t) le_rfl)

/- Adapted from OrbitWindow.lean, SHA-256 38c57e207af8ebba8e1dc554f5a214ee49de15765388435bdf30045ea63cfc09 -/
theorem support {v X b t : ℝ} (hv : 0 < v) (hX : 0 < X) (hb : 1 < b)
    (ht : |t| ≤ log b) (h : |log v - log X + t| ≤ log b) :
    |log v - log X| ≤ 2 * log b ∧ X/b^2 ≤ v ∧ v ≤ X*b^2 := by
  have h0 := zero_lt_one.trans hb
  have hr := log_pos hb
  have ha : |log v - log X| ≤ 2 * log b := by
    have h' := abs_add_le (log v - log X + t) (-t)
    rw [← sub_eq_add_neg,add_sub_cancel_right,abs_neg] at h'
    linarith
  refine ⟨ha,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).1]
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).2]

/- Adapted from OrbitDenseRound.lean, SHA-256 ffb0cf8d9683b55389d928bfe5cb77f8a3a97dd5a832251f2eda398b1efa9c7d -/
theorem capture {q b m N : ℕ} {δ θ ε : ℝ} (hq : 2 ≤ q)
    (h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧ L.card = N ∧ core.card = N ∧
      core.logLength = log q - N*(2*δ) ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - log (Xval b m) + log s| ≤ log b - 2 * log q
        then W (log p.val - log (Xval b m) + log s) else 0) ≤
      core.weight (s / Xval b m) w + 2*ε := by
  let X := Xval b m
  let U := X*(b:ℝ)^2
  let A := X/(b:ℝ)^2
  let x (p : Nat.Primes) := log p.val - log X
  let M := log U / A
  have hb := zero_lt_one.trans h.b_gt
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hX : 0 < X := by
    change 0 < (m:ℝ)^2 * (b:ℝ)^100
    exact mul_pos (pow_pos h.m_pos _) (pow_pos hb _)
  have hu : 0 < U := mul_pos hX (by positivity)
  have ha : 0 < A := h.l_pos
  have hM : 0 ≤ M := (div_pos h.z_pos ha).le
  obtain ⟨P,pc,_,mem⟩ := OrbitWindow.interval ha hu
  have hp : ∀ p ∈ P, A ≤ (p.val:ℝ) ∧ (p.val:ℝ) ≤ U :=
    fun p h₀ => (mem p).mp h₀
  have hsep (p) (hp' : p ∈ P) (r) (hr : r ∈ P) (hne : p ≠ r) :
      1/U ≤ |x p - x r| := by
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact SquareSeparation.integer_gap p.property.pos r.property.pos
      (hp p hp').2 (hp r hr).2 (fun e => hne (Nat.Primes.coe_nat_injective e))
  let C := OrbitDenseRates.contacts q b U N δ
  have hex : ∃ g : Mesh (log q) N, ∀ (t : ℝ) (S : Finset Nat.Primes), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*log q| ≤ log b ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C := by
    unfold C OrbitDenseRates.contacts
    split
    · rename_i hgap
      obtain ⟨g,free⟩ := GlobalSquareMesh.make hq h.b_gt.le h.n_pos hu hgap
      exact ⟨g,OrbitDenseExposure.single (free P X fun p hp' =>
        ⟨by exact_mod_cast h.primes.trans_le (hp _ hp').1,(hp _ hp').2⟩)⟩
    · have hn := h.n_pos
      obtain ⟨g,_⟩ := GlobalSquareMesh.make (δ := 0) hq h.b_gt.le hn hu
        (by rw [mul_zero]; positivity)
      exact ⟨g,OrbitCrowd.strips g P x hu h.d_pos.le h.window hsep⟩
  obtain ⟨g,bulk⟩ := hex
  have hmax (p) (hp' : p ∈ P) : w p ∈ Set.Icc 0 M :=
    ⟨hw p,(hw' p).trans (OrbitWeights.point ha (le_refl (log U)) h.z_pos (hp p hp'))⟩
  have htail := OrbitWeights.tail ha (le_refl (log U)) h.z_pos hw hw' hp
  have hB := log_pos (by exact_mod_cast hq : 1 < (q:ℝ))
  have hv := mul_le_mul_of_nonneg_left htail
    (by positivity : 0 ≤ 2*(log q/N)*U + 1)
  obtain ⟨a,bounds,read⟩ := simultaneous g P x w W hW hlip hprob
    hM hmax h.window bulk h.d_pos h.angle hu hsep hv pc h.events
  have count : N ≤ m^100 := by exact_mod_cast h.count
  obtain ⟨L,core,hl,_,readCore,lc,cc,size⟩ :=
    OrbitBands.pair hb hq0 g bounds count h.d_pos h.small h.buffer h.loss
  have mass : ∑ p ∈ P, w p ≤ U * M := by
    have hv := sum_le_card_nsmul P w M (fun p hp' => (hmax p hp').2)
    rw [nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right pc hM)
  have budget : C*M + (∑ p ∈ P, w p)*(log q/N) ≤ ε := by
    refine le_trans ?_ h.errors
    rw [← mul_assoc U M]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right mass
      (div_nonneg g.period_pos.le (Nat.cast_nonneg _)))
  refine ⟨L,core,hl,lc,cc,size,fun s hs => ?_⟩
  have hs0 := lt_of_lt_of_le (by positivity) hs.1
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log hs0 hs.2⟩
  rw [tsum_eq_sum (s := P)]
  · have h' := (read (log s)).trans
      (add_le_add (add_le_add (OrbitTransfer.below h.d_pos readCore P hw hs0 hX) le_rfl) budget)
    exact h'.trans_eq (by unfold X; ring)
  · intro p hp'
    rw [ite_eq_right, mul_zero]
    exact fun hh => hp' ((mem p).mpr
      (support (by exact_mod_cast p.property.pos) hX h.b_gt ht (by linarith only [hh,hB])).2)


/-- This is a single fundamental band and core for every shift s. A translation
of the test function costs no Lipschitz factor or period mass. -/
theorem translate {q b m N : ℕ} {δ θ ε a V T : ℝ} (hq : 2 ≤ q)
    (h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (tid : T + 2*a = log (Xval b m)) (rad : V+|a| ≤ log b - 2*log q)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - T + (log s-a)| ≤ V
        then W (log p.val - T + (log s-a)) else 0) ≤
      core.weight (s / Xval b m) w + 2*ε := by
  have prob (z : ℝ) (S : Finset ℤ) : ∑ k ∈ S, W (z+k*log q+a) ≤ 1 := by
    have eq (k : ℤ) : z+k*log q+a = z+a+k*log q := by ring
    simp_rw [eq]
    exact hprob _ _
  obtain ⟨L,core,reg,_,_,_,read⟩ := capture hq h (fun z => W (z+a))
    (fun z => hW _) (fun x y => by simpa only [add_sub_add_right_eq_sub] using hlip (x+a) (y+a))
    prob w hw hw'
  refine ⟨L,core,reg,fun s hs => ?_⟩
  have hb := zero_lt_one.trans h.b_gt
  have hq0 : 0 ≤ log q := (log_pos (by exact_mod_cast hq : 1 < (q:ℝ))).le
  let X := Xval b m
  have hX : 0 < X := by
    change 0 < (m:ℝ)^2 * (b:ℝ)^100
    exact mul_pos (pow_pos h.m_pos _) (pow_pos hb _)
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log (lt_of_lt_of_le (by positivity) hs.1) hs.2⟩
  obtain ⟨P,_,_,mem⟩ := OrbitWindow.interval (show 0 < X/(b:ℝ)^2 by positivity)
    (show 0 < X*(b:ℝ)^2 by positivity)
  have id (p : Nat.Primes) : log p.val - T + (log s-a) = log p.val - log X + log s + a := by
    unfold X
    linarith only [tid]
  have imp (p : Nat.Primes) (hp : |log p.val - T + (log s-a)| ≤ V) :
      |log p.val - log X + log s| ≤ log b - 2*log q := by
    rw [id p] at hp
    have d := abs_sub (log p.val - log X + log s + a) a
    rw [add_sub_cancel_right] at d
    exact d.trans ((add_le_add_left hp |a|).trans rad)
  have inside (p : Nat.Primes) (hp : |log p.val - log X + log s| ≤ log b - 2*log q) :
      p ∈ P := (mem p).mpr (support (by exact_mod_cast p.property.pos) hX h.b_gt ht
        (by linarith only [hp,hq0])).2
  refine le_trans ?_ (read s hs)
  rw [tsum_eq_sum (s := P),tsum_eq_sum (s := P)]
  · refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
    split
    · rename_i hit
      rw [ite_eq_left (imp p hit),id p]
    · split <;> [apply hW; exact le_rfl]
  · intro p hp
    rw [ite_eq_right (fun hx => hp (inside p hx)),mul_zero]
  · intro p hp
    rw [ite_eq_right (fun hx => hp (inside p (imp p hx))),mul_zero]

end PrimeOrb.Continuous.Rounding
#print axioms PrimeOrb.Continuous.Rounding.locate
#print axioms PrimeOrb.Continuous.Rounding.bound
#print axioms PrimeOrb.Continuous.Rounding.simultaneous
#print axioms PrimeOrb.Continuous.Rounding.support
#print axioms PrimeOrb.Continuous.Rounding.capture
#print axioms PrimeOrb.Continuous.Rounding.translate

/- Gaussian lower estimate -/
/-!
From a pole in the indicated open strip to a family of regular intervals.
The time origin is translated in both variables. All widths and regularity
constants are chosen before the base q. The contour argument adapts
FieldTarget.AxisMean.select, AxisMean.lean SHA-256 7dc975ae03c5488f652ad81910ae2602dd4e21021a27ce68a516b32439a9f373.
The single reading lets us pack the arcs directly, with no polynomial approximation.
The selection and Gaussian interfaces are from OpenAI math, Primes/Select
and Primes/Gaussian, version 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace PrimeOrb.Continuous.Shift
open FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open scoped ComplexConjugate
open Filter Real Set Topology FieldTarget.OrbitGauss
set_option maxHeartbeats 1600000
set_option maxRecDepth 6100
private theorem margin {A B δ : ℝ} (hAB : A < B) (he : -1/2 + 3*δ ≤ A)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧
      6 * exp (A*T) + C * exp ((-1/2 + 3*δ)*T) ≤ exp (B*T) := by
  have hl : Tendsto (fun T : ℝ => exp ((B-A)*T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hAB))
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop (6 + C))] with T ht hx
  refine ⟨ht,?_⟩
  have h := mul_le_mul_of_nonneg_right hx (exp_pos (A*T)).le
  rw [← exp_add,show (B-A)*T + A*T = B*T by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ht.le)) hC]

/- Adapted from OrbitGaussUniform.lean, SHA-256 41d2b526d4eb2744327009278f0ce86d637ff6868ddce08a40e5843d6960f40d -/
private theorem widths (c : ℝ) (z : ℂ)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ, (z.im = 0 → A.arg = 0) →
      ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), κ ≤ cos (A.arg + (phase c T u z).im) := by
  by_cases hz : z.im = 0
  · refine ⟨1,1,one_pos,one_pos,fun A harg T t => ⟨t,le_rfl,le_rfl,fun u _ => ?_⟩⟩
    simpa [phase, harg hz, hz, pow_two] using hκ1.le
  have hα := arccos_pos.mpr hκ1
  have hp := arccos_lt_pi_div_two.mpr hκ
  have hf := abs_pos.mpr hz
  refine ⟨2*π/|z.im| + 2*(arccos κ/|z.im|), 2*(arccos κ/|z.im|),
    by positivity, by positivity, fun A _ T t => ?_⟩
  obtain ⟨x,hl,hu,h⟩ := OrbitPhase.arc hz hα hp (A.arg + (phase c T 0 z).im) t
  refine ⟨x,hl,hu,fun u hmem => ?_⟩
  have hlin : A.arg + (phase c T u z).im =
      A.arg + (phase c T 0 z).im - z.im*u := by simp [phase]; ring
  rw [hlin]
  simpa only [cos_arccos (by linarith : -1 ≤ κ) hκ1.le] using h u hmem


def Read (q d : ℕ) (w : Nat.Primes → ℝ) (T u V : ℝ) (W : ℝ → ℝ) (E : ℝ) : Prop :=
  log q / d + 6*E ≤ ∑' p : Nat.Primes, w p * (if |log p.val - T + u| ≤ V
    then W (log p.val - T + u) else 0)

theorem high {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ} {ρ : ℂ} {A α σ : ℝ}
    (han : PrimeAnalytic w r d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (r x).re)
    (hρ₁ : ρ.re < 1) (hpole : r ρ ≠ 0)
    (ha : -1/2 < A) (hcost : A < ρ.re-1)
    (hα : 0 ≤ α) (hσ : 0 < σ) :
    ∃ k > 0, ∀ q : ℕ, 1 < q → ∀ᶠ T : ℝ in atTop,
      ∀ b m : ℕ, 1 ≤ b → 1/k ≤ log m → log m ≤ T → (α+σ)*T ≤ log b →
        ∃ (H : Band) (W : ℝ → ℝ), RegularH b m k H ∧
          (∀ z, 0 ≤ W z) ∧ (∀ x y, W x ≤ W y + |x-y|) ∧
          (∀ z (s : Finset ℤ), ∑ j ∈ s, W (z+j*log q) ≤ 1) ∧
          ∀ s ∈ H.carrier, Read q d w T (log s-α*T) (σ*T) W (exp (A*T)) := by
  classical
  let δ := min σ (min (1/2000) ((A+1/2)/4))
  have hδ : 0 < δ := by
    have : 0 < A+1/2 := by linarith
    unfold δ
    positivity
  have hδσ : δ ≤ σ := min_le_left ..
  have hδ₁ : δ < 1/1000 :=
    ((min_le_right ..).trans (min_le_left ..)).trans_lt (by norm_num)
  have he : -1/2 + 3*δ ≤ A := by
    have le : δ ≤ (A+1/2)/4 := (min_le_right ..).trans (min_le_right ..)
    linarith
  obtain ⟨B,hB,hpoleB⟩ := exists_between hcost
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have h0 : B < score 0 ρ 0 := by simpa [score] using hpoleB
    exact (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Ioc 0 (δ^2/10^12) :=
    eventually_mem_set.mpr (Ioc_mem_nhdsGT (by positivity))
  obtain ⟨c,⟨hc,hc'⟩,hscore⟩ := (hn.and hnear).exists
  have hρ : 1/2 + δ < ρ.re := by linarith
  obtain ⟨S,hρS,hS,hnz,hbox⟩ := boxes
    (G := Unit) (w := fun _ => w) (r := fun _ => r)
    (fun _ => han) hδ hδ₁ hc hρ hρ₁ ⟨(),hpole⟩
  obtain ⟨z,hz,lo,hi,gap,hlo,hwidth,hhi,hgap,hdom⟩ := OrbitLeader.leading_score hc hδ hρS hscore
  obtain ⟨hz₁,hz₂⟩ := hS z hz
  obtain ⟨_,hg⟩ := hnz z hz
  have harg (him : z.im = 0) : (r z).arg = 0 := by
    have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    exact Complex.arg_eq_zero_iff.mpr ⟨by simpa only [he] using hreal z.re hz₁ hz₂,
      Complex.conj_eq_iff_im.mp (by rw [← han.conj hz₁, Complex.conj_eq_iff_im.mpr him])⟩
  obtain ⟨a,H₀,F,hF,hbox'⟩ := hbox ()
  have hone : (1:ℂ) ∉ S := fun hy => by simpa using (hS 1 hy).2
  obtain ⟨L,ℓ,hL,hℓ,hwin⟩ : ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ,
      (z.im = 0 → A.arg = 0) → ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1/2 ≤ cos (A.arg + (phase c T u z).im) :=
    widths c z (κ := 1/2) (by norm_num) (by norm_num)
  obtain ⟨k,hk,hpack⟩ := OrbitPacking.pack (lo := lo+α) (hi := hi+α)
    (by linarith) (by linarith) hL hℓ
  refine ⟨k,hk,fun q hq => ?_⟩
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨K,hK,hread⟩ := reading hbox' hF hone hδ hδ₁ hc hc' hq'
  let C (y : ℂ) := r y * intervalFactor (log q) y
  have hne : C z ≠ 0 := mul_ne_zero hg (intervalFactor_ne_zero hq' hz₂)
  have hconj : C (conj z) = conj (C z) := by
    unfold C
    rw [map_mul,han.conj (hS z hz).1,intervalFactor_conj hq'.le]
  have harg' (him : z.im = 0) : (C z).arg = 0 := by
    have hi : (C z).im = 0 := Complex.conj_eq_iff_im.mp
      (by rw [← hconj,Complex.conj_eq_iff_im.mpr him])
    obtain ⟨hre,him'⟩ := Complex.arg_eq_zero_iff.mp (harg him)
    refine Complex.arg_eq_zero_iff.mpr ⟨?_,hi⟩
    simp only [C,Complex.mul_re,him',zero_mul,sub_zero]
    exact mul_nonneg hre (intervalFactor_pos hq' him).le
  have hd := OrbitPhase.sum_lower_bound (c := c) (B := B) hz C hne hconj hgap
  filter_upwards [hd, (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (4*log q)),
    margin hB he (mul_nonneg hq'.le hK)] with T hd hv hbuf hmargin
  intro b m hb hm hmT hZ
  obtain ⟨hT,hgain⟩ := hmargin
  change 2 ≤ c*T at hv
  change 4*log q ≤ δ*T at hbuf
  have hmain : r 1 = 1 / (d : ℂ) := by simpa using han.boundary 1 (by simp)
  have hmain' : log q / d = log q * (r 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  let P (t : ℝ) := Read q d w T (t-α*T) (σ*T) (weight (log q) (c*T)) (exp (A*T))
  have windows (t : ℝ) (ht : (lo+α)*T ≤ t) (ht' : t+L ≤ (hi+α)*T) :
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ v ∈ Icc x (x + ℓ), P v := by
    obtain ⟨x,hx,hx',hw⟩ := hwin (C z) harg' T (t-α*T)
    refine ⟨x+α*T,by linarith only [hx],by linarith only [hx'],fun v pv => ?_⟩
    let u := v-α*T
    have hu : u ∈ Icc x (x+ℓ) :=
      ⟨by unfold u; linarith only [pv.1],by unfold u; linarith only [pv.2]⟩
    have hlow : lo*T ≤ u := by linarith only [ht,hx,hu.1]
    have hhigh : u ≤ hi*T := by linarith only [ht',hx',hu.2]
    have hu₀ := (mul_pos hlo hT).le.trans hlow
    have huδ := hhigh.trans (mul_le_mul_of_nonneg_right hhi.le hT.le)
    have hr : δ*T/2 ≤ σ*T := by
      linarith only [mul_le_mul_of_nonneg_right hδσ hT.le,mul_pos hδ hT]
    have hbound := hread T hv hbuf u (σ*T) hu₀ huδ hr
    obtain ⟨hl,hr⟩ := hdom (u/T) ⟨(le_div_iff₀ hT).mpr hlow,(div_le_iff₀ hT).mpr hhigh⟩
    have hsum := hd u hl hr (hw u hu)
    unfold P Read
    refine le_trans ?_ (sub_le_iff_le_add.mpr hbound)
    rw [hmain', add_sub_assoc]
    exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hgain.trans hsum))
  have hr : (hi+α)*T ≤ log b := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hT.le) hZ
    linarith only [hhi,hδσ]
  obtain ⟨H,hreg,hgood⟩ := hpack b m T P hb hm hmT hr windows
  have hv' : 1 ≤ c*T := by linarith
  refine ⟨H, weight (log q) (c*T), hreg, weight_nonneg hq'.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv' (log q) x y)).2,
    weight_periodic_sum hq'.le (lt_of_lt_of_le zero_lt_one hv'),?_⟩
  exact fun s hs => (hgood s hs).2

end PrimeOrb.Continuous.Shift

#print axioms PrimeOrb.Continuous.Shift.high

/- The lower end of the prime band -/
namespace PrimeOrb.Continuous.Shift
open FieldTarget Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

def UpperPower (θ : ℝ) (Δ : ℕ → ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ b : ℕ in atTop, Δ b ≤ exp ((-θ+ξ)*log b)

structure Choice (J : ℕ) (θ β : ℝ) where
  D : ℝ
  A : ℝ
  α : ℝ
  σ : ℝ
  ξ : ℝ
  length : (J:ℝ) ≤ D
  pos : 0 < D
  start : 0 ≤ α
  width : 0 < σ
  margin : 0 < ξ
  fit : (α+σ)*D < 1
  identity : D+2*α*D = 2*J+100
  low : -1/2 < A
  high : A < β-1
  rate : -θ+ξ ≤ A*D

/-- Move the center towards X/b² and keep positive margins in both windows. -/
theorem parameters {J : ℕ} {θ β : ℝ} (ht : θ ≤ (J:ℝ)+49)
    (h : 1-θ/(2*J+98) < β) (hu : β < 1) : Nonempty (Choice J θ β) := by
  let D₀ : ℝ := 2*J+98
  have hp : 0 < D₀ := by unfold D₀; positivity
  have h₀ : (1-β)*D₀ < θ := (lt_div_iff₀ hp).mp (by dsimp [D₀]; linarith)
  have hp' : 1/2 ≤ 1-θ/D₀ := by
    rw [le_sub_comm,div_le_iff₀ hp]
    unfold D₀
    linarith
  let s := min (1/2) ((θ-(1-β)*D₀)/4)
  have sp : 0 < s := lt_min (by norm_num) (by linarith)
  have sl : s ≤ 1/2 := min_le_left ..
  have sh : s ≤ (θ-(1-β)*D₀)/4 := min_le_right ..
  let D := D₀ + 2*s
  have dp : 0 < D := by unfold D; positivity
  have gb : 0 < β := by change 1-θ/D₀ < β at h; linarith
  have bd : -θ/D < β-1 := by
    rw [div_lt_iff₀ dp]
    unfold D
    nlinarith only [sp,sh,mul_pos gb sp]
  obtain ⟨A,ha,hb⟩ := exists_between bd
  have ah := (div_lt_iff₀ dp).mp ha
  refine ⟨⟨D,A,(1-s)/D,(s/2)/D,A*D+θ,?_,dp,?_,?_,?_,?_,?_,?_,hb,?_⟩⟩
  · unfold D D₀
    linarith [Nat.cast_nonneg (α := ℝ) J]
  · exact div_nonneg (by linarith) dp.le
  · positivity
  · linarith
  · rw [add_mul, div_mul_cancel₀ _ dp.ne',div_mul_cancel₀ _ dp.ne']
    linarith
  · rw [mul_assoc,div_mul_cancel₀ _ dp.ne']
    unfold D D₀
    ring
  · refine lt_trans ?_ ha
    rw [lt_div_iff₀ dp]
    unfold D D₀
    linarith only [sp,ht]
  · linarith

/-- The lower estimate holds on every sufficiently large integer scale b.
The admissibility equation enters only when we turn the data into a Scale. -/
theorem obstruction {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d J : ℕ} {ρ : ℂ}
    {θ : ℝ} {Δ : ℕ → ℝ} (han : PrimeAnalytic w r d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (r x).re)
    (hJ : 100000 ≤ J) (ht : θ ≤ (J:ℝ)+49) (hu : UpperPower θ Δ)
    (hρ : 1-θ/(2*J+98) < ρ.re) (hρ₁ : ρ.re < 1) (hpole : r ρ ≠ 0) :
    ∃ k > 0, ∀ q : ℕ, 1 < q → ∀ᶠ b : ℕ in atTop,
      ∃ H L core, RegularH b (b^J) k H ∧ RegularL b (b^J) q L core ∧
        ∀ s ∈ H.carrier, log q / d + Δ b ≤ core.weight (s / Xval b (b^J)) w := by
  obtain ⟨p⟩ := parameters ht hρ hρ₁
  obtain ⟨k,hk,hhigh⟩ := high han hreal hρ₁ hpole p.low p.high p.start p.width
  refine ⟨k,hk,fun q hq => ?_⟩
  have qpos : 1 < (q:ℝ) := by exact_mod_cast hq
  have ln : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm := ln.const_mul_atTop (show 0 < (J:ℝ) by exact_mod_cast (show 0 < J by omega))
  have hT := ln.const_mul_atTop p.pos
  have fit := ln.const_mul_atTop (sub_pos.mpr p.fit)
  filter_upwards [eventually_ge_atTop 2,
    hm.eventually (eventually_ge_atTop (1/k)),
    fit.eventually (eventually_ge_atTop (2*log q)),
    hT.eventually (hhigh q hq),hu _ p.margin,
    OrbitDenseSharp.exists_bounds qpos hJ p.margin] with b hb bm bg good be bounds
  let T := p.D * log b
  let m := b^J
  have hlog : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
  have Tp : 0 < T := mul_pos p.pos hlog
  have ml : log (m:ℝ) = J*log b := by simp only [m,Nat.cast_pow,log_pow]
  have mT : log (m:ℝ) ≤ T := by
    rw [ml]
    exact mul_le_mul_of_nonneg_right p.length hlog.le
  have hs : (p.α+p.σ)*T ≤ log b - 2*log q := by
    change 2*log q ≤ (1-(p.α+p.σ)*p.D)*log b at bg
    unfold T
    linarith only [bg]
  obtain ⟨H,W,hH,wp,lip,prob,read⟩ :=
    good b m (by omega) (by rw [ml]; exact bm) mT (hs.trans
      (sub_le_self _ (by have := log_pos qpos; positivity)))
  obtain ⟨N,δ,t,ε,bounds,hε⟩ := bounds
  have tid : T + 2*(p.α*T) = log (Xval b m) := by
    rw [Xval,log_mul (pow_ne_zero 2 (by positivity)) (pow_ne_zero 100 (by positivity)),
      log_pow,log_pow,ml]
    push_cast
    unfold T
    linarith only [congrArg (fun x => x*log b) p.identity]
  have rad : p.σ*T + |p.α*T| ≤ log b - 2*log q := by
    rw [abs_of_nonneg (mul_nonneg p.start Tp.le),add_comm,← add_mul]
    exact hs
  obtain ⟨L,core,reg,cap⟩ := Rounding.translate hq bounds tid rad W wp lip prob w han.nonneg han.le
  refine ⟨H,L,core,hH,reg,fun s hs' => ?_⟩
  have hr := (read s hs').trans (cap s (hH.subset hs'))
  have step : exp ((-θ+p.ξ)*log b) ≤ exp (p.A*T) := by
    rw [exp_le_exp]
    unfold T
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right p.rate hlog.le
  have small : ε ≤ exp (p.A*T) := hε.trans (le_trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [ht]) hlog.le)) step)
  exact le_trans (add_le_add le_rfl (be.trans step))
    (by linarith only [hr, small, exp_pos (p.A*T)])

end PrimeOrb.Continuous.Shift
#print axioms PrimeOrb.Continuous.Shift.parameters
#print axioms PrimeOrb.Continuous.Shift.obstruction

/- VII. The fixed-exponent equivalence. -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget Filter Real AggregateReceiver NumberField
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnFront OrbArithmetic.Points
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 6200
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
variable {f F : ℂ → ℂ} {J : ℕ} {θ : ℝ} {Δ : ℕ → ℝ}

/-- The fixed width is chosen before q. For every sufficiently large b the
admissibility equation alone suffices for realization of the bad data. -/
def persistent (J : ℕ) (Δ : ℕ → ℝ) :=
  ∃ P : ScaleParams, P.J = J ∧ ∀ q : ℕ, 1 < q →
    ∀ᶠ b : ℕ in atTop, ∀ u : ℕ, b^J = q^u →
      ∃ s : Scale q P, s.b = b ∧
        ∀ v ∈ logs s.H, log q + Δ b ≤ Paper.turnMass s (exp v)

theorem persistence (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (hj : 100000 ≤ J) (ht : θ ≤ (J:ℝ)+49) (hupp : Shift.UpperPower θ Δ)
    (hp : 0 < θ) (hlow : LowerPower θ Δ)
    (pole : ¬ noPole f F (1-θ/(2*J+98))) : persistent J Δ := by
  rw [no_pole_iff hf hF,orderMatch] at pole
  push Not at pole
  obtain ⟨z,hl,hu,order⟩ := pole
  have nz : Nonempty (Layer Sextic.inc) := Fintype.card_pos_iff.mp (by
    rw [Sextic.count]; decide)
  have an := AxisLayer.analytic Sextic.inc hf hF nz
  rw [← Sextic.mean23,discriminant23_galois_field_finrank] at an
  have sign (x : ℝ) (hx : 1/2 < x) (hu : x < 1) :
      0 ≤ (AxisLayer.residue Sextic.inc f F x).re := by
    have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hu.ne
    have hn : meromorphicZeta F x ≠ 0 := mt (meromorphicZeta_zero_iff h1).mp
      (quadratic_nonzero hF hx hu)
    have h0 : orderPerDegree F23 F x = 0 := by
      simp [orderPerDegree, WithTop.untop₀_eq_zero, hF.order_ne_top,
        (hF.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, hn]
    rw [AxisLayer.residue,h0,sub_zero,Sextic.count]
    norm_num
    exact div_nonneg (order_nonneg hf (show (x:ℂ).re < 1 from hu)) (by norm_num)
  have z1 : z ≠ 1 := by rintro rfl; simp at hu
  have hn : AxisLayer.residue Sextic.inc f F z ≠ 0 := by
    intro zero
    apply order
    rw [AxisLayer.residue,Sextic.count,orderPerDegree,orderPerDegree,
      discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at zero
    have e : (meromorphicOrderAt (meromorphicZeta f) z).untop₀ =
        3 * (meromorphicOrderAt (meromorphicZeta F) z).untop₀ := by
      apply (Int.cast_injective (α := ℂ))
      push_cast at zero ⊢
      linear_combination 12 * zero
    rw [← remove_one hf z1, ← remove_one hF z1]
    have e' := congrArg (fun n : ℤ => (n : WithTop ℤ)) e
    simpa [WithTop.coe_untop₀_of_ne_top (hf.order_ne_top z),
      WithTop.coe_untop₀_of_ne_top (hF.order_ne_top z)] using e'
  obtain ⟨k,hk,bad⟩ := Shift.obstruction an sign hj ht hupp hl hu hn
  let P : ScaleParams := ⟨J,hj,k,hk⟩
  refine ⟨P,rfl,fun q hq => ?_⟩
  filter_upwards [bad q hq,eventually_ge_atTop 2,hlow θ hp] with b hb hb' hΔ
  obtain ⟨H,L,core,hH,hL,lo⟩ := hb
  intro u eu
  let s : Scale q P := ⟨b,b^J,u,hb',rfl,eu,L,core,H,hL,hH⟩
  refine ⟨s,rfl,fun v hv => ?_⟩
  have hm : exp v ∈ s.H.carrier := hv
  rw [Paper.turn_band _ _ hm]
  have lower := lo (exp v) hm
  change log q / (6:ℕ) + Δ b ≤ s.core.weight (exp v / s.X) (derivedAverage L23) at lower
  norm_num at lower ⊢
  linarith only [lower, (exp_pos _).le.trans hΔ]

theorem persistent_excludes (bad : persistent J Δ) :
    ¬ ∃ q : ℕ, 1 < q ∧ test q J Δ := by
  obtain ⟨P,hP,fail⟩ := bad
  rintro ⟨q,hq,h⟩
  have ok := h P hP
  rw [Scale.large,eventually_comap] at ok
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually ok).and (ht.eventually (fail q hq))).exists
  obtain ⟨s,hs,excess⟩ := hn' (n*J) (pow_mul q n J).symm
  obtain ⟨v,hv,lt⟩ := hn s hs
  rw [hs] at lt
  exact (excess v hv).not_gt lt


/-- Theorem 21.1 with the four assertions in printed order and the
persistent counterexample on every large admissible scale. -/
theorem fixed_exponent (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (hj : 100000 ≤ J) (hp : 0 < θ) (ht : θ ≤ (J:ℝ)+49)
    (hlow : LowerPower θ Δ) (hup : UpperPower θ Δ) :
    let i := ∃ q : ℕ, 1 < q ∧ test q J Δ
    let ii := noPole f F (1-θ/(2*J+98))
    let iii := ∀ q : ℕ, 1 < q → firstTest q J Δ
    let iv := ∀ q : ℕ, 1 < q → test q J Δ
    (i ↔ ii) ∧ (ii ↔ iii) ∧ (iii ↔ iv) ∧ (¬ ii → persistent J Δ) := by
  intro i ii iii iv
  have counter : ¬ii → persistent J Δ :=
    persistence hf hF hj ht hup hp hlow
  have ab : i → ii := fun good => by
    by_contra bad
    exact persistent_excludes (counter bad) good
  have bc : ii → iii := fun yes =>
    all_first_of_orders hf hF hp ht hlow ((no_pole_iff hf hF).mp yes)
  have cd : iii → iv := fun h q hq => test_of_first (h q hq)
  have da : iv → i := all_to_one
  exact ⟨⟨ab,fun b => da (cd (bc b))⟩,⟨bc,fun c => ab (da (cd c))⟩,
    ⟨cd,fun d => bc (ab (da d))⟩,counter⟩

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.persistence
#print axioms PrimeOrb.Continuous.persistent_excludes
#print axioms PrimeOrb.Continuous.fixed_exponent

/- VIII. Passage from a single strict exceptional measure bound. -/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Real MeasureTheory FieldTarget AggregateReceiver
open OrbArithmetic.Points
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Topology

/-- The strict exceptional measure supplied by Theorem 13.8. This
form separates the arithmetic construction at the initial base from
all later analytic estimates. A and L can be any fixed constants. -/
def capAt (q : ℕ) : Prop :=
  ∃ (A L : ℝ) (B d : ℕ), ∀ {P : ScaleParams} (s : Scale q P),
    B ≤ s.b → (log s.m)^d ≤ s.b →
      volume (Paper.badLogs s (A*log s.m)) < ENNReal.ofReal L

private theorem log_room (q : ℕ) (P : ScaleParams) (D : ℝ) (n : ℕ) :
    ∀ᶠ s in Scale.large q P, D*(log s.m)^n ≤ s.b := by
  have h : Tendsto (fun s : Scale q P => D * (P.J:ℝ)^n *
      (log (s.b:ℝ)^n / (1*s.b + 0))) (Scale.large q P) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).const_mul
        (D * (P.J:ℝ)^n)).comp (Scale.tendsto_b_real (q := q) (P := P))
  filter_upwards [h.eventually (eventually_lt_nhds zero_lt_one)] with s hs
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [one_mul,add_zero,← mul_div_assoc,div_lt_iff₀ bp,one_mul] at hs
  rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow,←mul_assoc]
  exact hs.le

theorem cap_gives_original {q : ℕ} (cap : capAt q) (J : ℕ) :
    test q J (original J) := by
  obtain ⟨A,L,B,d,f⟩ := cap
  intro P hj
  have big : Tendsto (fun s : Scale q P => P.c^2*log (s.m:ℝ)) (Scale.large q P) atTop :=
    (tendsto_log_atTop.comp Scale.tendsto_m_real).const_mul_atTop
      (sq_pos_of_pos P.c_pos)
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    log_room q P 1 d,log_room q P A 1,
    big.eventually (eventually_ge_atTop L)] with s hb hd small wide
  rw [pow_one] at small
  rw [one_mul] at hd
  have m : (s.m:ℝ) = (s.b:ℝ)^J := by rw [s.m_eq,hj,Nat.cast_pow]
  by_contra bad
  have h : logs s.H ⊆ Paper.badLogs s (A*log s.m) := by
    intro v hv
    refine ⟨hv,?_⟩
    have low : log q + original J s.b ≤ Paper.turnMass s (exp v) := by
      by_contra! lt
      exact bad ⟨v,hv,lt⟩
    refine le_trans ?_ low
    rw [original,←m]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left small (by norm_num)) (by positivity))
  have w := (measure_mono (μ := volume) h).trans_lt (f s hb hd)
  rw [volume_logs] at w
  exact w.not_ge (ENNReal.ofReal_le_ofReal (wide.trans (TurnFront.length_lower s)))

/-- Formula (onebasebound) of Corollary 35.1. A single strict bound at
one base suffices for every other base and every positive coefficient. -/
theorem first_from_single_cap {q₀ : ℕ} (hq₀ : 1 < q₀) (cap : capAt q₀) :
    ∀ q : ℕ, 1 < q → ∀ J : ℕ, 100000 ≤ J →
      ∀ ε : ℝ, 0 < ε → firstTest q J (reduced J ε) :=
  all_bases hq₀ (fun J _ => cap_gives_original cap J)

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.cap_gives_original
#print axioms PrimeOrb.Continuous.first_from_single_cap
