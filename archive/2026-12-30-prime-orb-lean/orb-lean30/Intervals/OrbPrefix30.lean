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
    · rw [if_pos ⟨h,ht⟩]
      rw [if_pos ht] at he
      exact he
    · rw [if_neg (fun e => ht e.2)]
      rw [if_neg ht] at he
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
