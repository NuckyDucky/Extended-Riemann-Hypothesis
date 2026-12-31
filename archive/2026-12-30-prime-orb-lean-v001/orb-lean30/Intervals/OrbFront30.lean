import TurnFront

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
