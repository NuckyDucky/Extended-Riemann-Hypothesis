import TurnFront
noncomputable section
namespace PrimeOrb.Address30
open Real MeasureTheory Finset Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean PrimeOrb.TurnFront
open scoped Classical Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

/-- One half-open interval per address, with ties assigned only once. -/
theorem split (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (l r y x : ℝ)
    (h : l ≤ y) (h' : y ≤ r) :
    readMass P turn d (Set.Ioc l y) x + readMass P turn d (Set.Ioc y r) x =
      readMass P turn d (Set.Ioc l r) x := by
  simp only [read_eq,Finset.sum_filter,Set.mem_Ioc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> grind

theorem adjacent (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (l a x : ℝ)
    (ha : 0 < a) (n : ℕ) :
    (∑ j ∈ range n, readMass P turn d (Set.Ioc (l+j*a) (l+j*a+a)) x) =
    readMass P turn d (Set.Ioc l (l+n*a)) x := by
  induction n with
  | zero => simp [read_eq]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact split _ _ _ _ _ _ (le_add_of_nonneg_right (by positivity)) (by linarith)

def uniform (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (l a : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, (1/(n:ℝ)) * (readMass P turn d (Set.Ioc (l+j*a) (l+j*a+a)) x / a)

/-- The uniform finite dual integrand equals that of the union before taking
the maximum, even if some endpoints are prime addresses. -/
theorem dual_union (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (l a x : ℝ)
    (ha : 0 < a) (n : ℕ) :
    uniform P d l a n x = readMass P turn d (Set.Ioc l (l+n*a)) x / (n*a) := by
  simp only [uniform,div_eq_mul_inv,← mul_assoc,one_mul,← Finset.sum_mul,← Finset.mul_sum]
  rw [adjacent P d l a x ha n,mul_inv_rev]
  ring

/-- The actual first interval contains the prescribed adjacent tests.
Each index in the M⁻¹⁵ mesh is explicitly j*M⁵. -/
theorem first_grid {q : ℕ} {P : ScaleParams} (s : Scale q P)
    (small : 1/(s.m:ℝ)^10 ≤ P.c/2) :
    let a := 1/(s.m:ℝ)^10
    let η := 1/(s.m:ℝ)^15
    let n := ⌊P.c/a⌋₊
    ∃ i ∈ s.H.intervals, 0 < n ∧ P.c/2 ≤ n*a ∧ (n:ℝ)*a ≤ P.c ∧
      log i.1+n*a ≤ log s.b-P.c^2*(P.J*log s.b)+P.c ∧
      ∀ j ∈ range n, log i.1+j*a = log i.1+((j*s.m^5:ℕ):ℝ)*η ∧
        log i.1+j*a ≤ log i.2-a := by
  intro a η n
  obtain ⟨i,fi⟩ := first_exists s
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have ap : 0 < a := by unfold a; positivity
  have upper : (n:ℝ)*a ≤ P.c := (le_div_iff₀ ap).mp (Nat.floor_le (div_nonneg P.c_pos.le ap.le))
  have h : P.c < ((n:ℝ)+1)*a := (div_lt_iff₀ ap).mp (Nat.lt_floor_add_one _)
  change a ≤ P.c/2 at small
  have low : P.c/2 ≤ (n:ℝ)*a := by linarith
  have nh : 0 < n := by
    by_contra! z
    have zero : (n:ℝ) = 0 := by exact_mod_cast (show n = 0 by omega)
    rw [zero] at low
    linarith [P.c_pos]
  have le := left_endpoint s fi
  rw [s.m_eq,Nat.cast_pow,log_pow] at le
  refine ⟨i,fi.1,nh,low,upper,by linarith,?_⟩
  intro j hj
  constructor
  · unfold a η
    push_cast
    field_simp
  · have e : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n from mem_range.mp hj)
    linarith [s.regH.length _ fi.1,mul_le_mul_of_nonneg_right e ap.le]

theorem near_grid (l r a η v : ℝ) (hp : 0 < η) (lo : l ≤ v-a/2) (hi : v+a/2 ≤ r) :
    ∃ j : ℕ, let u := l+(j:ℝ)*η
             u ≤ r-a ∧ u ≤ v-a/2 ∧ v-a/2 < u+η := by
  let j := ⌊(v-a/2-l)/η⌋₊
  have h : (j:ℝ)*η ≤ v-a/2-l :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr lo) hp.le))
  have g : v-a/2-l < ((j:ℝ)+1)*η := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨j,?_⟩
  dsimp
  constructor <;> [linarith; constructor <;> linarith]

#print axioms adjacent
#print axioms dual_union
#print axioms first_grid
#print axioms near_grid

/-- All prime addresses are evaluated on the same closed logarithmic band.
The smoothing fraction uses the half-open averaging interval. -/
def smoothed (L : Band) (v a z : ℝ) :=
  volume.real (Set.Ioc (v-a/2) (v+a/2) ∩ Peak.translate (logs L) z) / a

def avg (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (L : Band) (l a : ℝ) :=
  (∫ x in Set.Ioc l (l+a), readMass P turn d (logs L) x)/a

theorem smooth_identity (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (L : Band) (v a : ℝ) :
    (∑ p ∈ P, turn p * smoothed L v a (d p)) = avg P d L (v-a/2) a := by
  have fa : volume (Set.Ioc (v-a/2) (v+a/2)) ≠ ⊤ := by simp
  rw [avg,show v-a/2+a = v+a/2 by ring]
  unfold readMass
  rw [
    integral_finsetSum P (fun p _ => (integrableOn_const fa).indicator (Peak.meas (logs_measurable L) _))]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [setIntegral_indicator (Peak.meas (logs_measurable L) _),setIntegral_const,smul_eq_mul,smoothed]
  ring

theorem shift_lower (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (L : Band)
    {u w a : ℝ} (ap : 0 < a) (uw : u ≤ w) :
    avg P d L u a - (∑ p ∈ P, turn p)*(w-u)/a ≤ avg P d L w a := by
  let f := readMass P turn d (logs L)
  have fi {l r : ℝ} (le : l ≤ r) : IntervalIntegrable f volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mpr
      (read_int _ _ _ (by simp) (logs_measurable L))
  have first := intervalIntegral.integral_add_adjacent_intervals
    (fi (show u ≤ u+a by linarith)) (fi (show u+a ≤ w+a by linarith))
  have last := intervalIntegral.integral_add_adjacent_intervals
    (fi uw) (fi (show w ≤ w+a by linarith))
  rw [intervalIntegral.integral_of_le (by linarith : u ≤ u+a),
      intervalIntegral.integral_of_le (by linarith : u+a ≤ w+a)] at first
  rw [intervalIntegral.integral_of_le uw,
      intervalIntegral.integral_of_le (by linarith : w ≤ w+a)] at last
  have nn : 0 ≤ ∫ x in Set.Ioc (u+a) (w+a), f x :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => by
      rw [show f = readMass P turn d (logs L) from rfl,read_eq]
      exact sum_nonneg fun _ _ => positive_turn _
  have cap : (∫ x in Set.Ioc u w, f x) ≤ (∑ p ∈ P, turn p)*(w-u) := by
    have h := setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le uw).mp (fi uw))
      (integrableOn_const (C := ∑ p ∈ P, turn p) (by simp)) measurableSet_Ioc (by
        intro x _
        rw [show f = readMass P turn d (logs L) from rfl,read_eq]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => positive_turn p))
    rwa [setIntegral_const,smul_eq_mul,mul_comm,Real.volume_real_Ioc_of_le uw] at h
  rw [avg,avg,← sub_div,div_le_div_iff_of_pos_right ap]
  change (∫ x in Set.Ioc u (u+a), f x) - _ ≤ ∫ x in Set.Ioc w (w+a), f x
  linarith only [first,last,nn,cap]

/-- The interior estimate uses a left grid point, so only one boundary
contributes a loss. No regularity of the selected untrimmed band is needed. -/
theorem interior (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (L : Band)
    (Δ : ℝ → ℝ) {B Q ω l r a η v : ℝ}
    (ap : 0 < a) (ep : 0 < η) (ea : η ≤ a/2)
    (lo : l ≤ v-a/2) (hi : v+a/2 ≤ r)
    (modulus : ∀ y ∈ Set.Icc l r, |y-v| ≤ a → Δ v - Δ y ≤ ω)
    (di : IntegrableOn Δ (Set.Icc l r))
    (test : ∀ j : ℕ, let u := l+j*η
                     u ≤ r-a → Q+B+(∫ y in Set.Ioc u (u+a), Δ y)/a ≤ avg P d L u a) :
    Q + Δ v + B - ω - (∑ p ∈ P, turn p)*η/a ≤
      ∑ p ∈ P, turn p * smoothed L v a (d p) := by
  obtain ⟨j,hj,left,right⟩ := near_grid l r a η v ep lo hi
  let u := l+j*η
  have ul : l ≤ u := le_add_of_nonneg_right (by positivity)
  have sub : Set.Ioc u (u+a) ⊆ Set.Icc l r := fun y hy =>
    ⟨ul.trans hy.1.le,by linarith [hy.2,show u ≤ r-a from hj]⟩
  change u ≤ v-a/2 at left
  change v-a/2 < u+η at right
  have h := setIntegral_mono_on (integrableOn_const (C := Δ v-ω) (by simp)) (di.mono_set sub)
    measurableSet_Ioc (by
      intro y hy
      have dist : |y-v| ≤ a := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])
      linarith [modulus y (sub hy) dist])
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith : u ≤ u+a)] at h
  have h' : Δ v-ω ≤ (∫ y in Set.Ioc u (u+a), Δ y)/a := (le_div_iff₀ ap).mpr (by linarith)
  have t : Q+B+(∫ y in Set.Ioc u (u+a), Δ y)/a ≤ avg P d L u a := test j hj
  have loss := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show v-a/2-u ≤ η by linarith) (sum_nonneg fun p (_ : p ∈ P) => positive_turn p)) ap.le
  rw [smooth_identity]
  linarith only [h',t,loss,shift_lower P d L ap left]

#print axioms smooth_identity
#print axioms shift_lower
#print axioms interior
end PrimeOrb.Address30




namespace PrimeOrb.Address30
open Real MeasureTheory Finset Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean PrimeOrb.TurnFront
open scoped Classical Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500


/-- A uniform mixture on adjacent grid cells is a negative dual witness
when the envelope of the union has average below the constant threshold. -/
theorem negative_trial (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (Q R l a T : ℝ)
    (ha : 0 < a) (n : ℕ) (hn : 0 < n)
    (u : ℝ → ℝ) (great : ∀ x ∈ Set.Ioc 0 Q,
      IsGreatest {y | ∃ k : ℤ, x+k*Q ∈ Set.Icc (-R) R ∧
        y = readMass P turn d (Set.Ioc l (l+n*a)) (x+k*Q)} (u x))
    (low : (∫ x in Set.Ioc 0 Q, u x)/((n:ℝ)*a) < T) :
    (∑ _ ∈ range n, 1/(n:ℝ)) = 1 ∧
    ∃ U : ℝ → ℝ, (∀ x ∈ Set.Ioc 0 Q,
      IsGreatest {y | ∃ k : ℤ, x+k*Q ∈ Set.Icc (-R) R ∧
        y = uniform P d l a n (x+k*Q)} (U x)) ∧
      (∫ x in Set.Ioc 0 Q, U x) - ∑ _ ∈ range n, (1/(n:ℝ))*T < 0 := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  have sum : (∑ _ ∈ range n, 1/(n:ℝ)) = 1 := by
    rw [sum_const,card_range,nsmul_eq_mul,one_div,mul_inv_cancel₀ nz]
  refine ⟨sum,fun x => u x/((n:ℝ)*a),?_,?_⟩
  · intro x hx
    obtain ⟨⟨k,hk,eq⟩,high⟩ := great x hx
    refine ⟨⟨k,hk,?_⟩,?_⟩
    · rw [dual_union _ _ _ _ _ ha]
      exact congrArg (fun z : ℝ => z / ((n:ℝ)*a)) eq
    · rintro y ⟨j,hj,rfl⟩
      rw [dual_union _ _ _ _ _ ha]
      exact div_le_div_of_nonneg_right (high ⟨j,hj,rfl⟩) (by positivity)
  · rw [← Finset.sum_mul,sum,one_mul,integral_div,sub_neg]
    exact low
#print axioms negative_trial
end PrimeOrb.Address30



namespace PrimeOrb.Address30
open Real MeasureTheory Finset Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean PrimeOrb.TurnFront
open scoped Classical Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500


/-- Strict comparison for the two printed front errors, including θ=J+49.
The allowance is used only through its eventual lower power inequalities.
The arbitrary filter permits the admissible bases or actual scales. -/
theorem saving {α : Type} {F : Filter α} (b Δ : α → ℝ)
    (large : Tendsto b F atTop)
    {J θ c : ℝ} (jp : 100000 ≤ J) (tp : 0 < θ) (top : θ ≤ J+49) (cp : 0 < c)
    (allowance : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, (b i)^(-θ-ε) ≤ Δ i)
    (C : ℝ) :
    ∀ᶠ i in F, C*((b i)^(-θ-θ/(2*J+98)*c^2*J) + J*log (b i)/(b i)^(2*J+98)) < Δ i := by
  let A := θ/(2*J+98)*c^2*J
  let D := 2*J+98
  have j : 0 < J := by linarith
  have pa : 0 < A := by unfold A; positivity
  have pd : 0 < D-θ := by unfold D; linarith
  let ε := min A (D-θ)/2
  have pe : 0 < ε := half_pos (lt_min pa pd)
  have da : 0 < A-ε := by unfold ε; linarith [min_le_left A (D-θ)]
  have dd : 0 < D-θ-ε := by unfold ε; linarith [min_le_right A (D-θ)]
  have t₁ : Tendsto (fun i => (b i)^(-(A-ε))) F (𝓝 0) :=
    (tendsto_rpow_neg_atTop da).comp large
  have t₂ : Tendsto (fun i => log (b i)/(b i)^(D-θ-ε)) F (𝓝 0) :=
    (isLittleO_log_rpow_atTop dd).tendsto_div_nhds_zero.comp large
  have bound : Tendsto (fun i => C*((b i)^(-(A-ε)) + J*(log (b i)/(b i)^(D-θ-ε))))
      F (𝓝 0) := by simpa using (t₁.add (t₂.const_mul J)).const_mul C
  filter_upwards [large.eventually (eventually_gt_atTop 0),allowance ε pe,
    bound.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i bi di hi
  refine lt_of_lt_of_le ?_ di
  change C*((b i)^(-θ-A)+J*log (b i)/(b i)^D) < (b i)^(-θ-ε)
  have e₁ : (b i)^(-θ-A)/(b i)^(-θ-ε) = (b i)^(-(A-ε)) := by
    rw [← Real.rpow_sub bi,show (-θ-A)-(-θ-ε) = -(A-ε) by ring]
  have e₂ : J*log (b i)/(b i)^D/(b i)^(-θ-ε) = J*(log (b i)/(b i)^(D-θ-ε)) := by
    rw [show D-θ-ε = D+(-θ-ε) by ring, Real.rpow_add bi]
    ring
  rw [← div_lt_one (Real.rpow_pos_of_pos bi _),mul_div_assoc,add_div,e₁,e₂]
  exact hi
#print axioms saving
end PrimeOrb.Address30

