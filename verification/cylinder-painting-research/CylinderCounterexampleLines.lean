import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace CylinderCounterexampleLines

open scoped BigOperators

/-- Outer dual degree selects the prime layer. The inner dual degree carries paint. -/
def layer (a b : ℝ) : DualNumber (DualNumber ℝ) := ⟨1,⟨a,b⟩⟩

theorem layer_mul (a b c d : ℝ) : layer a b * layer c d = layer (a+c) (b+d) := by
  apply TrivSqZeroExt.ext
  · change (1 : DualNumber ℝ)*1=1
    simp
  · rw [DualNumber.snd_mul]
    let pack (x y : ℝ) : DualNumber ℝ := ⟨x,y⟩
    change (1 : DualNumber ℝ) * pack c d + pack a b * 1 = pack (a+c) (b+d)
    simp only [one_mul,mul_one]
    exact TrivSqZeroExt.ext (add_comm c a) (add_comm d b)

theorem local_inverse (a b : ℝ) : layer (-a) (-b) * layer a b = 1 := by
  rw [layer_mul]
  simp only [neg_add_cancel]
  rfl

theorem prime_layer_product (v : List (ℝ × ℝ)) :
    (v.map (fun e => layer e.1 e.2)).prod =
      layer (v.map Prod.fst).sum (v.map Prod.snd).sum := by
  induction v with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,layer_mul]

/-- An identity and two identical turns have the same product in either order. -/
theorem end_products {G : Type*} [Monoid G] (t : G) :
    (1 * t * t, t * t * 1) = (t^2, t^2) := by simp [pow_two]

def triple (u v f : ℝ) := 8*(u+v-2*f)

/-- The variables are the logarithms of three distinct ordered primes. -/
theorem opposite_scores {l m r : ℝ} (hl : l < m) (hr : m < r) :
    0 < triple m r l ∧ triple l m r < 0 := by
  unfold triple
  constructor <;> linarith

theorem triple_span {l r u v f : ℝ} (hu : u ∈ Set.Icc l r)
    (hv : v ∈ Set.Icc l r) (hf : f ∈ Set.Icc l r) :
    |triple u v f| ≤ 16*(r-l) := by
  obtain ⟨ul,ur⟩ := hu
  obtain ⟨vl,vr⟩ := hv
  obtain ⟨fl,fr⟩ := hf
  rw [abs_le]; unfold triple
  constructor <;> linarith

/-- (Signed score, log span) for each complete matched group. -/
theorem sum_span (groups : List (ℝ × ℝ))
    (hg : ∀ g ∈ groups, |g.1| ≤ 16*g.2) :
    |(groups.map Prod.fst).sum| ≤ 16*(groups.map Prod.snd).sum := by
  induction groups with
  | nil => simp
  | cons g gs ih =>
    have h := hg g (by simp)
    have t := ih (fun p hp => hg p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons,List.sum_cons]
    linarith [abs_add_le g.1 (gs.map Prod.fst).sum]

/-- K controls total matched log span relative to shell width. E bounds
unmatched prime mass. The conclusion is in Step 5's own height units. -/
theorem shell_bound (groups : List (ℝ × ℝ)) (x K residual E : ℝ) (hx : 0 < x)
    (hg : ∀ g ∈ groups, |g.1| ≤ 16*g.2)
    (hspan : (groups.map Prod.snd).sum ≤ K*Real.log 2) (he : |residual| ≤ E) :
    |((groups.map Prod.fst).sum + residual) / Real.sqrt x| ≤
      (16*K*Real.log 2+E)/Real.sqrt x := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg x)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.2 hx).le
  linarith [abs_add_le (groups.map Prod.fst).sum residual, sum_span groups hg]

/-- Both logarithm bounds use only field operations on the positive inputs. -/
theorem log_ratio_bounds {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    (n - d) / n ≤ Real.log (n / d) ∧ Real.log (n / d) ≤ (n - d) / d := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hd hn)
    rw [Real.log_div hd.ne' hn.ne'] at h
    rw [sub_div, div_self hn.ne', Real.log_div hn.ne' hd.ne']
    linarith
  · rw [sub_div, div_self hd.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hn hd)

/-- Width of the rational enclosure for the logarithm of a positive ratio. -/
theorem log_ratio_bound_width {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    (n - d) / d - (n - d) / n = (n - d)^2 / (n * d) := by
  field_simp [hn.ne', hd.ne']

/-- The signed score of two turns at `p, q` and one fixed prime at `r`. -/
theorem triple_log_eq {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    triple (Real.log p) (Real.log q) (Real.log r) =
      8 * Real.log (p * q / r^2) := by
  rw [Real.log_div (mul_ne_zero hp.ne' hq.ne') (pow_ne_zero _ hr.ne'),
    Real.log_mul hp.ne' hq.ne', Real.log_pow]
  norm_num [triple]

/-- The two assignments of the fixed slot can have identical forward and reverse
    products, yet their signed scores have opposite signs. -/
theorem reversible_frame_collision {G : Type*} [Monoid G] (t : G)
    {l m r : ℝ} (hl : l < m) (hr : m < r) :
    (([1, t, t] : List G).prod, ([1, t, t] : List G).reverse.prod) =
      (([t, t, 1] : List G).prod, ([t, t, 1] : List G).reverse.prod) ∧
    0 < triple m r l ∧ triple l m r < 0 := by
  exact ⟨by simp, opposite_scores hl hr⟩

/-- The largest square at or below the integer input. -/
def squareBinCenter (p : ℕ) : ℕ := p.sqrt^2

/-- The tangent-line value of the logarithm at the lower square. -/
noncomputable def squareBinLinear (p : ℕ) : ℝ :=
  let a : ℝ := squareBinCenter p
  Real.log a + ((p : ℝ) - a) / a

theorem squareBinCenter_bounds (p : ℕ) :
    squareBinCenter p ≤ p ∧ p - squareBinCenter p ≤ 2 * p.sqrt := by
  have h := Nat.sqrt_le_add p
  refine ⟨Nat.sqrt_le' p, ?_⟩
  unfold squareBinCenter
  rw [pow_two]
  omega

/-- The tangent error is positive and bounded by the rational log enclosure width. -/
theorem squareBinLinear_error (p : ℕ) (hp : 0 < p) :
    let a : ℝ := squareBinCenter p
    0 ≤ squareBinLinear p - Real.log (p : ℝ) ∧
    squareBinLinear p - Real.log (p : ℝ) ≤ ((p : ℝ) - a)^2 / ((p : ℝ) * a) ∧
    ((p : ℝ) - a)^2 / ((p : ℝ) * a) ≤ 4 / (p : ℝ) := by
  intro a
  have hm : 0 < p.sqrt := Nat.sqrt_pos.mpr hp
  have hm' : 0 < (p.sqrt : ℝ) := by exact_mod_cast hm
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have ha : 0 < a := by
    change 0 < ((squareBinCenter p : ℕ) : ℝ)
    simp only [squareBinCenter, Nat.cast_pow]
    exact pow_pos hm' 2
  obtain ⟨hle, hgap⟩ := squareBinCenter_bounds p
  have hgap' : (p : ℝ) - a ≤ 2 * (p.sqrt : ℝ) := by
    change (p : ℝ) - (squareBinCenter p : ℝ) ≤ 2 * (p.sqrt : ℝ)
    rw [← Nat.cast_sub hle]
    exact_mod_cast hgap
  have hle' : a ≤ (p : ℝ) := by
    change (squareBinCenter p : ℝ) ≤ (p : ℝ)
    exact_mod_cast hle
  have hsq : ((p : ℝ) - a)^2 ≤ 4 * a := by
    have h := mul_self_le_mul_self (sub_nonneg.mpr hle') hgap'
    calc
      ((p : ℝ) - a)^2 ≤ (2 * (p.sqrt : ℝ))^2 := by simpa only [pow_two] using h
      _ = 4 * a := by
        change (2 * (p.sqrt : ℝ))^2 = 4 * (squareBinCenter p : ℝ)
        simp only [squareBinCenter, Nat.cast_pow]
        ring
  obtain ⟨hl, hu⟩ := log_ratio_bounds hp' ha
  rw [Real.log_div hp'.ne' ha.ne'] at hl hu
  have hw := log_ratio_bound_width hp' ha
  change 0 ≤ Real.log a + ((p : ℝ) - a) / a - Real.log (p : ℝ) ∧
      Real.log a + ((p : ℝ) - a) / a - Real.log (p : ℝ) ≤ _ ∧ _
  refine ⟨by linarith, by linarith, ?_⟩
  calc
    ((p : ℝ) - a)^2 / ((p : ℝ) * a) ≤ (4 * a) / ((p : ℝ) * a) :=
      div_le_div_of_nonneg_right hsq (mul_pos hp' ha).le
    _ = 4 / (p : ℝ) := by field_simp [hp'.ne', ha.ne']

/-- Any set of distinct positive integers in an integer dyadic shell has reciprocal mass at most one. -/
theorem sum_reciprocals_le_one_of_shell {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.Ioc (n / 2) n) : ∑ p ∈ s, (1 : ℝ) / p ≤ 1 := by
  have hcard : s.card ≤ n / 2 + 1 := by
    have hc := Finset.card_le_card hs
    rw [Nat.card_Ioc] at hc
    omega
  have hdenom : 0 < ((n / 2 : ℕ) : ℝ) + 1 := by positivity
  calc
    ∑ p ∈ s, (1 : ℝ) / p ≤ ∑ _ ∈ s, 1 / (((n / 2 : ℕ) : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      refine one_div_le_one_div_of_le hdenom ?_
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ioc.mp (hs hp)).1
    _ = (s.card : ℝ) / (((n / 2 : ℕ) : ℝ) + 1) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hdenom).2 (by exact_mod_cast hcard)

/-- The signed aggregate error is bounded uniformly over every integer dyadic shell. -/
theorem squareBinLinear_shell_error {n : ℕ} {s : Finset ℕ} {c : ℕ → ℝ}
    (hs : s ⊆ Finset.Ioc (n / 2) n) (hc : ∀ p ∈ s, |c p| ≤ 16) :
    |∑ p ∈ s, c p * (squareBinLinear p - Real.log (p : ℝ))| ≤ 64 := by
  calc
    |∑ p ∈ s, c p * (squareBinLinear p - Real.log (p : ℝ))| ≤
        ∑ p ∈ s, |c p * (squareBinLinear p - Real.log (p : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ s, 64 * (1 / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (hs hp)).1
      obtain ⟨hlo, herr, h4⟩ := squareBinLinear_error p hp'
      rw [abs_mul, abs_of_nonneg hlo]
      calc
        |c p| * (squareBinLinear p - Real.log (p : ℝ)) ≤ 16 * (4 / (p : ℝ)) :=
          mul_le_mul (hc p hp) (herr.trans h4) hlo (by norm_num)
        _ = 64 * (1 / (p : ℝ)) := by ring
    _ ≤ 64 := by
      rw [← Finset.mul_sum]
      linarith [sum_reciprocals_le_one_of_shell hs]

/-- The same uniform error bound at any real shell cutoff. -/
theorem squareBinLinear_real_shell_error {x : ℝ} (hx : 0 ≤ x) {s : Finset ℕ} {c : ℕ → ℝ}
    (hs : ∀ p ∈ s, x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x) (hc : ∀ p ∈ s, |c p| ≤ 16) :
    |∑ p ∈ s, c p * (squareBinLinear p - Real.log (p : ℝ))| ≤ 64 := by
  let n := ⌊x⌋₊
  apply squareBinLinear_shell_error (n := n) _ hc
  intro p hp
  obtain ⟨hl, hr⟩ := hs p hp
  have hdiv : 2 * (n / 2) ≤ n := by omega
  have hdiv' : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
  have hn : (n : ℝ) ≤ x := Nat.floor_le hx
  have hl' : ((n / 2 : ℕ) : ℝ) < (p : ℝ) := by linarith
  exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast hl', Nat.le_floor hr⟩

/-- The pointwise positive-part error with the square-root and log-cutoff density. -/
theorem squareBinLinear_positive_density_error {x : ℝ} (hx : 0 ≤ x)
    {s : Finset ℕ} {c : ℕ → ℝ}
    (hs : ∀ p ∈ s, x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x) (hc : ∀ p ∈ s, |c p| ≤ 16) :
    let linear := ∑ p ∈ s, c p * squareBinLinear p
    let exactScore := ∑ p ∈ s, c p * Real.log (p : ℝ)
    |max linear 0 - max exactScore 0| / (x * Real.sqrt x) ≤ 64 / (x * Real.sqrt x) := by
  intro linear exactScore
  have h := squareBinLinear_real_shell_error hx hs hc
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  exact div_le_div_of_nonneg_right ((abs_max_sub_max_le_abs linear exactScore 0).trans h)
    (mul_nonneg hx (Real.sqrt_nonneg x))

/-- Exact integral of the positive-part density error majorant. -/
theorem integral_squareBinErrorMajorant {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R) :
    (∫ x in L..R, 64 / (x * Real.sqrt x)) = 128 * (1 / Real.sqrt L - 1 / Real.sqrt R) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc L R := by
    rw [Set.uIcc_of_le hLR]
    exact fun h => (not_le_of_gt hL) h.1
  have hmajor : (∫ x in L..R, 64 / (x * Real.sqrt x)) =
      ∫ x in L..R, 64 * x ^ (-(3 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hLR] at hx
    have hxpos : 0 < x := hL.trans_le hx.1
    change 64 / (x * Real.sqrt x) = 64 * x ^ (-(3 / 2 : ℝ))
    rw [Real.rpow_neg hxpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hxpos, Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hmajor, intervalIntegral.integral_const_mul,
    integral_rpow (r := -(3 / 2 : ℝ)) (Or.inr ⟨by norm_num, hzero⟩),
    show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (hL.trans_le hLR).le, Real.rpow_neg hL.le,
    ← Real.sqrt_eq_rpow R, ← Real.sqrt_eq_rpow L]
  ring

/-- An integral of the pointwise density error controls the change in positive area. -/
theorem integral_sub_abs_le_squareBinErrorMajorant {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f MeasureTheory.volume L R)
    (hg : IntervalIntegrable g MeasureTheory.volume L R)
    (h : ∀ x ∈ Set.Icc L R, |f x - g x| ≤ 64 / (x * Real.sqrt x)) :
    |(∫ x in L..R, f x) - (∫ x in L..R, g x)| ≤
      128 * (1 / Real.sqrt L - 1 / Real.sqrt R) := by
  have hcontinuous : ContinuousOn (fun x : ℝ => 64 / (x * Real.sqrt x)) (Set.Icc L R) := by
    apply continuousOn_const.div (continuous_id.mul Real.continuous_sqrt).continuousOn
    intro x hx
    have hxpos : 0 < x := hL.trans_le hx.1
    exact (mul_pos hxpos (Real.sqrt_pos.2 hxpos)).ne'
  rw [← intervalIntegral.integral_sub hf hg]
  calc
    |∫ x in L..R, (f x - g x)| ≤ ∫ x in L..R, |f x - g x| :=
      intervalIntegral.abs_integral_le_integral_abs hLR
    _ ≤ ∫ x in L..R, 64 / (x * Real.sqrt x) :=
      intervalIntegral.integral_mono_on hLR (hf.sub hg).abs
        (hcontinuous.intervalIntegrable_of_Icc hLR) h
    _ = 128 * (1 / Real.sqrt L - 1 / Real.sqrt R) := integral_squareBinErrorMajorant hL hLR

/-- A pulse in the dual algebra of the commutative slice. -/
def squareBinPulse {R : Type*} [CommRing R] (u t : R) : DualNumber R :=
  ⟨u, 16 * t * u^2⟩

/-- The dual component records the additive reading multiplied by the scalar product. -/
theorem squareBinPulse_product {R : Type*} [CommRing R] (v : List (R × R)) :
    (v.map (fun e => squareBinPulse e.1 e.2)).prod =
      ⟨(v.map Prod.fst).prod, (v.map Prod.fst).prod * (v.map (fun e => 16 * e.2 * e.1)).sum⟩ := by
  induction v with
  | nil => apply TrivSqZeroExt.ext <;> simp
  | cons e rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    apply TrivSqZeroExt.ext
    · rfl
    · change e.1 * ((rest.map Prod.fst).prod * (rest.map (fun f => 16 * f.2 * f.1)).sum) +
          (16 * e.2 * e.1^2) * (rest.map Prod.fst).prod =
        (e.1 * (rest.map Prod.fst).prod) *
          (16 * e.2 * e.1 + (rest.map (fun f => 16 * f.2 * f.1)).sum)
      ring

/-- For a nonzero scalar product, division recovers the additive reading. -/
theorem squareBinPulse_readout {R : Type*} [Field R] (v : List (R × R))
    (h : (v.map Prod.fst).prod ≠ 0) :
    let pulse := (v.map (fun e => squareBinPulse e.1 e.2)).prod
    pulse.snd / pulse.fst = (v.map (fun e => 16 * e.2 * e.1)).sum := by
  dsimp only
  rw [squareBinPulse_product]
  exact mul_div_cancel_left₀ _ h

end CylinderCounterexampleLines

#print axioms CylinderCounterexampleLines.end_products
#print axioms CylinderCounterexampleLines.opposite_scores
#print axioms CylinderCounterexampleLines.triple_span
#print axioms CylinderCounterexampleLines.sum_span
#print axioms CylinderCounterexampleLines.shell_bound
#print axioms CylinderCounterexampleLines.layer_mul
#print axioms CylinderCounterexampleLines.local_inverse
#print axioms CylinderCounterexampleLines.prime_layer_product
#print axioms CylinderCounterexampleLines.log_ratio_bounds
#print axioms CylinderCounterexampleLines.log_ratio_bound_width
#print axioms CylinderCounterexampleLines.triple_log_eq
#print axioms CylinderCounterexampleLines.reversible_frame_collision
#print axioms CylinderCounterexampleLines.squareBinCenter_bounds
#print axioms CylinderCounterexampleLines.squareBinLinear_error
#print axioms CylinderCounterexampleLines.sum_reciprocals_le_one_of_shell
#print axioms CylinderCounterexampleLines.squareBinLinear_shell_error
#print axioms CylinderCounterexampleLines.squareBinLinear_real_shell_error
#print axioms CylinderCounterexampleLines.squareBinLinear_positive_density_error
#print axioms CylinderCounterexampleLines.integral_squareBinErrorMajorant
#print axioms CylinderCounterexampleLines.integral_sub_abs_le_squareBinErrorMajorant
#print axioms CylinderCounterexampleLines.squareBinPulse_product
#print axioms CylinderCounterexampleLines.squareBinPulse_readout
