import TurnExact

/-!
# Recovery of the signed test from shifted positive parts

The shift is chosen after the scale and the interval. Its size is not uniform.
We integrate two elementary inequalities. Their difference is bounded
independently of the shift.
-/
noncomputable section
namespace PrimeOrb.TurnShift
open Real MeasureTheory Filter Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnRaw PrimeOrb.TurnRays
open PrimeOrb.TurnExact
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

/-- Exact when x is nonnegative. -/
lemma between {x a h : ℝ} (ha : 0 ≤ a) (hx : -h ≤ x) :
    (max x 0)^2 + 2*a*x + a^2 ≤ (max (x+a) 0)^2 ∧
    (max (x+a) 0)^2 ≤ (max x 0)^2 + 2*a*x + a^2 + h^2 := by
  rcases le_total 0 x with xp|xn
  · rw [max_eq_left xp,max_eq_left (add_nonneg xp ha)]
    constructor <;> linarith only [sq_nonneg h]
  rw [max_eq_right xn]
  have cap := pow_le_pow_left₀ (neg_nonneg.mpr xn) (show -x ≤ h by linarith only [hx]) 2
  rcases le_total 0 (x+a) with xap|xam
  · rw [max_eq_left xap]
    constructor <;> linarith only [cap,sq_nonneg x]
  · rw [max_eq_right xam]
    constructor
    · linarith only [mul_nonpos_of_nonneg_of_nonpos ha xam,sq_nonneg a]
    · linarith only [cap,sq_nonneg (x+a)]

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def moved (l r n v : ℝ) := exp v * (max (E s l r v+n*exp (-v)) 0)^2
def shifted (l r n : ℝ) := ∫ v in logs s.core, moved s l r n v
def poly (l r n v : ℝ) :=
  exp v * (max (E s l r v) 0)^2 + 2*n*E s l r v + n^2*exp (-v)
def cost (l r : ℝ) := ∫ v in logs s.core, exp v * (r-l)^2

theorem bounds (l r v : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    poly s l r n v ≤ moved s l r n v ∧
    moved s l r n v ≤ poly s l r n v + exp v * (r-l)^2 := by
  have low : -(r-l) ≤ E s l r v := by
    unfold E Peak.slice
    rw [← zero_sub]
    exact sub_le_sub (sum_nonneg fun p _ => positive_turn p) le_rfl
  obtain ⟨a,b⟩ := between (mul_nonneg hn (exp_pos (-v)).le) low
  have eq : poly s l r n v =
      exp v * ((max (E s l r v) 0)^2 + 2*(n*exp (-v))*E s l r v + (n*exp (-v))^2) := by
    unfold poly
    rw [exp_neg]
    field_simp
  rw [eq, moved, ← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left a (exp_pos _).le,mul_le_mul_of_nonneg_left b (exp_pos _).le⟩

theorem poly_int (l r n : ℝ) : IntegrableOn (poly s l r n) (logs s.core) :=
  ((raw_integrable s l r).add ((E_integrable s l r).const_mul (2*n))).add
    ((reciprocal_integrable s).const_mul (n^2))

theorem cost_int (l r : ℝ) : IntegrableOn (fun v => exp v * (r-l)^2) (logs s.core) :=
  (show Continuous (fun v : ℝ => exp v * (r-l)^2) by fun_prop).integrableOn_Icc.mono_set
    (core_subset s)

theorem moved_int (l r : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    IntegrableOn (moved s l r n) (logs s.core) := by
  have m := (E_integrable s l r).aemeasurable.add
    ((reciprocal_integrable s).const_mul n).aemeasurable
  have ae : AEMeasurable (moved s l r n) (volume.restrict (logs s.core)) :=
    continuous_exp.aemeasurable.mul ((m.max aemeasurable_const).pow_const (2:ℕ))
  apply Integrable.mono' ((poly_int s l r n).add (cost_int s l r)) ae.aestronglyMeasurable
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ moved s l r n v by unfold moved; positivity)]
  exact (bounds s l r v hn).2

theorem poly_sum (l r n : ℝ) :
    (∫ v in logs s.core, poly s l r n v) =
      rawEnergy s l r + 2*n*discrepancy s l r + n^2*reciprocal s := by
  unfold poly
  have u := (E_integrable s l r).const_mul (2*n)
  have w := (reciprocal_integrable s).const_mul (n^2)
  have g : IntegrableOn (fun v => exp v * (max (E s l r v) 0)^2 + 2*n*E s l r v) (logs s.core) :=
    (raw_integrable s l r).add u
  rw [integral_add g w,integral_add (raw_integrable s l r) u,
    integral_const_mul,integral_const_mul]
  rfl

theorem compare (l r : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    rawEnergy s l r + 2*n*discrepancy s l r + n^2*reciprocal s ≤ shifted s l r n ∧
    shifted s l r n ≤
      rawEnergy s l r + 2*n*discrepancy s l r + n^2*reciprocal s + cost s l r := by
  rw [← poly_sum,shifted,cost,← integral_add (poly_int s l r n) (cost_int s l r)]
  have m := moved_int s l r hn
  exact ⟨integral_mono (poly_int s l r n) m (fun v => (bounds s l r v hn).1),
    integral_mono m ((poly_int s l r n).add (cost_int s l r)) (fun v => (bounds s l r v hn).2)⟩

def Test (l r A n : ℝ) :=
  shifted s l r n * reciprocal s ≤ (A + n*reciprocal s)^2

theorem test_implies (l r : ℝ) {n A : ℝ} (hn : 0 ≤ n) (ha : 0 < A)
    (small : Test s l r A n) : discrepancy s l r < A := by
  have hw : 0 ≤ reciprocal s := integral_nonneg fun v => (exp_pos _).le
  by_contra! high
  have prior := mul_le_mul_of_nonneg_right (compare s l r hn).1 hw
  have plus := mul_le_mul_of_nonneg_right high (show 0 ≤ 2*n*reciprocal s by positivity)
  have base : rawEnergy s l r * reciprocal s ≤ A^2 := by
    unfold Test at small
    linarith only [prior,plus,small]
  exact (exact_discrepancy s l r ha base).not_ge high

theorem eventually_test (l r A : ℝ) (good : discrepancy s l r < A) :
    ∀ᶠ n : ℕ in atTop, Test s l r A n := by
  have hw : 0 ≤ reciprocal s := integral_nonneg fun v => (exp_pos _).le
  rcases hw.eq_or_lt with zero|pos
  · exact Eventually.of_forall fun n => by
      rw [Test,← zero,mul_zero]
      exact sq_nonneg _
  let d := 2*reciprocal s*(A-discrepancy s l r)
  have dp : 0 < d := mul_pos (by positivity) (sub_pos.mpr good)
  let t := ((rawEnergy s l r + cost s l r)*reciprocal s - A^2)/d
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop t)]
    with n hi
  have cap := (div_le_iff₀ dp).mp hi
  have up := mul_le_mul_of_nonneg_right
    (compare s l r (show 0 ≤ (n:ℝ) by positivity)).2 pos.le
  unfold Test
  unfold d at cap
  linarith only [up,cap]

theorem shifted_iff (l r : ℝ) {A : ℝ} (ha : 0 < A) :
    discrepancy s l r < A ↔ ∃ n : ℕ, Test s l r A n := by
  refine ⟨fun m => (eventually_test s l r A m).exists, ?_⟩
  rintro ⟨n,hn⟩
  exact test_implies s l r (Nat.cast_nonneg n) ha hn

theorem shifted_eventually_iff (l r : ℝ) {A : ℝ} (ha : 0 < A) :
    discrepancy s l r < A ↔ ∀ᶠ n : ℕ in atTop, Test s l r A n :=
  ⟨eventually_test s l r A, fun h => (shifted_iff s l r ha).2 h.exists⟩

theorem zero_test (l r A : ℝ) :
    Test s l r A 0 ↔ rawEnergy s l r * reciprocal s ≤ A^2 := by
  simp [Test,shifted,moved,rawEnergy]

#print axioms between
#print axioms moved_int
#print axioms compare
#print axioms test_implies
#print axioms eventually_test
#print axioms shifted_iff
#print axioms shifted_eventually_iff
#print axioms zero_test
end PrimeOrb.TurnShift
end
