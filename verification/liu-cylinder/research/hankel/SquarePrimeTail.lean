import SquarePrimeWeights

/-! Uniform tail control. Each cutoff is on logarithmic norm, counting
all prime ideals of the field and all powers whose rate is at most T. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open Filter Topology NumberField Finset
open DedekindZetaZeroFree.Odlyzko
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem mass_series {a : ℝ} (ha : 1 < a) :
    HasSum (Newton.mass K a) (Newton.b K a 0) := by
  simpa using Newton.prime_moment K ha 0

private theorem finite_rate {ι : Type} (r m : ι → ℝ) (T c : ℝ) (hc : 0 < c)
    (h : Summable m) (hb : ∀ v, r v ≤ T → c ≤ m v) :
    {v : ι | r v ≤ T}.Finite := by
  have he : ∀ᶠ v in cofinite, m v < c :=
    h.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  rw [Filter.eventually_cofinite] at he
  exact he.subset fun v hv => not_lt.mpr (hb v hv)

private theorem mass_lower (T : ℝ) (v : Newton.Powers K) (hv : Newton.rate K v ≤ T) :
    Real.log 2 * Real.exp (-2*T) ≤ Newton.mass K 2 v := by
  have hn : 2 ≤ primeIdealNorm K v.1 := Nat.succ_le_of_lt (one_lt_primeIdealNorm K v.1)
  have h₂ : (2:ℝ) ≤ primeIdealNorm K v.1 := by exact_mod_cast hn
  unfold Newton.mass
  have he : -2 * T ≤ -2 * Newton.rate K v := mul_le_mul_of_nonpos_left hv (by norm_num)
  exact mul_le_mul (Real.log_le_log (by norm_num) h₂)
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (Real.log_nonneg (by linarith only [h₂]))

theorem finitely_many (T : ℝ) : {v : Newton.Powers K | Newton.rate K v ≤ T}.Finite :=
  finite_rate (Newton.rate K) (Newton.mass K 2) T (Real.log 2 * Real.exp (-2*T))
    (mul_pos (Real.log_pos (by norm_num)) (Real.exp_pos _))
    (mass_series K (by norm_num : (1:ℝ) < 2)).summable (mass_lower K T)

def throughRate (T : ℝ) := (finitely_many K T).toFinset

@[simp] theorem mem_throughRate {v : Newton.Powers K} {T : ℝ} :
    v ∈ throughRate K T ↔ Newton.rate K v ≤ T := Set.Finite.mem_toFinset _

def part (T : ℝ) (N : ℕ) (p : ℕ → ℝ) :=
  ∑ v ∈ throughRate K T, Newton.mass K 2 v * primeValue N p (Newton.rate K v)

def tailConstant := 5 * Newton.b K (51/50) 0

theorem tail_nonneg : 0 ≤ tailConstant K :=
  mul_nonneg (by norm_num) (by
    rw [← (mass_series K (by norm_num : (1:ℝ) < 51/50)).tsum_eq]
    exact tsum_nonneg (Newton.mass_pos K _))

theorem individual_bound {T : ℝ} (N : ℕ) (p : ℕ → ℝ) (v : Newton.Powers K)
    (h : T ≤ Newton.rate K v) :
    |Newton.mass K 2 v * primeValue N p (Newton.rate K v)| ≤
      Newton.mass K (51/50) v * (5 * Real.exp (-(12/25)*T) * size N p ^ 2) := by
  rw [abs_mul,abs_of_nonneg (Newton.mass_pos K _ _)]
  refine (mul_le_mul_of_nonneg_left (value_bound N p (Newton.rate_pos K v))
    (Newton.mass_pos K _ _)).trans ?_
  let t := Newton.rate K v
  let l := Real.log (primeIdealNorm K v.1)
  have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (one_lt_primeIdealNorm K v.1).le)
  have e : Real.exp (-2*t)*Real.exp (t/2) ≤
      Real.exp (-(51/50)*t)*Real.exp (-(12/25)*T) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    dsimp [t]
    linarith only [h]
  unfold Newton.mass
  convert mul_le_mul_of_nonneg_left e
    (show 0 ≤ l * 5 * size N p ^ 2 by positivity) using 1 <;> unfold l t <;> ring

theorem tail_bound (T : ℝ) (N : ℕ) (p : ℕ → ℝ) :
    |total K N p - part K T N p| ≤
      tailConstant K * Real.exp (-(12/25)*T) * size N p ^ 2 := by
  let f := fun v => Newton.mass K 2 v * primeValue N p (Newton.rate K v)
  let g := fun v => if v ∈ throughRate K T then f v else 0
  have hs : HasSum g (∑ v ∈ throughRate K T, g v) :=
    hasSum_sum_of_ne_finset_zero fun v hv => ite_eq_right hv
  have he : (∑ v ∈ throughRate K T, g v) = part K T N p :=
    sum_congr rfl fun v hv => ite_eq_left hv
  rw [he] at hs
  have hf : HasSum f (total K N p) := (prime_comparison K N p).summable.hasSum
  let c := 5 * Real.exp (-(12/25)*T) * size N p ^ 2
  have hb (v : Newton.Powers K) : |f v - g v| ≤ Newton.mass K (51/50) v * c := by
    unfold g
    split_ifs with h
    · rw [sub_self,abs_zero]
      exact mul_nonneg (Newton.mass_pos K _ v) (by unfold c; positivity)
    · rw [sub_zero]
      exact individual_bound K N p v (le_of_not_ge (mt (mem_throughRate K).mpr h))
  have hm := (mass_series K (by norm_num : (1:ℝ) < 51/50)).mul_right c
  rw [show tailConstant K * Real.exp (-(12/25)*T) * size N p ^ 2 =
      Newton.b K (51/50) 0 * c by unfold tailConstant c; ring]
  exact abs_le.mpr ⟨hasSum_le (fun v => (abs_le.mp (hb v)).1) hm.neg (hf.sub hs),
    hasSum_le (fun v => (abs_le.mp (hb v)).2) (hf.sub hs) hm⟩

/-- Euclidean size in the basis 1, 2X, (2X)^2, ... used by the pole limit. -/
def energy (N : ℕ) (p : ℕ → ℝ) := ∑ i ∈ range N, (p i / 2^i)^2

theorem energy_nonneg (N : ℕ) (p : ℕ → ℝ) : 0 ≤ energy N p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem geometric_cost (n : ℕ) :
    (∑ i ∈ range (n+1), ((8/5:ℝ)^i)^2) ≤ 2*(64/25)^n := by
  have h (i : ℕ) : ((8/5:ℝ)^i)^2 = (64/25)^i := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp_rw [h]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih,show 0 ≤ (64/25:ℝ)^n by positivity]

theorem size_energy (n : ℕ) (p : ℕ → ℝ) :
    size (n+1) p ^ 2 ≤ energy (n+1) p * (2*(64/25)^n) := by
  have he : size (n+1) p =
      ∑ i ∈ range (n+1), |p i / 2^i| * (8/5)^i := by
    refine sum_congr rfl fun i _ => ?_
    rw [abs_div,abs_of_pos (show 0 < (2:ℝ)^i by positivity),div_mul_eq_mul_div,
      mul_div_assoc,← div_pow,show (8/5:ℝ)/2=4/5 by norm_num]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_left (geometric_cost n) (energy_nonneg _ _)

def ratio : ℝ := 64/25 * Real.exp (-(24/25))

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_lt : ratio < 99/100 := by
  have h : (1 + (3/200:ℝ))^64 ≤ Real.exp (24/25) := by
    rw [show (24/25:ℝ) = (64:ℕ)*(3/200:ℝ) by norm_num,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (3/200)]) _
  rw [ratio,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  norm_num at h
  linarith only [h]

theorem diagonal_tail (n : ℕ) (p : ℕ → ℝ) :
    |total K (n+1) p - part K (2*n) (n+1) p| ≤
      (2*tailConstant K*ratio^n) * energy (n+1) p := by
  refine (tail_bound K _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (size_energy n p)
    (mul_nonneg (tail_nonneg K) (Real.exp_pos _).le)).trans ?_
  rw [ratio,mul_pow,← Real.exp_natCast_mul,
    show -(12/25:ℝ)*(2*n)=(n:ℝ)*(-(24/25)) by ring]
  exact le_of_eq (by ring)

theorem eventual_tail :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ → ℝ,
      |total K (n+1) p - part K (2*n) (n+1) p| ≤ (99/100)^n * energy (n+1) p := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg ratio_pos.le (by norm_num : (0:ℝ) ≤ 99/100))
    ((div_lt_one (by norm_num)).mpr ratio_lt)).const_mul (2*tailConstant K)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  intro p
  exact (diagonal_tail K n p).trans (mul_le_mul_of_nonneg_right hn.le (energy_nonneg _ _))

#print axioms eventual_tail
#print axioms tail_bound
#print axioms ratio_lt
#print axioms diagonal_tail

end FieldTarget.NewtonReview.SquareTest.PrimeExpansion
end
