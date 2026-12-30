import Goals
import Energy
import Tower
import DottieMajorant

/-!
# A prime cylinder for all positive symmetric powers of Δ

The sum and order statements are algebraic. The zero estimates in Estimates
are explicit hypotheses of the analytic reduction. Existence of the tower
and the estimates for its L-functions are separate problems.
-/
noncomputable section
open Finset Filter Topology
namespace GrandRH.Cylinder

universe u
variable {ι : Type u}

/-- A uniform bound on the horizontal displacement of open-strip zeros. -/
def Band (L : ℂ → ℂ) (b : ℝ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → |s.re - 1 / 2| ≤ b

/-- One infinite sequence of common windows. -/
def Late (T : ℕ → ℝ) : Prop := ∃ᶠ N in atTop, T N ≤ 1

/-- P includes the positive weight assigned to each member.
The upper estimate has a common starting scale. The lower estimate may start
at a different scale for every zero. Neither estimate asserts a zero location. -/
structure Estimates (L : ι → ℂ → ℂ) (P : ι → ℕ → ℝ) : Prop where
  upper : ∃ A : ι → ℝ, Summable A ∧ ∀ᶠ N : ℕ in atTop,
    ∀ i b, 0 ≤ b → Band (L i) b →
      Real.sqrt N * P i N ≤ A i * Real.exp (3 * b * N)
  lower : ∀ i s, 0 < s.re → s.re < 1 → L i s = 0 → s.re ≠ 1 / 2 →
    ∀ᶠ N : ℕ in atTop, Real.exp (|s.re - 1 / 2| * N) ≤ P i N

section General
variable {L : ι → ℂ → ℂ} {P : ι → ℕ → ℝ} {T : ℕ → ℝ}
  (hs : ∀ N, HasSum (fun i => P i N) (T N)) (hp : ∀ i N, 0 ≤ P i N)
  (h : Estimates L P)

include hs hp in
theorem dominates (i : ι) (N : ℕ) : P i N ≤ T N :=
  le_hasSum (hs N) i fun j _ => hp j N

include hs hp h in
theorem band_of_frequent {b : ℝ} (hb : 0 ≤ b)
    (small : ∃ᶠ N : ℕ in atTop, T N ≤ Real.exp (b * N)) :
    ∀ i, Band (L i) b := by
  intro i s a d z
  by_contra! bad
  have off : s.re ≠ 1 / 2 := by
    intro eq
    simp only [eq, sub_self, abs_zero] at bad
    exact (not_lt.mpr hb) bad
  obtain ⟨N, sm, grow, pos⟩ :=
    (small.and_eventually ((h.lower i s a d z off).and (eventually_gt_atTop 0))).exists
  have lt := Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right bad (Nat.cast_pos.mpr pos : (0 : ℝ) < N))
  exact lt.not_ge ((grow.trans (dominates hs hp i N)).trans sm)

include hs hp h in
theorem vanishes (rh : FamilyRH L) : Tendsto T atTop (𝓝 0) := by
  obtain ⟨A, hA, hu⟩ := h.upper
  have grow : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := ∑' i, A i)).div_atTop grow)
    (Eventually.of_forall fun N => (hs N).nonneg fun i => hp i N) ?_
  filter_upwards [hu, eventually_gt_atTop 0] with N hN pos
  apply (le_div_iff₀' (show 0 < Real.sqrt (N : ℝ) by positivity)).mpr
  refine hasSum_le ?_ ((hs N).mul_left _) hA.hasSum
  intro i
  have hz : Band (L i) 0 := by
    intro s a b z
    simp [rh i s a b z]
  simpa using hN i 0 le_rfl hz

theorem late_of_vanishes (hT : Tendsto T atTop (𝓝 0)) : Late T :=
  (hT.eventually (ge_mem_nhds zero_lt_one)).frequently

include hs hp h in
theorem criterion : FamilyRH L ↔ Late T := by
  refine ⟨fun rh => late_of_vanishes (vanishes hs hp h rh), ?_⟩
  intro small i s a b z
  have hz := band_of_frequent hs hp h (b := 0) le_rfl (by simpa [Late] using small)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hz i s a b z))

end General

/-! ## The finite statistic -/

def window (N : ℕ) (y : ℝ) : ℝ :=
  (∑ r ∈ range (N+1), (-1 : ℝ)^r * (N.choose r : ℝ) *
    (max 0 (y - N / 2 - r))^(N-1)) / (Nat.factorial (N-1) : ℝ)

def primes (N : ℕ) : Finset ℕ :=
  (range (⌊Real.exp (3 * N / 2)⌋₊ + 1)).filter Nat.Prime

def weight (N p : ℕ) : ℝ := Real.sqrt p * Real.log p * window N (Real.log p)

def decay (k : ℕ) : ℝ := 1 / (max 1 (k : ℝ))^2
def W (p q : ℕ) := decay (max p q)

theorem form_nonneg (S : Finset ℕ) (v : ℕ → ℝ) :
    0 ≤ _root_.DeltaTower.form S W v := by
  have hd (j : ℕ) : decay (j+1) ≤ decay j := by
    unfold decay
    gcongr
    exact Nat.le_succ _
  have h := DeltaEnergy.nonneg S v decay (S.sup id)
    (fun i hi => le_sup (f := id) hi) (by unfold decay; positivity) (fun j _ => hd j)
  simpa only [_root_.DeltaTower.form, W, mul_assoc] using h

/-- The score uses Fourier coefficients directly and is independent of any choice of roots. -/
def t (p : ℕ) : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p /
    (p : ℂ) ^ ((11 : ℂ) / 2)).re

def score (N : ℕ) := _root_.DeltaTower.score (primes N) W (weight N) t

/-- Index i is degree j=i+1. Degree zero would require a pole correction. -/
def piece (i N : ℕ) : ℝ :=
  (1/2 : ℝ)^(i+1) * _root_.DeltaTower.form (primes N) W
    (fun p => weight N p * _root_.DeltaTower.g (t p) (i+2))

theorem piece_nonneg (i N : ℕ) : 0 ≤ piece i N :=
  mul_nonneg (by positivity) (form_nonneg _ _)

theorem trace_bound (D : GrandRH.DeltaTower) (p : ℕ) (hp : p.Prime) : |t p| ≤ 2 := by
  let q : Nat.Primes := ⟨p, hp⟩
  have e : t p = (D.α q + (D.α q)⁻¹).re := (congrArg Complex.re (D.trace_eq q)).symm
  rw [e]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
    rw [norm_inv, D.unitary q]; norm_num))


/-- The local parameters of the degree-j symmetric power. -/
def localSum (z : ℂ) (j : ℕ) : ℂ :=
  ∑ r ∈ range (j+1), z^(j-r) * z⁻¹^r

lemma local_step (z : ℂ) (j : ℕ) :
    localSum z (j+1) = z * localSum z j + z⁻¹^(j+1) := by
  unfold localSum
  rw [sum_range_succ, mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [show j+1-r=j-r+1 by have := mem_range.mp hr; omega, pow_succ]
  ring

theorem character (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    (_root_.DeltaTower.g (z + z⁻¹).re (j+1) : ℂ) = localSum z j := by
  have unit : z⁻¹ * z = 1 := inv_mul_cancel₀ (by intro e; simp [e] at hz)
  have cast : ((z + z⁻¹).re : ℂ) = z + z⁻¹ := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · simp [Complex.inv_im, Complex.normSq_eq_norm_sq, hz]
  induction j using Nat.twoStepInduction with
  | zero => simp [localSum, _root_.DeltaTower.g]
  | one =>
    simp only [_root_.DeltaTower.g, mul_one, sub_zero, cast]
    simp [localSum, Finset.sum_range_succ]
  | more j hj hj1 =>
    rw [show j+2+1=j+1+2 by omega, _root_.DeltaTower.g.eq_3,
        Complex.ofReal_sub, Complex.ofReal_mul, hj1, hj, cast, local_step z (j+1),
        local_step z j, pow_succ _ (j+1)]
    linear_combination localSum z j * unit

/-- Every prime-power coefficient of the logarithmic derivative, before log p.
The second parameter is the power of the prime and j is the symmetric degree. -/
theorem power_trace (D : GrandRH.DeltaTower) (p : Nat.Primes) (m j : ℕ) :
    (_root_.DeltaTower.g (D.α p ^ m + (D.α p ^ m)⁻¹).re (j+1) : ℂ) =
      ∑ r ∈ range (j+1), (D.α p ^ (j-r) * (D.α p)⁻¹ ^ r)^m := by
  rw [character _ (by simp [norm_pow, D.unitary])]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_pow, ← inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm m (j-r), Nat.mul_comm m r]

theorem prime_trace (D : GrandRH.DeltaTower) (p : Nat.Primes) (j : ℕ) :
    (_root_.DeltaTower.g (t p.val) (j+1) : ℂ) =
      ∑ r ∈ range (j+1), D.α p ^ (j-r) * (D.α p)⁻¹ ^ r := by
  rw [t, ← D.trace_eq p]
  exact character _ (D.unitary p) j

theorem expansion (D : GrandRH.DeltaTower) (N : ℕ) :
    HasSum (fun i => piece i N) (score N) :=
  _root_.DeltaTower.allDegrees _ _ _ _ fun p hp =>
    trace_bound D p (mem_filter.mp hp).2

theorem no_cancellation (D : GrandRH.DeltaTower) (i N : ℕ) :
    0 ≤ piece i N ∧ piece i N ≤ score N :=
  ⟨piece_nonneg i N, dominates (expansion D) piece_nonneg i N⟩

def TowerEstimates (D : GrandRH.DeltaTower) := Estimates (fun i => D.L (i+1)) piece

theorem tower_criterion (D : GrandRH.DeltaTower) (h : TowerEstimates D) :
    DeltaTowerRH D ↔ Late score := by
  rw [← criterion (expansion D) piece_nonneg h]
  refine ⟨fun H i => H (i+1) (by omega), ?_⟩
  intro H j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact H i

theorem delta_of_late (D : GrandRH.DeltaTower) (h : TowerEstimates D)
    (small : Late score) : DeltaRH :=
  ((deltaTower_iff D).mp ((tower_criterion D h).mpr small)).1

#print axioms dominates
#print axioms band_of_frequent
#print axioms vanishes
#print axioms criterion
#print axioms form_nonneg
#print axioms piece_nonneg
#print axioms trace_bound
#print axioms character
#print axioms power_trace
#print axioms prime_trace
#print axioms expansion
#print axioms no_cancellation
#print axioms tower_criterion
#print axioms delta_of_late
end GrandRH.Cylinder
