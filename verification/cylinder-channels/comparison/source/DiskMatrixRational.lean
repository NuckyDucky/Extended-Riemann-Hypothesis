import DiskMatrixNoise

/-!
# An exact rational checker for noisy Taylor data

Multiply rational complex pairs and subtract the constant target before taking
the sum of the absolute values of the two coordinates. Thus cancellations in a
row are retained. Each term in the resulting bound uses this norm at most once.
-/

namespace FieldTarget.DiskMatrix

open Metric Finset

variable {d m : ℕ} {r R B : ℚ}

/-- Extend a finite vector by zero. -/
def qExtend {α : Type} [Zero α] (a : Fin m → α) (i : ℕ) : α :=
  if h : i < m then a ⟨i,h⟩ else 0

def qMul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def qNorm1 (x : ℚ × ℚ) : ℚ := |x.1| + |x.2|

def qDefect (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) (i : ℕ) : ℚ × ℚ :=
  (∑ j ∈ range (i+1), qMul (qExtend b j) (qExtend a (i-j))) -
    (if i = 0 then (1,0) else 0)

def qResidual (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) (r : ℚ) : ℚ :=
  ∑ i ∈ range m, qNorm1 (qDefect a b i) * r ^ i

def qCap (b : Fin d → ℚ × ℚ) (R : ℚ) : ℚ :=
  ∑ j : Fin d, qNorm1 (b j) * R ^ j.val

def qNoise (b : Fin d → ℚ × ℚ) (e : Fin m → ℚ) (r : ℚ) : ℚ :=
  ∑ i ∈ range m, r ^ i * ∑ j ∈ range (i+1), qNorm1 (qExtend b j) * qExtend e (i-j)

/-- The exact rational bound, before any comparison with the threshold. -/
def checkBound (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) (e : Fin m → ℚ)
    (r R B : ℚ) : ℚ :=
  qResidual a b r + (qCap b R * B + 1) * (r/R)^m / (1-r/R) + qNoise b e r

/-- Check all rational side conditions as well as the strict threshold. -/
def passes (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) (e : Fin m → ℚ)
    (r R B : ℚ) : Bool :=
  decide (0 ≤ r ∧ r < R ∧ 0 ≤ B ∧ (∀ i, 0 ≤ e i) ∧ checkBound a b e r R B < 1)

theorem passes_iff (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) (e : Fin m → ℚ)
    (r R B : ℚ) :
    passes a b e r R B = true ↔
      0 ≤ r ∧ r < R ∧ 0 ≤ B ∧ (∀ i, 0 ≤ e i) ∧ checkBound a b e r R B < 1 := by
  simp only [passes, decide_eq_true_eq]

noncomputable section

def allow (e : Fin m → ℚ) (i : ℕ) : ℝ :=
  if h : i < m then (e ⟨i,h⟩ : ℝ) else 0

private def embed : (ℚ × ℚ) →+ ℂ where
  toFun := value
  map_zero' := by simp [value]
  map_add' := by
    intro x y
    simp [value]
    ring

private theorem embed_mul (x y : ℚ × ℚ) : embed (qMul x y) = embed x * embed y := by
  change value (qMul x y) = value x * value y
  apply Complex.ext <;> simp [qMul, value]

private theorem embed_extend (a : Fin m → ℚ × ℚ) (i : ℕ) :
    embed (qExtend a i) = column a i := by
  by_cases h : i < m
  · simp [qExtend, column, h, embed]
  · simp [qExtend, column, h]

theorem value_qDefect (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) (i : ℕ) :
    value (qDefect a b i) =
      row (column a) (column b) i - (if i = 0 then 1 else 0) := by
  change embed (qDefect a b i) = _
  simp only [qDefect, map_sub, map_sum, embed_mul, embed_extend, row]
  by_cases h : i = 0
  · simp [h, embed, value]
  · simp [h]

private def between (x y : ℝ) : Prop := x ≤ y ∧ y ≤ 2 * x

private theorem between_add {x y u v : ℝ} (h : between x y) (k : between u v) :
    between (x + u) (y + v) :=
  ⟨add_le_add h.1 k.1, (add_le_add h.2 k.2).trans_eq (mul_add _ _ _).symm⟩

private theorem between_sum {ι : Type} {s : Finset ι} {x y : ι → ℝ}
    (h : ∀ i ∈ s, between (x i) (y i)) :
    between (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
  ⟨sum_le_sum fun i hi => (h i hi).1,
    (sum_le_sum fun i hi => (h i hi).2).trans_eq (mul_sum _ _ _).symm⟩

private theorem between_mul {x y t : ℝ} (h : between x y) (ht : 0 ≤ t) :
    between (x * t) (y * t) :=
  ⟨mul_le_mul_of_nonneg_right h.1 ht,
    (mul_le_mul_of_nonneg_right h.2 ht).trans_eq (mul_assoc _ _ _)⟩

private theorem between_norm (x : ℚ × ℚ) : between ‖value x‖ (qNorm1 x : ℝ) := by
  have hv : (qNorm1 x : ℝ) = |(value x).re| + |(value x).im| := by
    simp [qNorm1, value]
  rw [hv]
  exact ⟨Complex.norm_le_abs_re_add_abs_im _,
    (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans_eq
      (two_mul _).symm⟩

private theorem between_residual (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ)
    (hr : 0 ≤ (r : ℝ)) :
    between (residual (column a) b r m) (qResidual a b r : ℝ) := by
  unfold residual qResidual
  push_cast
  refine between_sum fun i _ => between_mul ?_ (pow_nonneg hr _)
  rw [← value_qDefect]
  exact between_norm _

private theorem between_tail (b : Fin d → ℚ × ℚ) (hr : 0 ≤ (r : ℝ))
    (hrR : (r : ℝ) < R) (hB : 0 ≤ (B : ℝ)) :
    between (tail (cap b R * B + 1) r R m)
      (((qCap b R * B + 1) * (r/R)^m / (1-r/R) : ℚ) : ℝ) := by
  have hR := hr.trans_lt hrR
  have hc : between (cap b R) (qCap b R : ℝ) := by
    unfold cap qCap
    push_cast
    exact between_sum fun j _ => between_mul (between_norm _) (pow_nonneg hR.le _)
  have hone : between 1 1 := by norm_num [between]
  have hd := sub_nonneg.mpr ((div_lt_one hR).mpr hrR).le
  unfold tail
  push_cast
  rw [div_eq_mul_inv (_ * _), div_eq_mul_inv (_ * _)]
  exact between_mul (between_mul (between_add (between_mul hc hB) hone)
    (pow_nonneg (div_nonneg hr hR.le) _)) (inv_nonneg.mpr hd)

private theorem between_noise (b : Fin d → ℚ × ℚ) (e : Fin m → ℚ)
    (hr : 0 ≤ (r : ℝ)) (he : ∀ i, 0 ≤ e i) :
    between (noise b (allow e) r m) (qNoise b e r : ℝ) := by
  have he' (i : ℕ) : 0 ≤ allow e i := by
    unfold allow
    split
    · exact_mod_cast he _
    · exact le_rfl
  have heq (i : ℕ) : ((qExtend e i : ℚ) : ℝ) = allow e i := by
    by_cases h : i < m <;> simp [qExtend, allow, h]
  unfold noise qNoise
  push_cast
  refine between_sum fun i _ => ?_
  rw [mul_comm, mul_comm ((r : ℝ)^i)]
  refine between_mul (between_sum fun j _ => ?_) (pow_nonneg hr _)
  rw [heq, ← embed_extend]
  exact between_mul (between_norm _) (he' _)

private theorem between_checkBound (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) (e : Fin m → ℚ)
    (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B) (he : ∀ i, 0 ≤ e i) :
    between (score (column a) b r R B m + noise b (allow e) r m)
      (checkBound a b e r R B : ℝ) := by
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrR' : (r : ℝ) < R := by exact_mod_cast hrR
  have hB' : 0 ≤ (B : ℝ) := by exact_mod_cast hB
  rw [checkBound, Rat.cast_add, Rat.cast_add]
  exact between_add (between_add (between_residual a b hr') (between_tail b hr' hrR' hB'))
    (between_noise b e hr' he)

theorem score_add_noise_le_checkBound (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ)
    (e : Fin m → ℚ) (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B) (he : ∀ i, 0 ≤ e i) :
    score (column a) b r R B m + noise b (allow e) r m ≤ (checkBound a b e r R B : ℝ) :=
  (between_checkBound a b e hr hrR hB he).1

theorem checkBound_le_twice (a : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ)
    (e : Fin m → ℚ) (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B) (he : ∀ i, 0 ≤ e i) :
    (checkBound a b e r R B : ℝ) ≤ 2 * (score (column a) b r R B m + noise b (allow e) r m) :=
  (between_checkBound a b e hr hrR hB he).2

/-- The measured input may differ from the target in every Taylor entry and in the circle bound. -/
theorem score_le_checkBound {u : ℕ → ℂ} {M : ℝ}
    {a : Fin m → ℚ × ℚ} (b : Fin d → ℚ × ℚ) {e : Fin m → ℚ}
    (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B) (he : ∀ i, 0 ≤ e i)
    (hu : ∀ i < m, ‖u i - column a i‖ ≤ allow e i) (hM : M ≤ B) :
    score u b r R M m ≤ (checkBound a b e r R B : ℝ) :=
  (score_le_add_noise b (by exact_mod_cast hr) (by exact_mod_cast hrR) hu hM).trans
    (score_add_noise_le_checkBound a b e hr hrR hB he)

theorem score_lt_one_of_passes {u : ℕ → ℂ} {M : ℝ}
    {a : Fin m → ℚ × ℚ} {b : Fin d → ℚ × ℚ} {e : Fin m → ℚ}
    (hu : ∀ i < m, ‖u i - column a i‖ ≤ allow e i) (hM : M ≤ B)
    (hp : passes a b e r R B = true) :
    score u b r R M m < 1 := by
  obtain ⟨hr, hrR, hB, he, h⟩ := (passes_iff _ _ _ _ _ _).mp hp
  exact (score_le_checkBound b hr hrR hB he hu hM).trans_lt (by exact_mod_cast h)

/-- A successful rational check, together with evidence for its measurements, excludes
zeros throughout the closed disk. -/
theorem no_zero_of_passes {F : ℂ → ℂ} {c : ℂ} {M : ℝ}
    {a : Fin m → ℚ × ℚ} {b : Fin d → ℚ × ℚ} {e : Fin m → ℚ}
    (hF : DifferentiableOn ℂ F (closedBall c R))
    (hM : ∀ w ∈ sphere c R, ‖F w‖ ≤ M) (hMB : M ≤ B)
    (hu : ∀ i < m, ‖jet F c i - column a i‖ ≤ allow e i)
    (hp : passes a b e r R B = true) :
    ∀ z ∈ closedBall c r, F z ≠ 0 := by
  have hrR := ((passes_iff _ _ _ _ _ _).mp hp).2.1
  exact no_zero hF hM (by exact_mod_cast hrR) (score_lt_one_of_passes hu hMB hp)

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.passes_iff
#print axioms FieldTarget.DiskMatrix.value_qDefect
#print axioms FieldTarget.DiskMatrix.score_add_noise_le_checkBound
#print axioms FieldTarget.DiskMatrix.checkBound_le_twice
#print axioms FieldTarget.DiskMatrix.score_le_checkBound
#print axioms FieldTarget.DiskMatrix.score_lt_one_of_passes
#print axioms FieldTarget.DiskMatrix.no_zero_of_passes
