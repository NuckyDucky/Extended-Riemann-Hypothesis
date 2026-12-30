import GreenQuatGuardPair

/-!
# What survives the approximate order: denominators, digits and the nilpotent coefficient

Notation, fixed throughout (Liu 2612.04369 §32.2): **S ≼_a T** means that few signed dyadic
contractions of the *resource* T^{⊗m} approximate θ·S^{⊗m} (the *target*) modulo ℤ. The statement (M)
says the crossing S_L is not ≼_a the pairings T_L.

1. **Denominator control is free** (`truncate`). Drop every term with weight 2^{−h} ≤ 2^{−H}. If there
   are at most J terms and every entry is bounded by B, the change is at most J·B·2^{−H}. Taking
   2^{−H} ≤ ε/(J·B) gives one common denominator 2^H with at most doubled error. This is the regime of
   `RootedPrice.Fit`, which imposes one common dyadic denominator.
2. **Exact congruence is not free** (`resolution_lt_tolerance`). With the tolerance kept at ε and
   H ≥ log₂(J·B/ε), the resolution 2^{−H} is at least J·B times finer than ε. An approximation within ε
   modulo ℤ therefore never forces exact congruence modulo 2^{−H}ℤ once J·B ≥ 1. The mod-2 shadow of a
   maximal-denominator sector does not follow from Liu's tolerance alone.
3. **Signed digits** (`signed_digits`). Every integer with |z| < 2^K is Σ_{k<K} s_k 2^k with s_k ∈ {−1,0,1}.
   Integer coefficient vectors, such as the rows of Nick's CommonCutoff box, are dyadic combinations of
   signed vectors.
4. **The jet over the dyadics** (`jet_digits`). A bilinear reading uᵀMv of integer vectors is
   Σ_{k,l} 2^{k+l}·s_kᵀ M t_l, a dyadic-weighted sum of signed 2-leg contractions of M. This is the
   form Liu's contractions take. Products of two such readings are contractions of a product of two
   2-leg tensors, i.e. of the *pairing* (resource) side T, not of the crossing S.
5. **What the reflected difference loses** (`reflect_loses`, `jet_keeps`). Modulo ℤ, the reflected
   difference 4B loses two bits of B, and the nilpotent coefficient 2B loses one: 4B ∈ ℤ does not give
   2B ∈ ℤ (B = 1/4), while 2B ∈ ℤ always gives 4B ∈ ℤ.

Caveat (agreed with Nick's reviewer): NilpotentCutoff's form H has real entries (gamma and logarithm
terms). Items 4 and 5 apply to a dyadic-valued M only. They are conditional algebra, not a reduction of
the existing cutoff form modulo ℤ.

No OpenAI definitions. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.DyadicOrder
open Finset

/-- **Denominator control.** Terms with weight at most 2^{−H} change the sum by at most J·B·2^{−H}. -/
theorem truncate {ι : Type*} (s : Finset ι) (h : ι → ℕ) (Z : ι → ℝ) (B : ℝ) (H : ℕ)
    (hB : ∀ ν ∈ s, |Z ν| ≤ B) :
    |∑ ν ∈ s.filter (fun ν => H ≤ h ν), (2:ℝ)⁻¹ ^ h ν * Z ν| ≤ s.card * B * (2:ℝ)⁻¹ ^ H := by
  have hB0 : ∀ ν ∈ s, 0 ≤ B := fun ν hν => (abs_nonneg _).trans (hB ν hν)
  calc |∑ ν ∈ s.filter (fun ν => H ≤ h ν), (2:ℝ)⁻¹ ^ h ν * Z ν|
      ≤ ∑ ν ∈ s.filter (fun ν => H ≤ h ν), |(2:ℝ)⁻¹ ^ h ν * Z ν| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ ν ∈ s.filter (fun ν => H ≤ h ν), B * (2:ℝ)⁻¹ ^ H := by
        apply sum_le_sum
        intro ν hν
        rw [mem_filter] at hν
        rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
        apply mul_le_mul (hB ν hν.1) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hν.2)
          (by positivity) (hB0 ν hν.1)
    _ ≤ ∑ ν ∈ s, B * (2:ℝ)⁻¹ ^ H := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro ν hν _
        exact mul_nonneg (hB0 ν hν) (by positivity)
    _ = s.card * B * (2:ℝ)⁻¹ ^ H := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Exact congruence is not forced.** If the cut-off weight 2^{−H} is at most ε/(J·B), then it is
finer than the tolerance ε by at least the factor J·B. -/
theorem resolution_lt_tolerance (J B ε r : ℝ) (hJB : 1 ≤ J * B) (hε : 0 < ε)
    (hr : r ≤ ε / (J * B)) : r ≤ ε := by
  have hpos : 0 < J * B := by linarith
  calc r ≤ ε / (J * B) := hr
    _ ≤ ε := div_le_self hε.le hJB

/-- **Signed binary digits.** -/
theorem signed_digits (K : ℕ) : ∀ z : ℤ, |z| < 2 ^ K →
    ∃ s : ℕ → ℤ, (∀ k, |s k| ≤ 1) ∧ z = ∑ k ∈ range K, s k * 2 ^ k := by
  induction K with
  | zero =>
    intro z hz
    refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    have h1 : |z| < 1 := by simpa using hz
    rw [abs_lt] at h1
    simp only [range_zero, sum_empty]
    omega
  | succ K ih =>
    intro z hz
    have hP : (2:ℤ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    rw [hP] at hz
    set P : ℤ := 2 ^ K with hPdef
    have hz' := abs_lt.mp hz
    obtain ⟨r, q, hrq, hr, hq⟩ : ∃ r q : ℤ, z = r + 2 * q ∧ |r| ≤ 1 ∧ |q| < P := by
      rcases Int.emod_two_eq_zero_or_one z with h | h
      · refine ⟨0, z / 2, by omega, by simp, ?_⟩
        rw [abs_lt]; constructor <;> omega
      · by_cases hpos : 0 < z
        · refine ⟨1, (z - 1) / 2, by omega, by simp, ?_⟩
          rw [abs_lt]; constructor <;> omega
        · refine ⟨-1, (z + 1) / 2, by omega, by simp, ?_⟩
          rw [abs_lt]; constructor <;> omega
    obtain ⟨s', hs', hsum⟩ := ih q hq
    refine ⟨fun k => if k = 0 then r else s' (k - 1), fun k => ?_, ?_⟩
    · by_cases hk : k = 0
      · simp [hk, hr]
      · simp [hk, hs']
    · rw [sum_range_succ', hrq, hsum, mul_sum]
      simp only [if_pos rfl, pow_zero, mul_one, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring

/-- **The jet over the dyadics.** A bilinear reading of digit-expanded vectors is a dyadic-weighted sum
of signed 2-leg contractions. -/
theorem jet_digits {n : ℕ} (M : Fin n → Fin n → ℚ) (K : ℕ) (s t : ℕ → Fin n → ℤ) :
    (∑ i, ∑ j, ((∑ k ∈ range K, s k i * 2 ^ k : ℤ) : ℚ) * M i j *
        ((∑ l ∈ range K, t l j * 2 ^ l : ℤ) : ℚ)) =
      ∑ k ∈ range K, ∑ l ∈ range K, (2:ℚ) ^ (k + l) *
        (∑ i, ∑ j, (s k i : ℚ) * M i j * (t l j : ℚ)) := by
  have expand : ∀ i j, ((∑ k ∈ range K, s k i * 2 ^ k : ℤ) : ℚ) * M i j *
      ((∑ l ∈ range K, t l j * 2 ^ l : ℤ) : ℚ) =
      ∑ k ∈ range K, ∑ l ∈ range K, (2:ℚ) ^ (k + l) * ((s k i : ℚ) * M i j * (t l j : ℚ)) := by
    intro i j
    push_cast
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [pow_add]; ring
  calc (∑ i, ∑ j, ((∑ k ∈ range K, s k i * 2 ^ k : ℤ) : ℚ) * M i j *
        ((∑ l ∈ range K, t l j * 2 ^ l : ℤ) : ℚ))
      = ∑ i, ∑ j, ∑ k ∈ range K, ∑ l ∈ range K,
          (2:ℚ) ^ (k + l) * ((s k i : ℚ) * M i j * (t l j : ℚ)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => expand i j
    _ = ∑ i, ∑ k ∈ range K, ∑ j, ∑ l ∈ range K,
          (2:ℚ) ^ (k + l) * ((s k i : ℚ) * M i j * (t l j : ℚ)) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range K, ∑ i, ∑ j, ∑ l ∈ range K,
          (2:ℚ) ^ (k + l) * ((s k i : ℚ) * M i j * (t l j : ℚ)) := sum_comm
    _ = ∑ k ∈ range K, ∑ i, ∑ l ∈ range K, ∑ j,
          (2:ℚ) ^ (k + l) * ((s k i : ℚ) * M i j * (t l j : ℚ)) :=
        sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range K, ∑ l ∈ range K, ∑ i, ∑ j,
          (2:ℚ) ^ (k + l) * ((s k i : ℚ) * M i j * (t l j : ℚ)) :=
        sum_congr rfl fun k _ => sum_comm
    _ = _ := by simp only [mul_sum]

/-- The reflected difference 4B loses two bits of B modulo ℤ: B = 1/4 has 4B ∈ ℤ but 2B ∉ ℤ. -/
theorem reflect_loses : ∃ B : ℚ, (∃ z : ℤ, 4 * B = z) ∧ ¬ ∃ z : ℤ, 2 * B = z := by
  refine ⟨1/4, ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h : (2:ℚ) * z = 1 := by linarith
  have h' : (2 * z : ℤ) = 1 := by exact_mod_cast h
  omega

/-- The nilpotent coefficient 2B keeps more: 2B ∈ ℤ implies 4B ∈ ℤ. -/
theorem jet_keeps (B : ℚ) (h : ∃ z : ℤ, 2 * B = z) : ∃ z : ℤ, 4 * B = z := by
  obtain ⟨z, hz⟩ := h
  exact ⟨2 * z, by push_cast; linarith⟩

/-- **Normalization to one common denominator** (bridge steps 4 and 5). Suppose a dyadic sum
approximates a target t modulo ℤ within ε. Keeping the terms with h_ν < K and rewriting
2^{−h_ν} = 2^{−K}·2^{K−h_ν} gives an approximation with the single denominator 2^{−K} and natural
coefficients 2^{K−h_ν} ≤ 2^K, within ε + J·B·2^{−K}. This is the format of `RootedPrice.Fit`. -/
theorem normalize {ι : Type*} (s : Finset ι) (h : ι → ℕ) (Z : ι → ℝ) (B ε t : ℝ) (z : ℤ) (K : ℕ)
    (hB : ∀ ν ∈ s, |Z ν| ≤ B)
    (happ : |t - ∑ ν ∈ s, (2:ℝ)⁻¹ ^ h ν * Z ν - z| ≤ ε) :
    (∀ ν ∈ s.filter (fun ν => h ν < K), 2 ^ (K - h ν) ≤ 2 ^ K) ∧
    |t - ∑ ν ∈ s.filter (fun ν => h ν < K), (2:ℝ)⁻¹ ^ K * ((2 ^ (K - h ν) : ℕ) * Z ν) - z|
      ≤ ε + s.card * B * (2:ℝ)⁻¹ ^ K := by
  refine ⟨fun ν _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _), ?_⟩
  have split := (sum_filter_add_sum_filter_not s (fun ν => h ν < K)
    (fun ν => (2:ℝ)⁻¹ ^ h ν * Z ν)).symm
  have rewrite : ∑ ν ∈ s.filter (fun ν => h ν < K), (2:ℝ)⁻¹ ^ h ν * Z ν =
      ∑ ν ∈ s.filter (fun ν => h ν < K), (2:ℝ)⁻¹ ^ K * ((2 ^ (K - h ν) : ℕ) * Z ν) := by
    refine sum_congr rfl fun ν hν => ?_
    rw [mem_filter] at hν
    have hpow : (2:ℝ) ^ K = 2 ^ h ν * 2 ^ (K - h ν) := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [inv_pow, inv_pow, hpow]
    field_simp
  have drop : |∑ ν ∈ s.filter (fun ν => ¬ h ν < K), (2:ℝ)⁻¹ ^ h ν * Z ν| ≤
      s.card * B * (2:ℝ)⁻¹ ^ K := by
    have := truncate s h Z B K hB
    have eqf : s.filter (fun ν => ¬ h ν < K) = s.filter (fun ν => K ≤ h ν) := by
      ext ν; simp [not_lt]
    rwa [eqf]
  rw [split, rewrite] at happ
  set S1 := ∑ ν ∈ s.filter (fun ν => h ν < K), (2:ℝ)⁻¹ ^ K * ((2 ^ (K - h ν) : ℕ) * Z ν)
  set S2 := ∑ ν ∈ s.filter (fun ν => ¬ h ν < K), (2:ℝ)⁻¹ ^ h ν * Z ν
  have e1 : t - S1 - z = (t - (S1 + S2) - z) + S2 := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  linarith

end ClassChebotarev.DyadicOrder
end

#print axioms ClassChebotarev.DyadicOrder.truncate
#print axioms ClassChebotarev.DyadicOrder.resolution_lt_tolerance
#print axioms ClassChebotarev.DyadicOrder.signed_digits
#print axioms ClassChebotarev.DyadicOrder.jet_digits
#print axioms ClassChebotarev.DyadicOrder.reflect_loses
#print axioms ClassChebotarev.DyadicOrder.jet_keeps
#print axioms ClassChebotarev.DyadicOrder.normalize
