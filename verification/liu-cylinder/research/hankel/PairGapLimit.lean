import PairGapGeometry
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Normalize a countable sum of pair readings. Every peripheral term is real
and stationary. A positive surviving term forces eventual strict increase
when the normalizing base exceeds one, even after an additive error.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open Filter Topology
open scoped ComplexConjugate

variable {ι : Type*}

def value (m q : ι → ℂ) (n : ℕ) : ℝ :=
  ∑' i, (m i * (q i)^n).re

def survivor (m q : ι → ℂ) (B : ℝ) (i : ι) : ℝ := by
  classical
  exact if q i = (B:ℂ) then (m i).re else 0

theorem survivor_le (m q : ι → ℂ) (B : ℝ) (i : ι) :
    |survivor m q B i| ≤ ‖m i‖ := by
  unfold survivor
  split
  · exact Complex.abs_re_le_norm _
  · simp

theorem survivor_pos {m q : ι → ℂ} {B : ℝ}
    (hs : Summable fun i => ‖m i‖)
    (hn : ∀ i, q i = (B:ℂ) → 0 ≤ (m i).re)
    (hp : ∃ i, q i = (B:ℂ) ∧ 0 < (m i).re) :
    0 < ∑' i, survivor m q B i := by
  have hd : Summable (survivor m q B) := by
    exact hs.of_norm_bounded fun i => by rw [Real.norm_eq_abs]; exact survivor_le ..
  have h0 (i : ι) : 0 ≤ survivor m q B i := by
    unfold survivor
    split
    · exact hn i (by assumption)
    · exact le_rfl
  obtain ⟨i,hi,hm⟩ := hp
  exact lt_of_lt_of_le (by simpa [survivor,hi] using hm) (hd.le_tsum i fun j _ => h0 j)

theorem value_limit {m q : ι → ℂ} {B : ℝ} (hB : 0 < B)
    (hs : Summable fun i => ‖m i‖)
    (hc : ∀ i, ‖q i‖ < B ∨ q i = (B:ℂ)) :
    Tendsto (fun n : ℕ => value m q n / B^n) atTop
      (𝓝 (∑' i, survivor m q B i)) := by
  let r (i : ι) := q i / (B:ℂ)
  have hr (i : ι) : ‖r i‖ ≤ 1 := by
    simp only [r, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    apply (div_le_one hB).mpr
    rcases hc i with h|h
    · exact h.le
    · simp [h,abs_of_pos hB]
  have hval (n : ℕ) : value m q n / B^n = ∑' i, (m i * r i^n).re := by
    unfold value
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    simp only [r,div_pow,← Complex.ofReal_pow,← mul_div_assoc, Complex.div_ofReal_re]
  simp_rw [hval]
  apply tendsto_tsum_of_dominated_convergence hs
  · intro i
    rcases hc i with h|h
    · have h1 : ‖r i‖ < 1 := by
        simpa [r,norm_div,abs_of_pos hB,div_lt_one hB] using h
      have h2 : q i ≠ (B:ℂ) := by
        intro he
        simp [he,abs_of_pos hB] at h
      have h3 := (tendsto_const_nhds (x := m i)).mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1)
      simpa [survivor,h2,Function.comp_def] using (Complex.continuous_re.tendsto _).comp h3
    · have hi : r i = 1 := by simp [r,h,hB.ne']
      simp [hi,survivor,h]
  · apply Eventually.of_forall
    intro n i
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hr i))

theorem adjacent_limit {G : ℕ → ℝ} {B L : ℝ} (hB : 0 < B)
    (hl : Tendsto (fun n : ℕ => G n / B^n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (G (n+1)-G n) / B^n) atTop (𝓝 ((B-1)*L)) := by
  have hnext := hl.comp (tendsto_add_atTop_nat 1)
  have h := (hnext.const_mul B).sub hl
  rw [sub_mul,one_mul]
  apply h.congr'
  filter_upwards with n
  change B * (G (n+1)/B^(n+1)) - G n / B^n = _
  rw [pow_succ]
  field_simp

theorem increase {G : ℕ → ℝ} {B L : ℝ} (hB : 1 < B) (hp : 0 < L)
    (hl : Tendsto (fun n : ℕ => G n / B^n) atTop (𝓝 L)) :
    ∀ᶠ n in atTop, G n < G (n+1) := by
  have hb : 0 < B := by linarith
  filter_upwards [(adjacent_limit hb hl).eventually
    (Ioi_mem_nhds (mul_pos (sub_pos.mpr hB) hp))] with n hn
  exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos hb n)).mp hn)

theorem rising_pairs {m q : ι → ℂ} {B : ℝ} {G : ℕ → ℝ} (hB : 1 < B)
    (hs : Summable fun i => ‖m i‖)
    (hc : ∀ i, ‖q i‖ < B ∨ q i = (B:ℂ))
    (hn : ∀ i, q i = (B:ℂ) → 0 ≤ (m i).re)
    (hp : ∃ i, q i = (B:ℂ) ∧ 0 < (m i).re)
    (he : Tendsto (fun n => (G n - value m q n)/B^n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, G n < G (n+1) := by
  apply increase hB (survivor_pos hs hn hp)
  have h := (value_limit (by linarith : 0 < B) hs hc).add he
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [← add_div, add_sub_cancel]

def masses (m : ι → ℂ) (p : ι × ι) := m p.1 * m p.2
def bases (z : ι → ℂ) (p : ι × ι) := kernel (z p.1) (z p.2)
def full (m z : ι → ℂ) := value (masses m) (bases z)
def scale : ℝ := 15/16

theorem raise_scale {E : ℕ → ℝ} {B : ℝ} (hb : 1 ≤ B)
    (he : Tendsto (fun n => E n / scale^n) atTop (𝓝 0)) :
    Tendsto (fun n => E n / B^n) atTop (𝓝 0) := by
  have hp : 0 < B := by linarith
  have hk : 0 < scale := by norm_num [scale]
  have hlt : scale/B < 1 := by rw [div_lt_one hp]; unfold scale; linarith
  have h := he.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [div_pow]
  field_simp

theorem paired_top {z m : ι → ℂ} {b : ℝ}
    (hz : ∀ i, ‖z i‖ ≤ 1/8)
    (hi : ∀ i, (z i).im^2 ≤ b^2)
    (hconj : ∀ i j, z j = conj (z i) → m j = conj (m i))
    {p : ι × ι} (hp : bases z p = (growth b : ℂ)) :
    (masses m p).re = ‖m p.1‖^2 := by
  have h : growth b ≤ ‖kernel (z p.1) (z p.2)‖ := by
    change growth b ≤ ‖bases z p‖
    rw [hp,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  have hc := (extremal (hz _) (hz _) (hi _) (hi _) h).1
  rw [masses,hconj _ _ hc,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem off_line_increase {z m : ι → ℂ} {b : ℝ} {G : ℕ → ℝ}
    (hz : ∀ i, ‖z i‖ ≤ 1/8)
    (hi : ∀ i, (z i).im^2 ≤ b^2) (hb : 0 < b)
    (hmax : ∃ i j, (z i).im^2 = b^2 ∧ z j = conj (z i) ∧ m i ≠ 0)
    (hconj : ∀ i j, z j = conj (z i) → m j = conj (m i))
    (hs : Summable fun i => ‖m i‖)
    (he : Tendsto (fun n => (G n - full m z n)/scale^n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, G n < G (n+1) := by
  have hB : 1 < growth b := by unfold growth; nlinarith [sq_pos_of_pos hb]
  apply rising_pairs (m := masses m) (q := bases z) hB (hs.mul_norm hs)
  · intro i
    exact strict_or_top (hz _) (hz _) (hi _) (hi _)
  · intro i ht
    rw [paired_top hz hi hconj ht]
    exact sq_nonneg _
  · obtain ⟨i,j,hbi,hj,hm⟩ := hmax
    have ht : bases z (i,j) = (growth b : ℂ) := by
      change kernel (z i) (z j) = _
      rw [hj,matched hbi]
    refine ⟨(i,j),ht,?_⟩
    rw [paired_top hz hi hconj ht]
    exact sq_pos_of_pos (norm_pos_iff.mpr hm)
  · exact raise_scale hB.le he

end FieldTarget.CylinderThesis.PairGap
