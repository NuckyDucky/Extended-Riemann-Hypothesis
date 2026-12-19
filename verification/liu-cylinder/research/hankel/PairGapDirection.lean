import PairGapLimit

/-!
A single distinct pair gives a quantitative lower bound on every
decrement for real lifts. This beats a small dyadic perturbation.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open Filter Topology
open scoped ComplexConjugate
variable {ι : Type*}

def rbase (z : ι → ℂ) (p : ι × ι) := 1-((z p.1).re-(z p.2).re)^2

def realTerm (m z : ι → ℂ) (n : ℕ) (p : ι × ι) :=
  (m p.1).re*(m p.2).re * rbase z p ^ n

theorem real_full {m z : ι → ℂ}
    (hz : ∀ i, (z i).im = 0) (hm : ∀ i, (m i).im = 0) (n : ℕ) :
    full m z n = ∑' p, realTerm m z n p := by
  unfold full value
  apply tsum_congr
  intro p
  have e1 (i : ι) : ((z i).re:ℂ) = z i := Complex.ext rfl (by simp [hz])
  have e2 (i : ι) : ((m i).re:ℂ) = m i := Complex.ext rfl (by simp [hm])
  have h : masses m p * (bases z p)^n = (realTerm m z n p:ℂ) := by
    simp [realTerm,rbase,masses,bases,kernel,e1,e2]
  rw [h,Complex.ofReal_re]

theorem base_bounds {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1/8) (p : ι × ι) :
    scale ≤ rbase z p ∧ rbase z p ≤ 1 := by
  have h := (Complex.abs_re_le_norm _).trans (diff_norm (hz p.1) (hz p.2))
  rw [Complex.sub_re] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  unfold rbase scale
  exact ⟨by linarith,sub_le_self _ (sq_nonneg _)⟩

theorem term_summable {m z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1/8) (hs : Summable fun i => ‖m i‖) (n : ℕ) :
    Summable (realTerm m z n) := by
  apply (hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
  intro p
  obtain ⟨h1,h2⟩ := base_bounds hz p
  have h0 : 0 ≤ rbase z p := le_trans (by norm_num [scale]) h1
  rw [realTerm,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg h0 n)]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h2)).trans ?_
  exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    (abs_nonneg _) (norm_nonneg _)

theorem real_lower {m z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1/8) (hs : Summable fun i => ‖m i‖)
    (hz0 : ∀ i, (z i).im = 0) (hm0 : ∀ i, (m i).im = 0)
    (hm : ∀ i, 0 ≤ (m i).re)
    (hd : ∃ i j, 0 < (m i).re ∧ 0 < (m j).re ∧ (z i).re ≠ (z j).re) :
    ∃ c > 0, ∀ n : ℕ, c * scale^n ≤ full m z n - full m z (n+1) := by
  have h0 : 0 < scale := by norm_num [scale]
  obtain ⟨i,j,hi,hj,hij⟩ := hd
  let p := (i,j)
  let c (u : ι × ι) := (m u.1).re*(m u.2).re * (1 - rbase z u)
  have hc : 0 < c p := by
    apply mul_pos (mul_pos hi hj)
    simp only [rbase,sub_sub_cancel,p]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hij)
  refine ⟨c p,hc,fun n => ?_⟩
  have hdiff (t : ι × ι) : realTerm m z n t - realTerm m z (n+1) t =
      c t * rbase z t ^ n := by
    simp only [realTerm,c,pow_succ]
    ring
  have hnonneg (t : ι × ι) : 0 ≤ realTerm m z n t - realTerm m z (n+1) t := by
    rw [hdiff]
    obtain ⟨ha,hb⟩ := base_bounds hz t
    exact mul_nonneg (mul_nonneg (mul_nonneg (hm _) (hm _)) (sub_nonneg.mpr hb))
      (pow_nonneg (h0.le.trans ha) _)
  rw [real_full hz0 hm0,real_full hz0 hm0,← (term_summable hz hs n).tsum_sub
    (term_summable hz hs (n+1))]
  have h := ((term_summable hz hs n).sub (term_summable hz hs (n+1))).le_tsum p
    (fun k _ => hnonneg k)
  refine le_trans ?_ h
  change c p * scale ^ n ≤ realTerm m z n p - realTerm m z (n+1) p
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le (base_bounds hz p).1 n) hc.le

theorem decrease {g G : ℕ → ℝ}
    (hl : ∃ c > 0, ∀ n : ℕ, c * scale^n ≤ g n - g (n+1))
    (he : Tendsto (fun n => (G n - g n)/scale^n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, G (n+1) < G n := by
  obtain ⟨c,hc,hl⟩ := hl
  have h0 : 0 < scale := by norm_num [scale]
  have h := adjacent_limit (G := fun n => G n - g n) h0 he
  rw [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds hc)] with n hn
  have hh := (div_lt_iff₀ (pow_pos h0 n)).mp hn
  linarith [hl n]

/-- A pair array closed under conjugation, with positive masses on
the real axis. The upper imaginary radius must be attained. -/
structure ArrayData (m z : ι → ℂ) (b : ℝ) : Prop where
  summable : Summable fun i => ‖m i‖
  disk : ∀ i, ‖z i‖ ≤ 1/8
  nonneg : 0 ≤ b
  bound : ∀ i, (z i).im^2 ≤ b^2
  attained : ∃ i j, (z i).im^2 = b^2 ∧ z j = conj (z i) ∧ m i ≠ 0
  mirror : ∀ i j, z j = conj (z i) → m j = conj (m i)
  real_case : (∀ i, (z i).im = 0) →
    (∀ i, (m i).im = 0) ∧ (∀ i, 0 ≤ (m i).re) ∧
    (∃ i j, 0 < (m i).re ∧ 0 < (m j).re ∧ (z i).re ≠ (z j).re)

theorem adjacent_iff {m z : ι → ℂ} {b : ℝ} {G : ℕ → ℝ}
    (d : ArrayData m z b)
    (he : Tendsto (fun n => (G n - full m z n)/scale^n) atTop (𝓝 0)) :
    (∀ i, (z i).im = 0) ↔ ∃ᶠ n in atTop, G (n+1) ≤ G n := by
  constructor
  · intro h
    obtain ⟨hm0,hm,hd⟩ := d.real_case h
    have hr := real_lower d.disk d.summable h hm0 hm hd
    exact ((decrease hr he).mono fun _ hn => hn.le).frequently
  · intro h
    by_contra! hn
    obtain ⟨i,hi⟩ := hn
    have hb : 0 < b := lt_of_le_of_ne d.nonneg (by
      intro heq
      have hh := d.bound i
      rw [← heq] at hh
      nlinarith [sq_pos_of_ne_zero hi])
    have hr := off_line_increase d.disk d.bound hb d.attained d.mirror d.summable he
    obtain ⟨n,h1,h2⟩ := (h.and_eventually hr).exists
    exact h2.not_ge h1

end FieldTarget.CylinderThesis.PairGap
