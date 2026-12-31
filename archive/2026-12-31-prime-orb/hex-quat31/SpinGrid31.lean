import UnitGrid31
import PiPaint
import TwinPaint

/-! Two independently observed shifts and the existing winding paints. -/
noncomputable section
namespace SuperZeta.SpinGrid31
open Filter MellinRootPeeling MellinFilter31 RawHankel31 QuartetShiftContinuation
open scoped Topology ComplexConjugate Quaternion
open Complex (I)

def pair (a : ℝ) (s : ℂ) := (Complex.exp s, Complex.exp (s * (a:ℂ)))
def tag (a : ℝ) (k : ℤ) := Complex.exp (k * (2 * Real.pi * I) * (a:ℂ))

theorem shift_tag (a : ℝ) (s : ℂ) (k : ℤ) :
    (pair a (s + k * (2 * Real.pi * I))).2 = (pair a s).2 * tag a k := by
  simp [pair,tag,add_mul,Complex.exp_add]

theorem pi_tag (k : ℤ) : tag (1 / Real.pi) k = OrbAudit.PiPaint.paint k := by
  unfold tag OrbAudit.PiPaint.paint
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem e_tag (k : ℤ) :
    tag (1 / OrbTwin.E) k = Complex.exp ((OrbTwin.beta:ℂ)*I) ^ k := by
  rw [tag, ← Complex.exp_intCast_mul]
  congr 1
  unfold OrbTwin.beta
  push_cast
  ring

theorem pi_inj : Function.Injective (tag (1 / Real.pi)) := by
  intro k j h
  rw [pi_tag,pi_tag] at h
  exact OrbAudit.PiPaint.injective h

theorem e_inj : Function.Injective (tag (1 / OrbTwin.E)) := by
  intro k j h
  rw [e_tag,e_tag] at h
  exact OrbTwin.e_distinct h

theorem unique_rate {a : ℝ} (ha : Function.Injective (tag a)) :
    Function.Injective (pair a) := by
  intro s t h
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Prod.fst h)
  rw [hk] at h
  have he := congrArg Prod.snd h
  rw [shift_tag] at he
  have hz : (pair a t).2 ≠ 0 := Complex.exp_ne_zero _
  have ht : tag a k = tag a 0 := by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [tag]
  have h0 := ha ht
  simpa [h0] using hk

def reading (n : ℕ) (a : ℝ) (N : ℕ) :=
  (response n 1 N 1, response n 1 N a)

theorem measured (n : ℕ) (a : ℝ) :
    Tendsto (reading n a) atTop (𝓝 (pair a (shiftRate n))) := by
  have f : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((raw_limit n (show (0:ℝ) < 1 by norm_num) 1).comp f).prodMk_nhds
    ((raw_limit n (show (0:ℝ) < 1 by norm_num) a).comp f)
  unfold reading
  simpa only [Function.comp_def,node,Complex.ofReal_one,mul_one,pair] using h

theorem identifies (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) (s : ℂ)
    (hs : Tendsto (reading n a) atTop (𝓝 (pair a s))) :
    Complex.exp (s / (-2*I)) = upper n := by
  have he := unique_rate ha (tendsto_nhds_unique hs (measured n a))
  have hn : upper n ≠ 0 := by
    intro h
    have hp := upper_re_pos n
    simp [h] at hp
  rw [he,shiftRate,mul_div_cancel_left₀ _ (show -2*I ≠ 0 by simp),Complex.exp_log hn]

theorem rate_im_neg (n : ℕ) : (shiftRate n).im < 0 := by
  have hs := MellinCylinderRotation.recovered_radius_strip n
  rw [recover_from_mellin_alone] at hs
  have h : 1 < ‖upper n‖ := by
    apply lt_of_lt_of_le _ hs.1
    nlinarith [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have hl := Real.log_pos h
  simp [shiftRate,Complex.mul_im,Complex.mul_re,Complex.log_re]
  exact hl

theorem handed (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) :
    (pair a (shiftRate n)).1.im ≠ 0 ∨ (pair a (shiftRate n)).2.im ≠ 0 := by
  by_contra! h
  have hc : pair a (conj (shiftRate n)) = pair a (shiftRate n) := by
    apply Prod.ext
    · exact (Complex.exp_conj _).trans (Complex.conj_eq_iff_im.mpr h.1)
    · change Complex.exp (conj (shiftRate n) * (a:ℂ)) = _
      rw [← Complex.conj_ofReal a, ← map_mul, Complex.exp_conj]
      exact Complex.conj_eq_iff_im.mpr h.2
  exact (rate_im_neg n).ne (Complex.conj_eq_iff_im.mp (unique_rate ha hc))

theorem asymmetry (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) :
    ∀ᶠ N in atTop, (reading n a N).1.im ≠ 0 ∨ (reading n a N).2.im ≠ 0 := by
  rcases handed n ha with h|h
  · filter_upwards [(Complex.continuous_im.continuousAt.tendsto.comp
        (measured n a).fst_nhds).eventually_ne h] with N hn
    exact Or.inl hn
  · filter_upwards [(Complex.continuous_im.continuousAt.tendsto.comp
        (measured n a).snd_nhds).eventually_ne h] with N hn
    exact Or.inr hn

theorem both_clocks (n : ℕ) :
    ∀ᶠ N in atTop, (reading n (1/Real.pi) N).1.im ≠ 0 ∨
      ((reading n (1/Real.pi) N).2.im ≠ 0 ∧ (reading n (1/OrbTwin.E) N).2.im ≠ 0) := by
  filter_upwards [asymmetry n pi_inj, asymmetry n e_inj] with N hp he
  exact hp.elim Or.inl (fun p => he.elim Or.inl (fun e => Or.inr ⟨p,e⟩))

/- Multiplication puts the second response on the j axis. -/
def painted (p : ℂ × ℂ) : ℍ[ℝ] :=
  (⟨p.1.re,p.1.im,0,0⟩ : ℍ[ℝ]) * ⟨p.2.re,0,p.2.im,0⟩

def odd (p : ℂ × ℂ) := (p.1.im*p.2.re, p.1.re*p.2.im)

theorem odd_eq (p : ℂ × ℂ) :
    ((painted p).imI,(painted p).imJ) = odd p := by
  simp [painted,odd]

lemma odd_sq (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : odd (x,y) = (0,0)) : (x*x).im = 0 ∧ (y*y).im = 0 := by
  simp only [odd,Prod.mk.injEq,mul_eq_zero] at h
  simp only [Complex.mul_im]
  rcases h with ⟨ha|ha,hb|hb⟩
  · exact (hx (Complex.ext hb ha)).elim
  · simp [ha,hb]
  · simp [ha,hb]
  · exact (hy (Complex.ext ha hb)).elim

theorem oriented {a : ℝ} (ha : Function.Injective (tag a)) (s : ℂ) (hs : s.im ≠ 0) :
    odd (pair a s) ≠ (0,0) := by
  intro h
  obtain ⟨h₁,h₂⟩ := odd_sq _ _ (Complex.exp_ne_zero s)
      (Complex.exp_ne_zero (s * (a:ℂ))) h
  rw [← Complex.exp_add] at h₁
  rw [← Complex.exp_add, ← add_mul] at h₂
  have hc : pair a (conj (s+s)) = pair a (s+s) := by
    apply Prod.ext
    · exact (Complex.exp_conj _).trans (Complex.conj_eq_iff_im.mpr h₁)
    · change Complex.exp (conj (s+s) * (a:ℂ)) = _
      rw [← Complex.conj_ofReal a, ← map_mul, Complex.exp_conj]
      exact Complex.conj_eq_iff_im.mpr h₂
  have hzero := Complex.conj_eq_iff_im.mp (unique_rate ha hc)
  rw [Complex.add_im] at hzero
  exact hs (by linarith)

theorem measured_paint (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) :
    ∀ᶠ N in atTop, ((painted (reading n a N)).imI,
      (painted (reading n a N)).imJ) ≠ (0,0) := by
  have hc : Continuous odd := by unfold odd; fun_prop
  simp only [odd_eq]
  exact (hc.continuousAt.tendsto.comp (measured n a)).eventually_ne
    (oriented ha (shiftRate n) (rate_im_neg n).ne)

theorem paint_clocks (n : ℕ) :
    ∀ᶠ N in atTop, odd (reading n (1/Real.pi) N) ≠ (0,0) ∧
      odd (reading n (1/OrbTwin.E) N) ≠ (0,0) := by
  simpa only [odd_eq] using (measured_paint n pi_inj).and (measured_paint n e_inj)

#print axioms pi_tag
#print axioms e_tag
#print axioms unique_rate
#print axioms identifies
#print axioms handed
#print axioms both_clocks
#print axioms oriented
#print axioms measured_paint
#print axioms paint_clocks
end SuperZeta.SpinGrid31
