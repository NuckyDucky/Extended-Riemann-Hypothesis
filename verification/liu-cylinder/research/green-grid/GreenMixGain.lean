import GreenMixEdge

noncomputable section
namespace GreenMix
open Complex Filter Deduction
open scoped Topology

theorem amplify {d e σ γ : ℝ} {η b c : ℂ} {F : ℂ → ℂ}
    (hd : 0 < d) (he : d < e)
    (h1 : Tendsto (fun k : ℕ => (d:ℂ)^(k+1) * cf F (σ:ℂ) k) atTop (𝓝 b))
    (h2 : Tendsto (fun k : ℕ => (d:ℂ)^(k+1) * cf F ((σ:ℂ)+γ*I) k) atTop (𝓝 c))
    (hpos : 0 < b.re + (η*c).re) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M < e^n * read F σ γ η n := by
  have lim : Tendsto (fun n : ℕ => d^(n+1) * read F σ γ η n)
      atTop (𝓝 (b.re + (η*c).re)) := by
    convert (Complex.continuous_re.continuousAt.tendsto.comp h1).add
      (Complex.continuous_re.continuousAt.tendsto.comp (h2.const_mul η)) using 1
    funext n
    simp only [Function.comp_apply,read,← ofReal_pow,mul_re,mul_im,ofReal_re,ofReal_im]
    ring
  have he' := hd.trans he
  have hh : Tendsto (fun n : ℕ => (d/e)^n * (d*M)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd.le he'.le)
      ((div_lt_one he').mpr he)).mul_const (d*M)
  filter_upwards [hh.eventually_lt lim hpos] with n hn
  have hp : 0 < d^(n+1)/e^n := by positivity
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [show d^(n+1)/e^n*M = (d/e)^n * (d*M) by rw [pow_succ,div_pow]; ring,
    ← mul_assoc (d^(n+1)/e^n),div_mul_cancel₀ _ (pow_ne_zero _ he'.ne')]
  exact hn

def band (σ : ℝ) (z : ℂ) : Set ℂ :=
  {p | (p ∈ Metric.closedBall (σ:ℂ) (σ-z.re) ∨
    p ∈ Metric.closedBall ((σ:ℂ) + z.im * I) (σ-z.re)) ∧
    p.im ≠ 0 ∧ z.re < p.re}

theorem band_finite {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hp : PoleData g Φ Z)
    (σ : ℝ) {z : ℂ} (hz : 0 < z.re) : (Z ∩ band σ z).Finite := by
  have h1 := landau_finite hp.iso (z := (σ:ℂ)) (r := σ-z.re) (by simp; linarith)
  have h2 := landau_finite hp.iso (z := (σ:ℂ)+z.im*I) (r := σ-z.re) (by simp; linarith)
  exact (h1.union h2).subset fun _ h => h.2.1.imp (fun a => ⟨h.1,a⟩) (fun a => ⟨h.1,a⟩)

theorem dominant {g : ℝ → ℝ} {Φ A : ℂ → ℂ} {Z : Set ℂ} {σ θ : ℝ}
    {z η c : ℂ} (hp : PoleData g Φ Z) (hs : 2 < σ) (hz : 0 < z.re)
    (hz' : z.re < 1) (ht : θ < z.re) (hzZ : z ∈ Z) (hc : Part Φ z c)
    (ha : Delay A) (kill : ∀ p ∈ Z ∩ band σ z, A p = 0)
    (hη : z.im = 0 → η = 0) (hη' : z.im ≠ 0 → 0 < (η * (A z * c)).re)
    (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M < (σ-θ)^n * read (fun s => A s * Φ s) σ z.im η n := by
  obtain ⟨x,hx,hxs,hxZ,hmax⟩ := cap hp hs hz hz'
  let d := σ-x
  have hd : 0 < d := sub_pos.mpr hxs
  have hd' : d < σ := sub_lt_self _ (hz.trans_le hx)
  have hle : d ≤ σ-z.re := sub_le_sub_left hx σ
  let y : ℂ := (σ:ℂ) + z.im*I
  have hy : y.re = σ := by simp [y]
  have hy' : y.im = z.im := by simp [y]
  have hk (w : ℂ) (hw : w = (σ:ℂ) ∨ w = y) (p : ℂ) (hpz : p ∈ Z)
      (hpd : p ∈ Metric.closedBall w d) (hne : p ≠ w - (d:ℂ)) : A p = 0 := by
    have hs' : w.re = σ := hw.elim (fun h => by rw [h];rfl) (fun h => by rw [h,hy])
    have hxp : x < p.re := by
      have hh := left_edge hpd hne
      rw [hs'] at hh
      unfold d at hh
      linarith
    have hi : p.im ≠ 0 := fun hi => hxp.not_ge (hmax p hpz hi)
    refine kill p ⟨hpz,?_,hi,hx.trans_lt hxp⟩
    have h := Metric.closedBall_subset_closedBall hle hpd
    rcases hw with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨b,hb,hb0,hb'⟩ := real_part hp ha (hz.trans_le hx)
  have heq : (σ:ℂ) - (d:ℂ) = (x:ℂ) := by unfold d; push_cast; ring
  have hreal := coeff_limit hp ha (z := (σ:ℂ)) hs hd hd' (hk _ (Or.inl rfl)) (c := b)
    (by rw [heq]; exact hb)
  have hgain : d < σ-θ := sub_lt_sub_left (ht.trans_le hx) _
  have hmod {c : ℂ} := coeff_limit (c := c) hp ha (z := y) (by rwa [hy]) hd (by rwa [hy]) (hk _ (Or.inr rfl))
  by_cases hi : z.im = 0
  · have hbb : 0 < b.re := by
      apply hb'
      rcases hx.eq_or_lt with h|h
      · rwa [show (x:ℂ) = z by apply Complex.ext <;> simp [hi,h]]
      · exact hxZ h
    have hyy : y = (σ:ℂ) := by simp [y,hi]
    refine amplify hd hgain hreal (hmod (c := b) (by rw [hyy,heq];exact hb)) ?_ M
    simpa [hη hi] using hbb
  rcases hx.eq_or_lt with h|h
  · have he : y - (d:ℂ) = z := by
      apply Complex.ext
      · rw [sub_re,hy,ofReal_re]; unfold d; linarith
      · simp [hy']
    refine amplify hd hgain hreal (hmod (c := A z * c) (by rw [he]; exact hc.mult (ha.entire.analyticAt _))) ?_ M
    exact add_pos_of_nonneg_of_pos hb0 (hη' hi)
  · have hq : (y - (d:ℂ)).re = x := by rw [sub_re,hy,ofReal_re]; unfold d; ring
    have hkill : y - (d:ℂ) ∈ Z → A (y - (d:ℂ)) = 0 := by
      intro hZ
      refine kill _ ⟨hZ,Or.inr ?_,by simpa [hy'] using hi,by rwa [hq]⟩
      change y - (d:ℂ) ∈ Metric.closedBall y _
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,sub_sub_cancel,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hd]
      exact hle
    have hh := removed hp ha (by rw [hq]; exact hz.trans h) hkill
    refine amplify hd hgain hreal (hmod hh) ?_ M
    simpa using hb' (hxZ h)

#print axioms dominant
end GreenMix
