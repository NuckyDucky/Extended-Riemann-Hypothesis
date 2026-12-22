import GreenMixDisc

/-! A possible real pole to the right is useful. Each field uses its own
radius, while the two centers and the delay multiplier are common. -/
noncomputable section
namespace GreenMix
open Complex Deduction Filter Set
open scoped Topology

theorem left_edge {p z : ℂ} {d : ℝ} (h : p ∈ Metric.closedBall z d)
    (hne : p ≠ z - (d:ℂ)) : z.re - d < p.re := by
  have hb : ‖z - p‖ ≤ d := by rwa [Metric.mem_closedBall,dist_comm,dist_eq_norm] at h
  have hh := (le_abs_self (z-p).re).trans ((abs_re_le_norm _).trans hb)
  rw [sub_re] at hh
  by_contra! hn
  have he : z.re - p.re = d := by linarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,he] at hs
  apply hne
  apply Complex.ext <;> simp only [sub_re,ofReal_re,sub_im,ofReal_im]
  · linarith
  · nlinarith [sq_nonneg (z.im-p.im)]

theorem cap {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hp : PoleData g Φ Z)
    {σ α : ℝ} (hs : 2 < σ) (ha : 0 < α) (ha' : α < 1) :
    ∃ x : ℝ, α ≤ x ∧ x < σ ∧ (α < x → (x:ℂ) ∈ Z) ∧
      ∀ p ∈ Z, p.im = 0 → p.re ≤ x := by
  let R := {p ∈ Z | p.im = 0 ∧ α ≤ p.re}
  have hr : R.Finite := by
    refine (landau_finite hp.iso (z := (σ:ℂ)) (r := σ-α) (by simp; linarith)).subset ?_
    rintro p ⟨hz,hi,hr⟩
    refine ⟨hz,?_⟩
    have he : p = (p.re:ℂ) := Complex.ext rfl (by simp [hi])
    have hlt := landau_pole_re_le hp p hz
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,he,← ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (show 0 < σ-p.re by linarith)]
    linarith
  obtain ⟨x,hx,hm⟩ := Set.exists_max_image (insert α (Complex.re '' R)) id
    ((hr.image _).insert _) (Set.insert_nonempty _ _)
  have hx' : α ≤ x := hm _ (mem_insert _ _)
  have hz : α < x → (x:ℂ) ∈ Z := by
    intro h
    rcases mem_insert_iff.mp hx with he|⟨p,hp,he⟩
    · exact (h.ne' he).elim
    have he' : (x:ℂ) = p := Complex.ext he.symm (by simp [hp.2.1])
    exact he'.symm ▸ hp.1
  refine ⟨x,hx',?_,hz,fun p h h0 => ?_⟩
  · rcases hx'.eq_or_lt with he|h
    · linarith
    · exact (landau_pole_re_le hp _ (hz h)).trans_lt hs
  · rcases le_total p.re α with he|he
    · exact he.trans hx'
    · exact hm _ (mem_insert_of_mem _ ⟨p,⟨h,h0,he⟩,rfl⟩)

theorem removed {g : ℝ → ℝ} {Φ A : ℂ → ℂ} {Z : Set ℂ} (hp : PoleData g Φ Z)
    (ha : Delay A) {p : ℂ} (hr : 0 < p.re) (hk : p ∈ Z → A p = 0) :
    Part (fun s => A s * Φ s) p 0 := by
  by_cases hh : p ∈ Z
  · obtain ⟨c,_,_,hc⟩ := hp.pole p hh
    have hm := Part.mult (Φ := Φ) (p := p) (c := c) hc (ha.entire.analyticAt p)
    rwa [hk hh,zero_mul] at hm
  · exact ordinary ((ha.entire.analyticAt p).mul (regular hp hr hh))

theorem real_part {g : ℝ → ℝ} {Φ A : ℂ → ℂ} {Z : Set ℂ} (hp : PoleData g Φ Z)
    (ha : Delay A) {x : ℝ} (hx : 0 < x) :
    ∃ b : ℂ, Part (fun s => A s * Φ s) x b ∧ 0 ≤ b.re ∧ ((x:ℂ) ∈ Z → 0 < b.re) := by
  by_cases h : (x:ℂ) ∈ Z
  · obtain ⟨c,_,hr,hc⟩ := hp.pole x h
    have hm := Part.mult (Φ := Φ) (p := (x:ℂ)) (c := c) hc (ha.entire.analyticAt _)
    obtain ⟨hh,h0⟩ := ha.positive (z := (x:ℂ)) rfl
    have hpos : 0 < (A x * c).re := by
      rw [mul_re,h0,zero_mul,sub_zero]
      exact mul_pos hh (hr rfl).1
    exact ⟨_,hm,hpos.le,fun _ => hpos⟩
  · exact ⟨0,removed hp ha (p := (x:ℂ)) hx (fun h' => (h h').elim),le_refl _,fun h' => (h h').elim⟩

#print axioms cap
#print axioms real_part
end GreenMix
