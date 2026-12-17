import LiuAveragePowers
import LiuAverageCancellation

/-! Determine the exact strength of using the rectangle continuation
for arbitrarily small positive δ. This concerns the analytic input
to the proof, not a converse to the prime estimate. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology LiuPrime DirichletCharacter

theorem small_delta : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/16 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)] with δ h
  exact ⟨h.1,h.2.le⟩

theorem inside_eventually {s : ℂ} (hs : 1/2 < s.re) (hu : s.re ≤ 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), s-1 ∈ rectangle (depth δ) δ (height δ) := by
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 5*δ/2 < s.re - 1/2 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt
      (by fun_prop : Continuous (fun δ : ℝ => 5*δ/2)) continuous_const).mem_nhds
        (by dsimp; linarith))
  have h2 : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), |s.im| * δ < 1000000 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt
      (by fun_prop : Continuous (fun δ : ℝ => |s.im| * δ)) continuous_const).mem_nhds
        (by norm_num))
  filter_upwards [small_delta,h1,h2] with δ hδ ha hb
  have hh : |s.im| ≤ height δ := (le_div_iff₀ hδ.1).mpr hb.le
  rw [rectangle,Complex.mem_reProdIm,Complex.sub_re,Complex.one_re,Complex.sub_im,
    Complex.one_im,sub_zero,depth]
  exact ⟨⟨by linarith,by linarith [hδ.1]⟩,abs_le.mp hh⟩

theorem inside_half {δ : ℝ} (hd : 0 < δ) {z : ℂ}
    (hz : z ∈ rectangle (depth δ) δ (height δ)) : 1/2 < (1+z).re := by
  have h : -(depth δ) ≤ z.re := hz.1.1
  rw [Complex.add_re,Complex.one_re]
  unfold depth at h
  linarith

theorem half_plane_iff {f : ℂ → ℂ} (h : ∀ s : ℂ, 1 < s.re → f s ≠ 0) :
    (∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ z ∈ rectangle (depth δ) δ (height δ), f (1+z) ≠ 0) ↔
    ∀ s : ℂ, 1/2 < s.re → f s ≠ 0 := by
  constructor
  · intro he s hs
    rcases lt_or_ge 1 s.re with hu|hu
    · exact h s hu
    obtain ⟨δ,hδ,hz⟩ := (he.and_eventually (inside_eventually hs hu)).exists
    simpa using hδ (s-1) hz
  · intro he
    exact (small_delta.mono fun _ hδ z hz => he _ (inside_half hδ.1 hz)).frequently

theorem pole_half_iff : (∀ s : ℂ, 1/2 < s.re → poleRemoved s ≠ 0) ↔ RiemannHypothesis := by
  constructor
  · intro h s hs htriv h1
    have h0 : s ≠ 0 := by intro e; simp [e,riemannZeta_zero] at hs
    have hΓ : Complex.Gammaℝ s ≠ 0 := by
      intro hγ
      obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hγ
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ n =>
        apply htriv
        exact ⟨n,by simpa [neg_mul] using hn⟩
    rcases lt_trichotomy s.re (1/2) with hl|he|hr
    · have hw : 1/2 < (1-s).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
      have hn : 1-s ≠ 0 := by intro he; norm_num [he] at hw
      have hne : 1-s ≠ 1 := by simpa using h0
      have hc : completedRiemannZeta s = 0 := by
        rw [riemannZeta_def_of_ne_zero h0,div_eq_zero_iff] at hs
        exact hs.resolve_right hΓ
      exfalso
      apply h _ hw
      rw [poleRemoved,Function.update_of_ne hne,riemannZeta_def_of_ne_zero hn,
        completedRiemannZeta_one_sub,hc,zero_div,mul_zero]
    · exact he
    · exfalso
      apply h _ hr
      rw [poleRemoved,Function.update_of_ne h1,hs,mul_zero]
  · intro h s hs
    by_cases h1 : s = 1
    · simp [h1,poleRemoved]
    rw [poleRemoved,Function.update_of_ne h1]
    refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
    intro hz
    have hn : ¬∃ n : ℕ, s = -2 * (n+1) := by
      rintro ⟨n,rfl⟩
      simp at hs
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact hs.ne' (h s hz hn h1)

theorem rational_rectangles_iff :
    (∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), extendsOn rational (depth δ) δ (height δ)) ↔
      RiemannHypothesis := by
  have hn (s : ℂ) (hs : 1 < s.re) : poleRemoved s ≠ 0 := by
    simpa using pole_right (z:=s-1) (by simp [hs])
  rw [← pole_half_iff,← half_plane_iff hn]
  constructor
  · intro h
    apply (h.and_eventually small_delta).mono
    rintro δ ⟨he,hd,hδ⟩
    exact (rational_rect_iff (mesh_width hd hδ).2.2.1 hd
      (by unfold height; positivity)).mp he
  · intro h
    apply (h.and_eventually small_delta).mono
    rintro δ ⟨he,hd,_⟩
    exact rational_extends hd he

theorem rational_field_rectangles_iff : rectangles ℚ ↔ RiemannHypothesis := by
  rw [rectangles,degree_one_ink ℚ (by simp)]
  exact rational_rectangles_iff

theorem all_rectangles_imply_rh
    (h : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], rectangles K) :
    RiemannHypothesis := rational_field_rectangles_iff.mp (h ℚ)

theorem twist23_rectangles_iff :
    (∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      extendsOn (twist quadraticFactor sign23) (depth δ) δ (height δ)) ↔
    RiemannHypothesis ∧ ∀ s : ℂ, 1/2 < s.re → LFunction chi23 s ≠ 0 := by
  rw [← rational_rectangles_iff]
  constructor
  · intro h
    have he := h.and_eventually small_delta
    refine ⟨he.mono ?_, (half_plane_iff (f:=LFunction chi23)
      (fun s hs => LFunction_ne_zero_of_one_le_re chi23 (Or.inl chi23_ne_one) hs.le)).mp
      (he.mono ?_)⟩
    · rintro δ ⟨he,hd,hδ⟩
      have hz := (rectangle23_iff (mesh_width hd hδ).2.2.1 hd (by unfold height; positivity)).mp he
      exact rational_extends hd (fun z h => (hz z h).1)
    · rintro δ ⟨he,hd,hδ⟩ z h
      have hz := (rectangle23_iff (mesh_width hd hδ).2.2.1 hd (by unfold height; positivity)).mp he
      exact (hz z h).2
  · rintro ⟨h,hl⟩
    apply (h.and_eventually small_delta).mono
    rintro δ ⟨hr,hd,_⟩
    exact twist_extends quadraticFactor sign23_character chi23_ne_one hd hr
      (fun z hz => hl _ (inside_half hd hz))

/-- This is about the original coefficient including the untreated higher
powers. No ambiguity about the finitely many exceptional primes remains. -/
theorem base23_rectangles_iff :
    rectangles Base23 ↔ RiemannHypothesis ∧
      ∀ s : ℂ, 1/2 < s.re → LFunction chi23 s ≠ 0 := by
  rw [← twist23_rectangles_iff,rectangles]
  have h (δ : ℝ) (hd : 0 < δ) :
      extendsOn (combined Base23) (depth δ) δ (height δ) ↔
      extendsOn (twist quadraticFactor sign23) (depth δ) δ (height δ) :=
    extends_iff_large_primes (combined_bounds Base23)
      (twist_bounds quadraticFactor_abs sign23_abs) prime23 (by unfold depth; linarith) hd
  constructor
  · intro ht
    exact (ht.and_eventually small_delta).mono fun δ hδ => (h δ hδ.2.1).mp hδ.1
  · intro ht
    exact (ht.and_eventually small_delta).mono fun δ hδ => (h δ hδ.2.1).mpr hδ.1

/-- At each finite height the desired full condition would allow every
positive width below 1/2. The known fixed-height strip gives some width. -/
theorem widths_iff : rectangles ℚ ↔ ∀ H : ℝ, 0 < H →
    ∀ r : ℝ, 0 < r → r < 1/2 → extendsOn rational r r H := by
  rw [rational_field_rectangles_iff,← pole_half_iff]
  constructor
  · intro hn H _ r hr hr'
    apply rational_extends hr
    intro z hz
    apply hn
    rw [Complex.add_re,Complex.one_re]
    linarith [show -r ≤ z.re from hz.1.1]
  · intro h s hs
    rcases lt_or_ge 1 s.re with hu|hu
    · simpa using pole_right (z:=s-1) (by simp [hu])
    let r := (1-s.re+1/2)/2
    have hr : 0 < r := by unfold r; linarith
    have hr' : r < 1/2 := by unfold r; linarith
    have hH : 0 < |s.im| + 1 := by positivity
    have hz : s-1 ∈ rectangle r r (|s.im| + 1) := by
      rw [rectangle,Complex.mem_reProdIm,Complex.sub_re,Complex.one_re,Complex.sub_im,
        Complex.one_im,sub_zero]
      exact ⟨⟨by unfold r; linarith,by linarith⟩,abs_le.mp (by linarith)⟩
    simpa using (rational_rect_iff hr hr hH).mp (h _ hH r hr hr') (s-1) hz

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.rational_field_rectangles_iff
#print axioms FieldTarget.LiuAverage.all_rectangles_imply_rh
#print axioms FieldTarget.LiuAverage.twist23_rectangles_iff
#print axioms FieldTarget.LiuAverage.base23_rectangles_iff
#print axioms FieldTarget.LiuAverage.widths_iff
