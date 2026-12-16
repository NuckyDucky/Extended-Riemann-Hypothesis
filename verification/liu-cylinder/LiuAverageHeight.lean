import LiuAverageStrip
import LiuAverageQuadratic

/-!
For each fixed multiplier, the signed quadratic field estimate holds
on the entire mesh with a single product, for all sufficiently small
positive δ. We compare this with the exact requested exponent.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open NumberField Real Filter Finset Topology LiuPrime
open scoped NumberField Classical

local instance : Algebra.IsQuadraticExtension ℚ Base23 :=
  ⟨discriminant23QuadraticSubfield_finrank⟩

theorem mass23_multiple {A : ℝ} (hA : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, support δ T i P →
      mass Base23 δ T i P ≤ 1/2 + C*exp (-(A*δ^2*T)) := by
  filter_upwards [twist_multiple sign23_character chi23_ne_one sign23_abs quadraticFactor_abs hA,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)] with δ h hd
  obtain ⟨C,hC,hh⟩ := h
  exact ⟨C/2,by positivity,mass_of_primes Base23 prime23 hd.2.le hh⟩

theorem rows23_multiple {A : ℝ} (hA : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, support δ T i P →
      ∀ n ≤ length T, meanRow 2 (productAt Base23 integer23 T) δ T i P n ≤
        1/2 + C*exp (-(A*δ^2*T)) := by
  filter_upwards [mass23_multiple hA,multiple_gap hA,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)] with δ h hg hd
  obtain ⟨C,hC,hh⟩ := h
  have hrows := rows_of_mass Base23 integer23 integer23_pos hd.1 hd.2.le hg.1 hg.2.1.le hh
  rw [show Module.finrank ℚ Base23 = 2 from discriminant23QuadraticSubfield_finrank] at hrows
  exact ⟨inflate C,by unfold inflate; positivity,hrows⟩

/-- A necessary height condition for this horizontal-edge inequality. -/
theorem height_needed {δ T H a γ : ℝ} (hd : 0 < δ) (hT : 0 < T) (ha : 0 < a)
    (hh : T*a + beta δ*T/2*a^2 - (beta δ*T/2-1)*H^2 ≤ -(γ*T)) :
    γ < beta δ/2*H^2 := by
  have hb : 0 < beta δ := by unfold beta; positivity
  apply (mul_lt_mul_iff_left₀ hT).mp
  linarith only [hh,sq_nonneg H,mul_pos hT ha,
    mul_pos (mul_pos hb hT) (sq_pos_of_pos ha)]

/-- With the requested exponent, δH cannot tend to zero for this estimate. -/
theorem target_height_needed {δ T H a : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hT : 0 < T) (ha : 0 < a) (hH : 0 < H)
    (hh : T*a + beta δ*T/2*a^2 - (beta δ*T/2-1)*H^2 ≤ -(rate δ*T)) :
    750000 < δ*H := by
  have h := height_needed hd hT ha hh
  unfold beta rate at h
  by_contra! h'
  have hsq := mul_le_mul_of_nonneg_left h' (mul_pos hd hH).le
  linarith only [h,h',hsq,hδ]

/-- For this edge estimate the largest shift costs an additional δr.
Exact when i/T = δT, with the exact loss shown for every allowed i. -/
theorem edge_loss (δ T r : ℝ) (i : ℕ) :
    -(T-(i:ℝ)/T)*r + beta δ*T/2*r^2 =
      -(((1-δ)*r-beta δ/2*r^2)*T) - (δ*T-(i:ℝ)/T)*r := by ring

/-- The last permitted integer shift detects the sharp left-edge
threshold even if only arbitrarily late heights are tested. -/
theorem depth_needed {δ r γ : ℝ} (hd : 0 < δ) (hr : 0 < r)
    (h : ∃ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      -(T-(i:ℝ)/T)*r + beta δ*T/2*r^2 ≤ -(γ*T)) :
    γ ≤ (1-δ)*r-beta δ/2*r^2 := by
  by_contra! hγ
  let gap := γ-((1-δ)*r-beta δ/2*r^2)
  have hg : 0 < gap := sub_pos.mpr hγ
  obtain ⟨T,hT,ht,hl⟩ := (h.and_eventually ((eventually_ge_atTop 1).and
    (eventually_ge_atTop (r/gap)))).exists
  have ht' : 0 < T := by linarith
  let i := ⌊δ*T*T⌋₊
  have hi : (i:ℝ)/T ≤ δ*T := (div_le_iff₀ ht').mpr (Nat.floor_le (by positivity))
  have hlast : δ*T-(i:ℝ)/T < 1 := by
    have h0 : δ*T*T < (i:ℝ)+1 := Nat.lt_floor_add_one _
    rw [sub_lt_comm,lt_div_iff₀ ht']
    linarith
  have h1 := hT i hi
  rw [edge_loss] at h1
  have h2 := (div_le_iff₀ hg).mp hl
  unfold gap at h2
  linarith only [h1,h2,mul_lt_mul_of_pos_right hlast hr]

/-- Exact rate test for the two edge inequalities on the actual discrete
mesh. This does not assert necessity for the signed arithmetic estimate. -/
theorem edges_iff {δ r H γ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hr : 0 < r) (hr' : r ≤ 1) :
    (∃ a : ℝ, 0 < a ∧ a ≤ r ∧ ∃ᶠ T : ℝ in atTop,
      ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      -(T-(i:ℝ)/T)*r + beta δ*T/2*r^2 ≤ -(γ*T) ∧
      (T-(i:ℝ)/T)*a + beta δ*T/2*a^2 - (beta δ*T/2-1)*H^2 ≤ -(γ*T)) ↔
      γ ≤ (1-δ)*r-beta δ/2*r^2 ∧ γ < beta δ/2*H^2 := by
  constructor
  · rintro ⟨a,ha,_,h⟩
    refine ⟨depth_needed hd hr (h.mono fun T hT i hi => (hT i hi).1),?_⟩
    obtain ⟨T,hT,ht⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
    have hx := (hT 0 (by simp; exact (mul_pos hd ht).le)).2
    simp only [Nat.cast_zero,zero_div,sub_zero] at hx
    exact height_needed hd ht ha hx
  · rintro ⟨hv,hh⟩
    let a := min r ((beta δ/2*H^2-γ)/2)
    have ha : 0 < a := lt_min hr (by linarith)
    have har : a ≤ r := min_le_left _ _
    have hah : γ+2*a ≤ beta δ/2*H^2 := by
      linarith [show a ≤ (beta δ/2*H^2-γ)/2 from min_le_right _ _]
    refine ⟨a,ha,har,Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*H^2/a)] with T ht hA
    have haT : 2*H^2 ≤ a*T := by rwa [mul_comm a,← div_le_iff₀ ha]
    intro i hi
    exact (strip_exponents hd hδ hr hr' ha (har.trans hr') ht haT hv hah hi).2

theorem height_threshold (δ H : ℝ) :
    rate δ < beta δ/2*H^2 ↔ 10^12*(1-6*δ) < (δ*H)^2 := by
  unfold rate beta
  constructor <;> intro h <;> linarith

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.rows23_multiple
#print axioms FieldTarget.LiuAverage.target_height_needed
#print axioms FieldTarget.LiuAverage.edges_iff
#print axioms FieldTarget.LiuAverage.height_threshold
