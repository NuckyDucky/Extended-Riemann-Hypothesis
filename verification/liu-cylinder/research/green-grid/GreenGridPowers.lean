import GreenGridDecay

/-! A single exponent can serve several endpoint powers.
The exponent J is fixed independently of n, even for the limiting estimate. -/
noncomputable section
namespace GreenGrid
open Filter FieldTarget Finset GreenWordWeight
open scoped Topology

theorem progression (F : Type) [Field F] [NumberField F] {n r : ℕ}
    (hn : 0 < n) (hr : 1 ≤ r) :
    tail F n r = ∑ j ∈ Ico n (n^(r-1)),
      width (n*j) * max (centeredSplitPrimeCellScore F (n*j)) 0 := by
  have hpow : n^r = n * n^(r-1) := by rw [← pow_succ',Nat.sub_add_cancel hr]
  have he : (Ico (n^2) (n^r)).filter (fun i => i%n = 0) =
      (Ico n (n^(r-1))).image (fun j => n*j) := by
    ext i
    simp only [mem_filter,mem_Ico,mem_image,hpow,sq]
    constructor
    · rintro ⟨⟨hl,hu⟩,hd⟩
      obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hd
      subst i
      exact ⟨j,⟨le_of_mul_le_mul_left hl hn,lt_of_mul_lt_mul_left hu hn.le⟩,rfl⟩
    · rintro ⟨j,⟨hl,hu⟩,rfl⟩
      exact ⟨⟨Nat.mul_le_mul_left _ hl, Nat.mul_lt_mul_of_pos_left hu hn⟩,
        Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)⟩
  rw [tail,he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hn h)]

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {r J : ℕ}

/-- Pick the desired decay first. Only one pair of tests is used. -/
theorem rate_of_pair (hJ : 100000 ≤ J) (guards : Pair F J) (hr : 3 ≤ r)
    {p : ℝ} (hp : 0 ≤ p) (gap : 51*(r:ℝ) < (1-p)*(2*(J:ℝ)+100)) :
    Decay F r p := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  let ε := (1-p)/(r:ℝ)
  have he : ε < 1/2 := (div_lt_iff₀ hr0).mpr (by linarith)
  have hg : cutoff J < 1/2+ε := add_lt_add_right
    ((div_lt_div_iff₀ (by positivity : 0 < 2*(J:ℝ)+100) hr0).mpr gap) _
  have h := decay_of_pair hJ guards (by omega : 1 ≤ r) hg he
  rwa [show 1 - (r:ℝ)*ε = p by unfold ε; field_simp; ring] at h

theorem fixed_scale (guards : Pair F 100000) (hr : 3 ≤ r) (hu : r ≤ 3923) :
    Decay F r (1/10000) := by
  refine rate_of_pair (le_refl _) guards hr (by norm_num) ?_
  have : (r:ℝ) ≤ 3923 := by exact_mod_cast hu
  push_cast
  linarith

theorem half_rate (hr : 3 ≤ r) (guards : Pair F (max 100000 (51*r))) :
    Decay F r (1/2) := by
  refine rate_of_pair (le_max_left _ _) guards hr (by norm_num) ?_
  have h : 51*(r:ℝ) ≤ ((max 100000 (51*r) : ℕ):ℝ) := by
    exact_mod_cast (le_max_right 100000 (51*r))
  linarith

/-- Sparse J suffice, with the same two directions and no uniformity in n across r. -/
theorem budget_of_unbounded (unb : ∀ N : ℕ, ∃ J ≥ N, Pair F J) : TailBudget F := by
  intro r hr
  obtain ⟨J,hJ,h⟩ := unb (max 100000 (51*r))
  obtain ⟨ha,hb⟩ := max_le_iff.mp hJ
  refine ⟨1,(rate_of_pair ha h hr (p := 1/2) (by norm_num) ?_).one (by norm_num)⟩
  have : 51*(r:ℝ) ≤ J := by exact_mod_cast hb
  linarith

#print axioms progression
#print axioms rate_of_pair
#print axioms fixed_scale
#print axioms half_rate
#print axioms budget_of_unbounded
end GreenGrid
