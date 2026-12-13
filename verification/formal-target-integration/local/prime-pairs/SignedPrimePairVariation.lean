import SignedPrimePairBlocks
import SignedPrimePairCount

/-! A sufficient estimate with one term per twice-square block. Only
positive increments of the signed Riesz contrast enter the budget. -/
namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset
open scoped Classical
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

def upStep (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (tauContrast f (k^2) - tauContrast f ((k-1)^2)) 0

def upwardVariation (f : ℕ → ℝ) (U V : ℝ) : ℝ :=
  ∑ k ∈ (cells U V).image blockIndex, 12*(k:ℝ)*upStep f k

def VariationBudget (f : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    upwardVariation f U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem square_mass_lower {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ 2 * intervalMass ((k-1)^2) (k^2) * (k:ℝ)^3 := by
  have hr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k:ℝ)-1 := by linarith
  have h2 : 0 < (k:ℝ) := by linarith
  unfold intervalMass
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg ((k:ℝ)-1)]

theorem block_kernel_bound {U V : ℝ} (hu : 0 ≤ U) {m : ℕ} (hm : m ∈ cells U V)
    (h8 : 8 ≤ m) :
    2*(Real.exp (-(1/2:ℝ)*clippedLogEndpoint U V m) -
      Real.exp (-(1/2:ℝ)*clippedLogEndpoint U V (m+1))) ≤
    2 * intervalMass ((blockIndex m-1)^2) ((blockIndex m)^2) := by
  let k := blockIndex m
  let l := clippedLogEndpoint U V m
  let r := clippedLogEndpoint U V (m+1)
  let a := Real.exp (-(1/2:ℝ)*l)
  let b := Real.exp (-(1/2:ℝ)*r)
  obtain ⟨hk,hs,_,_⟩ := block_bounds h8
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (show 0 < blockIndex m by omega)
  have hs' : (k:ℝ)^2 ≤ m := by exact_mod_cast hs
  obtain ⟨hm1,_,hl,hw⟩ := clip_bounds hu hm
  have he : (m:ℝ) ≤ Real.exp l := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hm1)).mp hl
  have ha : 0 < a := Real.exp_pos _
  have hak : a*k ≤ 1 := by
    have heq : a^2 = Real.exp (-l) := by
      unfold a
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have ht : (a*k)^2 ≤ 1 := by
      rw [mul_pow, heq, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact hs'.trans he
    nlinarith only [ht, sq_nonneg (a*(k:ℝ)-1)]
  have hwk : width U V m * (k:ℝ)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs' hw).trans (cell_width_times_index hu hm)
  have hdiff : 2*(a-b) ≤ a * width U V m := by
    have t := Real.add_one_le_exp (-(1/2:ℝ)*r - (-(1/2:ℝ)*l))
    rw [Real.exp_sub] at t
    have e := (le_div_iff₀ ha).mp t
    change (_ + 1) * a ≤ b at e
    change 2*(a-b) ≤ a * (r-l)
    linarith only [e]
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  refine le_trans ?_ (square_mass_lower hk)
  change 2*(a-b) * (k:ℝ)^3 ≤ 1
  calc
    _ ≤ a * width U V m * (k:ℝ)^3 := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = (a*k) * (width U V m * (k:ℝ)^2) := by ring
    _ ≤ 1 := (mul_le_mul hak hwk (mul_nonneg hw (sq_nonneg _)) zero_le_one).trans (by norm_num)

theorem block_card (U V : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ((cells U V).filter fun m => blockIndex m = k).card ≤ 6*k := by
  have sub : ((cells U V).filter fun m => blockIndex m = k) ⊆ Ico (2*k^2) (2*(k+1)^2) := by
    intro m hm
    have he := (mem_filter.mp hm).2
    have hl : (blockIndex m)^2 ≤ m/2 := Nat.sqrt_le' _
    have hr : m/2 < (blockIndex m + 1)^2 := Nat.lt_succ_sqrt' _
    rw [he] at hl hr
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Ico,show 2*(k+1)^2 = 2*k^2+4*k+2 by ring]
  omega

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem block_area_le_variation {U V : ℝ} (hu : 8 ≤ U) :
    positiveAreaCellSum (blockScore K L) (1/2) U V ≤ upwardVariation (primeMarks K L) U V := by
  let f := primeMarks K L
  have hu' : 0 ≤ U := by linarith
  have h8 (m : ℕ) (hm : m ∈ cells U V) : 8 ≤ m :=
    (Nat.le_floor (show ((8:ℕ):ℝ) ≤ Real.exp U by push_cast; linarith [Real.add_one_le_exp U])).trans
      (mem_Ico.mp hm).1
  refine le_trans (b := ∑ m ∈ cells U V, 2 * upStep f (blockIndex m)) ?_ ?_
  · refine sum_le_sum fun m hm => ?_
    let k := blockIndex m
    have hk : 2 ≤ k := (block_bounds (h8 m hm)).1
    have hI : 0 < intervalMass ((k-1)^2) (k^2) :=
      interval_mass_pos (pow_pos (by omega) _) (Nat.pow_lt_pow_left (by omega) (by decide))
    have hs : max (blockScore K L m) 0 * intervalMass ((k-1)^2) (k^2) ≤ upStep f k := by
      rcases le_total 0 (blockScore K L m) with h|h
      · rw [max_eq_left h, blockScore, ite_eq_left (h8 m hm), squareReading, blockMean,
          div_mul_cancel₀ _ hI.ne']
        exact le_max_left _ _
      · rw [max_eq_right h,zero_mul]
        exact le_max_right _ _
    have he := mul_le_mul_of_nonneg_left (block_kernel_bound hu' hm (h8 m hm))
      (le_max_right (blockScore K L m) 0)
    dsimp only [k] at hs
    linarith only [he,hs]
  · have hmap : ∀ m ∈ cells U V, blockIndex m ∈ (cells U V).image blockIndex :=
      fun _ hm => mem_image_of_mem _ hm
    rw [← sum_fiberwise_of_maps_to' hmap (fun k => 2 * upStep f k)]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    have hc := Nat.cast_le (α := ℝ) |>.mpr (block_card U V (block_bounds (h8 m hm)).1)
    push_cast at hc
    rw [sum_const,nsmul_eq_mul]
    have hp : 0 ≤ upStep f (blockIndex m) := le_max_right _ _
    change _ ≤ 12 * (blockIndex m:ℝ) * upStep f (blockIndex m)
    linarith only [mul_le_mul_of_nonneg_right hc hp]

theorem variation_to_block_area (h : VariationBudget (primeMarks K L)) :
    CofinalPositiveCellArea (blockScore K L) := by
  intro κ hk hk'
  obtain ⟨δ,hd,g⟩ := h κ hk hk'
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,he⟩ := g (max t 8)
  have hu := (le_max_right _ _).trans hU
  exact ⟨U,(le_max_left _ _).trans hU,by linarith,(block_area_le_variation K L hu).trans he⟩

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.square_mass_lower
#print axioms FieldTarget.PrimePairs.block_kernel_bound
#print axioms FieldTarget.PrimePairs.block_card
#print axioms FieldTarget.PrimePairs.block_area_le_variation
#print axioms FieldTarget.PrimePairs.variation_to_block_area
