import CylinderRankComplete

/-! One choice of real centre, made before selecting cells, gives a
one-sided error below one for the whole weighted sum. The fixed starting
threshold U ≥ 4 removes the single even prime from every subset. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset Newton DyadicPrimeWindow
open scoped Classical

def topIndex (V : ℝ) := 2 * ⌈Real.exp V⌉₊
def loadAll (U V : ℝ) := ∑ p ∈ primes V, kernel (cells U V) U V p

theorem topIndex_pos (V : ℝ) : 0 < topIndex V := by
  unfold topIndex; positivity

theorem below_top {V : ℝ} {p : Nat.Primes} (hp : p ∈ primes V) : p.val ≤ topIndex V := by
  have h := mem_through.mp hp
  unfold topIndex
  omega

theorem opposite {V : ℝ} {p : Nat.Primes} (hp : p ∈ primes V) (ho : Odd p.val) :
    Odd (topIndex V - p.val) := by
  obtain ⟨k,hk⟩ := ho
  have h := below_top hp
  unfold topIndex at *
  exact ⟨⌈Real.exp V⌉₊-k-1,by omega⟩

theorem odd_or_zero {U V : ℝ} (hu : 4 ≤ U) {S : Finset ℕ} (hs : S ⊆ cells U V)
    (p : Nat.Primes) : Odd p.val ∨ kernel S U V p = 0 := by
  rcases le_or_gt p.val 2 with h|h
  · exact Or.inr (no_prefix hs (M:=2) (by push_cast; linarith) h)
  exact Or.inl (p.property.odd_iff.mpr h)

theorem load_nonneg (U V : ℝ) : 0 ≤ loadAll U V :=
  sum_nonneg fun p _ => kernel_nonneg _ _ _ p

theorem load_le {S : Finset ℕ} {U V : ℝ} (hs : S ⊆ cells U V) :
    (∑ p ∈ primes V, kernel S U V p) ≤ loadAll U V := by
  refine sum_le_sum fun p _ => ?_
  unfold kernel
  refine sum_le_sum_of_subset_of_nonneg hs fun m _ _ => mul_nonneg (cellWidth_nonneg _ _ _) ?_
  unfold pulse
  split
  · exact logp_pos p
  · exact le_rfl

variable (L : Type) [Field L] [NumberField L]

def focus (t : ℕ) (U V : ℝ) :=
  2 + Real.log ((1 + spread L t (topIndex V)) * (1 + loadAll U V)) / separation (topIndex V)

theorem focus_ge (t : ℕ) (U V : ℝ) : 2 ≤ focus L t U V := by
  have h := spread_nonneg L t (topIndex V)
  have h' := load_nonneg U V
  refine le_add_of_nonneg_right (div_nonneg (Real.log_nonneg ?_)
    (separation_pos (topIndex_pos V)).le)
  nlinarith only [h,h',mul_nonneg h h']

theorem width_small {t : ℕ} (ht : 0 < t) (U : ℝ) {V : ℝ} {p : Nat.Primes}
    (hp : p ∈ primes V) (ho : Odd p.val) :
    width L (focus L t U V) t (topIndex V) p ≤ (1 + loadAll U V)⁻¹ := by
  have h := spread_nonneg L t (topIndex V)
  have h' := load_nonneg U V
  refine (width_le L (focus_ge L t U V) ht (below_top hp) (opposite hp ho)).trans ?_
  have hh : -(focus L t U V-2)*separation (topIndex V) =
      -Real.log ((1 + spread L t (topIndex V)) * (1 + loadAll U V)) := by
    rw [focus,add_sub_cancel_left,neg_mul,div_mul_cancel₀ _
      (separation_pos (topIndex_pos V)).ne']
  rw [hh,Real.exp_neg,Real.exp_log (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact (spread_le L t (below_top hp)).trans (by
    rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]; linarith)

def target (S : Finset ℕ) (U V : ℝ) :=
  ∑ p ∈ primes V, (singles L p:ℝ) * kernel S U V p

def lower (t : ℕ) (S : Finset ℕ) (U V : ℝ) :=
  ∑ p ∈ primes V, estimate L (focus L t U V) t (topIndex V) p * kernel S U V p

theorem subset_error {t : ℕ} (ht : 0 < t) {U V : ℝ} (hu : 4 ≤ U)
    {S : Finset ℕ} (hs : S ⊆ cells U V) :
    0 ≤ target L S U V - lower L t S U V ∧ target L S U V - lower L t S U V < 1 := by
  have ha : 1 < focus L t U V := by linarith [focus_ge L t U V]
  have hi (p : Nat.Primes) (hp : p ∈ primes V) :
      let q := ((singles L p:ℝ) - estimate L (focus L t U V) t (topIndex V) p) * kernel S U V p
      0 ≤ q ∧ q ≤ (1+loadAll U V)⁻¹ * kernel S U V p := by
    dsimp only
    rcases odd_or_zero hu hs p with ho|hz
    · obtain ⟨hl,hh⟩ := prime_bracket L ha ht (below_top hp) (opposite hp ho)
      have hw := width_small L ht U hp ho
      unfold width at hw
      exact ⟨mul_nonneg (sub_nonneg.mpr hl) (kernel_nonneg _ _ _ _),
        mul_le_mul_of_nonneg_right (by linarith only [hh,hw]) (kernel_nonneg _ _ _ _)⟩
    · simp [hz]
  rw [target,lower,← sum_sub_distrib]
  simp only [← sub_mul]
  refine ⟨sum_nonneg fun p hp => (hi p hp).1,?_⟩
  have hc := load_nonneg U V
  refine lt_of_le_of_lt (sum_le_sum fun p hp => (hi p hp).2) ?_
  rw [← mul_sum,inv_mul_lt_iff₀ (by positivity)]
  linarith only [load_le hs]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms width_small
#print axioms subset_error
