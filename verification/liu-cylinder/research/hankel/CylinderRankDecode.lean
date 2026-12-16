import CylinderRankSqueeze

/-! One explicit real centre works simultaneously for all primes
through the chosen cutoff. Only Newton moments at two real centres enter
the resulting exact integer recovery. This is exact real arithmetic. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

def spread (t W : ℕ) := ∑ p ∈ through W, |width L 2 t W p|

def chosen (t W : ℕ) : ℝ :=
  2 + Real.log (1 + spread L t W) / separation W

theorem spread_nonneg (t W : ℕ) : 0 ≤ spread L t W :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem spread_le (t : ℕ) {W : ℕ} {p : Nat.Primes} (hp : p.val ≤ W) :
    width L 2 t W p ≤ spread L t W := by
  exact (le_abs_self _).trans
    (single_le_sum (f:=fun q => |width L 2 t W q|) (fun _ _ => abs_nonneg _) (mem_through.mpr hp))

theorem chosen_ge (t : ℕ) {W : ℕ} (hw : 0 < W) : 2 ≤ chosen L t W := by
  have hs := spread_nonneg L t W
  exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by linarith))
    (separation_pos hw).le)

theorem width_lt_one {t W : ℕ} (ht : 0 < t)
    {p : Nat.Primes} (hp : p.val ≤ W) (ho : Odd (W-p.val)) {a : ℝ} (ha : chosen L t W ≤ a) :
    width L a t W p < 1 := by
  have hw := p.property.pos.trans_le hp
  have hs := spread_nonneg L t W
  have hsep := separation_pos hw
  have hgap : -(a-2)*separation W ≤ -Real.log (1 + spread L t W) := by
    have hh := (div_le_iff₀ hsep).mp (show Real.log (1 + spread L t W) / separation W ≤
      a - 2 from by unfold chosen at ha; linarith)
    linarith only [hh]
  calc
    _ ≤ _ := width_le L ((chosen_ge L t hw).trans ha) ht hp ho
    _ ≤ Real.exp (-(a-2)*separation W) * spread L t W :=
      mul_le_mul_of_nonneg_left (spread_le L t hp) (Real.exp_pos _).le
    _ ≤ Real.exp (-Real.log (1 + spread L t W)) * spread L t W :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hgap) hs
    _ < 1 := by
      rw [Real.exp_neg,Real.exp_log (by positivity),inv_mul_lt_iff₀ (by positivity)]
      linarith

theorem simultaneous {t W : ℕ} (ht : 0 < t) {a : ℝ} (ha : chosen L t W ≤ a) :
    ∀ p ∈ through W, Odd (W-p.val) →
      estimate L a t W p ≤ singles L p ∧
      (singles L p : ℝ) ≤ estimate L a t (W+1) p ∧
      estimate L a t (W+1) p < (singles L p:ℝ)+1 ∧
      ⌊estimate L a t (W+1) p⌋₊ = singles L p := by
  intro p h ho
  have hp := mem_through.mp h
  have h₂ := (chosen_ge L t (p.property.pos.trans_le hp)).trans ha
  obtain ⟨hl,hu⟩ := prime_bracket L (by linarith : 1 < a) ht hp ho
  have hd := width_lt_one L ht hp ho ha
  unfold width at hd
  have hx : estimate L a t (W+1) p < (singles L p:ℝ)+1 := by linarith
  exact ⟨hl,hu,hx,(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hu)).mpr ⟨hu,hx⟩⟩

/-- Either W or W+1 gives the lower reading. Its successor gives the upper. -/
def lowerIndex (W : ℕ) (p : Nat.Primes) := if Odd (W-p.val) then W else W+1

theorem lowerIndex_spec {W : ℕ} {p : Nat.Primes} (hp : p.val ≤ W) :
    p.val ≤ lowerIndex W p ∧ Odd (lowerIndex W p - p.val) := by
  unfold lowerIndex
  split
  · next h => exact ⟨hp,h⟩
  · next h =>
    have he := (Nat.even_or_odd (W-p.val)).resolve_right h
    rw [show W+1-p.val = W-p.val+1 by omega]
    exact ⟨by omega,he.add_one⟩

def shared (t W : ℕ) := max (chosen L t W) (chosen L t (W+1))

def decoded (t W : ℕ) (p : Nat.Primes) : ℕ :=
  ⌊estimate L (shared L t W) t (lowerIndex W p + 1) p⌋₊

theorem decode_singles {t W : ℕ} (ht : 0 < t) {p : Nat.Primes} (hp : p.val ≤ W) :
    decoded L t W p = singles L p := by
  obtain ⟨h,h'⟩ := lowerIndex_spec hp
  have ha : chosen L t (lowerIndex W p) ≤ shared L t W := by
    unfold lowerIndex shared
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact (simultaneous L ht ha p (mem_through.mpr h) h').2.2.2

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms width_lt_one
#print axioms simultaneous
#print axioms decode_singles
