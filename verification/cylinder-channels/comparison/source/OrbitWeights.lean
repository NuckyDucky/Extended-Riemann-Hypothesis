import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime weights in a finite window

After removing the least label `p`, all remaining labels are at least
`p+1`. The difference of reciprocal bounds at these two endpoints
pays for the square of the removed weight.
-/
namespace FieldTarget.OrbitWeights
open Finset

theorem point {L U b : ℝ} {p : Nat.Primes} (hL : 0 < L) (hU : Real.log U ≤ b)
    (hb : 0 < b) (hp : L ≤ p.val ∧ p.val ≤ U) :
    Real.log p.val / p.val ≤ b / L :=
  div_le_div₀ hb.le ((Real.log_le_log (hL.trans_le hp.1) hp.2).trans hU) hL hp.1

private theorem step {x b : ℝ} (hx : 1 ≤ x) :
    (b / x)^2 + 2 * b^2 / (x+1) ≤ 2 * b^2 / x := by
  have hx0 := zero_lt_one.trans_le hx
  have h : 1 / x^2 + 2 / (x+1) ≤ 2 / x := by
    field_simp
    linarith only [hx]
  calc
    _ = b^2 * (1 / x^2 + 2 / (x+1)) := by rw [div_pow]; ring
    _ ≤ b^2 * (2 / x) := mul_le_mul_of_nonneg_left h (sq_nonneg b)
    _ = _ := by ring

theorem tail {P : Finset Nat.Primes} {L U b : ℝ} {w : Nat.Primes → ℝ}
    (hL : 0 < L) (hU : Real.log U ≤ b) (hb : 0 < b)
    (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ Real.log p.val / p.val)
    (hP : ∀ p ∈ P, L ≤ p.val ∧ p.val ≤ U) :
    ∑ p ∈ P, (w p)^2 ≤ 2 * b^2 / L := by
  induction P using Finset.strongInductionOn generalizing L with | _ P ih
  rcases P.eq_empty_or_nonempty with h | h
  · subst P
    rw [sum_empty]
    positivity
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image (fun p => p.val) h
  obtain ⟨hlo,hhi⟩ := hP p hp
  have hp0 := hL.trans_le hlo
  have hp1 : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hrest : ∑ r ∈ P.erase p, (w r)^2 ≤ 2 * b^2 / ((p.val : ℝ)+1) := by
    refine ih _ (erase_ssubset hp) (L := (p.val : ℝ)+1) (by positivity) ?_
    intro r hr
    obtain ⟨hne,hr'⟩ := mem_erase.mp hr
    have hlt : p.val < r.val := (hmin r hr').lt_of_ne
      (fun he => hne (Nat.Primes.coe_nat_injective he.symm))
    exact ⟨by exact_mod_cast hlt, (hP r hr').2⟩
  have hwp := (hw' p).trans (point (p := p) hp0 hU hb ⟨le_rfl,hhi⟩)
  rw [← add_sum_erase P _ hp]
  exact (add_le_add (pow_le_pow_left₀ (hw p) hwp 2) hrest).trans
    ((step (b := b) hp1).trans (div_le_div_of_nonneg_left (by positivity) hL hlo))

end FieldTarget.OrbitWeights

#print axioms FieldTarget.OrbitWeights.point
#print axioms FieldTarget.OrbitWeights.tail
