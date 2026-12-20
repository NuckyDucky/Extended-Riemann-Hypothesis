import LiuSliceEdge
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
A signed derivative that commutes with the scale steps. If the
derivative is nonnegative, so is the step with matching exponent.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Set

def Flow (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → HasDerivAt f ((g x + a * f x) / x) x

def Pos (f : ℝ → ℝ) : Prop := ∀ x, 0 < x → 0 ≤ f x

variable {a q : ℝ} {f g : ℝ → ℝ}

theorem Flow.diff (h : Flow a f g) (hq : 0 < q) (b : ℝ) :
    Flow a (step q b f) (step q b g) := by
  intro x hx
  have ht := ((h _ (mul_pos hq hx)).comp x ((hasDerivAt_id' x).const_mul q)).sub
    ((h _ hx).const_mul b)
  apply ht.congr_deriv
  unfold step
  field_simp
  ring

theorem positive_mono (h : ∀ x, 0 < x → HasDerivAt f (g x) x) (hp : Pos g) :
    MonotoneOn f (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) _ _ (f' := g)
  · exact fun x hx => hp x (interior_subset hx)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).hasDerivWithinAt

theorem Flow.inv_step (h : Flow (-1) f g) (hq : 1 ≤ q) (hp : Pos g) :
    Pos (step q q⁻¹ f) := by
  have hm : MonotoneOn (fun x => x * f x) (Ioi 0) := by
    apply positive_mono _ hp
    intro x hx
    apply ((hasDerivAt_id' x).mul (h _ hx)).congr_deriv
    field_simp
    ring
  intro x hx
  have hq' := zero_lt_one.trans_le hq
  have hle : x ≤ q*x := le_mul_of_one_le_left hx.le hq
  have he : x * f x ≤ q*x * f (q*x) := hm hx (mul_pos hq' hx) hle
  unfold step
  apply sub_nonneg.mpr
  rw [inv_mul_le_iff₀ hq']
  apply le_of_mul_le_mul_left _ hx
  linarith only [he]

theorem Flow.pow_step {n : ℕ} (h : Flow n f g) (hq : 1 ≤ q) (hp : Pos g) :
    Pos (step q (q^n) f) := by
  have hm : MonotoneOn (fun x => f x / x^n) (Ioi 0) := by
    have hd (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun y => f y / y^n) (g x / (x * x^n)) x := by
      have ha : HasDerivAt (fun y : ℝ => y^n) (n * x^n / x) x := by
        apply ((hasDerivAt_id' x).pow n).congr_deriv
        cases n with
        | zero => simp
        | succ n => simp only [Nat.add_sub_cancel,pow_succ]; field_simp
      apply ((h x hx).div ha (pow_ne_zero _ hx.ne')).congr_deriv
      field_simp
      ring
    exact positive_mono hd (fun x hx => div_nonneg (hp x hx) (by positivity))
  intro x hx
  have hq' := zero_lt_one.trans_le hq
  have hle : x ≤ q*x := le_mul_of_one_le_left hx.le hq
  have he : f x / x^n ≤ f (q*x) / (q*x)^n := hm hx (mul_pos hq' hx) hle
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow] at he
  unfold step
  apply sub_nonneg.mpr
  apply le_of_mul_le_mul_right _ (pow_pos hx n)
  linarith only [he]

theorem Flow.glue {u v : ℝ → ℝ}
    (hu : u 1 = v 1)
    (hf : ∀ x, 0 < x → HasDerivAt u ((f x + a * u x) / x) x)
    (hg : ∀ x, 0 < x → HasDerivAt v ((g x + a * v x) / x) x)
    (hfg : f 1 = g 1) :
    Flow a (fun x => if x ≤ 1 then u x else v x) (fun x => if x ≤ 1 then f x else g x) := by
  intro x hx
  let F := fun y => if y ≤ 1 then u y else v y
  have hl (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :
      HasDerivWithinAt F ((f y + a * u y) / y) (Iic 1) y :=
    (hf _ hy).hasDerivWithinAt.congr_of_mem (fun _ ht => ite_eq_left ht) hy'
  have hr (y : ℝ) (hy : 0 < y) (hy' : 1 ≤ y) :
      HasDerivWithinAt F ((g y + a * v y) / y) (Ici 1) y := by
    refine (hg _ hy).hasDerivWithinAt.congr_of_mem ?_ hy'
    intro t ht
    unfold F
    rcases (show 1 ≤ t from ht).eq_or_lt with eq|lt
    · subst t; simp [hu]
    · exact ite_eq_right (not_le.mpr lt)
  rcases lt_trichotomy x 1 with h|h|h
  · simp only [ite_eq_left h.le]
    exact (hl x hx h.le).hasDerivAt (Iic_mem_nhds h)
  · subst x
    have hh := hr 1 zero_lt_one le_rfl
    rw [← hu,← hfg] at hh
    have he := (hl 1 zero_lt_one le_rfl).union hh
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at he
    simp only [le_refl, ite_true]
    exact he
  · simp only [ite_eq_right (not_le.mpr h)]
    exact (hr x hx h.le).hasDerivAt (Ici_mem_nhds h)

#print axioms Flow.diff
#print axioms Flow.inv_step
#print axioms Flow.pow_step
#print axioms Flow.glue
end Scott.Endpoint.Slice
