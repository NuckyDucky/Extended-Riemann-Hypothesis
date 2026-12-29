import PrimeOrbWidthBudget29
import ChooseProbe

/-!
# Exact residue conditions for repeated Fejér rounding

Use the coefficient grid from AxisResidue, with its finite product identity.
A short *modular* relation is the only hypothesis for positivity of each
mode. The frequencies and the rounding use OrbKernel and OrbChoose. The
rescaling at the end follows AxisResidue.simultaneous.
-/
noncomputable section
namespace PrimeOrb.Grid
open Finset FieldTarget FieldTarget.AxisFejer FieldTarget.AxisResidue
open private FieldTarget.AxisResidue.product FieldTarget.AxisResidue.power from AxisResidue
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5400

variable {I J : Type} [Fintype I] [Fintype J]
variable {Q D m p L : ℕ}

theorem orthogonality (hl : 0 < L) (b : ℤ) :
    (∑ k : Fin L, turn ((b:ℝ) / L) ^ k.val) =
      if (L:ℤ) ∣ b then (L:ℂ) else 0 := by
  have h : (0:ℝ) < L := by exact_mod_cast hl
  split
  next hb =>
    obtain ⟨a,rfl⟩ := hb
    rw [Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ h.ne',turn_int]
    simp
  next hb =>
    have hn : turn ((b:ℝ) / L) ≠ 1 := by
      intro bad
      obtain ⟨a, ha⟩ := turn_one bad
      have e : b = a*(L:ℤ) := by exact_mod_cast (div_eq_iff h.ne').mp ha
      exact hb ⟨a,e.trans (mul_comm ..)⟩
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
    rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, ← FieldTarget.AxisResidue.power, mul_div_cancel₀ _ h.ne',
      turn_int,sub_self]

def Compatible (W : J → I → ℤ) (Y : I → ℤ) (Q D R : ℕ) : Prop :=
  ∀ f : I → ℤ, (∀ i, |f i| ≤ (R:ℤ)) →
    (∀ j, ((Q*D:ℕ):ℤ) ∣ ∑ i, f i * W j i) → (Q:ℤ) ∣ ∑ i, f i * Y i

theorem ready (W : J → I → ℤ) (Y : I → ℤ) (hq : 0 < Q) (hd : 0 < D)
    (h : Compatible W Y Q D ((2*p+1)*m)) :
    Kernel.Ready m p (angles W Y D (Q*D)) := by
  intro k hk
  rw [reading]
  simp only [Complex.ofReal_one,one_mul]
  rw [FieldTarget.AxisResidue.product]
  simp_rw [orthogonality (Nat.mul_pos hq hd), dvd_neg]
  by_cases e : ∀ j, ((Q*D:ℕ):ℤ) ∣ ∑ i, k i * W j i
  · obtain ⟨z,hz⟩ := h k hk e
    have eh : (D:ℝ)*((∑ i, k i * Y i : ℤ):ℝ) / (Q*D:ℕ) = z := by
      rw [hz]
      push_cast
      field_simp
    rw [eh,turn_int]
    simp only [ite_eq_left (e _),one_mul,prod_const,card_univ,← Nat.cast_pow]
    rw [Complex.natCast_re]
    positivity
  · push Not at e
    obtain ⟨j,hj⟩ := e
    rw [prod_eq_zero (mem_univ j) (ite_eq_right hj),mul_zero]
    simp

theorem round_grid (W : J → I → ℤ) (Y : I → ℤ) (hq : 0 < Q) (hd : 0 < D)
    (hc : Fintype.card I < 4^p) (ht : Compatible W Y Q D ((2*p+1)*Q^2)) :
    ∃ c : J → ℤ, (∀ j, 0 ≤ c j ∧ c j < (Q:ℤ)*D) ∧ ∀ i, ∃ z : ℤ,
      |(Y i : ℝ) - (∑ j, (D:ℝ)⁻¹ * ((c j * W j i : ℤ) : ℝ)) - Q * (z : ℝ)| ≤
        (Q:ℝ)⁻¹ := by
  let : NeZero (Q*D) := ⟨(Nat.mul_pos hq hd).ne'⟩
  obtain ⟨c,h⟩ := Kernel.choose (ready W Y hq hd (m := Q^2) (p := p) ht)
    (by positivity) hc
  refine ⟨fun j => ((c j).val:ℤ), fun j => ⟨by positivity, by dsimp; exact_mod_cast (c j).isLt⟩,
    fun i => ?_⟩
  let z := round (angles W Y D (Q*D) i c)
  have hz := h i
  rw [Nat.cast_pow] at hz
  refine ⟨z, ?_⟩
  have eq : (Y i : ℝ) - (∑ j, (D:ℝ)⁻¹ *
      ((((c j).val:ℤ) * W j i : ℤ) : ℝ)) - Q * (z:ℝ) =
        Q * (angles W Y D (Q*D) i c - (z:ℝ)) := by
    rw [← mul_sum, angles]
    push_cast
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < (Q:ℝ))]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ Q)).trans_eq (by field_simp)

omit [Fintype J] in
/-- The actual column sums suffice to rule out wrapping in the hypotheses.
No bound is needed on Y. -/
theorem of_exact {R : ℕ} (W : J → I → ℤ) (Y : I → ℤ)
    (small : ∀ j, (R:ℤ) * (∑ i, |W j i|) < ((Q*D:ℕ):ℤ))
    (test : ∀ f : I → ℤ, (∀ i, |f i| ≤ (R : ℤ)) →
      (∀ j, ∑ i, f i * W j i = 0) → ∑ i, f i * Y i = 0) :
    Compatible W Y Q D R := by
  intro f hf kill
  suffices ∀ j, ∑ i, f i * W j i = 0 by
    rw [test f hf this]
    exact dvd_zero _
  intro j
  have low : |∑ i, f i * W j i| < ((Q*D:ℕ):ℤ) := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs ..)
    refine lt_of_le_of_lt ?_ (small j)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)
  obtain ⟨b,e⟩ := kill j
  by_cases hz : b = 0
  · simp [e,hz]
  rw [e,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at low
  exact False.elim (low.not_ge (le_mul_of_one_le_right (Int.natCast_nonneg _)
    (Int.one_le_abs hz)))

/-- At width w a mask of radius (4w+3)Q² suffices for the dyadic grid.
Parameter a gives a power bound on the factor 4w+3 alone. -/
theorem dyadic (A w a : ℕ) (ha : 4*w+3 < 2^(a*w))
    (card : Fintype.card I = 2 ^ (4*w))
    (W : J → I → ℤ) (Y : I → ℤ) (hB : ∀ j i, |W j i| ≤ 2 ^ (2*w))
    (test : ∀ f : I → ℤ, (∀ i, |f i| ≤ 2 ^ ((2*A+a)*w)) →
      (∀ j, ∑ i, f i * W j i = 0) → ∑ i, f i * Y i = 0) :
    ∃ c : J → ℤ, (∀ j, |c j| ≤ 2 ^ ((2*A+(6+a))*w)) ∧ ∀ i, ∃ z : ℤ,
      |(Y i : ℝ) - (∑ j, (2:ℝ) ^ (-(((A+(6+a))*w : ℕ):ℤ)) *
        ((c j * W j i : ℤ) : ℝ)) - 2 ^ (A*w) * (z : ℝ)| ≤ ((2:ℝ) ^ (A*w))⁻¹ := by
  let Q := (2:ℕ)^(A*w)
  let p := 2*w+1
  let D := (2:ℕ)^((A+(6+a))*w)
  have count : Fintype.card I < 4^p := by
    rw [card,show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold p; omega)
  have short : (2*p+1)*Q^2 < 2^((2*A+a)*w) := by
    unfold p Q
    rw [show 2*(2*w+1)+1=4*w+3 by omega,← pow_mul,
      show (2*A+a)*w = a*w + A*w*2 by ring,pow_add]
    exact Nat.mul_lt_mul_of_pos_right ha (by positivity)
  have size (j : J) : (((2*p+1)*Q^2:ℕ):ℤ) * (∑ i, |W j i|) < ((Q*D:ℕ):ℤ) := by
    have g : ∑ i, |W j i| ≤ (2:ℤ)^(4*w) * 2^(2*w) := by
      simpa only [sum_const,card_univ,nsmul_eq_mul,card,Nat.cast_pow,Nat.cast_ofNat]
        using sum_le_sum (s := univ) (fun i _ => hB j i)
    have big : ((Q*D:ℕ):ℤ) = 2^((2*A+a)*w) * (2^(4*w) * 2^(2*w)) := by
      unfold Q D
      push_cast
      rw [← pow_add,← pow_add,← pow_add]
      congr 1
      ring
    rw [big]
    exact (mul_le_mul_of_nonneg_left g (Int.natCast_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (by exact_mod_cast short) (by positivity))
  obtain ⟨c,hc,h⟩ := round_grid W Y (show 0 < Q by unfold Q; positivity)
    (show 0 < D by unfold D; positivity) count (of_exact W Y size fun f hf =>
      test f (fun i => (hf i).trans (by exact_mod_cast short.le)))
  refine ⟨c, fun j => ?_, fun i => ?_⟩
  · rw [abs_of_nonneg (hc j).1,
      show (2*A+(6+a))*w = A*w+(A+(6+a))*w by ring,pow_add]
    simpa only [D,Q,Nat.cast_pow,Nat.cast_ofNat] using (hc j).2.le
  · simpa only [Q,D,Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zpow_natCast] using h i

theorem narrow {w : ℕ} (h : 5 ≤ w) : 4*w+3 < 2^(1*w) := by
  rw [one_mul]
  induction w,h using Nat.le_induction with
  | base => decide
  | succ w h ih => rw [pow_succ]; omega

theorem all_widths {w : ℕ} (h : 0 < w) : 4*w+3 < 2^(3*w) := by
  induction w,h using Nat.le_induction with
  | base => decide
  | succ w h ih => rw [Nat.mul_succ 3,pow_add]; omega

end PrimeOrb.Grid
end

#print axioms PrimeOrb.Grid.ready
#print axioms PrimeOrb.Grid.round_grid
#print axioms PrimeOrb.Grid.of_exact
#print axioms PrimeOrb.Grid.dyadic
