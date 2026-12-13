import OrbitDenseRound
import OrbitPacking

/-!
# Realizing regular scales with every positive exponent

The dilation band occupies a fixed positive fraction of the log window.
We pack unit log intervals between half of log b and log b. The constant
c depends only on J. Zero sample weights are used only to request the
geometric regular bands from the uniform rounding construction.
-/

namespace FieldTarget.OrbitRegular

open Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Every admissible dilation band is inhabited once b ≥ 2 and J ≥ 1. -/
theorem carrier {b J : ℕ} {c : ℝ} {H : Band}
    (hb : 2 ≤ b) (hJ : 1 ≤ J) (hc : 0 < c) (h : RegularH b (b ^ J) c H) :
    H.carrier.Nonempty := by
  have hm : 1 < b ^ J := one_lt_pow₀ (show 1 < b from hb) (by omega)
  have hlog := log_pos (show 1 < ((b ^ J : ℕ) : ℝ) by exact_mod_cast hm)
  have hcard : 0 < (H.card : ℝ) := (mul_pos hc hlog).trans_le h.le_card
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < H.intervals.card from Nat.cast_pos.mp hcard)
  exact ⟨i.1, H.interval_subset hi ⟨le_rfl, (H.lt i hi).le⟩⟩

/-- A single dilation constant works for every sufficiently large b. -/
theorem regular {q J : ℕ} (hq : 2 ≤ q) (hJ : 1 ≤ J) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∃ L core H,
      RegularL b (b ^ J) q L core ∧ RegularH b (b ^ J) c H ∧ H.carrier.Nonempty := by
  have hj : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hh : 0 < 1 / (J : ℝ) := by positivity
  obtain ⟨c,hc,pack⟩ := OrbitPacking.pack (half_pos hh) (half_lt_self hh)
    (L := 1) (ℓ := 1) zero_lt_one zero_lt_one
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by omega : J ≠ 0)))
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (1/c)),
    OrbitDenseRound.uniform hq hJ] with b hb hm h
  have hZ : 1 / (J : ℝ) * log ((b ^ J : ℕ) : ℝ) ≤ log b := by
    rw [Nat.cast_pow, log_pow, ← mul_assoc, div_mul_cancel₀ _ hj.ne', one_mul]
  obtain ⟨H,hH,_⟩ := pack b (b ^ J) _ (fun _ => True) (by omega) hm le_rfl hZ
    (fun t _ _ => ⟨t,le_rfl,le_rfl,fun _ _ => trivial⟩)
  have hw (p : Nat.Primes) : (0 : ℝ) ≤ log p.val / p.val :=
    div_nonneg (log_nonneg (by exact_mod_cast p.prop.pos)) (Nat.cast_nonneg _)
  obtain ⟨L,core,hL,_⟩ := h.2 (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ => 0) (fun _ => le_rfl) hw
  exact ⟨L, core, H, hL, hH, carrier hb hJ hc hH⟩

/-- Along the geometric sequence m = (q^n)^J is exactly q^(n*J). -/
theorem powers {q J : ℕ} (hq : 2 ≤ q) (hJ : 1 ≤ J) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, let b := q ^ n;
      ∃ L core H, RegularL b (b ^ J) q L core ∧ RegularH b (b ^ J) c H ∧ H.carrier.Nonempty := by
  obtain ⟨c,hc,h⟩ := regular hq hJ
  exact ⟨c,hc,(tendsto_pow_atTop_atTop_of_one_lt (show 1 < q from hq)).eventually h⟩

end FieldTarget.OrbitRegular

#print axioms FieldTarget.OrbitRegular.carrier
#print axioms FieldTarget.OrbitRegular.regular
#print axioms FieldTarget.OrbitRegular.powers
