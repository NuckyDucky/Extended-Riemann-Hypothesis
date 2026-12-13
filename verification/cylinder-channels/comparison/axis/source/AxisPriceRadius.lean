/-
Uses the definitions in OpenAI math, Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, and the support
factorization from Tensor/Tropical/Laws.lean.
-/
import AxisPriceBound
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Laws
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula

/-!
# Uniform comparison on variable integral arrays

After fixing the site set and growth rate, the same absolute error radius
works for every layout on those sites and every finite tensor dimension.
Either side of the comparison can supply the growth bound, independently
at each infinite place.
-/

namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Schanuel.TensorHeight
open Schanuel.Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis (ColdPrice)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price (archEu)
open Filter

variable {K X : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem local_arch [Fintype X] {v : X → K} {a : ℝ} (σ : K →+* ℂ)
    (h : archEu (.mk σ) v ≤ (2:ℝ) ^ a) : LocalBound (some σ) v a := by
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_le_iff] at h
  exact h.2

private theorem near_live [Fintype X] {v z : X → K} (hv : v ≠ 0)
    (hi : IntegralEntries v) {M : ℕ}
    (he : ∀ σ : K →+* ℂ, LocalBound (some σ) (v-z) (-2 * (M:ℝ) - 4)) : z ≠ 0 := by
  rintro rfl
  simp only [sub_zero] at he
  apply hv
  funext x
  apply exit_zero (fun t => t.elim 0 (fun _ => -1)) _ (hi x)
  · rw [tax_neg_iff]
    exact Finset.sum_neg (by simp) Finset.univ_nonempty
  · intro σ
    exact ((he σ).mono (b := -1) (by linarith [Nat.cast_nonneg (α:=ℝ) M])).entry x
  · exact DyadicBound.of_int (hi x)

/-- The comparison only needs a match of the two prices on live tensors. -/
def Matches (p : Price K Plane) (C : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {v : X → K}, v ≠ 0 →
    C.real L v = p (Raw.of L v).obj * Real.log 2

/-- A lower bound with a fixed radius and no tensor-power constraint. -/
def Radius (C : ColdPrice K) : Prop :=
  ∀ (S : Finset Plane) (D δ : ℝ), 0 < δ →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (v z : X → K),
        L.supp ⊆ S → v ≠ 0 → IntegralEntries v →
        (∀ w, archEu w (v-z) ≤ Real.exp (-A)) →
        (∀ w, min (archEu w v) (archEu w z) ≤ Real.exp (n * D)) →
        ↑(C.real L v - n * δ) < C.val L z

private lemma size [Fintype X] {v z : X → K} {n M d : ℕ} {D : ℝ}
    (hd : D ≤ d * Real.log 2) (hn : M + 5 ≤ n)
    (h : ∀ w, min (archEu w v) (archEu w z) ≤ Real.exp (n * D))
    (he : ∀ σ : K →+* ℂ, LocalBound (some σ) (v-z) (-2 * (M:ℝ) - 4)) :
    ∀ σ : K →+* ℂ, LocalBound (some σ) z (((n * (d+1) : ℕ) : ℝ) - M - 4) := by
  intro σ
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have b : Real.exp (n * D) ≤ (2:ℝ) ^ ((n:ℝ) * d) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd nn]
  have room : (n:ℝ) * d + 1 ≤ ((n * (d+1) : ℕ) : ℝ) - M - 4 := by
    push_cast
    have hn' : (M:ℝ) + 5 ≤ n := by exact_mod_cast hn
    linarith only [hn']
  rcases min_le_iff.mp ((h (.mk σ)).trans b) with small | small
  · have k : -2 * (M:ℝ) - 4 ≤ (n:ℝ) * d :=
      le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) M]) (by positivity : (0:ℝ) ≤ (n:ℝ) * d)
    have u := (local_arch σ small).add ((he σ).neg.mono k)
    rw [← sub_eq_add_neg, sub_sub_cancel] at u
    exact u.mono room
  · exact (local_arch σ small).mono (by linarith only [room])

theorem radius [Laws] {p : Price K Plane} {C : ColdPrice K}
    (metric : p.d = dist) (hom : Homog p) (pairs : Pairs p) (eq : Matches p C) :
    Radius C := by
  intro S D δ hδ
  obtain ⟨I, _, _, s, f, _, back⟩ := Tropical.finite_sites _ S.finite_toSet
  let w := (p.pull s).width id
  have hw : 0 ≤ w := (p.pull s).width_nonneg _
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d, hd⟩ := exists_nat_gt (D / Real.log 2)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ((d:ℝ) + 2) * w * Real.log 2 / δ)
  have m : (0:ℝ) < M := (by positivity : (0:ℝ) ≤
    2 * ((d:ℝ) + 2) * w * Real.log 2 / δ).trans_lt hM
  have room := (div_lt_iff₀ hδ).mp hM
  refine ⟨(2 * (M:ℝ) + 4) * Real.log 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (M+5)] with n hn X _ L v z hL hv hi small bound
  let := Fintype.ofFinite X
  let R := L.map f
  have mapL : R.map s = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g := id) (fun x hx => back x (hL hx))).trans L.map_id
  have he (σ : K →+* ℂ) : LocalBound (some σ) (v-z) (-2 * (M:ℝ) - 4) := by
    refine local_arch σ ((small (.mk σ)).trans_eq ?_)
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have nz := near_live hv hi he
  have est := finite_pair (L := R) metric hom pairs s hv hi (Nat.cast_pos.mp m)
    he (size ((div_lt_iff₀ lg).mp hd).le hn bound he)
  have e (u : X → K) : p.pull s (Raw.of R u).obj = p (Raw.of L u).obj := by
    rw [← mapL]
    rfl
  rw [e, e] at est
  have mn : (M:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [C.val_eq_real _ nz, WithBot.coe_lt_coe, eq _ hv, eq _ nz]
  apply lt_of_mul_lt_mul_left _ m.le
  have upper := mul_le_mul_of_nonneg_right est lg.le
  push_cast at upper
  unfold w at *
  linarith only [upper, mul_lt_mul_of_pos_left room np,
    mul_le_mul_of_nonneg_right mn (mul_nonneg hw lg.le)]

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.Matches
#print axioms FieldTarget.AxisPrice.Radius
#print axioms FieldTarget.AxisPrice.radius
