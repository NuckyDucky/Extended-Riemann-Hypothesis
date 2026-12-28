import ResidualCopies

/-! ## Finite probabilities and rounding the label multiplicities

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S : Type} [Fintype S] {R : ℕ}

def laws (S : Type) [Fintype S] : Set (S → ℝ) :=
  {w | (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1}

def mass (A : Set S) (w : S → ℝ) : ℝ := ∑ s ∈ Finset.univ.filter (· ∈ A), w s

lemma one {w : S → ℝ} (h : w ∈ laws S) (s : S) : w s ≤ 1 :=
  (Finset.single_le_sum (f:=w) (fun i _ => h.1 i) (Finset.mem_univ s)).trans_eq h.2

lemma mass_ge {w : S → ℝ} (h : w ∈ laws S) {s : S} {A : Set S} (hs : s ∈ A) :
    w s ≤ mass A w :=
  Finset.single_le_sum (f:=w) (fun i _ => h.1 i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s,hs⟩)

theorem largest [Finite E] [Nonempty E] {w : S → ℝ} (h : w ∈ laws S)
    (g : E → Y) {z : E → S} (hz : Function.Surjective z) :
    ∃ e, (1:ℝ) ≤ Fintype.card S * mass (block g z e) w ∧
      ∀ u, mass (block g z u) w ≤ mass (block g z e) w := by
  let := Fintype.ofFinite E
  obtain ⟨e,_,he⟩ := Finset.univ.exists_max_image (fun e => mass (block g z e) w)
    Finset.univ_nonempty
  refine ⟨e,?_,fun u => he u (Finset.mem_univ _)⟩
  calc
    _ = ∑ s, w s := h.2.symm
    _ ≤ ∑ _ : S, mass (block g z e) w := by
      apply Finset.sum_le_sum
      intro s _
      obtain ⟨u,rfl⟩ := hz s
      exact (mass_ge h (mem _ _ _)).trans (he u (Finset.mem_univ _))
    _ = _ := by simp

def copies (R : ℕ) (w : S → ℝ) (s : S) := ⌊R * w s⌋₊ + 1

theorem copies_bounds {w : S → ℝ} (h : w ∈ laws S) (R : ℕ) :
    (∀ s, 0 < copies R w s) ∧ (∀ s, copies R w s ≤ R+1) ∧
    (R:ℝ) ≤ ∑ s, (copies R w s : ℝ) ∧
    ∀ A : Set S, (∑ s ∈ Finset.univ.filter (· ∈ A), (copies R w s : ℝ)) ≤
      R * mass A w + Fintype.card S := by
  refine ⟨fun s => Nat.succ_pos _,fun s => Nat.succ_le_succ ?_,?_,?_⟩
  · apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (one h s)
  · calc
      _ = ∑ s, R * w s := by rw [← Finset.mul_sum,h.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun s _ => by
        simpa [copies] using (Nat.lt_floor_add_one (R * w s)).le
  · intro A
    let D := Finset.univ.filter (· ∈ A)
    calc
      _ ≤ ∑ s ∈ D, (R * w s + 1) := Finset.sum_le_sum fun s _ => by
        simpa [copies] using add_le_add_left
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg R) (h.1 s))) (1:ℝ)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
        exact add_le_add le_rfl (Nat.cast_le.mpr (Finset.card_le_univ _))

#print axioms one
#print axioms mass_ge
#print axioms largest
#print axioms copies_bounds
end OrbArithmetic.Residual
