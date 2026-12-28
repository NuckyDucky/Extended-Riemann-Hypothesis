import ResidualPlan

/-! ## Fractional lower bound for arbitrary hidden or overlapping classes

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

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}
variable [Fintype S] {g : E → Y} {z : E → S} {D : ℝ}

theorem Plan.slice [Fintype E] (h : Plan z g u f M) (i : I) (t : T) (e : E) :
    Nat.card (cell u f i t ∩ block g z e : Set S) ≤
      if u (z e) = i then min (largestCell u f i) M else 0 := by
  by_cases hi : u (z e) = i
  · rw [ite_eq_left hi]
    apply le_min
    · exact (Nat.card_le_card_of_injective
        (Set.inclusion (show cell u f i t ∩ block g z e ⊆ cell u f i t from Set.inter_subset_left))
        (Set.inclusion_injective _)).trans (cell_le ..)
    have bound : Nat.card (Set.range h.send) ≤ M := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
    apply le_trans _ bound
    apply local_count
    exact fun x y hx hy hg hc => h.finish x y hg (hx.2.trans hy.2.symm) hc
  · rw [ite_eq_right hi]
    have empty : cell u f i t ∩ block g z e = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨hs,x,hx,rfl⟩
      exact hi ((h.kept e x hx.symm).trans hs.1)
    simp [empty]

variable [Nonempty S] [Fintype E]

theorem Plan.row (h : Plan z g u f M) (hm : 0 < M) (hd : 0 ≤ D)
    (p : E → ℝ) (hp : p ∈ laws E)
    (lower : ∀ A : Set S, (Nat.card A:ℝ) ≤ D * ∑ e, p e * Nat.card (A ∩ block g z e : Set S))
    (i : I) : loadAt (largestCell u f i) M ≤ D * mass {e | u (z e) = i} p := by
  obtain ⟨t,ht⟩ := top_cell u f i
  let k := largestCell u f i
  by_cases hk : 0 < k
  · have hpos : 0 < (min k M : ℕ) := lt_min hk hm
    apply (div_le_iff₀ (by exact_mod_cast hpos : (0:ℝ) < (min k M : ℕ))).mpr
    calc
      (k:ℝ) = (Nat.card (cell u f i t):ℝ) := by rw [show k = _ from ht]
      _ ≤ _ := lower _
      _ ≤ D * mass {e | u (z e) = i} p * (min k M : ℕ) := by
        rw [mul_assoc,mass,Finset.sum_mul,Finset.sum_filter]
        apply mul_le_mul_of_nonneg_left _ hd
        refine Finset.sum_le_sum fun e _ => ?_
        have hs := h.slice i t e
        by_cases hi : u (z e) = i
        · rw [ite_eq_left hi] at hs
          rw [ite_eq_left (show e ∈ {e | u (z e) = i} from hi)]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (hp.1 e)
        · rw [ite_eq_right hi] at hs
          rw [ite_eq_right (show e ∉ {e | u (z e) = i} from hi),Nat.eq_zero_of_le_zero hs]
          simp
  · rw [show largestCell u f i = 0 from Nat.eq_zero_of_not_pos hk]
    simp only [loadAt,Nat.cast_zero,zero_div]
    exact mul_nonneg hd (Finset.sum_nonneg fun x _ => hp.1 x)

theorem Plan.bound [Fintype I] (h : Plan z g u f M) (hm : 0 < M) (hd : 0 ≤ D)
    (cov : Fractional (block g z) D) : fractional u f M ≤ D := by
  obtain ⟨p,hp,hp'⟩ := cov.expected
  calc
    _ ≤ ∑ i, D * mass {e | u (z e) = i} p := Finset.sum_le_sum fun i _ =>
        h.row hm hd p hp hp' i
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [mass,Set.mem_ofPred_eq,Finset.sum_filter]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq,hp.2]

#print axioms Plan.slice
#print axioms Plan.row
#print axioms Plan.bound
end OrbArithmetic.Residual
