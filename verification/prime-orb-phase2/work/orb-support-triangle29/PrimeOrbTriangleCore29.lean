import PrimeOrbTriangleRank29

/-!
# Necessary structure of a failed family

Deleting one column from a least-size failure gives an integer witness which
sees precisely that column and the target. At w+2 columns the shorter tests
from the triangular construction give a rigidity law.
-/
noncomputable section
namespace PrimeOrb.Triangle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1500000
variable {w r C D : ℕ}

def pairing (f g : Quad w → ℤ) := ∑ x, f x * g x

def masks (C : ℕ) (t : Fin r → Term w) (j : Fin r) (f : Quad w → ℤ) : Prop :=
  (∀ x, |f x| ≤ 2^(C*w)) ∧ ∀ i, i ≠ j → pairing f (read (t i)) = 0

def detects (C : ℕ) (t : Fin r → Term w) (j : Fin r) (f : Quad w → ℤ) : Prop :=
  masks C t j f ∧ pairing f target ≠ 0 ∧ pairing f (read (t j)) ≠ 0

theorem erase {A : ℕ} (t : Fin (r+1) → Term w) (j : Fin (r+1))
    (h : Separates A (fun i => t (j.succAbove i))) (le : A ≤ C)
    (bad : ¬ Separates C t) : ∃ f, detects A t j f := by
  obtain ⟨f,hf,kill,ne⟩ := h
  have off (i : Fin (r+1)) (hi : i ≠ j) : pairing f (read (t i)) = 0 := by
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hi
    exact kill a
  refine ⟨f,⟨hf,off⟩,ne,fun zero => bad (larger (C := A) ⟨f,hf,fun i => ?_,ne⟩ le)⟩
  by_cases h : i = j
  · subst i
    exact zero
  · exact off i h

/-- The same minimal list is expensive at every ordinary scale and
in the quotient by every sufficiently light set of columns. -/
theorem core (hw : 3 ≤ w) (hc : 69 ≤ C) (bad : ¬ Tests C D w) :
    ∃ r, ∃ t : Fin r → Term w, r ≤ 2^(w/D) ∧ (∀ j, Binary (t j)) ∧
      ¬ Separates C t ∧ Rectangle.Dense C t ∧
      (∀ L : Finset (Fin r), 24*(∑ i ∈ L, Rectangle.size (t i)) ≤ 2^w →
        w+2 ≤ residual t L) ∧ (∀ j, ∃ f, detects C t j f) := by
  let P (n : ℕ) := ∃ t : Fin n → Term w, n ≤ 2^(w/D) ∧ (∀ j, Binary (t j)) ∧ ¬ Separates C t
  have ex : ∃ n, P n := by
    unfold Tests at bad
    push Not at bad
    exact bad
  let n := Nat.find ex
  obtain ⟨t,hr,ht,fail⟩ := (show P n from Nat.find_spec ex)
  refine ⟨n,t,hr,ht,fail,?_,?_,?_⟩
  · intro s hs
    by_contra! h
    exact fail (Rectangle.scale_power (by omega) hs t ht (by omega) h)
  · intro L hL
    by_contra! h
    exact fail (larger (mod_light hw t ht L hL (by omega)) hc)
  · have minimal : ∀ m, m < n → ¬ P m := fun m hm => Nat.find_min ex hm
    suffices step : ∀ {k} (u : Fin k → Term w), k ≤ 2^(w/D) →
        (∀ j, Binary (u j)) → ¬ Separates C u → (∀ m, m < k → ¬ P m) →
        ∀ j, ∃ f, detects C u j f from step t hr ht fail minimal
    rintro (_|k) u size valid miss least j
    · exact Fin.elim0 j
    · refine erase u j ?_ le_rfl miss
      by_contra e
      exact least k (by omega) ⟨fun i => u (j.succAbove i),by omega,fun i => valid _,e⟩

theorem cost (z : Term w) (hz : Binary z) {f : Quad w → ℤ}
    (hf : ∀ x, |f x| ≤ 2^(33*w)) : |pairing f (read z)| ≤ 2^(39*w) := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Quad w, (2:ℤ)^(33*w) * 2^(2*w) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul (hf x) (CylinderTest.read_bound z hz x) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,card_quad,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        ← pow_add,← pow_add,show 4*w+(33*w+2*w) = 39*w by omega]

/-- Equality of every two-by-two minor for short masks omitting the same
column. This version does not need division or a nonzero response. -/
theorem rigid (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (bad : ¬ Separates 73 t) (j : Fin r) {f g : Quad w → ℤ}
    (hf : masks 33 t j f) (hg : masks 33 t j g) :
    pairing f (read (t j)) * pairing g target = pairing g (read (t j)) * pairing f target := by
  let A := pairing f (read (t j))
  let B := pairing g (read (t j))
  let m := fun x => A*g x - B*f x
  have eq (u : Quad w → ℤ) : pairing m u = A * pairing g u - B * pairing f u := by
    simp only [pairing,m,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
  by_contra ne
  apply bad
  refine ⟨m,fun x => ?_,fun i => ?_,?_⟩
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (cost (t j) (ht j) hf.1) (hg.1 x) (abs_nonneg _) (by positivity))
      (mul_le_mul (cost (t j) (ht j) hg.1) (hf.1 x) (abs_nonneg _) (by positivity))).trans ?_
    rw [← two_mul,← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by decide) (by omega)
  · change pairing m _ = 0
    rw [eq]
    by_cases h : i = j
    · subst i
      exact sub_eq_zero.mpr (mul_comm A B)
    · rw [hf.2 i h,hg.2 i h,mul_zero,mul_zero,sub_zero]
  · change pairing m target ≠ 0
    rw [eq]
    exact sub_ne_zero.mpr ne

/-- Every omitted column has one fixed, nonzero ratio on all short masks
which kill the others, including those chosen by different cut orders. -/
theorem forced_ratio (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ j, Binary (t j))
    (bad : ¬ Separates 73 t) (j : Fin (w+2)) :
    ∃ f, detects 33 t j f ∧ ∀ g, masks 33 t j g →
      pairing f (read (t j)) * pairing g target = pairing g (read (t j)) * pairing f target := by
  obtain ⟨f,hf⟩ := erase (r := w+1) t j
    (one_more hw _ (fun i => ht (j.succAbove i))) (by decide) bad
  exact ⟨f,hf,fun _ hg => rigid (by omega) t ht bad j hf.1 hg⟩

end PrimeOrb.Triangle
end
#print axioms PrimeOrb.Triangle.core
#print axioms PrimeOrb.Triangle.rigid
#print axioms PrimeOrb.Triangle.forced_ratio

