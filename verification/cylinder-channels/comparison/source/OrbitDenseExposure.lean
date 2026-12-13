import OrbitExposure

/-!
# Boundary exposure with a finite occupancy budget
The midpoint estimate from OrbitExposure is retained pointwise. The budget C
bounds the number of exceptional samples, with no uniqueness requirement.
-/
namespace FieldTarget.OrbitDenseExposure
open Finset OrbitExposure
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
variable {ι : Type*} {B R δ M : ℝ} {N : ℕ}

theorem single {g : Mesh B N} {P : Finset ι} {x : ι → ℝ}
    (huniq : GlobalSquareMesh.Unique g P x R δ) :
    ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ 1 := by
  intro t S hs h
  have hc : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp r hr
    obtain ⟨i,k,hk,hi⟩ := h p hp
    obtain ⟨j,l,hl,hj⟩ := h r hr
    exact huniq t p (hs hp) r (hs hr) i j k l hk hl hi hj
  exact_mod_cast hc

theorem bound (g : Mesh B N) (P : Finset ι) (x w W' : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    (t : ℝ) (hread : ∀ p ∈ P, W' p = if |x p + t| ≤ R / 2 then W (x p+t) else 0) :
    (∑ p ∈ P, w p * W' p) ≤
      (∑ i, ∑ k ∈ K, W (center g i + (k:ℝ)*B) * g.score P x w δ i k t) +
      (C*M + (∑ p ∈ P, w p)*(B/N)) := by
  classical
  let bad (p : ι) := ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p + t - g.left i k| ≤ δ
  let S := P.filter bad
  have hcount : (S.card : ℝ) ≤ C := hbulk t S (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2)
  have hbad : (∑ p ∈ P, if bad p then w p else 0) ≤ C*M := by
    rw [← sum_filter]
    have h := sum_le_card_nsmul S w M (fun p hp => (hw p (mem_filter.mp hp).1).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcount hM)
  let A (p : ι) (i : Fin N) (k : ℤ) :=
    W (center g i + (k:ℝ)*B) * if g.left i k + δ ≤ x p+t ∧ x p+t ≤ g.right i k-δ then w p else 0
  have hB := g.period_pos
  have hstep (p : ι) (hp : p ∈ P) :
      w p * W' p ≤ (∑ i, ∑ k ∈ K, A p i k) +
        ((if bad p then w p else 0) + w p * (B/N)) := by
    have h0 := (hw p hp).1
    have hA (i : Fin N) (k : ℤ) : 0 ≤ A p i k :=
      mul_nonneg (hW _) (by split <;> [exact h0; exact le_rfl])
    have ha : 0 ≤ ∑ i, ∑ k ∈ K, A p i k :=
      sum_nonneg fun i _ => sum_nonneg fun k _ => hA i k
    have ht : 0 ≤ w p * (B/N) := by positivity
    rw [hread p hp]
    by_cases h : bad p
    · rw [ite_eq_left h]
      refine le_trans (mul_le_of_le_one_right h0 ?_) (by linarith only [ha,ht])
      split <;> [apply hW'; exact zero_le_one]
    rw [ite_eq_right h]
    split
    · rename_i hy
      obtain ⟨i,k,hk,hit,hd⟩ := locate g hR K hK hy h
      have row : A p i k ≤ ∑ j, ∑ l ∈ K, A p j l :=
        (single_le_sum (f := A p i) (fun l _ => hA i l) hk).trans
          (single_le_sum (f := fun j => ∑ l ∈ K, A p j l)
            (fun j _ => sum_nonneg fun l _ => hA j l) (mem_univ i))
      unfold A at row
      rw [ite_eq_left hit,mul_comm] at row
      have step := (hlip (x p+t) (center g i + (k:ℝ)*B)).trans (add_le_add le_rfl hd)
      have hwstep := mul_le_mul_of_nonneg_left step h0
      rw [mul_add] at hwstep
      linarith only [hwstep,row]
    · rw [mul_zero]
      exact add_nonneg ha (add_nonneg le_rfl ht)
  have htotal := sum_le_sum hstep
  simp only [sum_add_distrib, ← sum_mul] at htotal
  refine htotal.trans (add_le_add ?_ (add_le_add hbad le_rfl))
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  unfold A Mesh.score
  rw [mul_sum]


end FieldTarget.OrbitDenseExposure

#print axioms FieldTarget.OrbitDenseExposure.single
#print axioms FieldTarget.OrbitDenseExposure.bound
