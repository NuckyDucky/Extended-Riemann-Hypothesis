import GlobalSquareMesh
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling

/-!
# Reading a smoothed prime weight on the square cylinder

Place each lift's mass at its midpoint. Off the strips the price is at
most half the cell width per unit of mass. Across the entire translated
window only one prime can meet any boundary strip. The mesh and score
interfaces are from OpenAI math, Primes.Round.
-/
namespace FieldTarget.OrbitExposure
open Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
variable {ι : Type*} {B R δ M : ℝ} {N : ℕ}

noncomputable def center (g : Mesh B N) (i : Fin N) : ℝ :=
  (g.cut i.val + g.cut (i.val+1)) / 2

/-- A loss to either end of a cell is detected by a left endpoint
in the allowed period window, including the wrap across the seam. -/
theorem locate (g : Mesh B N) (hR : 4*B ≤ R)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    {y : ℝ} (hy : |y| ≤ R/2)
    (away : ¬∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |y - g.left i k| ≤ δ) :
    ∃ (i : Fin N) (k : ℤ), k ∈ K ∧
      (g.left i k + δ ≤ y ∧ y ≤ g.right i k - δ) ∧
      |y - (center g i + (k:ℝ)*B)| ≤ B/N := by
  obtain ⟨i,k,hl,hr⟩ := g.cover y
  obtain ⟨ha,hb⟩ := g.bounds i k
  obtain ⟨h₀,h₁⟩ := abs_le.mp hy
  have hB := g.period_pos
  have hk : k ∈ K := (hK k).mpr (by constructor <;> linarith)
  have left : δ < |y - g.left i k| :=
    lt_of_not_ge fun h => away ⟨i,k,abs_le.mpr (by constructor <;> linarith),h⟩
  have right : δ < |y - g.right i k| := by
    obtain ⟨j,l,h,he⟩ := g.right_eq_left i k
    have hl' : |(l:ℝ)*B| ≤ R := by
      rcases h with rfl|rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    rw [he]
    exact lt_of_not_ge fun h => away ⟨j,l,hl',h⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at left
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at right
  refine ⟨i,k,hk,⟨by linarith,by linarith⟩,?_⟩
  have eq : center g i + (k:ℝ)*B = (g.left i k + g.right i k)/2 := by
    unfold center Mesh.left Mesh.right
    ring
  rw [eq,abs_le]
  constructor <;> linarith only [hl,hr,(g.length i k).2]

theorem bound (g : Mesh B N) (P : Finset ι) (x w W' : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) (huniq : GlobalSquareMesh.Unique g P x R δ)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    (t : ℝ) (hread : ∀ p ∈ P, W' p = if |x p + t| ≤ R / 2 then W (x p+t) else 0) :
    (∑ p ∈ P, w p * W' p) ≤
      (∑ i, ∑ k ∈ K, W (center g i + (k:ℝ)*B) * g.score P x w δ i k t) +
      (M + (∑ p ∈ P, w p)*(B/N)) := by
  classical
  let bad (p : ι) := ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p + t - g.left i k| ≤ δ
  let S := P.filter bad
  have hcount : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp r hr
    obtain ⟨hp,i,k,hk,hi⟩ := mem_filter.mp hp
    obtain ⟨hr,j,l,hl,hj⟩ := mem_filter.mp hr
    exact huniq t p hp r hr i j k l hk hl hi hj
  have hbad : (∑ p ∈ P, if bad p then w p else 0) ≤ M := by
    rw [← sum_filter]
    have h := sum_le_card_nsmul S w M (fun p hp => (hw p (mem_filter.mp hp).1).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_of_le_one_left hM (by exact_mod_cast hcount))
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

end FieldTarget.OrbitExposure

#print axioms FieldTarget.OrbitExposure.locate
#print axioms FieldTarget.OrbitExposure.bound
