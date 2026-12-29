import PrimeOrbGrid29

/-!
# Integer increments inside a tube around one fixed linear span

Round consecutive fractions of the target. The first and last choices
are exact, so their differences add to the original integer target and
the chosen coefficient differences have sum zero.
-/
noncomputable section
namespace PrimeOrb.IntegerWalk
open Finset FieldTarget.AxisResidue
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {I J : Type} [Fintype I] [Fintype J] {p m : ℕ}

def Blind (W : J → I → ℤ) (X : I → ℤ) (R : ℕ) : Prop :=
  ∀ f : I → ℤ, (∀ i, |f i| ≤ (R : ℤ)) →
    (∀ j, ∑ i, f i * W j i = 0) → ∑ i, f i * X i = 0

def Chain (W : J → I → ℤ) (X : I → ℤ) (m : ℕ) : Prop :=
  ∃ a : ℕ → J → ℝ, ∃ Z : ℕ → I → ℤ,
    (∀ j, a 0 j = 0) ∧ (∀ j, a m j = 0) ∧
    (∀ i, Z 0 i = 0) ∧ (∀ i, Z m i = X i) ∧
    (∀ k j, 0 ≤ a k j ∧ a k j < 1) ∧
    ∀ (k : ℕ) i, |(k:ℝ) * X i / m - (∑ j, a k j * W j i) - Z k i| ≤ (m:ℝ)⁻¹

theorem chain (W : J → I → ℤ) (X : I → ℤ) (hm : 0 < m)
    (hc : Fintype.card I < 4^p) (ht : Blind W X ((2*p+1)*m)) : Chain W X m := by
  let R := (2*p+1)*m
  let F (j : J) := (R:ℤ) * (∑ i, |W j i|)
  have fn : ∀ j, 0 ≤ F j := by intro j; unfold F; positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (∑ j, F j)
  have hd : 0 < D := by exact_mod_cast (sum_nonneg (s := univ) (fun j _ => fn j)).trans_lt hD
  have small (j : J) : F j < ((m*D:ℕ):ℤ) := by
    refine ((single_le_sum (f := F) (fun k _ => fn k) (mem_univ j)).trans_lt hD).trans_le ?_
    exact_mod_cast Nat.le_mul_of_pos_left D hm
  let : NeZero (m*D) := ⟨(Nat.mul_pos hm hd).ne'⟩
  have step (k : ℕ) : ∃ a : J → ℝ, ∃ z : I → ℤ,
      (k = 0 → (∀ j, a j = 0) ∧ (∀ i, z i = 0)) ∧
      (k = m → (∀ j, a j = 0) ∧ (∀ i, z i = X i)) ∧
      (∀ j, 0 ≤ a j ∧ a j < 1) ∧
      ∀ i, |(k:ℝ) * X i / m - (∑ j, a j * W j i) - z i| ≤ (m:ℝ)⁻¹ := by
    by_cases hk : k = 0
    · subst k
      refine ⟨fun _ => 0, fun _ => 0, by simp, by simp [hm.ne], by simp, fun i => ?_⟩
      simp
    by_cases hu : k = m
    · subst k
      refine ⟨fun _ => 0, X, by simp [hm.ne'], by simp, by simp, fun i => ?_⟩
      rw [mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)]
      simp
    let Y : I → ℤ := fun i => (k:ℤ)*X i
    have comp : Grid.Compatible W Y m D R := by
      refine Grid.of_exact W Y small ?_
      intro f hf kill
      change ∑ i, f i * ((k:ℤ) * X i) = 0
      simp_rw [mul_left_comm (f _) (k:ℤ)]
      rw [← mul_sum, ht f hf kill,mul_zero]
    obtain ⟨c,h⟩ := Kernel.choose (Grid.ready W Y hm hd (p := p) (m := m) comp) hm hc
    let L : ℝ := ((m*D:ℕ):ℝ)
    have hl : 0 < L := by unfold L; positivity
    refine ⟨fun j => ((c j).val:ℝ)/L,fun i => round (angles W Y D (m*D) i c),
      by simp [hk],by simp [hu],fun j => ⟨by positivity, (div_lt_one hl).mpr ?_⟩,fun i => ?_⟩
    · unfold L
      exact_mod_cast (c j).isLt
    · rw [show (k:ℝ) * X i / m - (∑ j, ((c j).val:ℝ) / L * W j i) =
          angles W Y D (m*D) i c by
        simp_rw [div_mul_eq_mul_div, ← sum_div]
        unfold angles L Y
        push_cast
        field_simp]
      exact h i
  choose a Z ha hz hb he using step
  exact ⟨a,Z,(ha 0 rfl).1,(hz m rfl).1,(ha 0 rfl).2,(hz m rfl).2,hb,he⟩

def Increments (W : J → I → ℤ) (X : I → ℤ) (m : ℕ) : Prop :=
  ∃ c : ℕ → J → ℝ, ∃ Y : ℕ → I → ℤ,
    (∀ j, ∑ k ∈ range m, c k j = 0) ∧ (∀ i, ∑ k ∈ range m, Y k i = X i) ∧
    (∀ k j, |c k j| ≤ 1) ∧
    ∀ k i, |(Y k i:ℝ) - ∑ j, c k j * W j i| ≤ 3 / m

theorem increments (W : J → I → ℤ) (X : I → ℤ) (hm : 0 < m)
    (hx : ∀ i, |X i| ≤ 1) (h : Chain W X m) : Increments W X m := by
  obtain ⟨a,Z,ha0,ham,hz0,hzm,hb,he⟩ := h
  refine ⟨fun k j => a k j - a (k+1) j,fun k i => Z (k+1) i - Z k i,?_,?_,?_,?_⟩
  · intro j
    simpa only [ha0,ham,sub_self] using sum_range_sub' (fun k => a k j) m
  · intro i
    simpa only [hz0,hzm,sub_zero] using sum_range_sub (fun k => Z k i) m
  · intro k j
    exact abs_le.mpr (by constructor <;> linarith [(hb k j).1,(hb k j).2,
      (hb (k+1) j).1,(hb (k+1) j).2])
  · intro k i
    have ht : |(X i:ℝ)| ≤ 1 := by exact_mod_cast hx i
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hi : |(X i:ℝ)/m| ≤ (m:ℝ)⁻¹ := by
      rw [abs_div,abs_of_pos hm',← one_div]
      exact div_le_div_of_nonneg_right ht hm'.le
    have hl := abs_le.mp (he k i)
    have hr := abs_le.mp (he (k+1) i)
    have ht' := abs_le.mp hi
    simp only [Int.cast_sub, Nat.cast_add, Nat.cast_one, sub_mul,
      sum_sub_distrib,div_eq_mul_inv] at hl hr ht' ⊢
    rw [abs_le]
    constructor <;> linarith only [hl,hr,ht']

theorem walk (W : J → I → ℤ) (X : I → ℤ) (hm : 0 < m)
    (hx : ∀ i, |X i| ≤ 1) (hc : Fintype.card I < 4^p)
    (ht : Blind W X ((2*p+1)*m)) : Increments W X m :=
  increments W X hm hx (chain W X hm hc ht)

end PrimeOrb.IntegerWalk
end

#print axioms PrimeOrb.IntegerWalk.chain
#print axioms PrimeOrb.IntegerWalk.increments
#print axioms PrimeOrb.IntegerWalk.walk
