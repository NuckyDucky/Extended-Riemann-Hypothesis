import Mathlib

/-! A common rounding for finitely many real linear functionals. -/
namespace GreenMixRound
open Finset Filter Set
open scoped Topology Classical
variable {ι : Type*} (I : Finset ℕ) (J : Finset ι) (h t : ℕ → ℝ) (x : ι → ℕ → ℝ)

private theorem direction (F : Finset ℕ) (sub : F ⊆ I) (big : J.card < F.card) :
    ∃ d : ℕ → ℝ, (∀ i ∉ F, d i = 0) ∧ (∃ i ∈ F, d i ≠ 0) ∧
      ∀ j ∈ J, ∑ i ∈ I, d i * x j i = 0 := by
  let v : F → J → ℝ := fun i j => x j i
  have hn : ¬ LinearIndependent ℝ v := by
    intro hl
    have hs := hl.fintype_card_le_finrank
    rw [Module.finrank_pi] at hs
    exact big.not_ge (by simpa using hs)
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let d (k : ℕ) := if hk : k ∈ F then a ⟨k,hk⟩ else 0
  refine ⟨d,fun k hk => by simp [d,hk],⟨i,i.property,by simpa [d] using hi⟩,?_⟩
  intro j hj
  rw [← sum_subset sub (f := fun k => d k * x j k) (fun k _ hk => by simp [d,hk]),
    ← sum_attach F (fun k => d k * x j k)]
  have hz := congrFun ha (⟨j,hj⟩ : J)
  rw [Finset.sum_apply] at hz
  rw [Finset.attach_eq_univ]
  refine (sum_congr rfl ?_).trans hz
  intro b _
  change d b.val * x j b.val = a b * x j b.val
  simp [d]

private def norm2 (y : ℕ → ℝ) := ∑ i ∈ I, (y i)^2

private theorem perturb (y d : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hd : ∃ i ∈ I, d i ≠ 0) :
    2*norm2 I y < norm2 I (fun i => y i + a*d i) + norm2 I (fun i => y i + -a*d i) := by
  unfold norm2
  rw [mul_sum,← sum_add_distrib]
  obtain ⟨k,hk,hn⟩ := hd
  apply sum_lt_sum
  · intro i _
    nlinarith only [sq_nonneg (a*d i)]
  · exact ⟨k,hk,by nlinarith only [sq_pos_of_ne_zero (mul_ne_zero ha hn)]⟩

set_option maxHeartbeats 600000 in
theorem sparse (ht : ∀ i ∈ I, 0 ≤ t i ∧ t i ≤ h i) :
    ∃ y : ℕ → ℝ, (∀ i ∈ I, 0 ≤ y i ∧ y i ≤ h i) ∧
      (∀ j ∈ J, ∑ i ∈ I, y i * x j i = ∑ i ∈ I, t i * x j i) ∧
      (I.filter (fun i => 0 < y i ∧ y i < h i)).card ≤ J.card := by
  let H := fun i => max (h i) 0
  let A : Set (ℕ → ℝ) := Set.Icc 0 H ∩
    {y | ∀ j ∈ J, ∑ i ∈ I, y i * x j i = ∑ i ∈ I, t i * x j i}
  have hH (i : ℕ) (hi : i ∈ I) : H i = h i :=
    max_eq_left ((ht i hi).1.trans (ht i hi).2)
  have ca : IsCompact A := by
    apply isCompact_Icc.inter_right
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const) continuous_const
  have na : A.Nonempty := by
    refine ⟨fun i => if i ∈ I then t i else 0,⟨?_,?_⟩,?_⟩
    · intro i
      by_cases hi : i ∈ I
      · simpa [hi] using (ht i hi).1
      · simp [hi]
    · intro i
      by_cases hi : i ∈ I
      · simpa [hi,hH i hi] using (ht i hi).2
      · simp [hi,H]
    · intro j _
      exact sum_congr rfl fun i hi => by simp [hi]
  obtain ⟨y,hy,hmax⟩ := ca.exists_isMaxOn na
    (show ContinuousOn (norm2 I) A from
      (continuous_finsetSum I (fun i _ => (continuous_apply i).pow 2)).continuousOn)
  have yb (i : ℕ) (hi : i ∈ I) : 0 ≤ y i ∧ y i ≤ h i :=
    ⟨hy.1.1 i,(hy.1.2 i).trans_eq (hH i hi)⟩
  refine ⟨y,yb,hy.2,?_⟩
  by_contra! big
  let F := I.filter (fun i => 0 < y i ∧ y i < h i)
  have sub : F ⊆ I := filter_subset _ _
  obtain ⟨d,hd,⟨k,hk,hne⟩,hz⟩ := direction I J x F sub big
  let z (a : ℝ) := fun i => y i + a*d i
  have near : ∀ᶠ a : ℝ in 𝓝 0, z a ∈ A := by
    have e : ∀ᶠ a : ℝ in 𝓝 0, ∀ i ∈ F, z a i ∈ Set.Ioo 0 (h i) := by
      refine (eventually_all_finset F).mpr fun i hi => ?_
      have hc : Continuous (fun a : ℝ => z a i) := by unfold z; fun_prop
      exact hc.continuousAt.eventually (isOpen_Ioo.eventually_mem
        (by simpa [z] using (mem_filter.mp hi).2 : z 0 i ∈ Set.Ioo 0 (h i)))
    filter_upwards [e] with a ha
    have bounds (i : ℕ) : 0 ≤ z a i ∧ z a i ≤ H i := by
      by_cases hi : i ∈ F
      · exact ⟨(ha i hi).1.le,(ha i hi).2.le.trans_eq (hH i (sub hi)).symm⟩
      · simpa [z,hd i hi] using (show 0 ≤ y i ∧ y i ≤ H i from ⟨hy.1.1 i,hy.1.2 i⟩)
    refine ⟨⟨fun i => (bounds i).1,fun i => (bounds i).2⟩,?_⟩
    intro j hj
    simp only [z,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hz j hj,mul_zero,add_zero,hy.2 j hj]
  have neg : ∀ᶠ a : ℝ in 𝓝 0, z (-a) ∈ A :=
    (show Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) by simpa using
      (continuous_neg.continuousAt (x := (0:ℝ))).tendsto).eventually near
  obtain ⟨a,⟨ha,hna⟩,hne'⟩ := (((near.and neg).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[≠] 0, a ∈ ({0} : Set ℝ)ᶜ)).exists
  have lt := perturb I y d a hne' ⟨k,sub hk,hne⟩
  rw [two_mul] at lt
  exact lt.not_ge (add_le_add (hmax ha) (hmax hna))

theorem round {C : ℝ} (hc : 0 ≤ C) (ht : ∀ i ∈ I, 0 ≤ t i ∧ t i ≤ h i)
    (hx : ∀ j ∈ J, ∀ i ∈ I, |h i * x j i| ≤ C) :
    ∃ T ⊆ I, ∀ j ∈ J, (∑ i ∈ I, t i * x j i) ≤ (∑ i ∈ T, h i * x j i) + J.card * C := by
  obtain ⟨y,hy,he,hn⟩ := sparse I J h t x ht
  let F := I.filter (fun i => 0 < y i ∧ y i < h i)
  refine ⟨I.filter (fun i => y i = h i),filter_subset _ _,fun j hj => ?_⟩
  have hcost : (∑ _i ∈ F, C) ≤ J.card * C := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc
  rw [← he j hj]
  refine le_trans ?_ (add_le_add le_rfl hcost)
  unfold F
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h0,h1⟩ := hy i hi
  rcases h1.eq_or_lt with h2|h2
  · simp [h2]
  rcases h0.eq_or_lt with h3|h3
  · simp [← h3,ne_of_lt (h3 ▸ h2 : 0 < h i)]
  rw [ite_eq_right h2.ne,ite_eq_left ⟨h3,h2⟩,zero_add]
  rcases le_total (x j i) 0 with hn|hp
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 hn).trans hc
  · exact (mul_le_mul_of_nonneg_right h1 hp).trans ((le_abs_self _).trans (hx j hj i hi))

#print axioms sparse
#print axioms round
end GreenMixRound
