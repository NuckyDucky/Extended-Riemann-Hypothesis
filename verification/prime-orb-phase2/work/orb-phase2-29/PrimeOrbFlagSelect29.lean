import PrimeOrbFlagBox29

/-!
# Choice of a surviving output letter

Both triangular systems use the same ordering. Once the integer
solution is known, the last surviving block of the first nonempty
strip gives the output. Its identity reading is either Y at a
selected letter or the product of two nonzero integers.
-/
noncomputable section
namespace PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}


theorem lastActive (y : Columns w m) (hy : ∃ j a, y j a ≠ 0) :
    ∃ k u, y k u ≠ 0 ∧ ∀ j, k < j → ∀ a, y j a = 0 := by
  classical
  let T := univ.filter (fun j => ∃ a, y j a ≠ 0)
  obtain ⟨j,hj⟩ := hy
  have ht : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image T id ht
  obtain ⟨u,hu⟩ := (mem_filter.mp hk).2
  refine ⟨k,u,hu,fun i hi a => ?_⟩
  by_contra bad
  exact hi.not_ge (hmax i (mem_filter.mpr ⟨mem_univ _,a,bad⟩))

def Vanish (A B : P → Form w) (F : Pair w → ℤ) (q : Pair w) : Prop :=
  ∀ i, ∑ p, F p * (A i p.1 q.2 * B i p.2 q.1) = 0

theorem chooseOutput {A B : P → Form w} {U : Q → Form w} {d c : Fin m → Label w}
    {x : Columns w m} {z : Data w m}
    (hd : Function.Injective d) (hx : Frame A d x c b) (hz : Good A B U d c x z h) :
    ∃ q, mask d x z q ≠ 0 ∧ Vanish A B (mask d x z) q := by
  classical
  by_cases yes : ∃ j a, Y z j a ≠ 0
  · obtain ⟨k,u,ne,late⟩ := lastActive _ yes
    refine ⟨(u,d k),?_,?_⟩
    · simpa only [mask,hd.eq_iff,sum_ite_eq',mem_univ,ite_true,hz.cross,
        mul_zero,sum_const_zero,add_zero] using ne
    · intro i
      rw [reflected d x z (fun a => A i a (d k)) (fun a => B i a u)]
      simp only [hx.kill,zero_mul,sum_const_zero,add_zero]
      apply sum_eq_zero
      intro j _
      rcases le_or_gt j k with le|lt
      · rw [hz.ordY j k le i,zero_mul]
      · simp [late j lt]
  · push Not at yes
    have someG : ∃ j a, G z j a ≠ 0 := by
      obtain ⟨v,hv⟩ := hz.active
      rcases v with t|t
      · exact (hv (yes t.1 t.2)).elim
      · exact ⟨t.1,t.2,hv⟩
    obtain ⟨k,u,ne,late⟩ := lastActive _ someG
    refine ⟨(c k,u),?_,?_⟩
    · simp only [mask,yes,ite_self,sum_const_zero,zero_add]
      rw [sum_eq_single_of_mem k (mem_univ _)]
      · exact mul_ne_zero (hx.pivot k) ne
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with lt|lt
        · rw [hx.zeros j k lt,zero_mul]
        · rw [late j lt u,mul_zero]
    · intro i
      rw [reflected d x z (fun a => A i a u) (fun a => B i a (c k))]
      simp only [yes,zero_mul,sum_const_zero,zero_add]
      apply sum_eq_zero
      intro j _
      rcases le_or_gt j k with le|lt
      · rw [hz.ordG j k le i,mul_zero]
      · simp [late j lt]

/-- Short simultaneous integer annihilators in the two complementary cuts.
Only the factors paired with the two strips have height hypotheses. -/
theorem two [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hb : 0 < b) (hh : 0 < h)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w)
    (space : (b+2)*(Fintype.card P*m+m) ≤ b*2^w)
    (room : (h+b+5)*(Fintype.card Q+Fintype.card P*m*(m+1)+m*m) ≤ h*(2*2^w*m)) :
    ∃ (F : Pair w → ℤ) (q : Pair w), (∀ p, |F p| ≤ 2^((h+b+2)*w)) ∧ F q ≠ 0 ∧
      (∀ i, ∑ p, F p * U i p.1 p.2 = 0) ∧ Vanish A B F q := by
  let d : Fin m → Label w := Fin.castLE hn
  have hd : Function.Injective d := fun _ _ eq => Fin.ext (congrArg (fun a : Label w => a.val) eq)
  obtain ⟨x,c,hx⟩ := frame A d hw hb hA space m le_rfl
  obtain ⟨z,hz⟩ := make A B U d c x hw hm hn hh hA hB hU hx.bound room
  obtain ⟨q,hq,hkill⟩ := chooseOutput hd hx hz
  exact ⟨mask d x z,q,bound_mask d x z hw hn hx.bound hz.bound,hq,hz.kill,hkill⟩

end PrimeOrb.Flags
end
#print axioms PrimeOrb.Flags.chooseOutput
#print axioms PrimeOrb.Flags.two
