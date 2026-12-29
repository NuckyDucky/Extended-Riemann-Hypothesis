import Density

/-!
# Simultaneous test intervals at prescribed powers of one base

Choose a finite set of positive integer exponents. A density estimate at
several integral dilations of the same R leaves one common exponent k.
-/
noncomputable section
namespace PrimeOrb.Schedules
open Filter FieldTarget.CylinderTest
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- All simultaneous families within the stated budget use the same C,D.
The threshold on R may depend on the family and n. -/
theorem grids (d : ℕ) (hd : 0 < d) :
    ∃ C D : ℕ, 0 < D ∧ ∀ (A : Finset ℕ) (n : ℕ), (∀ a ∈ A, 0 < a) →
      2*(n+13)*(∑ a ∈ A, a) < d → ∀ᶠ R : ℕ in atTop,
      ∃ k, 1000*(d*R) ≤ k ∧ k < 1001*(d*R) ∧
        ∀ a ∈ A, ∀ t : ℕ, 2^(a*k) ≤ t → t ≤ 2^(a*k+n) → Tests C D t := by
  obtain ⟨C,D,e,g,hD,h⟩ := density d hd
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  refine ⟨C,D,hD,?_⟩
  intro A n pos room
  filter_upwards [eventually_ge_atTop u,eventually_gt_atTop (A.card*((n+13)*g) + e + n)]
    with R late paid
  let I := Finset.Ico (1000*(d*R)) (1001*(d*R)-e-n)
  let E (a : ℕ) := exceptions C D d (a*R) e n
  let bad (a : ℕ) := I.filter (fun k => a*k ∈ E a)
  have bound (a) (ha : a ∈ A) :
      (bad a).card ≤ (2*(n+13)*R)*a + (n+13)*g := by
    apply le_trans (b := (E a).card)
    · apply Finset.card_le_card_of_injOn (fun k => a*k)
      · exact fun k hk => (Finset.mem_filter.mp hk).2
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pos a ha) h
    · exact (hu (a*R) (late.trans (Nat.le_mul_of_pos_left R (pos a ha))) n).trans_eq (by ring)
  have fee : (A.biUnion bad).card ≤ 2*(n+13)*(∑ a ∈ A, a)*R + A.card*((n+13)*g) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum bound).trans_eq ?_)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul]
    ring
  have cheap : (A.biUnion bad).card < I.card := by
    have spare := Nat.mul_le_mul_right R room
    rw [Nat.succ_mul] at spare
    unfold I
    rw [Nat.card_Ico]
    omega
  obtain ⟨k,hk,ok⟩ := Finset.exists_mem_notMem_of_card_lt_card cheap
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  refine ⟨k,lo,by omega,?_⟩
  intro a ha t lt ht
  by_contra fail
  apply ok
  refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hk,?_⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,t,lt,ht,fail⟩
  · have l := Nat.mul_le_mul_left a lo
    rw [show a*(1000*(d*R)) = 1000*(d*(a*R)) by ring] at l
    omega
  · have s := Nat.mul_lt_mul_of_pos_left
      (show k+e+n < 1001*(d*R) by omega) (pos a ha)
    rw [show a*(1001*(d*R)) = 1001*(d*(a*R)) by ring, Nat.mul_add,Nat.mul_add] at s
    have := Nat.le_mul_of_pos_left e (pos a ha)
    have := Nat.le_mul_of_pos_left n (pos a ha)
    omega

/-- The family A may be arbitrary and finite. The constants now follow A,n. -/
theorem simultaneous_powers (A : Finset ℕ) (n : ℕ) (ha : ∀ a ∈ A, 0 < a) :
    ∃ C D : ℕ, 0 < D ∧ ∃ᶠ k : ℕ in atTop,
      ∀ a ∈ A, ∀ t : ℕ, 2^(a*k) ≤ t → t ≤ 2^(a*k+n) → Tests C D t := by
  let d := 2*(n+13)*(∑ a ∈ A, a)+1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨C,D,hD,h⟩ := grids d hd
  refine ⟨C,D,hD,?_⟩
  intro deny
  obtain ⟨m,hm⟩ := eventually_atTop.mp deny
  obtain ⟨R,⟨k,l,_,ok⟩,late⟩ :=
    ((h A n ha (Nat.lt_succ_self _)).and (eventually_ge_atTop m)).exists
  have := Nat.le_mul_of_pos_left R hd
  exact hm k (by omega) ok

theorem separation : Separation := by
  obtain ⟨C,D,hD,h⟩ := simultaneous_powers {1} 0 (by simp)
  refine ⟨C,D,hD,?_⟩
  intro deny
  obtain ⟨m,hm⟩ := eventually_atTop.mp deny
  obtain ⟨k,ok,late⟩ := (h.and_eventually (eventually_ge_atTop m)).exists
  exact hm (2^k) (late.trans Nat.lt_two_pow_self.le) (by simpa using
    (ok 1 (by simp) (2^k) (by simp) (by simp)))

theorem failure : Four.Failure := fun h => Direct.cannot_buy separation (h.buy rfl)

theorem pair : type_of% (@OrbArithmetic.price_pair) := Four.pair (Four.of_failure failure)

end PrimeOrb.Schedules
end

#print axioms PrimeOrb.Schedules.grids
#print axioms PrimeOrb.Schedules.simultaneous_powers
#print axioms PrimeOrb.Schedules.separation
#print axioms PrimeOrb.Schedules.pair
example : type_of% (@OrbArithmetic.price_pair) := @PrimeOrb.Schedules.pair

