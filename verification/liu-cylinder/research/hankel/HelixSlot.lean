import HelixPacking

/-! A marked slot records the unique factor of two.
It can be located by parity before decoding the star runs. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
open Finset
variable {d k : ℕ}

def labels (d k : ℕ) := (Set.univ : Set (Fin (d+1))) ×ˢ runs d k

def twice (j : Fin (d+1)) (q : Runs d) : Runs d :=
  fun i => (if i = j then 2 else 1) * q i

def amplify (a : Fin (d+1) × Runs d) := twice a.1 (powers a.2)

theorem twice_prod (j : Fin (d+1)) (q : Runs d) :
    (∏ i, twice j q i) = 2 * ∏ i, q i := by
  simp only [twice,prod_mul_distrib]
  simp

theorem twice_injective (j : Fin (d+1)) : Function.Injective (twice j) := by
  intro x y h
  funext i
  exact Nat.eq_of_mul_eq_mul_left (show 0 < (if i = j then 2 else 1 : ℕ) by
    split <;> decide) (congrFun h i)

theorem tag (a : Fin (d+1) × Runs d) (i : Fin (d+1)) :
    2 ∣ amplify a i ↔ i = a.1 := by
  by_cases h : i = a.1
  · simp [amplify,twice,h]
  have hn : ¬2 ∣ 3^(a.2 i) :=
    fun hh => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hh)
  simp [amplify,twice,powers,h,hn]

theorem amplify_injective : Function.Injective (amplify (d:=d)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have h : i = j := (tag (j,y) i).mp (by rw [← he];exact (tag (i,x) i).mpr rfl)
  subst j
  exact Prod.ext rfl (powers_inj (twice_injective i he))

theorem pack_twice : Set.BijOn amplify (labels d k) (tuples d (2*3^k)) := by
  refine ⟨?_,amplify_injective.injOn,?_⟩
  · rintro ⟨j,r⟩ ⟨_,hr⟩
    exact (twice_prod j (powers r)).trans (congrArg (2*·) (pack.mapsTo hr))
  · intro q hq
    change (∏ i, q i) = 2*3^k at hq
    have hp : 2 ∣ ∏ i, q i := by rw [hq];exact dvd_mul_right _ _
    obtain ⟨j,_,b,hb⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff q).mp hp
    let x : Runs d := fun i => if i = j then b else q i
    have he : twice j x = q := by
      funext i
      by_cases h : i = j <;> simp [twice,x,h,hb]
    have hx : x ∈ tuples d (3^k) := by
      have h := twice_prod j x
      rw [he,hq] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h.symm
    obtain ⟨r,hr,hpow⟩ := pack.surjOn hx
    exact ⟨(j,r),⟨Set.mem_univ _,hr⟩,(congrArg (twice j) hpow).trans he⟩

#print axioms tag
#print axioms pack_twice
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
