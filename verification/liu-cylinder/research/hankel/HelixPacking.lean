import HelixSpelling

/-! Turn lengths of star runs into powers of three. The last slot is
the residual multiplier b, and the other slots determine the exponents. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
open Finset
variable {d k n : ℕ}

def tuples (d n : ℕ) : Set (Runs d) := {q | ∏ i, q i = n}
def powers (r : Runs d) : Runs d := fun i => 3^(r i)

theorem powers_inj : Function.Injective (powers (d:=d)) := by
  intro a b h
  funext i
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) (congrFun h i)

theorem pack : Set.BijOn powers (runs d k) (tuples d (3^k)) := by
  have he (r : Runs d) : (∏ i, powers r i) = 3^(∑ i, r i) :=
    prod_pow_eq_pow_sum _ _ _
  refine ⟨fun r hr => (he r).trans (congrArg (fun n => 3^n) hr),powers_inj.injOn,?_⟩
  intro q hq
  have hx (i : Fin (d+1)) : ∃ a : ℕ, q i = 3^a := by
    have hd : q i ∣ 3^k := hq ▸ dvd_prod_of_mem q (mem_univ i)
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    exact ⟨a,ha⟩
  choose a ha using hx
  have hw : powers a = q := (funext ha).symm
  have hsum : 3^(∑ i, a i) = (3:ℕ)^k := by rw [← he,hw];exact hq
  exact ⟨a,Nat.pow_right_injective (by decide : 2 ≤ 3) hsum,hw⟩

def storeClass (c : ℕ) (q : Runs d) : Mark d :=
  (fun i => q i.castSucc, 2*(q (Fin.last d):ℤ)*chi c)

theorem store_bij (c : ℕ) (hn : 0 < n) :
    Set.BijOn (storeClass c) (tuples d n) (fixedClass d n c) := by
  have ht (q : Runs d) (hq : q ∈ tuples d n) :
      weight (storeClass c q).1 * q (Fin.last d) = n := by
    change (∏ i, q i) = n at hq
    rw [Fin.prod_univ_castSucc] at hq
    exact hq
  refine ⟨fun q hq => ⟨q (Fin.last d),ht q hq,rfl⟩,?_,?_⟩
  · intro x hx y hy h
    have he := congrArg Prod.fst h
    have hh := ht x hx
    have hp : 0 < weight (storeClass c x).1 := Nat.pos_of_mul_pos_right (hh.symm ▸ hn)
    have hy' := ht y hy
    rw [← he] at hy'
    funext i
    cases i using Fin.lastCases with
    | last => exact Nat.eq_of_mul_eq_mul_left hp (hh.trans hy'.symm)
    | cast i => exact congrFun he i
  · rintro ⟨x,v⟩ ⟨b,hb,he⟩
    change weight x * b = n at hb
    change v = 2*(b:ℤ)*chi c at he
    refine ⟨Fin.snoc x b,?_,?_⟩
    · simp [tuples,Fin.prod_univ_castSucc,← hb,weight]
    · simp [storeClass,he]

theorem runs_count (d k : ℕ) : (runs d k).ncard = bin d k := by
  have h := (store_bij (d:=d) 2 (by positivity : 0 < (3:ℕ)^k)).ncard_eq
  rw [pack.ncard_eq,h,class_count _ (by positivity),show 3*3^k = 3^(k+1) by
    rw [pow_succ,mul_comm],quiet_three,lag]

#print axioms pack
#print axioms store_bij
#print axioms runs_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
