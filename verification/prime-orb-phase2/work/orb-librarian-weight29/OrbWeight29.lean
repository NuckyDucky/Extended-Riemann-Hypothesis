import OrbSum29

/-!
The crossing rule weights an integer contraction by a real power of two.
The integer contraction itself is independent of the exponent.
These statements preserve Small and make no Binary assumption.
-/
namespace PrimeOrb.Weight29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
noncomputable section

variable {w H D k C : ℕ}

def setExponent (t : Term w) (z : ℤ) : Term w := { t with e := z }

theorem contract_set (t : Term w) (z : ℤ) (a b c d : Label w) :
    (setExponent t z).contract a b c d = t.contract a b c d := rfl

theorem small_iff {t : Term w} (ht : t.Small C) (z : ℤ) :
    (setExponent t z).Small C ↔ |z| ≤ (↑(C*w) : ℤ) :=
  ⟨fun h => h.1,fun h => ⟨h,ht.2⟩⟩

variable {I : Type*} [Fintype I] (Q : I → Polygon 4 w 4)
    (a b c d : I → Label w → Msg w)

/-- The map back to leaves allows weights to be chosen after the term list.
Each real scalar is repeated on exactly the terms contributed by its leaf. -/
theorem external (K : I → ℕ) (hp : ∀ i, (Q i).Small H)
    (load : ∀ i j, (Q i).web.cost (inc j) ≤ w)
    (nc : ∀ i, Noncrossing ((Q i).web.Fat (K i))) :
    ∃ (n : ℕ) (T : Fin n → Term w) (leaf : Fin n → I),
      n ≤ (∑ i, 2^(K i)) ∧
      (∀ o, (T o).Small (2*H)) ∧ (∀ o, (T o).e = 0) ∧
      ∀ (f : I → ℝ) (x y z l : Label w),
        (∑ i, f i * ((Q i).eval ![a i x,b i y,c i z,d i l] : ℝ)) =
          ∑ o, f (leaf o) * ((T o).contract x y z l : ℝ) := by
  choose n t ht using fun i =>
    Sum29.indexed (Q i) (a i) (b i) (c i) (d i) (hp i) (load i) (nc i)
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  let L : (Σ i, Fin (n i)) → Term w := fun p => t p.1 p.2
  refine ⟨Fintype.card (Σ i, Fin (n i)),fun o => L (e o),fun o => (e o).1,?_,
    fun o => (ht (e o).1).2.1 (e o).2,fun o => (ht (e o).1).2.2.1 (e o).2,?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact sum_le_sum (fun i _ => (ht i).1)
  intro f x y z l
  refine Eq.trans ?_ (e.sum_comp (fun p => f p.1 * ((L p).contract x y z l : ℝ))).symm
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [(ht i).2.2.2,Int.cast_sum,mul_sum] <;> rfl

/-- An integer exponent per leaf uses the existing height budget.
This covers negative exponents as well as nonnegative ones. -/
theorem dyadic (K : I → ℕ) (hp : ∀ i, (Q i).Small H)
    (load : ∀ i j, (Q i).web.cost (inc j) ≤ w)
    (nc : ∀ i, Noncrossing ((Q i).web.Fat (K i)))
    (E : I → ℤ) (he : ∀ i, |E i| ≤ (↑(2*H*w) : ℤ)) :
    ∃ (n : ℕ) (T : Fin n → Term w) (leaf : Fin n → I),
      n ≤ (∑ i, 2^(K i)) ∧
      (∀ o, (T o).Small (2*H)) ∧ (∀ o, (T o).e = E (leaf o)) ∧
      ∀ x y z l, (∑ i, (2:ℝ)^(E i) * ((Q i).eval ![a i x,b i y,c i z,d i l] : ℝ)) =
        ∑ o, (2:ℝ)^(T o).e * ((T o).contract x y z l : ℝ) := by
  obtain ⟨n,T,leaf,hn,hs,_,eq⟩ := external Q a b c d K hp load nc
  exact ⟨n,fun o => setExponent (T o) (E (leaf o)),leaf,hn,
    fun o => (small_iff (hs o) _).mpr (he (leaf o)),fun _ => rfl,
    eq (fun i => (2:ℝ)^(E i))⟩

theorem uniform (hc : Fintype.card I ≤ 2^D) (hp : ∀ i, (Q i).Small H)
    (load : ∀ i j, (Q i).web.cost (inc j) ≤ w)
    (nc : ∀ i, Noncrossing ((Q i).web.Fat k))
    (E : I → ℤ) (he : ∀ i, |E i| ≤ (↑(H*w) : ℤ)) :
    ∃ (n : ℕ) (T : Fin n → Term w), n ≤ 2^(D+k) ∧
      (∀ o, (T o).Small (2*H)) ∧
      ∀ x y z l, (∑ i, (2:ℝ)^(E i) * ((Q i).eval ![a i x,b i y,c i z,d i l] : ℝ)) =
        ∑ o, (2:ℝ)^(T o).e * ((T o).contract x y z l : ℝ) := by
  have he' (i : I) : |E i| ≤ (↑(2*H*w) : ℤ) := by
    rw [mul_assoc]
    have := he i
    omega
  obtain ⟨n,T,_,hn,hs,_,eq⟩ := dyadic Q a b c d (fun _ => k) hp load nc E he'
  refine ⟨n,T,hn.trans ?_,hs,eq⟩
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ hc

#print axioms contract_set
#print axioms small_iff
#print axioms external
#print axioms dyadic
#print axioms uniform
end
end PrimeOrb.Weight29
