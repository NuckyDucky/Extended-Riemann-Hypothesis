import PrimeOrbSides29

/-!
# A sparse gap for five columns per four bits

Maximize the indicated quadratic score over subsets. Comparing the
maximizer with every deletion and insertion gives the two moment bounds.
Reflection keeps the same two bounds with interchanged roles and
puts the selected gap in the upper half of the width range.
-/
namespace PrimeOrb.Sides
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {r w b a i : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

def score (v : Fin r → ℕ) (b : ℕ) (S : Finset (Fin r)) : ℤ :=
  4*(S.card:ℤ)^2 + b*S.card - 10*∑ j ∈ S, (v j:ℤ)

def Peak (v : Fin r → ℕ) (b : ℕ) (S : Finset (Fin r)) : Prop :=
  ∀ T, score v b T ≤ score v b S

theorem peak (v : Fin r → ℕ) (b : ℕ) : ∃ S, Peak v b S := by
  obtain ⟨S,_,hi⟩ := exists_max_image univ (score v b) univ_nonempty
  exact ⟨S,fun T => hi T (mem_univ _)⟩

theorem remove (p : Peak v b S) (T : Finset (Fin r)) (ht : T ⊆ S) :
    4 * T.card^2 + 10*(∑ j ∈ T, v j) ≤ (8*S.card+b)*T.card := by
  have h := p (S \ T)
  have u : ((S \ T).card:ℤ) = (S.card:ℤ)-T.card := by
    apply eq_sub_of_add_eq
    exact_mod_cast card_sdiff_add_card_eq_card ht
  have z : (∑ j ∈ S \ T, (v j:ℤ)) = (∑ j ∈ S, (v j:ℤ)) - ∑ j ∈ T, (v j:ℤ) :=
    eq_sub_of_add_eq (sum_sdiff ht)
  unfold score at h
  rw [u,z] at h
  have f : 4*(T.card:ℤ)^2 + 10*(∑ j ∈ T, (v j:ℤ)) ≤
      (8*(S.card:ℤ)+b)*T.card := by linarith only [h]
  exact_mod_cast f

theorem insert_set (p : Peak v b S) (T : Finset (Fin r)) (ht : T ⊆ Sᶜ) :
    4 * T.card^2 + (8*S.card+b)*T.card ≤ 10*(∑ j ∈ T, v j) := by
  have h := p (S ∪ T)
  have hd : Disjoint S T := disjoint_left.mpr (fun _ hs hT => (mem_compl.mp (ht hT)) hs)
  unfold score at h
  rw [card_union_of_disjoint hd,sum_union hd,Nat.cast_add] at h
  have f : 4*(T.card:ℤ)^2 + (8*(S.card:ℤ)+b)*T.card ≤
      10*(∑ j ∈ T, (v j:ℤ)) := by linarith only [h]
  exact_mod_cast f

structure Split (v : Fin r → ℕ) (S : Finset (Fin r)) (i a : ℕ) : Prop where
  odd : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9
  low : ∀ j ∈ S, v j ≤ i
  high : ∀ j ∈ Sᶜ, i+1 ≤ v j
  left : Bound S (fun j => i-v j) a
  right : Bound Sᶜ (fun j => v j-(i+1)) (10-a)

theorem split_at (p : Peak v b S) (e : 8*S.card+b = 10*i+a)
    (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9) : Split v S i a := by
  have lo (j) (hj : j ∈ S) : v j ≤ i := by
    have h := remove p {j} (singleton_subset_iff.mpr hj)
    simp only [card_singleton,sum_singleton] at h
    omega
  have hi (j) (hj : j ∈ Sᶜ) : i+1 ≤ v j := by
    have h := insert_set p {j} (singleton_subset_iff.mpr hj)
    simp only [card_singleton,sum_singleton] at h
    omega
  refine ⟨ha,lo,hi,?_,?_⟩
  · intro T ht
    have h := remove p T ht
    have z : (∑ j ∈ T, (i-v j)) + (∑ j ∈ T, v j) = T.card*i := by
      rw [← sum_add_distrib]
      exact (sum_congr rfl fun j hj => Nat.sub_add_cancel (lo j (ht hj))).trans
        (by rw [sum_const,smul_eq_mul])
    rw [e,add_mul,mul_assoc,mul_comm i,← z,mul_add] at h
    dsimp only
    omega
  · intro T ht
    have h := insert_set p T ht
    have z : (∑ j ∈ T, v j) = (∑ j ∈ T, (v j-(i+1))) + T.card*(i+1) := by
      rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun j hj => (Nat.sub_add_cancel (hi j (ht hj))).symm
    have l : (8*S.card+b)*T.card + (10-a)*T.card = 10*(T.card*(i+1)) := by
      rw [← add_mul,show 8*S.card+b+(10-a) = 10*(i+1) by omega]
      ring
    rw [z,mul_add,← l] at h
    dsimp only
    omega

theorem reverse (h : Split v S i a) (hw : i < w) (hv : ∀ j, v j ≤ w) :
    Split (fun j => w-v j) Sᶜ (w-1-i) (10-a) := by
  have ha := h.odd
  constructor
  · omega
  · intro j hj
    have := h.high j hj
    omega
  · rw [compl_compl]
    intro j hj
    have := h.low j hj
    omega
  · have eq (j : Fin r) : w-1-i-(w-v j) = v j-(i+1) := by
      have := hv j
      omega
    simpa only [eq] using h.right
  · rw [compl_compl,Nat.sub_sub_self (by omega : a ≤ 10)]
    have eq (j : Fin r) : w-v j-(w-1-i+1) = i-v j := by omega
    simpa only [eq] using h.left

def Upper (v : Fin r → ℕ) (w : ℕ) : Prop :=
  ∃ S i a, Split v S i a ∧ i < w ∧ 5*w ≤ 10*i+a

theorem oriented (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 4*r+1 ≤ 5*w) :
    Upper v w ∨ Upper (fun j => w-v j) w := by
  obtain ⟨S,p⟩ := peak v 1
  let i := (8*S.card+1)/10
  let a := (8*S.card+1)%10
  have e : 8*S.card+1 = 10*i+a := by unfold i a; omega
  have ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 := by unfold a; omega
  have q := split_at p e ha
  have size : S.card ≤ r := (card_le_univ S).trans_eq (Fintype.card_fin r)
  have hw : i < w := by omega
  by_cases h : 5*w ≤ 10*i+a
  · exact Or.inl ⟨S,i,a,q,hw,h⟩
  exact Or.inr ⟨_,_,_,reverse q hw hv,by omega,by omega⟩

theorem left_cost (h : Split v S i a) (hw : 5 ≤ w) (hi : i < w) :
    480*(∑ j ∈ S, (4:ℕ)^(v j)) ≤ factor a * 4^i := by
  have ha := h.odd
  have hi' : ∀ j ∈ S, i-v j ≤ w := fun _ _ => (Nat.sub_le ..).trans hi.le
  have g := mass h.left (by omega) hw hi'
  have move (j) (hj : j ∈ S) : 4^(w-(i-v j)) = 4^(v j) * (4:ℕ)^(w-i) := by
    have := h.low j hj
    rw [← pow_add,show w-(i-v j) = v j+(w-i) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(w-i))
  rw [mul_assoc,mul_assoc (factor a),← pow_add, Nat.add_sub_of_le hi.le,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans g

theorem right_cost (h : Split v S i a) (hw : 5 ≤ w) (hi : i < w)
    (hv : ∀ j, v j ≤ w) :
    480*(∑ j ∈ Sᶜ, (4:ℕ)^(w-v j)) ≤ factor (10-a) * 4^(w-(i+1)) := by
  have ha := h.odd
  have hi' : ∀ j ∈ Sᶜ, v j-(i+1) ≤ w := fun j _ => (Nat.sub_le ..).trans (hv j)
  have g := mass h.right (by omega) hw hi'
  have move (j) (hj : j ∈ Sᶜ) :
      4^(w-(v j-(i+1))) = 4^(w-v j) * (4:ℕ)^(i+1) := by
    have := h.high j hj
    have := hv j
    rw [← pow_add,show w-(v j-(i+1)) = w-v j+(i+1) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(i+1))
  rw [mul_assoc,mul_assoc (factor _),← pow_add, Nat.sub_add_cancel hi,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans g

end PrimeOrb.Sides
#print axioms PrimeOrb.Sides.split_at
#print axioms PrimeOrb.Sides.reverse
#print axioms PrimeOrb.Sides.left_cost
#print axioms PrimeOrb.Sides.right_cost
#print axioms PrimeOrb.Sides.oriented
