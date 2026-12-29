import PrimeOrbOddRows29

/-! A common list of original row indices and integer coefficients.
The endpoint U is inclusive. R = (U-1)/(L-1) counts admissible levels. -/

noncomputable section
namespace FieldTarget.OddRows
open Finset
open LiuParity (track)
variable {V : Type*} [AddCommGroup V]

def radius (L U : ℕ) := (U-1)/(L-1)

def slots (L U : ℕ) :=
  (((Ioc 0 (radius L U)).image fun k => half (U/k)) ∪
    ((Ioc 0 (radius L U / 2)).image fun j => half (U/(2*j)+1))).filter
    (fun n => half L ≤ n ∧ n ≤ half U)

theorem slots_card (L U : ℕ) :
    (slots L U).card ≤ radius L U + radius L U / 2 := by
  unfold slots
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  simp

theorem slots_range {L U n : ℕ} (hn : n ∈ slots L U) :
    L ≤ 2*n ∧ 2*n ≤ U+1 := by
  have h := (mem_filter.mp hn).2
  unfold half at h
  omega

def Near (U k m : ℕ) : Prop := k*m < U + k ∧ U < k*m + k

theorem near_root (U : ℕ) {k : ℕ} (hk : 0 < k) : Near U k (U/k) := by
  have := Nat.div_add_mod U k
  have := Nat.mod_lt U hk
  unfold Near
  omega

theorem near_child {U k m a : ℕ} (h : Near U k m)
    (lo : m ≤ 2*a+1) (hi : 2*a ≤ m+1) : Near U (2*k) a := by
  have hl := Nat.mul_le_mul_left k lo
  have hh := Nat.mul_le_mul_left k hi
  constructor <;> nlinarith [h.1, h.2]

theorem near_slot {L U k m : ℕ} (hL : 2 ≤ L)
    (hk : 0 < k) (hm : L ≤ m) (hu : m ≤ U) (h : Near U k m)
    (he : m = U/k ∨ 2 ∣ k) : half m ∈ slots L U := by
  have hr : k ≤ radius L U := by
    unfold radius
    rw [Nat.le_div_iff_mul_le (by omega : 0 < L-1)]
    have hh := Nat.mul_le_mul_left k hm
    have eq := Nat.mul_add k (L-1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mul_one] at eq
    have := h.1
    omega
  refine mem_filter.mpr ⟨?_, by unfold half; omega⟩
  by_cases eq : m = U/k
  · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨k, mem_Ioc.mpr ⟨hk,hr⟩, by rw [eq]⟩))
  have ha : m = U/k+1 := by
    have := Nat.div_add_mod U k
    have hm' : U/k < m := by
      by_contra! hle
      have := Nat.mul_le_mul_left k hle
      have h2 := Nat.mul_div_le U k
      have h3 := h.2
      have h4 := Nat.mul_le_mul_left k (show m+1 ≤ U/k by omega)
      rw [Nat.mul_add, Nat.mul_one] at h4
      omega
    have hhi : m < U/k+2 := by
      by_contra! hle
      have h1 := Nat.mul_le_mul_left k hle
      rw [Nat.mul_add, Nat.mul_two] at h1
      have h2 := h.1
      have h3 := Nat.mod_lt U hk
      omega
    omega
  obtain ⟨j, rfl⟩ := he.resolve_left eq
  exact mem_union.mpr (Or.inr (mem_image.mpr ⟨j, mem_Ioc.mpr (by omega), by rw [ha]⟩))

variable {L U : ℕ} {e f : ℕ → V}

theorem recover_congr (hL : 2 ≤ L) (he : ∀ n ∈ slots L U, e n = f n)
    (m : ℕ) (hu : m ≤ U) (k : ℕ) (hk : 0 < k) (hk' : 2 ∣ k)
    (h : Near U k m) : recover L e m = recover L f m := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    conv_lhs => rw [recover]
    conv_rhs => rw [recover]
    split_ifs with hm
    · have hi := he _ (near_slot hL hk hm.1 hu h (Or.inr hk'))
      rw [hi,
        ih (half m) (by unfold half; omega) (by unfold half; omega) (2*k) (by omega)
          (dvd_mul_right _ _) (near_child h (by unfold half; omega) (by unfold half; omega)),
        ih (m/2) (by omega) (by omega) (2*k) (by omega) (dvd_mul_right _ _)
          (near_child h (by omega) (by omega))]
    · rfl

theorem inverse_congr (hL : 2 ≤ L) (he : ∀ n ∈ slots L U, e n = f n) :
    inverse L U e = inverse L U f := by
  refine sum_congr rfl fun u hu => ?_
  have hk := (mem_Ioc.mp hu).1
  have hr := near_root U hk
  have hb := Nat.div_le_self U u
  unfold oddRead
  split_ifs with ho hm
  · rw [he _ (near_slot hL hk hm hb hr (Or.inl rfl)),
      recover_congr hL he _ (by unfold half; omega) (2*u) (by omega)
        (dvd_mul_right _ _) (near_child hr (by unfold half; omega) (by unfold half; omega))]
  all_goals rfl

variable {W : Type*} [AddCommGroup W]

theorem recover_map (g : V →+ W) (e : ℕ → V) (L m : ℕ) :
    g (recover L e m) = recover L (fun n => g (e n)) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    conv_lhs => rw [recover]
    conv_rhs => rw [recover]
    split_ifs with hm
    · rw [map_add, map_add, ih (half m) (by unfold half; omega), ih (m/2) (by omega)]
    · exact map_zero g

theorem inverse_map (g : V →+ W) (e : ℕ → V) (L U : ℕ) :
    g (inverse L U e) = inverse L U (fun n => g (e n)) := by
  rw [inverse, inverse, map_sum]
  refine sum_congr rfl fun u _ => ?_
  unfold oddRead
  split_ifs <;> simp only [map_zsmul, map_add, map_zero, recover_map]

def unit (n i : ℕ) : ℤ := if i = n then 1 else 0
def weights (L U : ℕ) : ℕ → ℤ := inverse L U unit

def pair (S : Finset ℕ) (e : ℕ → V) : (ℕ → ℤ) →+ V where
  toFun w := ∑ i ∈ S, w i • e i
  map_zero' := by simp
  map_add' a b := by simp [add_smul, sum_add_distrib]

theorem weighted (hL : 2 ≤ L) (U : ℕ) (e : ℕ → V) :
    (∑ n ∈ slots L U, weights L U n • e n) = inverse L U e := by
  change (pair (slots L U) e) (inverse L U unit) = _
  rw [inverse_map]
  apply inverse_congr hL
  intro n hn
  change (∑ i ∈ slots L U, unit n i • e i) = e n
  rw [sum_eq_single_of_mem n hn]
  · simp [unit]
  · intro i _ hi
    simp [unit,hi]

/-- The same list of integer coefficients recovers every assignment of odd marks. -/
theorem sparse (hL : 2 ≤ L) {x : ℕ → V} (hx : Supported L x) (U : ℕ) :
    (∑ n ∈ slots L U, weights L U n • track x (2*n)) = ∑ d ∈ Ioc 0 U, x d :=
  (weighted hL U (fun n => track x (2*n))).trans (exact_total hL hx U)

end FieldTarget.OddRows
end
#print axioms FieldTarget.OddRows.slots_card
#print axioms FieldTarget.OddRows.slots_range
#print axioms FieldTarget.OddRows.inverse_congr
#print axioms FieldTarget.OddRows.weighted
#print axioms FieldTarget.OddRows.sparse
