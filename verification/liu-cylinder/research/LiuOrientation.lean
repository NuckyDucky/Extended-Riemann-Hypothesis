import LiuCylinderReturn
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Vandermonde

/-! The two oriented classes in Liu, pp. 103 and 127.
Choose the ordered roots so that translation by one is the plus class.
The calculation takes a permutation as input, with no assumed Frobenius data. -/
namespace CylinderWeilTrace.Liu.Orientation
open Equiv Equiv.Perm Finset ArithmeticFunction
noncomputable section

abbrev S := Perm (ZMod 5)
abbrev A := alternatingGroup (ZMod 5)
def shift : S := Equiv.addLeft 1

theorem shift_apply (k : ℕ) (x : ZMod 5) : (shift ^ k) x = k + x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    change 1 + ((k : ZMod 5) + x) = (↑(k+1) : ZMod 5) + x
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_comm 1]

theorem shift_order : orderOf shift = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Perm.ext
    intro x
    rw [shift_apply, ZMod.natCast_self, zero_add, Perm.one_apply]
  · intro h
    have hz := shift_apply 1 0
    rw [h, one_pow, Perm.one_apply, Nat.cast_one, add_zero] at hz
    exact zero_ne_one hz

private theorem cycle_of_order {g : S} (hg : orderOf g = 5) :
    g.IsCycle ∧ g.supportFinset.card = 5 := by
  have hbound := card_le_univ g.supportFinset
  rw [ZMod.card] at hbound
  have hc := isCycle_of_prime_order (σ := g) (by rw [hg]; decide) (by omega)
  exact ⟨hc, hc.orderOf.symm.trans hg⟩

theorem is_five_cycle (g : S) :
    IsConj shift g ↔ orderOf g = 5 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := isConj_iff.mp h
    exact (SemiconjBy.orderOf_eq p (mul_inv_eq_iff_eq_mul.mp hp)).symm.trans shift_order
  · intro hg
    obtain ⟨hs,hs'⟩ := cycle_of_order shift_order
    obtain ⟨hc,hc'⟩ := cycle_of_order hg
    exact hs.isConj hc (hs'.trans hc'.symm)

theorem shift_even : sign shift = 1 := by
  obtain ⟨hc,hn⟩ := cycle_of_order shift_order
  rw [hc.sign,hn]
  decide

/-- Changing the starting point of the orbit amounts to an even translation. -/
theorem centralizer {p : S} (hp : Commute p shift) :
    p = shift ^ (p 0).val ∧ sign p = 1 := by
  have he : p = shift ^ (p 0).val := by
    apply Perm.ext
    intro x
    have h := congrArg (fun a : S => a 0) (hp.pow_right x.val).eq
    change p ((shift ^ x.val) 0) = (shift ^ x.val) (p 0) at h
    rw [shift_apply, shift_apply, ZMod.natCast_zmod_val, add_zero] at h
    rw [h, shift_apply, ZMod.natCast_zmod_val, add_comm]
  refine ⟨he, ?_⟩
  exact (congrArg sign he).trans (by rw [map_pow, shift_even, one_pow])

open scoped Classical in
def orientation (g : S) : ℤ :=
  if h : IsConj shift g then ↑(sign (isConj_iff.mp h).choose) else 0

/-- Every conjugator gives the same value. -/
theorem from_conjugator (p : S) : orientation (p * shift * p⁻¹) = ↑(sign p) := by
  have h : IsConj shift (p * shift * p⁻¹) := isConj_iff.mpr ⟨p,rfl⟩
  let q := (isConj_iff.mp h).choose
  have hq : q * shift * q⁻¹ = p * shift * p⁻¹ := (isConj_iff.mp h).choose_spec
  have hcomm : Commute (p⁻¹ * q) shift := by
    unfold Commute SemiconjBy
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp hq]
    simp [mul_assoc]
  have he := (centralizer hcomm).2
  rw [map_mul, map_inv, inv_mul_eq_one] at he
  rw [orientation, dite_eq_left h]
  exact congrArg Units.val he.symm

theorem oriented_iff (g : S) : orientation g ≠ 0 ↔ orderOf g = 5 := by
  rw [← is_five_cycle]
  by_cases h : IsConj shift g
  · rw [orientation, dite_eq_left h]
    exact iff_of_true (Units.ne_zero _) h
  · rw [orientation, dite_eq_right h]
    exact iff_of_false (not_not.mpr rfl) h

theorem relabel (p g : S) : orientation (p * g * p⁻¹) = ↑(sign p) * orientation g := by
  have hpg : IsConj g (p * g * p⁻¹) := isConj_iff.mpr ⟨p,rfl⟩
  by_cases h : IsConj shift g
  · obtain ⟨q,rfl⟩ := isConj_iff.mp h
    have he : p * (q * shift * q⁻¹) * p⁻¹ = p*q * shift * (p*q)⁻¹ := by
      simp [mul_assoc]
    rw [he, from_conjugator, from_conjugator, map_mul, Units.val_mul]
  · have hn : ¬IsConj shift (p * g * p⁻¹) := fun h' => h (h'.trans hpg.symm)
    rw [orientation, dite_eq_right hn, orientation, dite_eq_right h, mul_zero]

/-- Conjugacy *in the alternating group*, restricted to actual five-cycles. -/
theorem same_class {g h : A} (hg : orderOf g.val = 5) (hh : orderOf h.val = 5) :
    IsConj g h ↔ orientation g.val = orientation h.val := by
  rw [isConj_iff]
  constructor
  · rintro ⟨p,rfl⟩
    change _ = orientation (p.val * g.val * p.val⁻¹)
    rw [relabel, mem_alternatingGroup.mp p.property, Units.val_one, one_mul]
  · intro he
    obtain ⟨p,hp⟩ := isConj_iff.mp ((is_five_cycle _).mpr hg)
    obtain ⟨q,hq⟩ := isConj_iff.mp ((is_five_cycle _).mpr hh)
    rw [← hp, ← hq, from_conjugator, from_conjugator] at he
    have hs : sign p = sign q := Units.ext he
    refine ⟨⟨q*p⁻¹, mem_alternatingGroup.mpr (by rw [map_mul, map_inv, hs, mul_inv_cancel])⟩, ?_⟩
    apply Subtype.ext
    change q*p⁻¹ * g.val * (q*p⁻¹)⁻¹ = h.val
    rw [← hp, ← hq]
    simp [mul_assoc]

/-- Multiplication by two fixes zero and cycles the other four indices. -/
private def twice : S :=
  swap 1 3 * swap 1 4 * swap 1 2

private theorem twice_odd : sign twice = -1 := by
  unfold twice
  rw [Perm.sign_mul, Perm.sign_mul, sign_swap (by decide), sign_swap (by decide), sign_swap (by decide)]
  decide

private theorem shift_power (k : ℕ) : orientation (shift ^ k) = chi k := by
  have hchi : chi k = chi (k % 5) := by
    unfold chi
    rw [← ZMod.val_natCast 5 k, ZMod.natCast_zmod_val]
  have horder : shift ^ 5 = 1 := by simpa only [shift_order] using pow_orderOf_eq_one shift
  have hm := Nat.mod_lt k (by decide : 0 < 5)
  rw [pow_eq_pow_mod k horder, hchi]
  generalize k % 5 = r at *
  interval_cases r
  · rw [pow_zero]
    have he : ¬IsConj shift 1 := by rw [is_five_cycle, orderOf_one]; decide
    rw [orientation, dite_eq_right he]
    decide
  · rw [pow_one, show orientation shift = 1 from by simpa using from_conjugator 1]
    decide
  · have he : twice * shift * twice⁻¹ = shift^2 := by apply Perm.ext; decide +kernel
    rw [← he, from_conjugator, twice_odd]
    decide
  · have he : twice^3 * shift * (twice^3)⁻¹ = shift^3 := by apply Perm.ext; decide +kernel
    rw [← he, from_conjugator, map_pow, twice_odd]
    decide
  · have he : twice^2 * shift * (twice^2)⁻¹ = shift^4 := by apply Perm.ext; decide +kernel
    rw [← he, from_conjugator, map_pow, twice_odd]
    decide

/-- For any permutation of these five roots, including all non-five-cycles.
The exponent may be zero or a multiple of five. -/
theorem orientation_power (g : S) (k : ℕ) :
    orientation (g ^ k) = chi k * orientation g := by
  by_cases hg : orderOf g = 5
  · obtain ⟨p, hp⟩ := isConj_iff.mp ((is_five_cycle _).mpr hg)
    rw [← hp, conj_pow, relabel, shift_power, from_conjugator, mul_comm]
  · have hn : orderOf (g ^ k) ≠ 5 := by
      intro hpow
      obtain ⟨hc, hcard⟩ := cycle_of_order hpow
      have hsub : g.supportFinset ⊆ (g ^ k).supportFinset := by
        have heq : (g ^ k).supportFinset = univ := by
          apply eq_of_subset_of_card_le (subset_univ _)
          rw [card_univ, ZMod.card, hcard]
        rw [heq]
        exact subset_univ _
      have hl := card_le_univ g.supportFinset
      rw [ZMod.card] at hl
      have hh := card_le_card (supportFinset_pow_subset g k)
      apply hg
      rw [(hc.of_pow hsub).orderOf]
      omega
    have h₀ : orientation g = 0 := not_ne_iff.mp (fun h => hg ((oriented_iff _).mp h))
    have h₁ : orientation (g^k) = 0 := not_ne_iff.mp (fun h => hn ((oriented_iff _).mp h))
    rw [h₀,h₁,mul_zero]

/-- The positive and negative conjugacy classes of the alternating group. -/
def base : A := ⟨shift, mem_alternatingGroup.mpr shift_even⟩

theorem two_classes {g : A} (hg : orderOf g.val = 5) :
    (IsConj base g ↔ orientation g.val = 1) ∧
    (IsConj (base^2) g ↔ orientation g.val = -1) ∧
    (IsConj base g ∨ IsConj (base^2) g) := by
  have h₁ : orientation base.val = 1 := by simpa [base] using from_conjugator 1
  have h₂ : orientation (base^2).val = -1 := by
    change orientation (shift^2) = -1
    rw [shift_power]
    decide
  have ho : orderOf (base^2).val = 5 := (oriented_iff _).mp (by rw [h₂]; decide)
  rw [same_class (g:=base) shift_order hg, same_class ho hg, h₁, h₂]
  refine ⟨eq_comm, eq_comm, ?_⟩
  obtain ⟨p,hp⟩ := isConj_iff.mp ((is_five_cycle _).mpr hg)
  rw [← hp, from_conjugator]
  rcases Int.units_eq_one_or (sign p) with h|h <;> simp [h]

/-- The actual oriented power classes satisfy the original Möbius rule. -/
theorem oriented_inverse (g : S) (k : ℕ) :
    (∑ d ∈ k.divisors, moebius d * chi d * orientation (g ^ (k/d))) =
      if k=1 then orientation g else 0 := by
  simp_rw [orientation_power]
  exact five_inverse (orientation g) k

/-- Starting at any root x, the orbit ordering realizes the conjugator sign. -/
theorem orbit_order {g : S} (hg : orderOf g = 5) (x : ZMod 5) :
    ∃ q : S, (∀ i : ZMod 5, q i = (g ^ i.val) x) ∧ orientation g = ↑(sign q) := by
  obtain ⟨p, hp⟩ := isConj_iff.mp ((is_five_cycle _).mpr hg)
  refine ⟨p * shift ^ (p⁻¹ x).val, fun i => ?_, ?_⟩
  · rw [← hp, conj_pow]
    simp only [Perm.mul_apply, shift_apply, ZMod.natCast_zmod_val]
    rw [add_comm]
  · rw [← hp, from_conjugator, map_mul, map_pow, shift_even, one_pow, mul_one]

/-- Liu's p. 103 orientation test, for a fixed ordering r of the roots.
The reference determinant must distinguish its two signs to decode a class. -/
theorem orbit_vandermonde {R : Type} [CommRing R] (r : ZMod 5 → R) {g : S}
    (hg : orderOf g = 5) (x : ZMod 5) :
    (Matrix.vandermonde fun i : Fin 5 => r ((g ^ i.val) x)).det =
      (orientation g : R) * (Matrix.vandermonde fun i : Fin 5 => r i).det := by
  obtain ⟨q, hq, hs⟩ := orbit_order hg x
  let M := Matrix.vandermonde (fun i : Fin 5 => r i)
  have hm : Matrix.vandermonde (fun i : Fin 5 => r ((g ^ i.val) x)) =
      M.submatrix (q : Perm (Fin 5)) id := by
    ext i j
    exact congrArg (fun z : ZMod 5 => r z ^ j.val) (hq i).symm
  rw [hm, hs]
  exact Matrix.det_permute (n:=Fin 5) q M

/-- A five-cycle and its square are separated in A₅ even though all the
original subgroup membership tests agree at every power. -/
theorem square_contrast {g : A} (hg : orderOf g.val = 5) :
    ¬IsConj g (g^2) ∧
    ∀ (k : ℕ) (H : Subgroup A) (x : A), x⁻¹*g^k*x ∈ H ↔ x⁻¹*(g^2)^k*x ∈ H := by
  have hpow : g^5 = 1 := by
    apply Subtype.ext
    change g.val^5 = 1
    simpa only [hg] using pow_orderOf_eq_one g.val
  have hne := (oriented_iff _).mpr hg
  have hneg : orientation (g^2).val = -orientation g.val := by
    change orientation (g.val^2) = _
    rw [orientation_power, show chi 2 = -1 by decide, neg_one_mul]
  have h2 := (oriented_iff (g^2).val).mp (by rw [hneg]; exact neg_ne_zero.mpr hne)
  rw [same_class hg h2, hneg]
  exact ⟨by omega, same_subgroups g hpow⟩

/-- The reference determinant and its negative must be distinct.
This does not require the coefficient ring to be a field. -/
theorem decode_vandermonde {R : Type} [CommRing R] (r : ZMod 5 → R) {g : A}
    (hg : orderOf g.val = 5) (x : ZMod 5)
    (D : R) (hD : (Matrix.vandermonde fun i : Fin 5 => r i).det = D) (hne : D ≠ -D) :
    let V := (Matrix.vandermonde fun i : Fin 5 => r ((g.val ^ i.val) x)).det
    (V = D ↔ IsConj base g) ∧ (V = -D ↔ IsConj (base^2) g) := by
  dsimp only
  obtain ⟨h₁,h₂,hc⟩ := two_classes hg
  rw [orbit_vandermonde r hg x, hD, h₁, h₂]
  rcases hc with h|h
  · simp [h₁.mp h,hne]
  · simp [h₂.mp h,Ne.symm hne]

#print axioms shift_apply
#print axioms shift_order
#print axioms is_five_cycle
#print axioms shift_even
#print axioms centralizer
#print axioms from_conjugator
#print axioms oriented_iff
#print axioms relabel
#print axioms same_class
#print axioms orientation_power
#print axioms two_classes
#print axioms oriented_inverse
#print axioms orbit_order
#print axioms orbit_vandermonde
#print axioms square_contrast
#print axioms decode_vandermonde

end
end CylinderWeilTrace.Liu.Orientation
