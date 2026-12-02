import CylinderCornerReadout
import QuaternionPlaceMatrices

/-! Integral quaternion representatives for the ordered root labels of the
discriminant -23 sextic.  Products are kept integral by clearing the harmless
scalar in the quaternion for a turn. -/
namespace FieldTarget.CylinderWindows

open PrimeHorn Finset

private instance : DecidableEq (Quaternion ℤ) := fun a b =>
  decidable_of_iff (Quaternion.equivProd ℤ a = Quaternion.equivProd ℤ b)
    (Quaternion.equivProd ℤ).injective.eq_iff

def axisI {R : Type*} [CommRing R] : Quaternion R := ⟨0,1,0,0⟩
def axisJ {R : Type*} [CommRing R] : Quaternion R := ⟨0,0,1,0⟩
def axisK {R : Type*} [CommRing R] : Quaternion R := ⟨0,0,0,1⟩

def cornerMarkOver (R : Type*) [CommRing R] : Fin 3 → Quaternion R :=
  ![axisI - axisJ, axisJ + axisK, -(axisK + axisI)]

abbrev cornerMark : Fin 3 → Quaternion ℤ := cornerMarkOver ℤ

def turnQuat : Quaternion ℤ := ⟨1,-1,-1,1⟩
def swapQuat : Quaternion ℤ := axisI + axisK

/-- Each label has a different zero imaginary coordinate. This distinction
survives reduction modulo every integer greater than one, including two. -/
theorem cornerMarkOver_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (cornerMarkOver R) := by
  intro a b h
  have hi := congrArg (fun q : Quaternion R => q.imI) h
  have hj := congrArg (fun q : Quaternion R => q.imJ) h
  have hk := congrArg (fun q : Quaternion R => q.imK) h
  fin_cases a <;> fin_cases b <;> simp_all [cornerMarkOver, axisI, axisJ, axisK]

theorem cornerMark_injective : Function.Injective cornerMark := cornerMarkOver_injective ℤ

theorem marks_center_and_norm :
    cornerMark 0 + cornerMark 1 + cornerMark 2 = 0 ∧
      ∀ a : Fin 3, Quaternion.normSq (cornerMark a) = 2 := by decide +kernel

theorem marks_irreducible (a : Fin 3) : Irreducible (cornerMark a) := by
  apply QuaternionPlaceMatrices.intQuaternion_irreducible_of_prime_norm
  rw [marks_center_and_norm.2 a]
  decide +kernel

/-- In Hamilton's basis the proposed word and fourth power can be read exactly. -/
theorem hamilton_word_values :
    (axisI * axisJ^2 * axisK^3 : Quaternion ℤ) = -axisJ ∧
    (axisK^4 : Quaternion ℤ) = 1 ∧ (axisI^2 : Quaternion ℤ) = -1 := by decide +kernel

/-- Right multiplication by the chosen imaginary unit keeps an arbitrary
quaternion coefficient. This works over every commutative coefficient ring. -/
theorem nested_mark_recovers {R : Type*} [CommRing R] (q : Quaternion R) :
    ((axisI + q * axisJ) - axisI) * (-axisJ) = q := by
  have hj : (axisJ : Quaternion R) * (-axisJ) = 1 := by
    apply Quaternion.ext <;> simp [axisJ]
  rw [add_sub_cancel_left, mul_assoc, hj, mul_one]

/-- The basepoint and imaginary axis may both depend on the prime. The axis
used at this prime, once recorded, suffices to invert its paint. -/
theorem recorded_axis_recovers {R : Type*} [Ring R] (base q J : R) (hJ : J * J = -1) :
    ((base + q * J) - base) * (-J) = q := by
  rw [add_sub_cancel_left, mul_assoc, mul_neg, hJ, neg_neg, mul_one]

theorem transport_of_j :
    turnQuat * axisJ = (-axisK) * turnQuat ∧ swapQuat * axisJ = (-axisJ) * swapQuat := by
  decide +kernel

/-- A coefficient and an unrecorded axis can change sign simultaneously. -/
theorem hidden_axis_ambiguity :
    (axisI + (1 : Quaternion ℤ) * axisJ) = axisI + (-1 : Quaternion ℤ) * (-axisJ) ∧
    (axisJ : Quaternion ℤ) ≠ -axisJ := by decide +kernel

def turnIndex : Fin 3 → Fin 3 := ![1,2,0]
def swapIndex : Fin 3 → Fin 3 := ![1,0,2]

theorem generator_actions :
    (∀ a, turnQuat * cornerMark a = cornerMark (turnIndex a) * turnQuat) ∧
    (∀ a, swapQuat * cornerMark a = cornerMark (swapIndex a) * swapQuat) ∧
    Quaternion.normSq turnQuat = 4 ∧ Quaternion.normSq swapQuat = 2 := by decide +kernel

/-- There is exactly one permutation of three slots with prescribed parity
and prescribed image of a single known slot. -/
theorem one_image_and_parity (a : Fin 3) (g h : TrianglePose)
    (hs : Equiv.Perm.sign g = Equiv.Perm.sign h)
    (hm : cornerMark (g a) = cornerMark (h a)) : g = h := by
  have H : ∀ t : Fin 3, ∀ b c : TrianglePose,
      Equiv.Perm.sign b = Equiv.Perm.sign c → b t = c t → b = c := by decide +kernel
  exact H a g h hs (cornerMark_injective hm)

/-- One observed quaternion label at every position together with the
parities determines the entire chronological sequence of Frobenius actions. -/
theorem path_recovered_from_one_label (s t : ℕ → TrianglePose) (i : Fin 3)
    (hs : ∀ n, Equiv.Perm.sign (s n) = Equiv.Perm.sign (t n))
    (hm : ∀ n, cornerMark (orderedPose s n i) = cornerMark (orderedPose t n i)) : s = t := by
  funext n
  apply one_image_and_parity (orderedPose s n i) _ _ (hs n)
  have h := hm (n+1)
  change cornerMark ((s n) (orderedPose s n i)) = cornerMark ((t n) (orderedPose t n i)) at h
  rwa [← cornerMark_injective (hm n)] at h

def cornerWord : Fin 6 → Quaternion ℤ :=
  ![1, turnQuat, turnQuat^2, swapQuat, turnQuat * swapQuat, turnQuat^2 * swapQuat]

def realizesSlots (w : Fin 6) (g : TrianglePose) : Prop :=
  ∀ t, cornerWord w * cornerMark t = cornerMark (g t) * cornerWord w

instance (w : Fin 6) (g : TrianglePose) : Decidable (realizesSlots w g) :=
  inferInstanceAs (Decidable (∀ t, cornerWord w * cornerMark t = cornerMark (g t) * cornerWord w))

set_option maxRecDepth 8192 in
theorem unique_word_for_slots :
    (∀ w, cornerWord w ≠ 0) ∧
    ∀ g : TrianglePose, ∃ w, realizesSlots w g ∧ ∀ v, realizesSlots v g → v = w := by
  decide +kernel

/-- Apply the six-word result to the actual Frobenius, in an arbitrary
orientation inherited from the primes preceding p. -/
theorem actual_step_has_quaternion_word (P : PlaceChoices) (p : ℕ) :
    ∃ w : Fin 6, cornerWord w ≠ 0 ∧ ∀ t : Fin 3,
      cornerWord w * cornerMark (orderedPose (sexticStep P) p t) =
        cornerMark (orderedPose (sexticStep P) (p+1) t) * cornerWord w := by
  obtain ⟨w, hw, _⟩ := unique_word_for_slots.2 (sexticStep P p)
  exact ⟨w, unique_word_for_slots.1 w, fun t => hw (orderedPose (sexticStep P) p t)⟩

/-- The log mass obtained from one actual quaternion label and the quadratic
base has the exact sextic prime-box value on every finite unramified shell. -/
theorem shell_from_one_quaternion_mark (P : PlaceChoices) (i : Fin 3) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 23) :
    (∑ p ∈ s, discriminant23PrimeLogWeight p) =
      3 * (∑ p ∈ s, if Equiv.Perm.sign (sexticStep P p) = 1 ∧
        cornerMark (orderedPose (sexticStep P) (p+1) i) ≠
          cornerMark (orderedPose (sexticStep P) p i) then Real.log p else 0) -
      2 * (∑ p ∈ s, if Equiv.Perm.sign (sexticStep P p) = 1 then Real.log p else 0) := by
  have hne (a b : Fin 3) : (cornerMark a ≠ cornerMark b) ↔ a ≠ b :=
    not_congr cornerMark_injective.eq_iff
  simpa only [hne] using shell_from_one_corner P i s hs

/-- For any group acting on labels, a quotient reading and one marked image
determine the action element precisely when the quotient kernel has trivial
stabilizer at that label. -/
theorem quotient_and_one_label_iff {G H X : Type*} [Group G] [Group H] [MulAction G X]
    (π : G →* H) (x : X) :
    Function.Injective (fun g : G => (π g, g • x)) ↔
      ∀ k : G, π k = 1 → k • x = x → k = 1 := by
  constructor
  · intro hinj k hπ hx
    apply hinj
    exact Prod.ext (hπ.trans π.map_one.symm) (hx.trans (one_smul G x).symm)
  · intro h a b he
    have hπ : π a = π b := congrArg Prod.fst he
    have hx : a • x = b • x := congrArg Prod.snd he
    have hk : b⁻¹ * a = 1 := h _
      (by rw [map_mul, map_inv, hπ, inv_mul_cancel])
      (by rw [mul_smul, hx, inv_smul_smul])
    calc
      a = b * (b⁻¹ * a) := by simp
      _ = b := by rw [hk, mul_one]

#print axioms cornerMarkOver_injective
#print axioms cornerMark_injective
#print axioms marks_center_and_norm
#print axioms marks_irreducible
#print axioms hamilton_word_values
#print axioms nested_mark_recovers
#print axioms recorded_axis_recovers
#print axioms transport_of_j
#print axioms hidden_axis_ambiguity
#print axioms generator_actions
#print axioms one_image_and_parity
#print axioms path_recovered_from_one_label
#print axioms unique_word_for_slots
#print axioms actual_step_has_quaternion_word
#print axioms shell_from_one_quaternion_mark
#print axioms quotient_and_one_label_iff

end FieldTarget.CylinderWindows
