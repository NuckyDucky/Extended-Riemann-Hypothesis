import PrimeOrbMinorLocal29

/-!
# Visibility of an omitted width column

Generalize the local cofactor proof in PrimeOrbMinorLocal29 to arbitrary
height. Keep the full rational rank bound until the final specialization.
-/
noncomputable section
namespace PrimeOrb.Triangle.Minor
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1700000
variable {w r d : ℕ} {X : Type} [Fintype X]

/-- A response outside the rational span admits a short integer witness
when the number of bits per observation times the rank fits. -/
theorem witness_at {C : ℕ} (Y : X → ℤ) (B : Fin r → X → ℤ)
    (no : (fun x => (Y x : ℚ)) ∉ features B)
    (mass : ∀ x, |Y x| + (∑ j, |B j x|) ≤ 2^d)
    (size : d * Module.finrank ℚ (features B) ≤ C*w) :
    ∃ f : X → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, (∑ x, f x * B j x) = 0) ∧ (∑ x, f x * Y x) ≠ 0 := by
  let v : Fin r → X → ℚ := fun i x => (B i x : ℚ)
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' ℚ v
  let := Fintype.ofInjective a inj
  have card : Fintype.card J = Module.finrank ℚ (features B) := by
    rw [← finrank_span_eq_card li,span]; rfl
  let F : Option J → X → ℤ := fun i x =>
    match i with
    | none => Y x
    | some j => B (a j) x
  have low (x : X) : (∑ i, |F i x|) ≤ 2^d := by
    rw [Fintype.sum_option]
    apply le_trans _ (mass x)
    change |Y x| + (∑ j, |B (a j) x|) ≤ _
    apply add_le_add_right
    have subset : univ.image a ⊆ (univ : Finset (Fin r)) := subset_univ _
    have hs : (∑ i ∈ univ.image a, |B i x|) ≤ ∑ i, |B i x| :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => abs_nonneg _)
    rwa [sum_image inj.injOn] at hs
  have h : LinearIndependent ℚ (fun i x => (F i x : ℚ)) := by
    apply linearIndependent_option.mpr
    refine ⟨li,?_⟩
    change (fun x => (Y x : ℚ)) ∉ Submodule.span ℚ (Set.range (v ∘ a))
    rw [span]
    exact no
  obtain ⟨u,hu,nz⟩ := sample _ h
  let A := Matrix.of fun i k => F i (u k)
  change A.det ≠ 0 at nz
  have room : Room w C A := by
    apply room_of_bound _ d (fun k => low (u k))
    rw [Fintype.card_option,Nat.add_sub_cancel,card]
    exact size
  obtain ⟨f,hf,pair⟩ := Rectangle.place (by positivity : 0 ≤ (2:ℤ)^(C*w)) u hu
    (A.cramer (Pi.single none 1)) (fun k => cramer_bound A _ _ (room k))
  have hit (i : Option J) : (∑ x, f x * F i x) =
      A.det * (Pi.single none 1 : Option J → ℤ) i := by
    rw [pair]
    have g := response A none i 1
    simp only [one_mul] at g
    exact g
  have ortho (y : X → ℚ) (hy : y ∈ Submodule.span ℚ (Set.range (v ∘ a))) :
      ∑ x, (f x : ℚ) * y x = 0 := by
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j,rfl⟩ := hb
      have g := hit (some j)
      rw [Pi.single_eq_of_ne (by simp),mul_zero] at g
      change (∑ x, f x * B (a j) x) = 0 at g
      change (∑ x, (f x : ℚ) * (B (a j) x : ℚ)) = 0
      exact_mod_cast g
    | zero => simp
    | add a b _ _ ih jh => simp [mul_add,sum_add_distrib,ih,jh]
    | smul z a _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(f _)) z]
      rw [← mul_sum,ih,mul_zero]
  refine ⟨f,hf,?_,?_⟩
  · intro j
    have zero := ortho (v j) (by rw [span]; exact Submodule.subset_span ⟨j,rfl⟩)
    unfold v at zero
    exact_mod_cast zero
  · have ne := hit none
    rw [Pi.single_eq_same,mul_one] at ne
    exact ne.trans_ne nz

/-- Integer pivot for an arbitrary list length. One can replace d by any
upper bound on the bits needed to count all columns, including p. -/
theorem visible_of_bits {C : ℕ} (t : Fin (r+1) → Term w) (ht : ∀ j, Binary (t j))
    (p : Fin (r+1))
    (no : (fun x => (read (t p) x : ℚ)) ∉
      features (fun i x => read (t (p.succAbove i)) x))
    (hd : r+1 ≤ 2^d) (cost : (d+2*w)*r ≤ C*w) :
    ∃ f, masks C t p f ∧ pairing f (read (t p)) ≠ 0 := by
  let B := fun i => read (t (p.succAbove i))
  have hr : Module.finrank ℚ (features B) ≤ r := by
    unfold features
    exact (finrank_range_le_card (R:=ℚ) (fun i x => (B i x : ℚ))).trans_eq
      (Fintype.card_fin r)
  have size := (Nat.mul_le_mul_left (d+2*w) hr).trans cost
  have mass (x : Quad w) : |read (t p) x| + (∑ i, |B i x|) ≤ 2^(d+2*w) := by
    have s := sum_le_sum (s := univ)
      (fun i _ => CylinderTest.read_bound _ (ht (p.succAbove i)) x)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    apply le_trans (add_le_add (CylinderTest.read_bound _ (ht p) x) s)
    rw [← one_add_mul,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 1+r ≤ 2^d by omega)
  obtain ⟨f,bound,kill,hit⟩ := witness_at (read (t p)) B no mass size
  refine ⟨f,⟨bound,?_⟩,hit⟩
  intro i ne
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
  exact kill a

def price (w : ℕ) : ℕ := if w ≤ 13 then 33 else 3*(w+1)

/-- At w=13 one pays at most 14·30=420 bits, below the 429-bit budget. -/
theorem visible (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ j, Binary (t j))
    (p : Fin (w+2))
    (no : (fun x => (read (t p) x : ℚ)) ∉
      features (fun i x => read (t (p.succAbove i)) x)) :
    ∃ f, masks (price w) t p f ∧ pairing f (read (t p)) ≠ 0 := by
  unfold price
  split
  · next small =>
      apply visible_of_bits (d:=4) t ht p no (by omega)
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hw
      rw [hu]
      have top : u ≤ 10 := by omega
      linarith only [top,Nat.mul_le_mul_left u top]
  · apply visible_of_bits (d:=w) t ht p no (by have := card_le hw; omega)
    exact le_of_eq (by ring)

end PrimeOrb.Triangle.Minor
end
#print axioms PrimeOrb.Triangle.Minor.witness_at
#print axioms PrimeOrb.Triangle.Minor.visible_of_bits
#print axioms PrimeOrb.Triangle.Minor.visible


