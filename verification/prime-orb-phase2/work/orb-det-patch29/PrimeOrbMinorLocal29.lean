import PrimeOrbMinorExact29

/-! # Local interpolation forced by failure

Select observations first. The number of independent columns on the selected
set controls the multiplier, even for a dependent or very long list.
-/
noncomputable section
namespace PrimeOrb.Triangle.Minor
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1700000
variable {w r d : ℕ} {X : Type} [Fintype X]

def features (B : Fin r → X → ℤ) := Submodule.span ℚ
  (Set.range (fun i x => (B i x : ℚ)))

def score (B : Fin r → X → ℤ) (z : X → Quad w) (x : X) :=
  |target (z x)| + ∑ j, |B j x|

/-- A response outside the rational span admits a short integer witness
when the number of bits per observation times the rank fits. -/
theorem witness (Y : X → ℤ) (B : Fin r → X → ℤ)
    (no : (fun x => (Y x : ℚ)) ∉ features B)
    (mass : ∀ x, |Y x| + (∑ j, |B j x|) ≤ 2^d)
    (size : d * Module.finrank ℚ (features B) ≤ 33*w) :
    ∃ f : X → ℤ, (∀ x, |f x| ≤ 2^(33*w)) ∧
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
  have room : Room w 33 A := by
    apply room_of_bound _ d (fun k => low (u k))
    rw [Fintype.card_option,Nat.add_sub_cancel,card]
    exact size
  obtain ⟨f,hf,pair⟩ := Rectangle.place (by positivity : 0 ≤ (2:ℤ)^(33*w)) u hu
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

/-- The local columns can be divided exactly by arbitrary integer factors. -/
theorem local_exact (t : Fin r → Term w) (bad : ¬ Separates 33 t)
    (z : X → Quad w) (hz : Function.Injective z)
    (B : Fin r → X → ℤ) (c : Fin r → ℤ)
    (eq : ∀ j x, read (t j) (z x) = c j * B j x)
    (mass : ∀ x, score B z x ≤ 2^d)
    (size : d * Module.finrank ℚ (features B) ≤ 33*w) :
    (fun x => (target (z x) : ℚ)) ∈ features B := by
  by_contra no
  obtain ⟨f,hf,kill,ne⟩ := witness (fun x => target (z x)) B no mass size
  obtain ⟨g,hg,transfer⟩ := Rectangle.place (by positivity : 0 ≤ (2:ℤ)^(33*w)) z hz f hf
  apply bad
  refine ⟨g,hg,?_,?_⟩
  · intro j
    rw [transfer]
    simp_rw [eq,mul_left_comm (f _) (c j)]
    rw [← mul_sum,kill,mul_zero]
  · rw [transfer]
    exact ne

def restricted (t : Fin r → Term w) (z : X → Quad w) (i : Fin r) (x : X) :=
  read (t i) (z x)

theorem rank_eleven (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 33 t) (z : X → Quad w) (hz : Function.Injective z)
    (hr : Module.finrank ℚ (features (restricted t z)) ≤ 11) :
    (fun x => (target (z x) : ℚ)) ∈ features (restricted t z) := by
  apply local_exact (d := 3*w) t bad z hz _ (fun _ => 1) (by simp [restricted])
  · intro x
    have small : ∀ i : Option (Fin (w+2)), |augmented t i (z x)| ≤ 2^(2*w) := by
      rintro (_|j)
      · change |target (z x)| ≤ _
        unfold target
        split
        · rw [abs_one]; exact one_le_pow₀ (by decide)
        · rw [abs_zero]; positivity
      · exact CylinderTest.read_bound _ (ht j) _
    have le := sum_le_sum (s := univ) (fun i _ => small i)
    rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
      Fintype.sum_option] at le
    apply le.trans
    rw [show 3*w=w+2*w by omega,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le hw
  · have := Nat.mul_le_mul_left (3*w) hr
    omega

/-- One rational fit on every chosen set of twelve input points. -/
theorem dozen (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 33 t) (z : X → Quad w) (hz : Function.Injective z)
    (hx : Fintype.card X ≤ 12) :
    (fun x => (target (z x) : ℚ)) ∈ features (restricted t z) := by
  by_cases hr : Module.finrank ℚ (features (restricted t z)) ≤ 11
  · exact rank_eleven hw t ht bad z hz hr
  have top : features (restricted t z) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have le := (features (restricted t z)).finrank_le
    rw [Module.finrank_pi] at le ⊢
    exact le_antisymm le (hx.trans (Nat.lt_of_not_ge hr))
  rw [top]
  exact Submodule.mem_top

/-- On an arbitrary off-diagonal sample, one column outside the local
span of the others suffices. The others can all be present and dependent. -/
theorem local_area (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin (w+2)) (z : X → Quad w) (hz : Function.Injective z)
    (off : ∀ x, target (z x) = 0)
    (no : (fun x => (read (t j) (z x) : ℚ)) ∉
      features (restricted (fun i => t (j.succAbove i)) z))
    (hr : Module.finrank ℚ (features (restricted (fun i => t (j.succAbove i)) z)) ≤ 11) :
    Area t j := by
  let B := restricted (fun i => t (j.succAbove i)) z
  let Y := fun x => read (t j) (z x)
  have size : 3*w * Module.finrank ℚ (features B) ≤ 33*w := by
    have := Nat.mul_le_mul_left (3*w) hr
    unfold B
    omega
  have mass (x : X) : |Y x| + (∑ i, |B i x|) ≤ 2^(3*w) := by
    have s := sum_le_sum (s := univ)
      (fun i _ => CylinderTest.read_bound _ (ht (j.succAbove i)) (z x))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    apply le_trans (add_le_add (CylinderTest.read_bound _ (ht j) (z x)) s)
    rw [← one_add_mul,show 3*w=w+2*w by omega,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 1+(w+1) ≤ 2^w by have := card_le hw; omega)
  obtain ⟨f,hf,kill,ne⟩ := witness Y B no mass size
  obtain ⟨g,hg,transfer⟩ := Rectangle.place (by positivity : 0 ≤ (2:ℤ)^(33*w)) z hz f hf
  refine of_pivot hw t ht j g ⟨hg,?_⟩ ?_ ?_
  · intro i hi
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hi
    unfold pairing
    rw [transfer]
    exact kill a
  · unfold pairing
    rw [transfer]
    simp [off]
  · unfold pairing
    rw [transfer]
    exact ne

theorem area_dozen (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin (w+2)) (z : X → Quad w) (hz : Function.Injective z)
    (off : ∀ x, target (z x) = 0) (hx : Fintype.card X ≤ 12)
    (no : (fun x => (read (t j) (z x) : ℚ)) ∉
      features (restricted (fun i => t (j.succAbove i)) z)) :
    Area t j := by
  apply local_area hw t ht j z hz off no
  by_contra hr
  let S := features (restricted (fun i => t (j.succAbove i)) z)
  have top : S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have le := S.finrank_le
    rw [Module.finrank_pi] at le ⊢
    exact le_antisymm le (hx.trans (Nat.lt_of_not_ge hr))
  apply no
  rw [show features (restricted (fun i => t (j.succAbove i)) z) = ⊤ from top]
  exact Submodule.mem_top

end PrimeOrb.Triangle.Minor
end
#print axioms PrimeOrb.Triangle.Minor.local_exact
#print axioms PrimeOrb.Triangle.Minor.rank_eleven
#print axioms PrimeOrb.Triangle.Minor.dozen
#print axioms PrimeOrb.Triangle.Minor.local_area
#print axioms PrimeOrb.Triangle.Minor.area_dozen
