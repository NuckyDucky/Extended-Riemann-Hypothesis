import Discriminant23RamifiedPrime
import DedekindDiscriminant23NormForms
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace PrimeOrb.RamifiedRing31
open FieldTarget NumberField
open scoped NumberField
local notation "O" => 𝓞 (discriminant23QuadraticSubfield : Type)
local notation "s" => discriminant23RamifiedGenerator
local notation "ω" => discriminant23Omega
set_option maxHeartbeats 1500000
def I : Ideal O := Ideal.span {(23 : O)}
abbrev R := O ⧸ I
def π : O →+* R := Ideal.Quotient.mk I
def ε : R := π s

theorem mod23 : (23 : R) = 0 := by
  rw [← map_ofNat π 23]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))

theorem square : ε ^ 2 = 0 := by
  rw [ε,← map_pow,discriminant23_ramifiedGenerator_sq,map_neg,map_ofNat,mod23,neg_zero]

theorem survives : ε ≠ 0 := by
  intro h
  have hm : s ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
  have hn : s ≠ 0 := by
    intro hs
    have hh := discriminant23_ramifiedGenerator_sq
    rw [hs] at hh
    norm_num at hh
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp hm
  have hi : s * 1 = s * (s * (-x)) := by
    rw [← mul_assoc,← pow_two,discriminant23_ramifiedGenerator_sq,neg_mul_neg,mul_one]
    exact hx
  have ht := mul_left_cancel₀ hn hi
  apply discriminant23RamifiedPrime.isPrime.ne_top
  rw [discriminant23_ramifiedPrime_asIdeal,Ideal.eq_top_iff_one,Ideal.mem_span_singleton]
  exact ⟨-x,ht⟩

theorem units : IsUnit (2:R) ∧ IsUnit (4:R) ∧ IsUnit (8:R) := by
  refine ⟨isUnit_iff_exists_inv.mpr ⟨12,?_⟩, isUnit_iff_exists_inv.mpr ⟨6,?_⟩, isUnit_iff_exists_inv.mpr ⟨3,?_⟩⟩ <;>
    linear_combination mod23

theorem eight : (8:R) * ε ≠ 0 := by
  intro h
  have h' := congrArg (fun z : R => 3 * z) h
  apply survives
  change 3 * (8 * ε) = 3 * 0 at h'
  linear_combination h' - ε * mod23

def conjugate : O →+* O := discriminant23ResidueHom (1 - ω)
  (by linear_combination discriminant23Omega_sq)

theorem omega_image : conjugate ω = 1 - ω := by
  simpa [conjugate] using (discriminant23ResidueHom_apply
    (r := 1 - ω) (by linear_combination discriminant23Omega_sq) 0 1)

theorem conjugate_twice (x : O) : conjugate (conjugate x) = x := by
  obtain ⟨a,b,rfl⟩ : ∃ a b : ℤ, x = (a:O) + b * ω :=
    ⟨_,_,discriminant23Integers_coordinates x⟩
  simp [omega_image]

def bar : R →+* R := Ideal.Quotient.lift I (π.comp conjugate) (by
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy,map_mul,map_ofNat,mod23,zero_mul])

theorem bar_mk (x : O) : bar (π x) = π (conjugate x) := rfl

theorem involution (x : R) : bar (bar x) = x := by
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x
  change π y = x at hy
  rw [← hy,bar_mk,bar_mk,conjugate_twice]

theorem flip : bar ε = -ε := by
  have hc : conjugate s = -s := by
    rw [discriminant23RamifiedGenerator,map_sub,map_mul,map_ofNat,map_one,omega_image]
    ring
  rw [ε,bar_mk,hc,map_neg]

theorem distinct : bar ε ≠ ε := by
  rw [flip]
  intro h
  apply eight
  linear_combination -4 * h

#print axioms distinct
#print axioms mod23
#print axioms square
#print axioms survives
#print axioms units
#print axioms eight
#print axioms involution
#print axioms flip
end PrimeOrb.RamifiedRing31
end

