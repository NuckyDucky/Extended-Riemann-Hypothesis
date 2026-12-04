import PrimeHornFrobeniusCountBound
import Discriminant23CubicRootTrace
import SexticThetaRoot
import Discriminant23CutoffAudit
import Discriminant23ContourWindow

namespace PrimeHorn
open FieldTarget
noncomputable section

def signedPrimeCoefficient (places : PlaceChoices) (p : ℕ) : ℝ :=
  if p.Prime ∧ p ≠ 23 then -(decodedPrimeTrace places p : ℝ) else 0

theorem signedPrimeCoefficient_mul_log (places : PlaceChoices) (p : ℕ) :
    signedPrimeCoefficient places p * Real.log p = discriminant23PrimeLogWeight p := by
  rw [← sextic_path_weight places p]
  unfold signedPrimeCoefficient decodedPrimeTrace pathLogWeight
  split_ifs <;> simp

end
end PrimeHorn

namespace SuperZetaResearch.Discriminant23SplitMass
open FieldTarget Finset IsDedekindDomain NumberField Polynomial
open SuperZetaResearch.LiuComparison
open scoped NumberField Classical
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

theorem discriminant23_relativeGoodPrimeScore_eq_cubic_roots {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    relativeGoodPrimeScore F23 L23 p =
      2 * (1 - (discriminant23CubicRootCount p : ℝ)) * Real.log p := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hDisc := discriminant23_not_dvd_discr hp h23
  rw [relativeGoodPrimeScore, ite_eq_left ⟨hp, hDisc⟩,
    relativeDedekindPrimeScore_of_splitTower F23 L23 hp hDisc.1 hDisc.2,
    discriminant23_galois_field_finrank, discriminant23QuadraticSubfield_finrank]
  have hRoots := discriminant23CubicRootCount_eq_split_indicators hp h23
  by_cases hTop : rationalPrimeSplitsCompletely L23 p
  · have hBase := rationalPrimeSplitsCompletely_of_tower F23 L23 hp hDisc.1 hDisc.2 hTop
    simp only [hBase, hTop, ite_true] at hRoots ⊢
    norm_num at hRoots
    have hR : (discriminant23CubicRootCount p : ℝ) = 3 := by exact_mod_cast hRoots
    rw [hR]
    ring
  · by_cases hBase : rationalPrimeSplitsCompletely F23 p
    · simp only [hBase, hTop, ite_true, ite_false] at hRoots ⊢
      norm_num at hRoots
      have hR : (discriminant23CubicRootCount p : ℝ) = 0 := by exact_mod_cast hRoots
      rw [hR]
      ring
    · simp only [hBase, hTop, ite_false] at hRoots ⊢
      norm_num at hRoots
      have hR : (discriminant23CubicRootCount p : ℝ) = 1 := by exact_mod_cast hRoots
      rw [hR]
      ring

theorem sextic_prime_score_from_theta_codes {p : ℕ} (hp : Nat.Prime p) (h23 : p ≠ 23) :
    relativeGoodPrimeScore (discriminant23QuadraticSubfield : Type) Discriminant23GaloisField p =
      2 * (1 - (sexticPrimeCodeCount p : ℝ)) * Real.log p := by
  rw [sexticPrimeCodeCount_eq_rootCount hp, discriminant23_relativeGoodPrimeScore_eq_cubic_roots hp h23]

end
end SuperZetaResearch.Discriminant23SplitMass

namespace PrimeHorn.CylinderAudit
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget MeasureTheory NumberField Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open private cubicRootCount_eq_filter from Discriminant23CutoffAudit
open scoped Classical ComplexConjugate

theorem displayed_roots_eq_field_roots {p : ℕ} (hp : p.Prime) :
    cubicRootCount p = discriminant23CubicRootCount p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let good := fun x : ℕ => (x^3 + p - (x+1)) % p == 0
  let xs := (List.range p).filter good
  have mem (x : ℕ) : x ∈ xs.toFinset ↔
      x < p ∧ (x : ZMod p)^3 - x - 1 = 0 := by
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_range, good, beq_iff_eq]
    apply and_congr_right
    intro hx
    have hle : x+1 ≤ x^3+p := by omega
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, Nat.cast_add_one]
    simp [sub_sub]
  change xs.length = _
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter good), cubicRootCount_eq_filter hp]
  apply Finset.card_bij (s := xs.toFinset) (fun (x : ℕ) _ => (x : ZMod p))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem x).mp hx).2⟩
  · intro x hx y hy hxy
    simpa only [ZMod.val_natCast_of_lt ((mem x).mp hx).1,
      ZMod.val_natCast_of_lt ((mem y).mp hy).1] using congrArg ZMod.val hxy
  · intro a ha
    exact ⟨a.val, (mem _).mpr ⟨ZMod.val_lt a, by
      rw [ZMod.natCast_zmod_val]
      exact (Finset.mem_filter.mp ha).2⟩, ZMod.natCast_zmod_val a⟩

theorem painted_trace_eq_displayed_roots_sub_one (P : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) :
    (decodedPrimeTrace P p : ℝ) = (cubicRootCount p : ℝ) - 1 := by
  have h := (relativeGoodPrimeScore_eq_twice_classLogWeight p).symm.trans
    (sextic_prime_score_from_theta_codes hp h23)
  rw [← signedPrimeCoefficient_mul_log P p, signedPrimeCoefficient, ite_eq_left ⟨hp,h23⟩,
    sexticPrimeCodeCount_eq_rootCount hp, ← displayed_roots_eq_field_roots hp] at h
  have hl : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hz : ((decodedPrimeTrace P p : ℝ) - ((cubicRootCount p : ℝ)-1)) *
      Real.log p = 0 := by linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hl)

end PrimeHorn.CylinderAudit

#print axioms PrimeHorn.signedPrimeCoefficient_mul_log
#print axioms SuperZetaResearch.Discriminant23SplitMass.discriminant23_relativeGoodPrimeScore_eq_cubic_roots
#print axioms SuperZetaResearch.Discriminant23SplitMass.sextic_prime_score_from_theta_codes
#print axioms PrimeHorn.CylinderAudit.displayed_roots_eq_field_roots
#print axioms PrimeHorn.CylinderAudit.painted_trace_eq_displayed_roots_sub_one
