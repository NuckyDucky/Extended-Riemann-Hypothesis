import HelixDivisors

/-! At dimension zero, several different factorizations can give the same
signed count. Keep one representative for each color, using 3 for zero. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ}

def keep (c : ℕ) : Prop := ¬3 ∣ c ∨ c = 3
instance (c : ℕ) : Decidable (keep c) := by unfold keep;infer_instance

def representatives (N : ℕ) := N.divisors.filter keep
def bare (N c : ℕ) : Mark 0 := (fun _ => 0,2*((N/c:ℕ):ℤ)*chi c)

theorem chi_zero (c : ℕ) : chi c = 0 ↔ 3 ∣ c := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold chi
  split_ifs <;> simp_all

theorem bare_image (hN : 0 < N) :
    marks 0 N = bare N '' (representatives N : Set ℕ) := by
  ext r
  constructor
  · rintro ⟨b,c,h,hd⟩
    have hbc : b*c = N := by simpa [weight] using h
    by_cases hc : 3 ∣ c
    · have h3 : 3 ∣ N := hbc ▸ dvd_mul_of_dvd_right hc _
      refine ⟨3,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3,hN.ne'⟩,Or.inr rfl⟩,?_⟩
      refine Prod.ext (Subsingleton.elim _ _) ?_
      change 2*((N/3:ℕ):ℤ)*chi 3 = r.2
      rw [hd,(chi_zero c).mpr hc,(chi_zero 3).mpr (dvd_refl _),mul_zero,mul_zero]
    · have hdiv : c ∣ N := hbc ▸ dvd_mul_left _ _
      refine ⟨c,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hN.ne'⟩,Or.inl hc⟩,?_⟩
      have hc' := Nat.pos_of_dvd_of_pos hdiv hN
      refine Prod.ext (Subsingleton.elim _ _) ?_
      change 2*((N/c:ℕ):ℤ)*chi c = r.2
      rw [hd,← hbc,Nat.mul_div_cancel _ hc']
  · rintro ⟨c,hc,rfl⟩
    refine ⟨N/c,c,?_,rfl⟩
    have hdiv := (Nat.mem_divisors.mp (mem_filter.mp hc).1).1
    simpa [weight] using Nat.div_mul_cancel hdiv

theorem bare_injective (hN : 0 < N) :
    Set.InjOn (bare N) (representatives N : Set ℕ) := by
  intro c hc d hd he
  obtain ⟨hc,hkc⟩ := mem_filter.mp hc
  obtain ⟨hd,hkd⟩ := mem_filter.mp hd
  have pc := Nat.pos_of_mem_divisors hc
  have pd := Nat.pos_of_mem_divisors hd
  have ac := Nat.div_pos (Nat.le_of_dvd hN (Nat.mem_divisors.mp hc).1) pc
  have ad := Nat.div_pos (Nat.le_of_dvd hN (Nat.mem_divisors.mp hd).1) pd
  have eq : 2*((N/c:ℕ):ℤ)*chi c = 2*((N/d:ℕ):ℤ)*chi d := congrArg Prod.snd he
  by_cases hc3 : 3 ∣ c
  · have hc' := hkc.resolve_left (not_not.mpr hc3)
    rw [(chi_zero _).mpr hc3,mul_zero] at eq
    have hdz : chi d = 0 := (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
    exact hc'.trans (hkd.resolve_left (not_not.mpr ((chi_zero _).mp hdz))).symm
  · have hz : chi c ≠ 0 := mt (chi_zero _).mp hc3
    have hab : N/c = N/d := by
      unfold chi at hz eq
      split_ifs at hz eq <;> omega
    have hc' := Nat.div_mul_cancel (Nat.mem_divisors.mp hc).1
    have hd' := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    exact Nat.eq_of_mul_eq_mul_left ac (by rw [hc',hab,hd'])

theorem count_zero (hN : 0 < N) : total 0 N = (representatives N).card := by
  rw [total,bare_image hN,(bare_injective hN).ncard_image,Set.ncard_coe_finset]

def baseCount (c : ℕ) : ℕ := if keep c then 1 else 0

theorem start_sum (hN : 0 < N) :
    total 0 N = ∑ c ∈ N.divisors, baseCount c := by
  rw [count_zero hN,representatives]
  simp [baseCount]

#print axioms count_zero
#print axioms start_sum
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
