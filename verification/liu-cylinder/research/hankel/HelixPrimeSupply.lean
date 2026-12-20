import HelixAdaptiveGap

/-! The two kinds of prime factors that constrain the ternary phases. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- Count prime factors of a residue class with multiplicity. -/
def supply (N : ℕ) (r : Fin 3) : ℕ :=
  (N.primeFactorsList.map digit).count r

/-- How many coordinates ask for this residue? -/
def demand (u : Fin d → Fin 3) (r : Fin 3) : ℕ :=
  ∑ i, if u i = r then 1 else 0

/-- The unrestricted digit is 1, since the factor 1 costs nothing. -/
def feasible (N : ℕ) (u : Fin d → Fin 3) : Prop :=
  ∀ r : Fin 3, r ≠ 1 → demand u r ≤ supply N r

theorem supply_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : Fin 3) :
    supply (a*b) r = supply a r + supply b r := by
  have h := (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map digit
  unfold supply
  rw [h.count_eq r,List.map_append,List.count_append]

theorem supply_pos_iff (N : ℕ) (r : Fin 3) :
    0 < supply N r ↔ ∃ p ∈ N.primeFactorsList, digit p = r := by
  rw [supply,List.count_pos_iff,List.mem_map]

/-- A product with digit 0 or 2 uses a prime of that same digit. -/
theorem costs_one {n : ℕ} (hn : 0 < n) {r : Fin 3} (hr : r ≠ 1) :
    (if digit n = r then 1 else 0) ≤ supply n r := by
  split_ifs with h
  · have aux (l : List ℕ) (hl : digit l.prod = r) : ∃ p ∈ l, digit p = r := by
      induction l with
      | nil => exact (hr hl.symm).elim
      | cons p l ih =>
        rw [List.prod_cons] at hl
        by_cases hp : digit p = r
        · exact ⟨p,List.mem_cons_self,hp⟩
        have hm : digit l.prod = r := by
          have chk : ∀ b c s : Fin 3, s ≠ 1 → b ≠ s →
              (b.val * c.val) % 3 = s.val → c = s := by decide +kernel
          apply chk (digit p) _ _ hr hp
          rw [← hl]
          exact (Nat.mul_mod p l.prod 3).symm
        obtain ⟨q,hq,hqr⟩ := ih hm
        exact ⟨q,List.mem_cons_of_mem _ hq,hqr⟩
    apply (supply_pos_iff n r).mpr
    apply aux
    rwa [Nat.prod_primeFactorsList hn.ne']
  · exact Nat.zero_le _

/-- A single coordinate can use just one prime, or the unit for digit 1. -/
theorem choose_factor {a : Fin 3} (h : a ≠ 1 → 0 < supply N a) :
    ∃ p : ℕ, digit p = a ∧ p ∣ N ∧ ∀ r : Fin 3, r ≠ 1 →
      supply p r = if a = r then 1 else 0 := by
  by_cases ha : a = 1
  · subst a
    exact ⟨1,rfl,one_dvd _,fun r hr => by simp [supply,Ne.symm hr]⟩
  obtain ⟨p,hp,hpa⟩ := (supply_pos_iff N a).mp (h ha)
  refine ⟨p,hpa,Nat.dvd_of_mem_primeFactorsList hp,?_⟩
  intro r _
  rw [supply,Nat.primeFactorsList_prime (Nat.prime_of_mem_primeFactorsList hp)]
  simp [hpa,List.count_cons]

#print axioms supply_mul
#print axioms costs_one
#print axioms choose_factor
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
