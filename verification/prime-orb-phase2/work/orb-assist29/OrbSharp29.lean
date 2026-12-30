import OrbSigned29

namespace PrimeOrb.Assist.Signed
open PrimeOrb.RawWitness

/-- Total widths attained by one exact column, with unrestricted integer entries. -/
def widths (k : ℕ) : Set ℕ :=
  {n | ∃ t : Raw k, (∀ q, PrimeOrb.RawWitness.read t q = target q) ∧ t.u + t.v = n}

/-- The actual zero-one singleton supplies an upper bound at every scale. -/
theorem singleton_attains (k : ℕ) : 3 * k ∈ widths k := by
  refine ⟨PrimeOrb.RawWitness.singleton k 0, fun q => read_eq q, ?_⟩
  change 2 * k + k = 3 * k
  omega

/-- At scale one even arbitrary signed tables cannot improve the singleton. -/
theorem sharp_one : IsLeast (widths 1) 3 := by
  refine ⟨singleton_attains 1, ?_⟩
  intro n hn
  obtain ⟨t, ht, rfl⟩ := hn
  exact signed_width t ht

/-- For a family exact at every scale, retain both cuts and the extra bit at one. -/
theorem simultaneous (t : ∀ k, Raw k)
    (h : ∀ k q, PrimeOrb.RawWitness.read (t k) q = target q) (k : ℕ) :
    2 * k + (if k = 1 then 1 else 0) ≤ (t k).u + (t k).v := by
  by_cases hk : k = 1
  · subst k
    simpa using signed_width (t 1) (h 1)
  · obtain ⟨hu, hv⟩ := exact_widths (t k) (h k)
    rw [if_neg hk]
    omega

#print axioms singleton_attains
#print axioms sharp_one
#print axioms simultaneous
end PrimeOrb.Assist.Signed
