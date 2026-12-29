import OrbRouting29

namespace PrimeOrb.MergeWidth29
open PrimeOrb.Routing29 (Routes)
variable {x y z t d e w : ℕ}

/-- Failing the direct route leaves both adjacent slacks odd. Reserving
one bit of width for a signed crossing then leaves an even first slack. -/
theorem reduced (hd : 0 < d) (he : 0 < e)
    (h₀ : x+t+d ≤ w) (h₂ : y+z+d ≤ w)
    (h₁ : x+y+e ≤ w) (h₃ : z+t+e ≤ w)
    (failed : ¬ Routes x y z t d w 0) :
    Routes x y z t (d-1) (w-1) 0 := by
  have odd : (w-(x+y))%2 = 1 := by
    by_contra hn
    exact failed ((Routing29.zero_iff h₀ h₂ (by omega) (by omega)).mpr
      (fun bad => hn bad.2.2.1))
  apply (Routing29.zero_iff (x := x) (y := y) (z := z) (t := t)
    (d := d-1) (w := w-1) (by omega) (by omega) (by omega) (by omega)).mpr
  intro bad
  have secondOdd := bad.2.2.1
  omega

/-- Either route all d bits directly or reserve one width bit and pair
the final d bit with one e bit. No comparison of d and e is required. -/
theorem alternative (hd : 0 < d) (he : 0 < e)
    (h₀ : x+t+d ≤ w) (h₂ : y+z+d ≤ w)
    (h₁ : x+y+e ≤ w) (h₃ : z+t+e ≤ w) :
    Routes x y z t d w 0 ∨
      ∃ p q : ℕ, p+q+1 = d ∧ max (x+p) (z+q) + max (y+p) (t+q) + 1 ≤ w := by
  by_cases ok : Routes x y z t d w 0
  · exact Or.inl ok
  obtain ⟨p,q,hpq,hmax⟩ := reduced hd he h₀ h₂ h₁ h₃ ok
  exact Or.inr ⟨p,q,by omega,by omega⟩

#print axioms reduced
#print axioms alternative
end PrimeOrb.MergeWidth29
