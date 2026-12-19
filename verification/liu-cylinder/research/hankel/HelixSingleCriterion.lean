import HelixCover

/-! The divisors of the half-height decide if one fixed reading can work. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

theorem detectable (x e : Fin d → ℕ) :
    chi (weight (x+e)) ≠ 0 ↔ ∀ i, ¬3 ∣ x i + e i := by
  unfold weight
  rw [chi_prod,prod_ne_zero_iff]
  simp only [mem_univ,true_implies,Pi.add_apply,Ne,chi_zero]

theorem weight_single (i : Fin d) (a : ℕ) :
    weight (Function.update (fun _ => 1) i a) = a := by
  unfold weight
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- In positive dimension this is equivalent to missing a residue among
the divisors of N. The residue of 1 is always present. -/
theorem single_iff (hi : independent ps) (hn : 0 < N) (hd : 0 < ps.length) :
    (∃ j, Set.InjOn (fun f => f j) (allTraces ps N)) ↔
      ¬3 ∣ N ∨ ∀ b : ℕ, b ∣ N → b % 3 ≠ 2 := by
  constructor
  · rintro ⟨j,hj⟩
    let i : Fin ps.length := ⟨0,hd⟩
    have hs : separates ps N (fun _ : Unit => j) := by
      intro f hf g hg he
      exact hj hf hg (congrFun he ())
    have h (b : ℕ) (hb : b ∣ N) : ¬3 ∣ b+j i := by
      obtain ⟨_,he⟩ := must_cover hi hn hs (Function.update (fun _ => 1) i b)
        (by rw [weight_single];exact hb)
      simpa using (detectable _ _ |>.mp he) i
    by_cases h3 : 3 ∣ N
    · right
      intro b hb
      have h1 := h 1 (one_dvd N)
      have h0 := h 3 h3
      have h2 := h b hb
      omega
    exact Or.inl h3
  · intro hp
    obtain ⟨a,ha⟩ : ∃ a : ℕ, ∀ b : ℕ, b ∣ N → ¬3 ∣ b+a := by
      rcases hp with h|h
      · exact ⟨0,fun b hb hc => h (dvd_trans (by simpa using hc : 3 ∣ b) hb)⟩
      · refine ⟨1,fun b hb => ?_⟩
        have := h b hb
        omega
    let q : Unit → Fin ps.length → ℕ := fun _ _ => a
    have hc : covers N q := by
      intro x hx
      refine ⟨(),(detectable _ _).mpr fun i => ha (x i) ?_⟩
      exact dvd_trans (dvd_prod_of_mem _ (mem_univ i)) hx
    obtain ⟨z,_,hz⟩ := realize_cover hi hn hc
    refine ⟨q () + turns (z ()),?_⟩
    intro f hf g hg he
    exact hz hf hg (funext fun l => by cases l;exact he)

#print axioms detectable
#print axioms weight_single
#print axioms single_iff
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
