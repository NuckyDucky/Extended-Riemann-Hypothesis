import HelixAdaptiveGap

/-! The second reading never has to reverse direction. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- Starting at the current point, one step on each suppressed axis
is sufficient. It is also coordinatewise minimal. -/
theorem least_forward (x j : Fin d → ℕ) :
    chi (weight (x+(j+adjust (x+j)))) ≠ 0 ∧
    ∀ k : Fin d → ℕ, chi (weight (x+(j+k))) ≠ 0 → adjust (x+j) ≤ k := by
  constructor
  · rw [← add_assoc]
    exact adjust_nonzero (x+j)
  · intro k h i
    rw [← add_assoc,detectable] at h
    unfold adjust
    split
    · rename_i hd
      apply Nat.pos_of_ne_zero
      intro hz
      exact h i (by rw [hz,add_zero];exact hd)
    · exact Nat.zero_le _

theorem identify_at {x y : Fin d → ℕ} {a b u v : ℤ} {f g : Trace d}
    (hf : model N x a u f) (hg : model N y b v g)
    (hxy : x = y) (hm : ∀ j, a*(weight (x+j) : ℤ) = b*(weight (y+j) : ℤ))
    {j : Fin d → ℕ} (hn : chi (weight (x+j)) ≠ 0) (he : f j = g j) : f = g := by
  subst y
  have hu := congrArg ((3:ℤ) * ·) he
  rw [hf.2.2.2,hg.2.2.2,level,level,hm] at hu
  have h := mul_left_cancel₀ hn (add_left_cancel hu)
  funext i
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  rw [hf.2.2.2,hg.2.2.2,level,level,hm,h]

/-- When two different traces give the same first integer at the selected
visit, the exact obstruction to separating them is a zero digit. -/
theorem split_iff {x y : Fin d → ℕ} {a b u v : ℤ} {f g : Trace d}
    (hf : model N x a u f) (hg : model N y b v g)
    (hxy : x = y) (hm : ∀ j, a*(weight (x+j) : ℤ) = b*(weight (y+j) : ℤ))
    (hn : f ≠ g) (j : Fin d → ℕ) :
    f j ≠ g j ↔ chi (weight (x+j)) ≠ 0 := by
  constructor
  · intro h he
    subst y
    apply h
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    rw [hf.2.2.2,hg.2.2.2,level,level,hm,he,zero_mul,zero_mul]
  · exact fun h eq => hn (identify_at hf hg hxy hm h eq)

/-- The second visit can continue forward from the first one. The same
increment is minimal for every pair of distinct traces left in each fiber. -/
theorem least_followup (hi : independent ps) (hn : 0 < N) (e : Fin ps.length → ℕ) :
    ∃ (z : Fin ps.length → ℕ) (advance : ℤ → Fin ps.length → ℕ),
      let j := e+turns z
      (∀ i, z i ≤ (phase e '' allTraces ps N).ncard.choose 2) ∧
      (∀ r i, advance r i ≤ 1) ∧
      ∀ f ∈ allTraces ps N, ∀ g ∈ allTraces ps N,
        f j = g j → f ≠ g →
          IsLeast {k : Fin ps.length → ℕ | f (j+k) ≠ g (j+k)} (advance (f j)) := by
  classical
  obtain ⟨z,hz,hs⟩ := select_phase hi hn e
  let j := e+turns z
  have step (r : ℤ) : ∃ k : Fin ps.length → ℕ, (∀ i, k i ≤ 1) ∧
      ∀ f ∈ allTraces ps N, ∀ g ∈ allTraces ps N, f j = r → g j = r → f ≠ g →
      IsLeast {t : Fin ps.length → ℕ | f (j+t) ≠ g (j+t)} k := by
    by_cases h : ∃ f ∈ allTraces ps N, f j = r
    · obtain ⟨f,hf,rfl⟩ := h
      obtain ⟨x,a,u,h0⟩ := trace_model hi hn hf
      refine ⟨adjust (x+j),adjust_small _,?_⟩
      intro g hg h hh eg eh neq
      obtain ⟨y,b,v,h1⟩ := trace_model hi hn hg
      obtain ⟨w,c,t,h2⟩ := trace_model hi hn hh
      obtain ⟨rfl,_,_⟩ := phase_information hn h0 h1 (hs _ hf _ hg eg.symm)
      obtain ⟨rfl,_,hm⟩ := phase_information hn h1 h2 (hs _ hg _ hh (eg.trans eh.symm))
      have key := split_iff h1 h2 rfl hm neq
      exact ⟨(key _).mpr (least_forward _ j).1,
        fun k hk => (least_forward _ j).2 k ((key _).mp hk)⟩
    · exact ⟨0,fun _ => by simp,fun f hf _ _ eq _ _ => (h ⟨f,hf,eq⟩).elim⟩
  choose next hsmall hadapt using step
  exact ⟨z,next,hz,hsmall,fun f hf g hg hfg => hadapt (f j) f hf g hg rfl hfg.symm⟩

#print axioms least_forward
#print axioms identify_at
#print axioms split_iff
#print axioms least_followup
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
