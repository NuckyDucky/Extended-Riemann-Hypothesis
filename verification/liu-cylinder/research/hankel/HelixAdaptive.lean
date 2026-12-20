import HelixSelectPhase

/-! Two queries, with a binary step in each axis on the second query. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- Knowing the whole mass profile leaves a single coefficient to learn. -/
theorem last_color {x y : Fin d → ℕ} {a b u v : ℤ} {f g : Trace d}
    (hf : model N x a u f) (hg : model N y b v g)
    (hxy : x = y) (hm : ∀ j, a*(weight (x+j) : ℤ) = b*(weight (y+j) : ℤ))
    (he : f (adjust x) = g (adjust x)) : f = g := by
  subst y
  have hu := congrArg ((3:ℤ) * ·) he
  rw [hf.2.2.2,hg.2.2.2,level,level,hm] at hu
  have h := mul_left_cancel₀ (adjust_nonzero x) (add_left_cancel hu)
  funext j
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  rw [hf.2.2.2,hg.2.2.2,level,level,hm,h]

/-- Choose the next offset using only the integer returned on the first visit.
The second location is measured from the original start. -/
theorem adaptive_pair (hi : independent ps) (hn : 0 < N) (e : Fin ps.length → ℕ) :
    ∃ (z : Fin ps.length → ℕ) (next : ℤ → Fin ps.length → ℕ),
      (∀ i, z i ≤ (phase e '' allTraces ps N).ncard.choose 2) ∧
      (∀ r i, next r i ≤ 1) ∧ Set.InjOn
        (fun f => (f (e+turns z),f (next (f (e+turns z))))) (allTraces ps N) := by
  classical
  obtain ⟨z,hz,hs⟩ := select_phase hi hn e
  let j := e+turns z
  have step (r : ℤ) : ∃ k : Fin ps.length → ℕ, (∀ i, k i ≤ 1) ∧
      ∀ f ∈ allTraces ps N, ∀ g ∈ allTraces ps N,
      f j = r → g j = r → f k = g k → f = g := by
    by_cases h : ∃ f ∈ allTraces ps N, f j = r
    · obtain ⟨f,hf,rfl⟩ := h
      obtain ⟨x,a,u,h0⟩ := trace_model hi hn hf
      refine ⟨adjust x,adjust_small x,?_⟩
      intro g hg h hh eg eh eq
      obtain ⟨y,b,v,h1⟩ := trace_model hi hn hg
      obtain ⟨w,c,t,h2⟩ := trace_model hi hn hh
      obtain ⟨rfl,_,_⟩ := phase_information hn h0 h1 (hs _ hf _ hg eg.symm)
      obtain ⟨rfl,_,hm⟩ := phase_information hn h1 h2 (hs _ hg _ hh (eg.trans eh.symm))
      exact last_color h1 h2 rfl hm eq
    · exact ⟨0,fun _ => by simp,fun f hf _ _ eq _ _ => (h ⟨f,hf,eq⟩).elim⟩
  choose next hsmall hadapt using step
  refine ⟨z,next,hz,hsmall,?_⟩
  intro f hf g hg he
  change (f j,f (next (f j))) = (g j,g (next (g j))) at he
  obtain ⟨a,b⟩ := Prod.mk.inj he
  rw [← a] at b
  exact hadapt (f j) f hf g hg rfl a.symm b

#print axioms last_color
#print axioms adaptive_pair
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
