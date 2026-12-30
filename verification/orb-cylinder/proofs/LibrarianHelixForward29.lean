import HelixSingleCriterion

/-! One common starting point for all bounded forward continuations. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
open Finset ArithmeticFunction
variable {ps : List ℕ} {N d : ℕ}

abbrev Point (d : ℕ) := Fin d → ℕ

def Within (o j : Point d) (m : ℕ) : Prop :=
  ∀ i, o i ≤ j i ∧ j i ≤ o i + m

def Robust (ps : List ℕ) (N m : ℕ) (o : Point ps.length) : Prop :=
  ∀ j : Point ps.length, Within o j m →
    ∀ f ∈ allTraces ps N, ∀ g ∈ allTraces ps N, f j = g j →
      ∀ {x y : Point ps.length} {a b u v : ℤ},
        model N x a u f → model N y b v g → x = y

theorem common (hi : independent ps) (hn : 0 < N) (m : ℕ) :
    ∃ o, Robust ps N m o := by
  classical
  let S := allTraces ps N
  letI : Fintype S := (traces_finite hi hn).fintype
  let R := Fin ps.length → Fin (m+1)
  let A := R × S × S
  let shift (r : R) : Point ps.length := fun i => (r i).val
  let T : Finset A := univ.filter fun p =>
    phase (shift p.1) p.2.1.val ≠ phase (shift p.1) p.2.2.val
  let bad (p : A) (z : Point ps.length) :=
    phase (shift p.1) p.2.1.val z = phase (shift p.1) p.2.2.val z
  have witness (p : A) (hp : p ∈ T) : ∃ z, ¬bad p z := by
    by_contra! h
    exact (mem_filter.mp hp).2 (funext h)
  obtain ⟨z,_,good⟩ := dodge_all T bad
    (fun p _ => phase_two hi hn (shift p.1) p.2.1.property p.2.2.property) witness
  refine ⟨turns z, ?_⟩
  intro j hj f hf g hg eq x y a b u v h₁ h₂
  let r : R := fun i => ⟨j i - turns z i, by have := hj i; omega⟩
  have e : shift r + turns z = j := by
    funext i
    exact Nat.sub_add_cancel (hj i).1
  have same : phase (shift r) f = phase (shift r) g := by
    by_contra ne
    let p : A := (r, ⟨f,hf⟩, ⟨g,hg⟩)
    apply good p (mem_filter.mpr ⟨mem_univ _,ne⟩)
    change f (shift r + turns z) = g (shift r + turns z)
    rw [e,eq]
  exact (phase_information hn h₁ h₂ same).1

/-- At a visible point two models with the same profile cannot collide. -/
theorem visible {f g : Trace d} {x : Point d} {a b u v : ℤ}
    (hn : 0 < N) (hf : model N x a u f) (hg : model N x b v g)
    (j : Point d) (hc : chi (weight (x+j)) ≠ 0) (eq : f j = g j) : f = g := by
  have hw : (weight x : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos hf.1 hn).ne'
  have ab := mul_right_cancel₀ hw (hf.2.2.1.trans hg.2.2.1.symm)
  subst b
  have h := congrArg ((3:ℤ) * ·) eq
  rw [hf.2.2.2,hg.2.2.2,level,level] at h
  have uv := mul_left_cancel₀ hc (add_left_cancel h)
  funext i
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  rw [hf.2.2.2,hg.2.2.2,level,level,uv]

def Ready (S : Set (Trace d)) (j : Point d) (f : Trace d) : Prop :=
  ∀ g ∈ S, f j = g j → f = g

theorem next_step (hi : independent ps) (hn : 0 < N)
    {m : ℕ} {o : Point ps.length} (hr : Robust ps N m o)
    (j : Point ps.length) (r : ℤ) :
    ∃ k : Point ps.length, (∀ i, k i ≤ 1) ∧
      (Within o j m → Within o (j+k) m →
        ∀ f ∈ allTraces ps N, f j = r → Ready (allTraces ps N) (j+k) f) := by
  classical
  by_cases h : ∃ f ∈ allTraces ps N, f j = r
  · obtain ⟨f,hf,rfl⟩ := h
    obtain ⟨x,a,u,hx⟩ := trace_model hi hn hf
    let k := adjust (x+j)
    refine ⟨k,adjust_small _,?_⟩
    intro hj hk g hg eg l hl el
    obtain ⟨y,b,v,hy⟩ := trace_model hi hn hg
    obtain ⟨w,c,t,hw⟩ := trace_model hi hn hl
    have ex := hr j hj f hf g hg eg.symm hx hy
    have ey := hr (j+k) hk g hg l hl el hy hw
    subst w
    subst y
    refine visible hn hy hw (j+k) ?_ el
    rw [← add_assoc]
    exact adjust_nonzero (x+j)
  exact ⟨0,fun _ => by simp,fun _ _ f hf e => (h ⟨f,hf,e⟩).elim⟩

#print axioms common
#print axioms visible
#print axioms next_step
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
end
