import HelixMiddleLayer
import HelixForward

/-! The unbounded gap between adaptive and fixed visits at a single height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- For one prime factor of each constrained residue, the middle
binomial coefficient is the exact capacity of m fixed readings. -/
theorem exact_axis_capacity (hi : independent ps) (hd : 2 ≤ ps.length) (hn : 0 < N)
    (h₀ : supply N 0 = 1) (h₂ : supply N 2 = 1) :
    (∃ q : Fin m → Fin ps.length → ℕ, separates ps N q) ↔
      ps.length ≤ m.choose (m/2) := by
  constructor
  · rintro ⟨q,h⟩
    simpa using visit_bound hi hn (by omega) (by omega) h
  · intro h
    obtain ⟨q,hq,_⟩ := middle_plan hd h
    exact (schedule_iff hi hn).mpr ⟨q,hq.covers hn h₀.le h₂.le⟩

/-- The first such height is 12, with half-height 6. -/
theorem capacity_twelve (hi : independent ps) (hd : 2 ≤ ps.length) :
    (∃ q : Fin m → Fin ps.length → ℕ, separates ps 6 q) ↔
      ps.length ≤ m.choose (m/2) :=
  exact_axis_capacity hi hd (by decide) (by decide +kernel) (by decide +kernel)

theorem capacity_grows (hm : 1 ≤ m) :
    m.choose (m/2) < (m+1).choose ((m+1)/2) := by
  have h := Nat.choose_le_middle (m/2 + 1) (m+1)
  rw [Nat.choose_succ_succ'] at h
  have he : 0 < m.choose (m/2 + 1) := Nat.choose_pos (by omega)
  omega

/-- The second visit is strictly needed when there are at least two axes. -/
theorem no_single_twelve (hi : independent ps) (hd : 2 ≤ ps.length) :
    ¬∃ j, Set.InjOn (fun f => f j) (allTraces ps 6) := by
  rintro ⟨j,hj⟩
  have h : separates ps 6 (fun _ : Fin 1 => j) := by
    intro f hf g hg he
    exact hj hf hg (congrFun he 0)
  have hc := (capacity_twelve (m:=1) hi hd).mp ⟨_,h⟩
  change ps.length ≤ 1 at hc
  omega

/-- Two visits suffice and we may always move forward. Each prime
is used at most once on the second leg. -/
theorem two_forward (hi : independent ps) (hn : 0 < N) :
    ∃ (j : Fin ps.length → ℕ) (k : ℤ → Fin ps.length → ℕ),
      (∀ r i, k r i ≤ 1) ∧ Set.InjOn (fun f => (f j,f (j+k (f j)))) (allTraces ps N) := by
  obtain ⟨z,k,_,hk,hs⟩ := least_followup hi hn 0
  refine ⟨0 + turns z,k,hk,?_⟩
  intro f hf g hg he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  by_contra hne
  have h := (hs f hf g hg h₁ hne).1
  rw [← h₁] at h₂
  exact h h₂

/-- Given any m ≥ 1 and any cutoff, choose actual prime axes above it.
At the same fixed height 12, m preselected visits fail, m+1 work,
and exactly two adaptive visits work. -/
theorem unbounded_fixed_gap (hm : 1 ≤ m) (K : ℕ) :
    ∃ ps : List ℕ, ps.length = m.choose (m/2)+1 ∧ independent ps ∧ (∀ p ∈ ps, K < p) ∧
      (¬∃ q : Fin m → Fin ps.length → ℕ, separates ps 6 q) ∧
      (∃ q : Fin (m+1) → Fin ps.length → ℕ, separates ps 6 q) ∧
      (¬∃ j, Set.InjOn (fun f => f j) (allTraces ps 6)) ∧
      ∃ (j : Fin ps.length → ℕ) (k : ℤ → Fin ps.length → ℕ),
        (∀ r i, k r i ≤ 1) ∧ Set.InjOn (fun f => (f j,f (j+k (f j)))) (allTraces ps 6) := by
  obtain ⟨ps,hl,hi,hK⟩ := FieldTarget.CylinderThesis.Ellipse.supply (m.choose (m/2)+1) K
  have hd : 2 ≤ ps.length := by
    have hc : 0 < m.choose (m/2) := Nat.choose_pos (by omega)
    omega
  refine ⟨ps,hl,hi,hK,?_,?_,no_single_twelve hi hd,two_forward hi (by decide)⟩
  · rw [capacity_twelve hi hd,hl]
    omega
  · rw [capacity_twelve hi hd,hl]
    exact capacity_grows hm

#print axioms exact_axis_capacity
#print axioms capacity_twelve
#print axioms capacity_grows
#print axioms no_single_twelve
#print axioms two_forward
#print axioms unbounded_fixed_gap
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
