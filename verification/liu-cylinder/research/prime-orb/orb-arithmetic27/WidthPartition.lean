import WidthTiles

/-! ## Fixed dilation parameters with every permitted position present -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {q n b m J : ℕ}

/-- Subdividing the full closed dilation band. -/
theorem partition (A L : ℝ) (hl : 0 < L) (n : ℕ) (hn : 0 < n) :
    ∃ H : Band, H.card = n ∧ H.carrier = Set.Icc (exp A) (exp (A+n*L)) ∧
      ∀ i ∈ H.intervals, log i.2 - log i.1 = L := by
  let edge (k : ℕ) := exp (A+k*L)
  have mono : StrictMono edge := fun _ _ h => exp_lt_exp.mpr
    (add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) hl) A)
  let cell := fun i : ℕ => (edge i,edge (i+1))
  have inj : Function.Injective cell := fun _ _ e => mono.injective (congrArg Prod.fst e)
  let H : Band := {
    intervals := (Finset.range n).image cell
    pos := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact exp_pos _
    lt := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mono (Nat.lt_succ_self _)
    separated := by
      intro u hu v hv ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      have ij : i ≠ j := fun e => ne (congrArg cell e)
      exact ij.lt_or_gt.imp (fun h => mono.monotone h) (fun h => mono.monotone h) }
  have start : edge 0 = exp A := by simp [edge]
  refine ⟨H,?_,?_,?_⟩
  · change ((Finset.range n).image cell).card = n
    rw [card_image_of_injective _ inj,card_range]
  · ext x
    rw [Band.mem_carrier]
    constructor
    · rintro ⟨i,hi,lo,up⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact ⟨start.symm.trans_le ((mono.monotone (Nat.zero_le _)).trans lo),
        up.trans (mono.monotone (mem_range.mp hj))⟩
    · rintro ⟨lo,up⟩
      change x ≤ edge n at up
      suffices h : ∀ k, 0 < k → x ≤ edge k → ∃ i < k, x ∈ Set.Icc (edge i) (edge (i+1)) by
        obtain ⟨i,hi,e⟩ := h n hn up
        exact ⟨cell i,mem_image_of_mem cell (mem_range.mpr hi),e⟩
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro _ e
        by_cases t : edge k ≤ x
        · exact ⟨k,Nat.lt_succ_self _,t,e⟩
        have hk : 0 < k := mono.lt_iff_lt.mp ((start.trans_le lo).trans_lt (not_le.mp t))
        obtain ⟨i,hi,hx⟩ := ih hk (le_of_not_ge t)
        exact ⟨i,hi.trans (Nat.lt_succ_self _),hx⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp only [cell,edge,log_exp,Nat.cast_add,Nat.cast_one]
    ring

#print axioms partition
end OrbArithmetic.Sampling
