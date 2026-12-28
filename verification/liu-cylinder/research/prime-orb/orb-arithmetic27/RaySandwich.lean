import RayExpected

/-! ## One closed fundamental band dominates the test at every shift -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes Primes.Round
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {h : ℝ} {N : ℕ} (g : Mesh h N) (a : Fin N → ℤ)
variable {K : Finset ℤ} {R R' : ℝ}

lemma lift_range (ha : ∀ i, a i ∈ K)
    (hk : ∀ k ∈ K, -R' ≤ k*h ∧ k*h+h ≤ R') :
    (liftBand g a).carrier ⊆ Set.Icc (exp (-R')) (exp R') := by
  intro y hy
  have ep := (liftBand g a).pos_of_mem hy
  rw [← exp_log ep] at hy ⊢
  obtain ⟨i,l,r⟩ := (lift_mem g a _).mp hy
  obtain ⟨lo,hi⟩ := hk _ (ha i)
  obtain ⟨x,z⟩ := g.bounds i (a i)
  exact ⟨exp_le_exp.mpr (lo.trans (x.trans l)),exp_le_exp.mpr (r.trans (z.trans hi))⟩

variable (P : Finset Nat.Primes) (w : Nat.Primes → ℝ)

lemma slices_le (hw : ∀ p, 0 ≤ w p) (t : ℝ) :
    (∑ i, slice g P (fun p => log p.val) w i (a i) t) ≤ (liftBand g a).weight (exp (-t)) w := by
  unfold slice
  rw [sum_comm]
  let S := (liftBand g a).primes (exp (-t))
  apply le_trans (b := ∑ p ∈ P, if p ∈ S then w p else 0)
  · refine sum_le_sum fun p _ => ?_
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    have mem (i : Fin N) (l : g.left i (a i) ≤ log p.val - t)
        (r : log p.val - t < g.right i (a i)) : p ∈ S := by
      apply (liftBand g a).mem_primes.mpr
      rw [mul_comm,← exp_log hp,← exp_add,← sub_eq_add_neg,lift_mem]
      exact ⟨i,l,r.le⟩
    have pos : 0 ≤ if p ∈ S then w p else 0 := by split <;> [exact hw _; exact le_rfl]
    refine sum_ite_le_unique pos ?_ ?_
    · rintro i _ ⟨l,r⟩
      rw [ite_eq_left (mem i l r)]
    · rintro i _ ⟨a₁,b₁⟩ j _ ⟨a₂,b₂⟩
      by_contra ne
      rcases g.separated ne (a i) (a j) with h|h <;> linarith
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun i _ _ => hw i)

include g in
theorem sandwich (hk : K.Nonempty)
    {f : ℝ → ℝ} {J : Finset ℝ} (hf : RegularTest h R K J f)
    (haveK : ∀ k : ℤ, -(R+h) ≤ k*h → k*h ≤ R → k ∈ K)
    (place : ∀ k ∈ K, -R' ≤ k*h ∧ k*h+h ≤ R') {q : ℝ} (hq : 0 < q) (hlog : log q = h)
    {M θ ε δ W : ℝ} (hd : 2*(h/N) ≤ δ) (hM : 0 ≤ M)
    (hw : ∀ p, 0 ≤ w p) (cap : ∀ p ∈ P, w p ≤ M)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*δ < |log p.val - log q.val|)
    (hθ : 0 < θ) (hs : θ*M ≤ 1)
    (hu : 2*((P.card:ℝ)*(N*K.card))+1 ≤ exp (θ*ε-N*(θ*M)^2)) :
    ∃ L : Band, L.Fundamental q ∧ L.card = N ∧
      L.carrier ⊆ Set.Icc (exp (-R')) (exp R') ∧ ∀ t ≤ W,
        ∑ p ∈ P, w p * f (log p.val-t) ≤ L.weight (exp (-t)) w + ε +
          (∑ p ∈ P, w p)*δ+J.card*M := by
  have ww : ∀ p ∈ P, w p ∈ Set.Icc (0:ℝ) M := fun p hp => ⟨hw p,cap p hp⟩
  have hh := g.period_pos
  have d0 : 0 ≤ δ := le_trans (by positivity) hd
  have gap := fun p hp q hq' ne =>
    (lt_of_le_of_lt (by linarith only [hd,d0] : 2*(h/N) ≤ 2*δ) (hgap p hp q hq' ne))
  obtain ⟨a,ha,bound⟩ := round_all g P (fun p => log p.val) w K W hk f
    (fun v => (hf.1 v).1) hf.2.1 hM ww gap hθ hs hu
  refine ⟨liftBand g a,lift_fundamental g a hq hlog,lift_count g a,lift_range g a ha place,?_⟩
  intro t ht
  refine (cost g P (fun p => log p.val) w K f hf haveK hd hM ww hgap t).trans ?_
  exact add_le_add (add_le_add ((bound t ht).trans
    (add_le_add (slices_le g a P w hw t) le_rfl)) le_rfl) le_rfl

#print axioms lift_range
#print axioms slices_le
#print axioms sandwich
end OrbArithmetic.Sharp
