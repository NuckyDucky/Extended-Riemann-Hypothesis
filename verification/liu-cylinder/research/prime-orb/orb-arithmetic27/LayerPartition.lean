import LayerRow

/-! ## Splitting the original band without losing any total length -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

variable {c : ℝ} {I : Type} [Fintype I]

theorem partition (hc : 0 < c)
    (l w : I → ℝ) (lo : ∀ i, c ≤ w i)
    (dis : ∀ i j, i ≠ j → l i+w i ≤ l j ∨ l j+w j ≤ l i)
    {U : ℝ → Prop} (ok : ∀ i, ∀ x ∈ Set.Icc (l i) (l i+w i), U x) :
    ∃ N : ℕ, ∃ S : Row c N, S.Runs U ∧ ∑ j, S.width j = ∑ j, w j := by
  choose t ht ex using fun i => split_count hc (lo i)
  choose a ha hb eq using ex
  let A := (i : I) × Fin (t i)
  let b (p : A) := l p.1 + p.2.val*a p.1
  let r (p : A) := a p.1
  have ap (i : I) : 0 < a i := hc.trans_le (ha i)
  have low (p : A) : l p.1 ≤ b p :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (ap _).le)
  have high (p : A) : b p + r p ≤ l p.1 + w p.1 := by
    have h : (p.2.val:ℝ)+1 ≤ t p.1 := by exact_mod_cast p.2.isLt
    unfold b r
    linarith only [mul_le_mul_of_nonneg_right h (ap p.1).le,eq p.1]
  have one (i : I) (k k' : Fin (t i)) (lt : k < k') :
      b ⟨i,k⟩ + r ⟨i,k⟩ ≤ b ⟨i,k'⟩ := by
    have h : (k.val:ℝ)+1 ≤ k'.val := by exact_mod_cast (show k.val+1 ≤ k'.val from lt)
    change l i + k.val*a i + a i ≤ l i + k'.val*a i
    linarith only [mul_le_mul_of_nonneg_right h (ap i).le]
  have sep (p q : A) (hne : p ≠ q) : b p+r p ≤ b q ∨ b q+r q ≤ b p := by
    by_cases h : p.1 = q.1
    · rcases p with ⟨i,k⟩
      rcases q with ⟨j,m⟩
      change i=j at h
      subst j
      have ne : k ≠ m := fun h => hne (by rw [h])
      exact (lt_or_gt_of_ne ne).imp (one i k m) (one i m k)
    · exact (dis _ _ h).imp (fun h' => (high p).trans (h'.trans (low q)))
        (fun h' => (high q).trans (h'.trans (low p)))
  obtain ⟨S,hS,size⟩ := order hc b r (fun p => ha p.1) (fun p => hb p.1) sep
    (fun p x hx => ok p.1 x ⟨(low p).trans hx.1,hx.2.trans (high p)⟩)
  refine ⟨_,S,hS,size.trans ?_⟩
  change ∑ p : (i : I) × Fin (t i), a p.1 = _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by
    change ∑ _ : Fin (t i), a i = w i
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; exact eq i

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

theorem translated {U : ℝ → Prop}
    (high : ∀ u ∈ s.H.carrier, U (log (u/s.X))) :
    ∃ N : ℕ, ∃ S : Row P.c N, S.Runs U ∧ ∑ j, S.width j = s.H.logLength := by
  let I := ↥s.H.intervals
  let l (i : I) := log i.val.1 - log s.X
  let w (i : I) := log i.val.2 - log i.val.1
  have lo (i : I) : P.c ≤ w i := s.regH.length _ i.property
  have rel (i : I) : l i + w i = log i.val.2 - log s.X := by unfold l w;ring
  have sep (i j : I) (h : i.val.2 ≤ j.val.1) : l i + w i ≤ l j := by
    rw [rel]
    exact sub_le_sub_right (log_le_log
      ((s.H.pos _ i.property).trans (s.H.lt _ i.property)) h) _
  have dis (i j : I) (ne : i ≠ j) : l i+w i ≤ l j ∨ l j+w j ≤ l i :=
    (s.H.separated _ i.property _ j.property (fun h => ne (Subtype.ext h))).imp (sep i j) (sep j i)
  have ok (i : I) (x : ℝ) (hx : x ∈ Set.Icc (l i) (l i + w i)) : U x := by
    have u : exp (x + log s.X) ∈ s.H.carrier := by
      apply s.H.interval_subset i.property
      constructor
      · apply (log_le_iff_le_exp (s.H.pos _ i.property)).mp
        exact sub_le_iff_le_add.mp hx.1
      · apply (le_log_iff_exp_le ((s.H.pos _ i.property).trans (s.H.lt _ i.property))).mp
        exact le_sub_iff_add_le.mp (hx.2.trans_eq (rel i))
    simpa only [log_div (exp_pos _).ne' s.X_pos.ne',log_exp,add_sub_cancel_right] using high _ u
  obtain ⟨N,S,hS,sz⟩ := partition P.c_pos l w lo dis ok
  exact ⟨_,S,hS,sz.trans (s.H.intervals.sum_attach (fun i => log i.2 - log i.1))⟩

#print axioms partition
#print axioms translated
end OrbArithmetic.Layers
