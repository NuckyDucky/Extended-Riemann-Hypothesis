import WidthUpper

/-! ## A matching lower bound with each shared endpoint counted once -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

lemma Good.lower (h : Good K s) (T : Band)
    (sub : T.carrier ⊆ Set.Icc (1 / (s.b:ℝ)) (s.b:ℝ))
    {x : ℝ} (hx : 0 < x) (hi : x ≤ s.b / s.X) (g : Gal(K/ℚ)) :
    T.logLength / Module.finrank ℚ K - T.card * toll s ≤ T.weight x (ordinary g) := by
  let S := fun i : ℝ × ℝ => betweenPrimes (i.1/x) (i.2/x)
  have localize (i) (mem : i ∈ T.intervals) (p : Nat.Primes) (hp : p ∈ S i) :
      x * p.val ∈ Set.Ico i.1 i.2 := by
    have a := T.pos i mem
    obtain ⟨hl,hr⟩ := (between_iff (div_pos a hx) (div_pos (a.trans (T.lt i mem)) hx)).mp hp
    exact ⟨(div_le_iff₀' hx).mp hl,(lt_div_iff₀' hx).mp hr⟩
  have dis : (T.intervals : Set (ℝ × ℝ)).PairwiseDisjoint S := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have u := localize i hi p hp
    have v := localize j hj p hp'
    rcases T.separated i hi j hj ne with l|r
    · exact u.2.not_ge (l.trans v.1)
    · exact v.2.not_ge (r.trans u.1)
  have inc : T.intervals.biUnion S ⊆ T.primes x := by
    intro p hp
    obtain ⟨i,mem,hp'⟩ := mem_biUnion.mp hp
    exact T.mem_primes.mpr (T.interval_subset mem (Set.Ico_subset_Icc_self (localize i mem p hp')))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => ordinary_nonneg g p))
  rw [sum_biUnion dis,Band.logLength,Finset.sum_div,Band.card,← nsmul_eq_mul,
    ← sum_const,← sum_sub_distrib]
  refine sum_le_sum fun i mem => ?_
  have low := (sub (T.interval_subset mem (Set.left_mem_Icc.mpr (T.lt i mem).le))).1
  have a := T.pos i mem
  have b := a.trans (T.lt i mem)
  have e := (abs_le.mp (h _ _ (base_le hx hi low) (div_le_div_of_nonneg_right (T.lt i mem).le hx.le) g)).1
  rw [show log (i.2/x)-log (i.1/x) = log i.2-log i.1 by
    rw [log_div b.ne' hx.ne',log_div a.ne' hx.ne']; ring] at e
  unfold S
  linarith only [e]

#print axioms Good.lower
end OrbArithmetic.Peak
