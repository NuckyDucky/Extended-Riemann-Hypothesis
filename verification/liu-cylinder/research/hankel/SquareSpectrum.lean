import SquareTrace

/-! The field spectrum, including multiplicities. Its power sums are the
actual Taylor coefficients at s = 2. A finite polynomial filter and any
shift can be applied inside the absolutely convergent sum. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Complex Finset Topology

variable (K : Type) [Field K] [NumberField K]

abbrev Copies := Σ x : ℂ, Fin (analyticOrderNatAt (D K) x)

def q (i : Copies K) : ℂ := node (9/4) i.1

theorem is_root (i : Copies K) : D K i.1 = 0 := by
  by_contra hn
  have he : analyticOrderNatAt (D K) i.1 = 0 := by
    simp [analyticOrderNatAt, ((entireD K).analyticAt i.1).analyticOrderAt_eq_zero.mpr hn]
  exact (Nat.ne_of_gt (Nat.zero_lt_of_lt i.2.isLt)) he

theorem powers (k : ℕ) :
    HasSum (fun i : Copies K => (q K i)^(k+1)) (atTwo K k) := by
  apply HasSum.sigma_of_hasSum (trace K k)
  · intro x
    simpa only [q,atom,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      hasSum_fintype (fun _ : Fin (analyticOrderNatAt (D K) x) =>
        node (9/4) x ^ (k+1))
  · apply Summable.of_norm
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun x => (hasSum_fintype _).summable,?_⟩
    simpa only [q,tsum_fintype,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      atom,norm_mul,Complex.norm_natCast] using (trace K k).summable.norm

theorem absolute : Summable fun i : Copies K => ‖q K i‖ := by
  simpa using (powers K 0).summable.norm

theorem block_series (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    HasSum (fun i => weight (9/4) (q K i) * (q K i)^m * read N p (q K i)^2)
      (block (9/4) (atTwo K) N p m) := by
  have h := hasSum_sum (s:=range N) fun r _ =>
    hasSum_sum (s:=range N) fun s _ =>
      ((powers K (m+r+s)).sub ((powers K (m+r+s+1)).mul_left (↑((9:ℝ)/4):ℂ))).mul_left
        ((p r:ℂ) * (p s:ℂ))
  refine h.congr_fun fun i => ?_
  simpa only [block,one_mul] using (geometric (9/4) N p m (q K i) 1).symm

theorem Q_series (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    HasSum (fun i => (weight (9/4) (q K i) * (q K i)^m * read N p (q K i)^2).re)
      (Q (9/4) (atTwo K) N p m) :=
  Complex.hasSum_re (block_series K N p m)

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.powers
#print axioms FieldTarget.NewtonReview.SquareTest.Q_series
