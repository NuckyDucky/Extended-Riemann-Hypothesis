import XiBlocks

/-! An eventual recovery-volume obstruction forces the same exceptional
sites to witness the prime overlap inequality and the Green block test. -/
noncomputable section
namespace XiTent
open XiTail FieldTarget NumberField Finset Real Filter ArtinPrimitiveRootsConjecture
open MeasureTheory AreaReview AreaReview.Scale PaintBlock.Motion PaintBlock.Motion.Turn
open FieldTarget.NewtonReview SquareTest SquareTest.SpectralReview SquareTest.PrimeExpansion

variable (K : Type) [Field K] [NumberField K]

theorem forced_iff : CylinderThesis.Forced K ↔ ¬ DedekindZetaRH K := by
  refine ⟨?_,CylinderThesis.forced_of_failure K⟩
  rintro ⟨N,A,hA,h⟩ hf
  obtain ⟨B,hB,he⟩ := CylinderThesis.empty_of_field K hf N
  obtain ⟨j,hj,hem⟩ := ((h N le_rfl (A+B+1) (by linarith)).and he).exists
  rw [hem (A+B+1) (by linarith),measure_empty] at hj
  exact (not_lt_of_ge bot_le) hj

def Joint (D : ℕ → ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ max N 2, ∃ t : ℝ, 0 < t ∧
    let A := (Ico n (n^2)).filter (fun k => t ≤ normDef (deficit K 0) n k)
    2*tolerance K n < t ∧
    (n:ℝ)^ε < t * (∑ k ∈ A, wt k) ∧
    (n:ℝ)^ε < 2*log n*t ∧ (n:ℝ)^ε < A.card*c ∧
    A ⊆ centers K D n (t/4) ∧
    (∑ m ∈ Icc 1 (2*n^3), XiReduced.a K 0 m * overlap n A m) <
      c * (∑ k ∈ A, √((n:ℝ)*k)/k) - (n:ℝ)^ε

theorem joint_of_forced {D : ℕ → ℕ → ℝ} (hd : Tracks K D) (hf : CylinderThesis.Forced K) :
    Joint K D := by
  obtain ⟨ε,he,N,hN⟩ := persistent K ((forced_iff K).mp hf)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hd.and (scale_small K he))
  refine ⟨ε,he,max N M,?_⟩
  intro n hn
  obtain ⟨t,ht,hm,hl,hc⟩ := hN n (by omega)
  obtain ⟨hD,hb,_⟩ := hM n (by omega)
  have hn2 : 2 ≤ n := by omega
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
  have hbig : 2*tolerance K n < t := by
    apply lt_of_mul_lt_mul_left _ hlog.le
    linarith
  refine ⟨t,ht,hbig,hm,hl,hc,sites_sub K hn2 hD ht hbig.le,?_⟩
  exact (overlap_le K hn2 ht _ (Finset.Subset.refl _)).trans_lt (sub_lt_sub_left hm _)

theorem green_pressure [IsGalois ℚ K] (h : CylinderThesis.Forced K) :
    Joint K (greenNorm K) := joint_of_forced K (green_tracks K) h

theorem row_pressure (h : CylinderThesis.Forced K) :
    Joint K (rowNorm K) := joint_of_forced K (row_tracks K) h

theorem joint_conclusion {D : ℕ → ℕ → ℝ} (hd : Tracks K D) (h : Blocks K D) :
    DedekindZetaRH K ∧ CylinderThesis.Region K ∧ ¬ CylinderThesis.Forced K ∧
    (∀ n, (freshMatrix K n).PosSemidef) ∧ uniformFloor K 1 := by
  obtain ⟨hf,hp⟩ := combined K ((blocks_iff K hd).mp h)
  exact ⟨hf,(CylinderThesis.field_iff_region K).mp hf,fun h' => (forced_iff K).mp h' hf,hp⟩

theorem green_blocks [IsGalois ℚ K] (h : Blocks K (greenNorm K)) :
    DedekindZetaRH K ∧ CylinderThesis.Region K ∧ ¬ CylinderThesis.Forced K ∧
    (∀ n, (freshMatrix K n).PosSemidef) ∧ uniformFloor K 1 :=
  joint_conclusion K (green_tracks K) h

theorem no_joint_ERH (h : ∀ (L : Type) [Field L] [NumberField L], ¬ Joint L (rowNorm L)) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  apply statement_iff_psd.mpr
  intro L _ _
  apply (field_iff_psd L).mp
  by_contra hn
  exact h L (row_pressure L (CylinderThesis.forced_of_failure L hn))

#print axioms forced_iff
#print axioms green_pressure
#print axioms row_pressure
#print axioms joint_conclusion
#print axioms green_blocks
#print axioms no_joint_ERH
end XiTent
end
