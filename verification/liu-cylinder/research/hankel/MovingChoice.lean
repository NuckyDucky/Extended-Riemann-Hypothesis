import HalfStep
import RecoveryMeasure

/-!
For a requested height the mesh ratio can have any fixed bound, and
the recovery measurement can use any of finitely many strengths. Each
measurement can choose a larger box after seeing its values.
-/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter MeasureTheory StripCover ArtinPrimitiveRootsConjecture Finset
open HalfStep AreaReview.Scale

variable (K : Type) [Field K] [NumberField K]

theorem sites_mono {b d : ℕ} (h : b ≤ d) (C : ℝ) (j : ℕ) :
    RecoveryJet.sites K b C j ⊆ RecoveryJet.sites K d C j := by
  rintro w ⟨hw,hp⟩
  have hm : margin d ≤ margin b := by
    unfold margin
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := Complex.mem_reProdIm.mp hw
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  exact ⟨Complex.mem_reProdIm.mpr ⟨⟨by linarith,by linarith⟩,
    by linarith,by linarith⟩,hp⟩

/-- At stage j, choose one of four tests. H and both box indices
may depend on j. The mesh tolerance shrinks with the request R. -/
def FlexibleAt (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool)
    (R : ℕ) (A : ℝ) (V : Finset ℝ) (j : ℕ) : Prop :=
  (∃ H ≥ R, H ≤ j ∧ BoxAt K j H (pick j)) ∨ GramAt K B j ∨
  (∃ b ≥ R, ∃ C ∈ V, (R:ℝ)+1 ≤ C ∧
    volume (RecoveryJet.sites K b C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2))) ∨
  (∃ b ≥ R, MeshAt (paired K j) b j A (1 / ((R:ℝ)+1)))

theorem flexible_failure (hb : ¬ DedekindZetaRH K) (B : ℕ → ℕ)
    (pick : ∀ n, Row n → ℕ → Bool) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ (A : ℝ) (V : Finset ℝ),
      ∀ᶠ j in atTop, ¬ FlexibleAt K B pick R A V j := by
  obtain ⟨D,hD⟩ := no_late_box K hb
  obtain ⟨_,_,_,b₀,L,_,hc⟩ := joint_failure K hb B (show (1:ℝ) ≤ 1 from le_rfl)
  obtain ⟨d,η,hη,hm⟩ := no_late_mesh K hb (m := id) tendsto_id
  obtain ⟨n,hn⟩ := exists_nat_gt (max L (1/η))
  refine ⟨max (max D b₀) (max d n),?_⟩
  intro R hR A V
  have hl : L < (R:ℝ)+1 := by
    have hh : (n:ℝ) ≤ R := Nat.cast_le.mpr (by omega)
    linarith only [hh,(le_max_left _ _).trans_lt hn]
  have ht : 1 / ((R:ℝ)+1) ≤ η := by
    have hh : (n:ℝ) ≤ R := Nat.cast_le.mpr (by omega)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < R+1), mul_comm, ← div_le_iff₀ hη]
    linarith only [hh,(le_max_right _ _).trans_lt hn]
  have hv : ∀ᶠ j : ℕ in atTop, ∀ C ∈ V, (R:ℝ)+1 ≤ C →
      ENNReal.ofReal (Real.pi/(16*C^2)) < volume (RecoveryJet.sites K R C j) := by
    apply (eventually_all_finset V).mpr
    intro C _
    by_cases hq : (R:ℝ)+1 ≤ C
    · filter_upwards [hc R (by omega) C (hl.trans_le hq)] with j hj _
      exact hj.2.2
    · exact .of_forall fun _ hh => (hq hh).elim
  have hg := not_frequently.mp (mt (field_iff_rows K B).mpr hb)
  filter_upwards [hD,hg,hv,hm A] with j h1 h2 h3 h4 hj
  rcases hj with ⟨H,hH,_,hf⟩ | hf | ⟨b,hb',C,hC,hu,hs⟩ | ⟨b,hb',hp⟩
  · exact h1 H (by omega) _ hf
  · exact h2 hf
  · exact (h3 C hC hu).not_ge ((measure_mono (sites_mono K hb' C j)).trans hs)
  · exact h4 b (by omega) fun w hw hq => (hp w hw hq).trans (add_le_add_right ht _)

theorem flexible_iff (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ ∀ R : ℕ, ∃ (A : ℝ) (V : Finset ℝ),
      ∃ᶠ j in atTop, FlexibleAt K B pick R A V j := by
  constructor
  · intro h R
    exact ⟨1,∅,(Eventually.of_forall fun j => Or.inr (Or.inl (rows_of_field K h B j))).frequently⟩
  · intro h
    by_contra hb
    obtain ⟨R,hR⟩ := flexible_failure K hb B pick
    obtain ⟨A,V,hj⟩ := h R
    exact hj (hR R le_rfl A V)

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.flexible_failure
#print axioms FieldTarget.CylinderThesis.flexible_iff
