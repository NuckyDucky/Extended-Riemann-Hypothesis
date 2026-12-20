import AdaptiveHeight

/-!
# Sparse success and simultaneous failure

Choose at most one of three tests on each occasion. For the area option,
fix the box and strength first. For the arithmetic option the height
ceiling may stay far below the index and is chosen with that occasion.
-/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter MeasureTheory ArtinPrimitiveRootsConjecture NumberField Finset
open Oriented Extension

variable (K : Type) [Field K] [NumberField K]

/-- A single measurement of bounded loss at the prescribed minimum height. -/
def BoxAt (n H : ℕ) (pick : Row n → ℕ → Bool) : Prop :=
  ∀ q : Row n, fits H q → excess K (pick q) q ≤ 1

theorem box_of_pass {n : ℕ} (hp : Pass K n) (H : ℕ) (pick : Row n → ℕ → Bool) :
    BoxAt K n H pick :=
  (envelope_iff K n H pick 1).mpr (fun q _ => hp q)

/-- Even if all ceilings between a fixed threshold and n are allowed, no
choice hides a fixed polynomial after its coefficients enter the box. -/
theorem no_late_box (h : ¬ DedekindZetaRH K) :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H ≥ D, ∀ pick, ¬BoxAt K n H pick := by
  obtain ⟨N,z,hz,hg⟩ := fixed_failure K h (show (0:ℝ) ≤ 1 by norm_num)
  let D := ∑ i ∈ range N, (z i).natAbs
  have hb (i : ℕ) : (z i).natAbs ≤ D := by
    by_cases hi : i < N
    · exact single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hi)
    · simp [hz i (le_of_not_gt hi)]
  refine ⟨D,?_⟩
  filter_upwards [hg,eventually_ge_atTop N,eventually_ge_atTop D] with n hn hN hD H hu pick hp
  obtain ⟨q,hq,hf⟩ := row_of_height hz (by omega) hD hb
  have hs : fits H q := fun i => (hf i).trans (Nat.cast_le.mpr hu)
  have hl := (envelope_iff K n H pick 1).mp hp q hs
  rw [hq] at hl
  exact hn.2.not_ge hl

/-- One stage per requested height suffices. No bound on the delay is used. -/
theorem sparse_box (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ ∀ H : ℕ, ∃ n ≥ H, BoxAt K n H (pick n) := by
  constructor
  · intro h H
    obtain ⟨n,hn,hp⟩ := ((eventually_ge_atTop H).and (eventually_pass K h)).exists
    exact ⟨n,hn,box_of_pass K hp H (pick n)⟩
  · intro h
    by_contra hb
    obtain ⟨D,hd⟩ := no_late_box K hb
    obtain ⟨J,hj⟩ := eventually_atTop.1 hd
    obtain ⟨n,hn,hp⟩ := h (max J D)
    exact hj n (le_trans (le_max_left _ _) hn) _ (le_max_right _ _) _ hp

/-- An even sparser criterion. For fixed b and C, any of the three
successes counts, and the choice can vary with the stage. -/
theorem alternating (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔
      ∀ R : ℕ, ∃ b ≥ R, ∃ C : ℝ, (R:ℝ)+1 ≤ C ∧ ∃ᶠ n : ℕ in atTop,
        (∃ H ≥ R, H ≤ n ∧ BoxAt K n H (pick n)) ∨
        GramAt K B n ∨
        volume (RecoveryJet.sites K b C n) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) := by
  constructor
  · intro h R
    refine ⟨R,le_rfl,R+1,le_rfl,?_⟩
    exact (Eventually.of_forall fun n => Or.inr (Or.inl (rows_of_field K h B n))).frequently
  · intro alt
    by_contra hb
    obtain ⟨D,hd⟩ := no_late_box K hb
    obtain ⟨_,_,_,b₀,A,_,ha⟩ := joint_failure K hb B (show (1:ℝ) ≤ 1 from le_rfl)
    obtain ⟨r,hr⟩ := exists_nat_gt A
    let R := max (max D b₀) r
    obtain ⟨b,hb',C,hC,hf⟩ := alt R
    have hd' : D ≤ R := by unfold R; omega
    have h₀ : b₀ ≤ b := by unfold R at hb'; omega
    have hr' : (r:ℝ) ≤ R := Nat.cast_le.mpr (by unfold R; omega)
    have hc : A < C := by linarith only [hr,hr',hC]
    obtain ⟨n,hs,hf',_,hm,hv⟩ := (hf.and_eventually (hd.and (ha b h₀ C hc))).exists
    rcases hs with ⟨H,hu,_,hp⟩ | hg | hg
    · exact hf' H (hd'.trans hu) _ hp
    · exact hm hg
    · exact hv.not_ge hg

/-- At one stage, an error in the positive model costs H² times the
weighted residual. A one-sided prime tail suffices. -/
theorem box_of_model {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Shift V) {a : ℕ → ℝ} {n H : ℕ} {E T : ℝ}
    (he : ∀ r, (∑ k ∈ range r, ((k:ℝ)+1) * |a k - S.moment k|) ≤ E)
    (ht : TailAt K a n H T) (hb : (H:ℝ)^2 * E + T ≤ 1)
    (pick : Row n → ℕ → Bool) : BoxAt K n H pick := by
  apply (envelope_iff K n H pick 1).mpr
  intro q hq
  have hp : ∀ i < n+1, |vector q i| ≤ (H:ℝ) := fun i _ => hq i
  linarith only [residual_floor S he (n+1) (vector q) hp,ht q hp,hb]

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.sparse_box
#print axioms FieldTarget.CylinderThesis.alternating
#print axioms FieldTarget.CylinderThesis.box_of_model
