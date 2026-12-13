import OrbitPacking

/-!
# Separated subintervals of a log band

Inside each interval of a band we take alternating half-cells. The
strict gaps make every endpoint eligible in a closed-cell root count.
The band and RegularH definitions are those in OpenAI math,
Primes/Scale.lean, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0.
-/
namespace FieldTarget.AxisColor
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

noncomputable section

/-- A band with n intervals contributes exactly nM separated closed cells. -/
theorem divide (B : Band) {w : ℝ} (hw : 0 < w) (M : ℕ)
    (hwidth : ∀ I ∈ B.intervals, M * (2*w) ≤ log I.2 - log I.1) :
    ∃ x : B.intervals × Fin M → ℝ,
      (∀ i j, i ≠ j → x i + w < x j ∨ x j + w < x i) ∧
      ∀ i u, u ∈ Set.Icc (x i) (x i+w) → exp u ∈ B.carrier := by
  let x (i : B.intervals × Fin M) := log i.1.val.1 + i.2.val * (2*w)
  have left (i : B.intervals × Fin M) : log i.1.val.1 ≤ x i :=
    le_add_of_nonneg_right (by positivity)
  have right (i : B.intervals × Fin M) : x i + w < log i.1.val.2 := by
    have h : (i.2.val:ℝ) + 1 ≤ M := by exact_mod_cast i.2.isLt
    unfold x
    linarith only [hw,hwidth _ i.1.property,
      mul_le_mul_of_nonneg_right h (show 0 ≤ 2*w by positivity)]
  have across (i j : B.intervals × Fin M) (h : i.1.val.2 ≤ j.1.val.1) :
      x i + w < x j :=
    (right i).trans_le ((log_le_log ((B.pos _ i.1.property).trans (B.lt _ i.1.property)) h).trans
      (left j))
  have within (t : B.intervals) (a b : Fin M) (h : a < b) :
      x (t,a) + w < x (t,b) := by
    have he : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast h
    dsimp only [x]
    linarith only [hw,mul_le_mul_of_nonneg_right he (show 0 ≤ 2*w by positivity)]
  refine ⟨x,?_,?_⟩
  · rintro ⟨t,a⟩ ⟨s,b⟩ he
    by_cases ht : t = s
    · subst s
      exact (lt_or_gt_of_ne (fun e : a = b => he (by rw [e]))).imp
        (within t a b) (within t b a)
    · exact (B.separated _ t.property _ s.property (fun h => ht (Subtype.ext h))).imp
        (across (t,a) (s,b)) (across (s,b) (t,a))
  · intro i u hu
    apply B.interval_subset i.1.property
    exact ⟨(log_le_iff_le_exp (B.pos _ i.1.property)).mp ((left i).trans hu.1),
      (le_log_iff_exp_le ((B.pos _ i.1.property).trans (B.lt _ i.1.property))).mp
        (hu.2.trans (right i).le)⟩

/-- Turn a selected finite family of closed log cells back into a regular band. -/
theorem assemble {ι : Type*} (S : Finset ι) (x : ι → ℝ) {w c : ℝ} {b m : ℕ}
    (hc : 0 < c) (hw : c ≤ w) (hb : 1 ≤ b)
    (hl : c * log m ≤ S.card) (hu : (S.card:ℝ) ≤ c⁻¹ * log m)
    (hsep : ∀ i j, i ≠ j → x i + w < x j ∨ x j + w < x i)
    (P : ℝ → Prop)
    (hP : ∀ i ∈ S, ∀ u ∈ Set.Icc (x i) (x i+w), u ∈ Set.Icc 0 (log b) ∧ P u) :
    ∃ H : Band, RegularH b m c H ∧ ∀ s ∈ H.carrier, P (log s) := by
  let cell (i : ι) := (exp (x i), exp (x i + w))
  have inj : Function.Injective cell := by
    intro i j he
    have ht : x i = x j := exp_injective (congrArg Prod.fst he)
    by_contra hne
    rcases hsep i j hne with h | h <;> linarith
  let H : Band := {
    intervals := S.image cell
    pos := by
      intro I h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact exp_pos _
    lt := by
      intro I h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact exp_lt_exp.mpr (lt_add_of_pos_right _ (hc.trans_le hw))
    separated := by
      intro I hi J hj hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      exact (hsep i j (fun h => hne (congrArg cell h))).imp
        (fun h => exp_le_exp.mpr h.le) (fun h => exp_le_exp.mpr h.le) }
  have hcard : H.card = S.card := card_image_of_injective _ inj
  have good : ∀ s ∈ H.carrier, log s ∈ Set.Icc 0 (log b) ∧ P (log s) := by
    intro s hs
    have hp := H.pos_of_mem hs
    obtain ⟨I,hi,hmem⟩ := H.mem_carrier.mp hs
    obtain ⟨i,hin,rfl⟩ := mem_image.mp hi
    exact hP i hin _ ⟨(le_log_iff_exp_le hp).mpr hmem.1,(log_le_iff_le_exp hp).mpr hmem.2⟩
  refine ⟨H,⟨?_,by rwa [hcard],by rwa [hcard],?_⟩,fun s hs => (good s hs).2⟩
  · intro s hs
    have hp := H.pos_of_mem hs
    have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
    have hb0 := zero_lt_one.trans_le hb'
    obtain ⟨hlo,hhi⟩ := (good s hs).1
    exact ⟨(div_le_one_of_le₀ hb' hb0.le).trans ((log_nonneg_iff hp).mp hlo),
      (log_le_log_iff hp hb0).mp hhi⟩
  · intro I hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    simpa [cell] using hw

end
end FieldTarget.AxisColor

#print axioms FieldTarget.AxisColor.divide
#print axioms FieldTarget.AxisColor.assemble
