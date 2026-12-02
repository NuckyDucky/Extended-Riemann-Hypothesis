import PrimeHornMarkOrderBound

/-! The two arrival times controlling the rank wait in the discriminant -23 field.
The prefix comparisons use the actual decoded Frobenius counts. -/
namespace PrimeHorn

open Finset FieldTarget

noncomputable section

private theorem traceCount_mono (P : PlaceChoices) (k : ℤ) : Monotone (traceCount P k) := by
  intro a b hab
  unfold traceCount
  exact card_le_card (filter_subset_filter _ (range_mono (by omega)))

/-- The first crossing of a count rank. Does not presume all possible ranks occur. -/
def FirstRank (f : ℕ → ℕ) (r m : ℕ) : Prop := r ≤ f m ∧ ∀ u < m, f u < r

private theorem firstRank_before {f : ℕ → ℕ} {r m : ℕ} (h : r ≤ f m) :
    ∃ u ≤ m, FirstRank f r u := by
  classical
  let hex : ∃ u, r ≤ f u := ⟨m,h⟩
  refine ⟨Nat.find hex,Nat.find_min' hex h,Nat.find_spec hex,?_⟩
  exact fun u hu => lt_of_not_ge (Nat.find_min hex hu)

/-- A deadline is the last admissible position, including the starting position. -/
theorem rank_deadlines_iff (P : PlaceChoices) (deadline : ℕ → ℕ)
    (hd : Monotone deadline) :
    (∀ m, traceCount P (-1) m ≤ 2 * traceCount P 2 (deadline m) ∧
      2 * traceCount P 2 m ≤ traceCount P (-1) (deadline m)) ↔
    (∀ j x, FirstRank (traceCount P (-1)) (2*j+1) x →
      j+1 ≤ traceCount P 2 (deadline x)) ∧
    (∀ j x, FirstRank (traceCount P 2) (j+1) x →
      2*(j+1) ≤ traceCount P (-1) (deadline x)) := by
  constructor
  · intro h
    constructor
    · intro j x hx
      have h₁ := (h x).1
      have h₂ := hx.1
      omega
    · intro j x hx
      have h₁ := (h x).2
      have h₂ := hx.1
      omega
  · rintro ⟨hc,hg⟩ m
    constructor
    · by_cases hzero : traceCount P (-1) m = 0
      · simp [hzero]
      let j := (traceCount P (-1) m - 1)/2
      have hr : 2*j+1 ≤ traceCount P (-1) m := by dsimp [j]; omega
      obtain ⟨x,hxm,hx⟩ := firstRank_before hr
      have ht := (hc j x hx).trans (traceCount_mono P 2 (hd hxm))
      dsimp [j] at ht
      omega
    · by_cases hzero : traceCount P 2 m = 0
      · simp [hzero]
      let j := traceCount P 2 m - 1
      have hj : j+1 = traceCount P 2 m := by dsimp [j]; omega
      obtain ⟨x,hxm,hx⟩ := firstRank_before hj.le
      have ht := (hg j x hx).trans (traceCount_mono P (-1) (hd hxm))
      rwa [hj] at ht

theorem hasRankWait_iff_first_arrivals (P : PlaceChoices) {β : ℝ} (hβ : 0 ≤ β) :
    HasRankWait P β ↔ ∃ K ≥ (0 : ℝ),
      let d := fun m : ℕ => m + ⌊K*(m : ℝ)^β⌋₊
      (∀ j x, FirstRank (traceCount P (-1)) (2*j+1) x → j+1 ≤ traceCount P 2 (d x)) ∧
      (∀ j x, FirstRank (traceCount P 2) (j+1) x → 2*(j+1) ≤ traceCount P (-1) (d x)) := by
  constructor
  · rintro ⟨K,hK,hw⟩
    refine ⟨K,hK,(rank_deadlines_iff P _ ?_).mp ?_⟩
    · intro a b hab
      exact Nat.add_le_add hab (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) hβ) hK))
    · intro m
      obtain ⟨h,⟨hc,hg⟩,hbound⟩ := hw m
      have hf := Nat.add_le_add_left (Nat.le_floor hbound) m
      exact ⟨hc.trans (Nat.mul_le_mul_left 2 (traceCount_mono P 2 hf)),
        hg.trans (traceCount_mono P (-1) hf)⟩
  · rintro ⟨K,hK,hh⟩
    let d := fun m : ℕ => m + ⌊K*(m : ℝ)^β⌋₊
    have hd : Monotone d := fun a b hab => Nat.add_le_add hab (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg a)
        (by exact_mod_cast hab) hβ) hK))
    refine ⟨K,hK,fun m => ⟨⌊K*(m : ℝ)^β⌋₊,(rank_deadlines_iff P d hd).mpr hh m,?_⟩⟩
    exact Nat.floor_le (by positivity)

/-- Backlog is signed. New arrivals are measured at the opposite side of the queue. -/
theorem caughtUp_iff_backlog (P : PlaceChoices) (m h : ℕ) :
    let c := fun t => (traceCount P (-1) t : ℤ)
    let g := fun t => (traceCount P 2 t : ℤ)
    ranksCaughtUp P m h ↔ c m - 2*g m ≤ 2*(g (m+h)-g m) ∧
      2*g m-c m ≤ c (m+h)-c m := by
  dsimp [ranksCaughtUp]
  omega

/-- Four endpoint errors relative to the increasing Chebotarev main term suffice.
This is a transfer lemma; the estimates for the two actual counts are explicit. -/
theorem caughtUp_of_common_main_growth (P : PlaceChoices) (m h : ℕ)
    (F : ℕ → ℝ) (E : ℝ)
    (hc : ∀ x ∈ ({m,m+h} : Finset ℕ), |(traceCount P (-1) x : ℝ) - F x/3| ≤ E)
    (hg : ∀ x ∈ ({m,m+h} : Finset ℕ), |(traceCount P 2 x : ℝ) - F x/6| ≤ E)
    (hF : 9*E ≤ F (m+h) - F m) : ranksCaughtUp P m h := by
  obtain ⟨hc₀,hc₁⟩ := abs_le.mp (hc m (by simp))
  obtain ⟨hc₂,hc₃⟩ := abs_le.mp (hc (m+h) (by simp))
  obtain ⟨hg₀,hg₁⟩ := abs_le.mp (hg m (by simp))
  obtain ⟨hg₂,hg₃⟩ := abs_le.mp (hg (m+h) (by simp))
  constructor
  · have : (traceCount P (-1) m : ℝ) ≤ 2*(traceCount P 2 (m+h) : ℝ) := by linarith
    exact_mod_cast this
  · have : 2*(traceCount P 2 m : ℝ) ≤ (traceCount P (-1) (m+h) : ℝ) := by linarith
    exact_mod_cast this

/-- Acting on every coordinate by the same local Frobenius is reversible.
Counts fixed ordered tuples at *all* finite nesting depths. -/
theorem diagonal_fixed_tuples (g : Equiv.Perm (Fin 3)) (n : ℕ) :
    Fintype.card {t : Fin n → Fin 3 // ∀ i, g (t i) = t i} =
      Fintype.card {i : Fin 3 // g i = i} ^ n := by
  let e : {t : Fin n → Fin 3 // ∀ i, g (t i) = t i} ≃
      (Fin n → {i : Fin 3 // g i = i}) :=
    { toFun := fun t i => ⟨t.val i,t.property i⟩
      invFun := fun f => ⟨fun i => (f i).val,fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

theorem diagonal_action_inverse (g : Equiv.Perm (Fin 3)) {n : ℕ} (t : Fin n → Fin 3) :
    (fun i => g.symm (g (t i))) = t := by simp

theorem trace_conjugate_square (g : Equiv.Perm (Fin 3)) :
    s3StandardTrace g * s3StandardTrace g⁻¹ =
      1 + (Equiv.Perm.sign g : ℤˣ) + s3StandardTrace g := by
  have hc : ∀ a : Equiv.Perm (Fin 3), s3StandardTrace a * s3StandardTrace a⁻¹ =
      1 + ((Equiv.Perm.sign a : ℤˣ) : ℤ) + s3StandardTrace a := by decide +kernel
  exact hc g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem green_and_cycle_arrivals_through_271 :
    let ps := (primesBelow 272).filter (· != 23)
    (ps.filter fun p => cubicRootCount p == 3) = [59,101,167,173,211,223,271] ∧
    ((ps.filter fun p => cubicRootCount p == 0).take 14) =
      [2,3,13,29,31,41,47,71,73,127,131,139,151,163] := by decide +kernel

end
end PrimeHorn

#print axioms PrimeHorn.rank_deadlines_iff
#print axioms PrimeHorn.hasRankWait_iff_first_arrivals
#print axioms PrimeHorn.caughtUp_iff_backlog
#print axioms PrimeHorn.caughtUp_of_common_main_growth
#print axioms PrimeHorn.diagonal_fixed_tuples
#print axioms PrimeHorn.diagonal_action_inverse
#print axioms PrimeHorn.trace_conjugate_square
#print axioms PrimeHorn.green_and_cycle_arrivals_through_271
