import HelixCoverExtremes

/-! The exact fixed minimum at every three-axis height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- The minimum number of visits chosen before the first answer arrives.
The arguments count prime factors equal to 3 and prime factors 2 mod 3. -/
def fixedCost (k s : ℕ) : ℕ :=
  if k = 0 ∨ s = 0 then 1
  else if 2 ≤ k ∧ 2 ≤ s then 5
  else if 3 ≤ k ∨ 3 ≤ s then 4
  else 3

theorem optimal_design (k s : ℕ) :
    ∃ q : Fin (fixedCost k s) → Fin 3 → ℕ, coversDigits k s q := by
  generalize hc : fixedCost k s = c
  unfold fixedCost at hc
  split_ifs at hc with h j t <;> subst c
  · rcases h with rfl|rfl
    · exact ⟨_,one_design s⟩
    · exact ⟨_,(one_design k).reflect⟩
  · exact ⟨_,five_design k s⟩
  · by_cases hk : k ≤ 1
    · exact ⟨_,(four_design s).restrict hk le_rfl⟩
    · exact ⟨_,(four_design k).reflect.restrict le_rfl (by omega)⟩
  · by_cases hk : k ≤ 1
    · exact ⟨_,three_design.restrict hk (by omega)⟩
    · exact ⟨_,three_design.reflect.restrict (by omega) (by omega)⟩

variable {ι : Type*} [Fintype ι] {ps : List ℕ}

theorem design_lower {q : ι → Fin 3 → ℕ} {k s : ℕ} (hc : coversDigits k s q) :
    fixedCost k s ≤ Fintype.card ι := by
  unfold fixedCost
  split_ifs with h j t
  · exact hc.nonempty
  · exact need_five (hc.restrict j.1 j.2)
  · rcases t with hk|hs
    · exact need_four (hc.reflect.restrict (by omega) hk)
    · exact need_four (hc.restrict (by omega) hs)
  · exact need_three (hc.restrict (by omega) (by omega))

/-- At true height 2N the fixed minimum depends on just two counts in N,
including multiplicities. The selected visits concern a single unnamed ellipse. -/
def minimumVisits (N : ℕ) : ℕ := fixedCost (supply N 0) (supply N 2)

theorem exact_fixed_visits (hi : independent ps) (hd : ps.length = 3) (hn : 0 < N) :
    (∃ q : Fin (minimumVisits N) → Fin ps.length → ℕ, separates ps N q) ∧
    (∀ q : ι → Fin ps.length → ℕ, separates ps N q → minimumVisits N ≤ Fintype.card ι) := by
  constructor
  · rw [schedule_iff hi hn,hd]
    obtain ⟨q,hq⟩ := optimal_design (supply N 0) (supply N 2)
    exact ⟨q,(covers_three hn q).mpr hq⟩
  · intro q hq
    have key : ∀ e : ι → Fin ps.length → ℕ, covers N e → minimumVisits N ≤ Fintype.card ι := by
      rw [hd]
      exact fun e h => design_lower ((covers_three hn e).mp h)
    exact key q (must_cover hi hn hq)

/-- Two preselected visits offer no additional resolving power on three axes. -/
theorem pair_to_single (hi : independent ps) (hd : ps.length = 3) (hn : 0 < N)
    {q : Fin 2 → Fin ps.length → ℕ} (hq : separates ps N q) :
    ∃ j, Set.InjOn (fun f => f j) (allTraces ps N) := by
  obtain ⟨ha,hb⟩ := exact_fixed_visits (ι:=Fin 2) hi hd hn
  have hle : minimumVisits N ≤ 2 := by simpa using hb q hq
  have he : minimumVisits N = 1 := by
    unfold minimumVisits fixedCost at hle ⊢
    split_ifs at * <;> omega
  rw [he] at ha
  obtain ⟨e,h⟩ := ha
  refine ⟨e 0,?_⟩
  intro f hf g hg hfg
  apply h hf hg
  funext i
  fin_cases i
  exact hfg

#print axioms optimal_design
#print axioms design_lower
#print axioms exact_fixed_visits
#print axioms pair_to_single
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
