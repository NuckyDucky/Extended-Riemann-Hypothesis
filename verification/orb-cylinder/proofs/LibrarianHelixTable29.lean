import LibrarianHelixSteiner29
import LibrarianHelixShort29
import LibrarianHelixFaultRank29
import HelixVisitCapacity

/-! Capacity for arbitrary offsets. This statement does not optimize offset height. -/
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset

variable {ps : List ℕ} {e s : ℕ}

def capacity (q : ℕ) :=
  if q ≤ 1 then 924 else if q ≤ 2 then 132 else if q ≤ 3 then 22
  else if q ≤ 4 then 4 else if q ≤ 6 then 2 else if q ≤ 8 then 1 else 0

theorem single_plan (hi : independent ps) (hd : ps.length = 1)
    (hq : 2*e+s+1 ≤ 8) :
    ∃ p : Fin 12 → Fin ps.length → ℕ, Corrects ps 6 e s p := by
  apply (common_iff hi (by decide)).mpr
  refine ⟨fun l _ => l.val % 3,?_⟩
  intro B hb
  apply coversThin.covers _ (by decide) (by decide +kernel) (by decide +kernel)
  intro u _
  let i : Fin ps.length := ⟨0,by omega⟩
  have eight : ∀ r : Fin 3,
      tally 12 (fun l => if r ≠ missed (l.val % 3) then 1 else 0) = 8 := by
    decide +kernel
  have hc := eight (u i)
  rw [tally_eq,← card_filter] at hc
  have hn : ¬ (univ.filter fun l : Fin 12 => u i ≠ missed (l.val % 3)) ⊆ B :=
    fun h => (not_le_of_gt hb) (hq.trans (hc.ge.trans (card_le_card h)))
  obtain ⟨l,hl,hout⟩ := not_subset.mp hn
  refine ⟨⟨l,hout⟩,fun j => ?_⟩
  have he : j = i := Fin.ext (by omega)
  rw [he]
  exact (mem_filter.mp hl).2

theorem four_rows : verifyPairs 0xf30ccc3c303f 4 4 = true := by decide +kernel
theorem two_rows : verifyPairs 0xfc003f 2 6 = true := by decide +kernel

theorem weaken_pairs {d table q r : ℕ} (h : verifyPairs table d q = true)
    (hr : r ≤ q) : Directed r (family table d) :=
  fun i j hij => hr.trans (pairs_ok h i j hij)

theorem fit_rows (hi : independent ps) (hd : 2 ≤ ps.length)
    {table d q : ℕ} (hle : ps.length ≤ d) (h : verifyPairs table d q = true)
    (hr : 2*e+s+1 ≤ q) :
    ∃ p : Fin 12 → Fin ps.length → ℕ, Corrects ps 6 e s p := by
  apply (common_iff hi (by decide)).mpr
  refine ⟨binaryPlan (family table ps.length),(binary_iff hd _).mpr ?_⟩
  intro i j hij
  rw [count_exact]
  unfold verifyPairs at h
  have hh := allBelow_spec (allBelow_spec h i.val (i.isLt.trans_le hle))
    j.val (j.isLt.trans_le hle)
  exact hr.trans ((of_decide_eq_true hh).resolve_left (fun he => hij (Fin.ext he)))

theorem table_upper (hi : independent ps) (hd : 1 ≤ ps.length)
    {p : Fin 12 → Fin ps.length → ℕ} (h : Corrects ps 6 e s p) :
    ps.length ≤ capacity (2*e+s+1) := by
  have hs := corrects_iff.mp h
  have hv := necessary hi (by decide) hs
  have h9 := limit9 hv
  have h7 := limit7 hv
  have h5 := limit5 hv
  have h4 := limit4 hv
  have h3 : 3 ≤ 2*e+s+1 → ps.length ≤ 22 := fun hh =>
    quarter_bound (q:=2*e+s+1) (by omega) (by decide) (by omega) hv
  have h2 : 2 ≤ 2*e+s+1 → ps.length ≤ 132 := by
    intro hh
    exact erasure_upper (p:=p) (fun B hb => hv B (hb.trans_le hh))
  have h1 : ps.length ≤ 924 := by
    by_cases hh : 2 ≤ ps.length
    · have hc := (hv ∅ (by simp)).coversThin (by decide)
        (by decide +kernel) (by decide +kernel)
      have hc' : coversThin p := by
        intro u hu
        obtain ⟨l,hl⟩ := hc u hu
        exact ⟨l.val,hl⟩
      have ht := hc'.sperner
      rw [Fintype.card_fin] at ht
      exact ht.trans (by decide +kernel)
    · omega
  unfold capacity
  split_ifs <;> omega

theorem table_iff (hi : independent ps) (hd : 1 ≤ ps.length) :
    (∃ p : Fin 12 → Fin ps.length → ℕ, Corrects ps 6 e s p) ↔
      ps.length ≤ capacity (2*e+s+1) := by
  constructor
  · rintro ⟨p,h⟩
    exact table_upper hi hd h
  intro h
  by_cases h1 : ps.length = 1
  · apply single_plan hi h1
    unfold capacity at h
    split_ifs at h <;> omega
  have ht : 2 ≤ ps.length := by omega
  unfold capacity at h
  split_ifs at h with ha hb hc he hf hg
  · have hle : ps.length ≤ Nat.choose 12 (12/2) := h.trans (by decide +kernel)
    obtain ⟨p,hp⟩ := (capacity_twelve hi ht).mpr hle
    refine ⟨p,corrects_iff.mpr ?_⟩
    intro B hB f hf' g hg' hh
    have hzero : B = ∅ := card_eq_zero.mp (by omega)
    apply hp hf' hg'
    funext l
    exact congrFun hh ⟨l,by simp [hzero]⟩
  · exact fit_rows hi ht h steiner_ok.1 hb
  · exact fit_rows hi ht h paley_ok.1 hc
  · exact fit_rows hi ht h four_rows he
  · exact fit_rows hi ht h two_rows hf
  · omega
  · omega

#print axioms single_plan
#print axioms four_rows
#print axioms two_rows
#print axioms fit_rows
#print axioms table_upper
#print axioms table_iff
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
