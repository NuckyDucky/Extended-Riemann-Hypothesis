import LibrarianHelixOverlap29
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Dual interpolation at 0,1,2,3 and the exact rank of arbitrary real mixtures. -/
noncomputable section
namespace PrimeOrb.HelixSums29
open Finset FieldTarget.CylinderThesis.Ellipse
open FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {d N : ℕ} {ps : List ℕ}

abbrev Slot (d N : ℕ) :=
  Σ p : Bool, {t : Mask d // (changes p t).card ≤ cost p N}

def basisColumn (u : Slot d N) : Reading d := column u.1 u.2.val

def four (p t : Bool) (j : Fin 4) : ℝ :=
  let b : ℝ := if t then 1 else 2
  let a : ℝ := if t then 2 else 1
  let z : ℝ := if j.val = 0 then 3 else if j.val = 3 then -a else b
  (if p then (if j.val = 0 then 3*a else if j.val = 1 then
    (if t then -3 else 3) else 0) - z else z)/9

theorem four_pair (p t q u : Bool) :
    (∑ j : Fin 4, four p t j * row q u j.val) =
      if p = q ∧ t = u then 1 else 0 := by
  cases p <;> cases t <;> cases q <;> cases u <;>
    norm_num [Fin.sum_univ_succ, four, row]

def test (u : Slot d N) (f : Reading d) : ℝ :=
  ∑ e : Fin d → Fin 4, (∏ i, four u.1 (u.2.val i) (e i)) * f (fun i => (e i).val)

theorem biorthogonal (hd : 0 < d) (u v : Slot d N) :
    test u (basisColumn v) = if u = v then 1 else 0 := by
  classical
  have h : test u (basisColumn v) =
      ∏ i, (if u.1 = v.1 ∧ u.2.val i = v.2.val i then (1:ℝ) else 0) := by
    have step : (∏ i, ∑ j : Fin 4, four u.1 (u.2.val i) j * row v.1 (v.2.val i) j.val) =
        test u (basisColumn v) := by
      rw [Fintype.prod_sum]
      unfold test
      apply sum_congr rfl
      intro e _
      rw [prod_mul_distrib] <;> rfl
    simp only [four_pair] at step
    exact step.symm
  rw [h]
  by_cases he : u = v
  · subst v
    simp
  · rw [ite_eq_right he]
    have bad : ∃ i, ¬ (u.1 = v.1 ∧ u.2.val i = v.2.val i) := by
      by_contra! all
      apply he
      obtain ⟨p,⟨t,ht⟩⟩ := u
      obtain ⟨q,⟨s,hs⟩⟩ := v
      have hp : p = q := (all ⟨0,hd⟩).1
      have ht' : t = s := funext fun i => (all i).2
      subst q
      subst s
      rfl
    obtain ⟨i,hi⟩ := bad
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem independent_columns (hd : 0 < d) :
    LinearIndependent ℝ (basisColumn (d := d) (N := N)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  have h : test u (∑ v, g v • basisColumn v) = ∑ v, g v * test u (basisColumn v) := by
    simp only [test,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hg] at h
  simp only [biorthogonal hd] at h
  simpa [test,mul_ite] using h.symm

theorem span_columns (hi : independent ps) (hn : 0 < N) :
    mixtures ps N = Submodule.span ℝ (Set.range (basisColumn (d := ps.length) (N := N))) := by
  let V := Submodule.span ℝ (Set.range (basisColumn (d := ps.length) (N := N)))
  have mem (p : Bool) (x : Point ps.length) (hx : weight x ∣ N) : tensor p x ∈ V := by
    have eq : tensor p x = ∑ t : Mask ps.length, coef t (tensor p x) • column p t := by
      funext j
      rw [Finset.sum_apply]
      exact tensor_expand p x j
    rw [eq]
    apply V.sum_mem
    intro t _
    by_cases h : coef t (tensor p x) = 0
    · simp [h]
    exact V.smul_mem _ (Submodule.subset_span ⟨⟨p,⟨t,support hn hx h⟩⟩,rfl⟩)
  apply le_antisymm
  · unfold mixtures
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨x,a,u,hx,he⟩ := trace_decomp hi hn hf
    change (fun j => (f j : ℝ)) ∈ V
    rw [he]
    exact V.add_mem (V.smul_mem _ (mem false x hx)) (V.smul_mem _ (mem true x hx))
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact column_mem hi hn v.1 v.2.val v.2.property

def D (d b : ℕ) := ∑ k ∈ range (min b d + 1), d.choose k

theorem count_masks (d b : ℕ) (p : Bool) :
    Fintype.card {t : Mask d // (changes p t).card ≤ b} = D d b := by
  let S := (univ : Finset (Mask d)).filter (fun t => (changes p t).card ≤ b)
  let f := fun t : Mask d => (changes p t).card
  have h : (S : Set (Mask d)).MapsTo f (range (min b d + 1)) := by
    intro t ht
    have he : (changes p t).card ≤ d := by
      simpa using (card_le_univ (changes p t))
    exact mem_range.mpr (Nat.lt_succ_of_le (le_min (mem_filter.mp ht).2 he))
  rw [Fintype.card_subtype]
  change S.card = _
  rw [card_eq_sum_card_fiberwise h,D]
  apply sum_congr rfl
  intro k hk
  have hkb : k ≤ b := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_left _ _)
  have e : (univ : Finset (Fin d)).card = d := by simp
  have he : ((univ : Finset (Fin d)).powersetCard k).card = d.choose k := by
    rw [card_powersetCard,e]
  rw [← he]
  refine card_bij (fun t _ => changes p t) ?_ ?_ ?_
  · intro t ht
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ht).2⟩
  · exact fun _ _ _ _ eq => changes_injective p eq
  · intro s hs
    have hc := (mem_powersetCard.mp hs).2
    refine ⟨fromSet p s, ?_,changes_fromSet p s⟩
    simp [S,f,hc,hkb]

theorem rank_total (hi : independent ps) (hn : 0 < N) (hd : 0 < ps.length) :
    Module.finrank ℝ (mixtures ps N) =
      D ps.length (cost false N) + D ps.length (cost true N) := by
  rw [span_columns hi hn, finrank_span_eq_card (independent_columns hd)]
  unfold Slot
  rw [Fintype.card_sigma, Fintype.sum_bool]
  simp only [count_masks]
  omega

#print axioms four_pair
#print axioms biorthogonal
#print axioms independent_columns
#print axioms span_columns
#print axioms count_masks
#print axioms rank_total
end PrimeOrb.HelixSums29
end
