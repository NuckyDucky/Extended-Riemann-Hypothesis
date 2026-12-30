import LibrarianHelixSupport29
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
namespace PrimeOrb.HelixSums29
open Finset FieldTarget.CylinderThesis.Ellipse
open FieldTarget.CylinderThesis.Ellipse.Corners
open FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {d N : ℕ} {ps : List ℕ}

theorem tensor_mem (hi : independent ps) (hn : 0 < N)
    (p : Bool) {x : Point ps.length} (hx : weight x ∣ N) :
    tensor p x ∈ mixtures ps N := by
  obtain ⟨b,hb⟩ := hx
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hn : 0 < weight x * b)
  let r : Mark ps.length := (x,2*(b:ℤ))
  have hr : r ∈ marks ps.length N :=
    ⟨b,1,by simp [r,hb],by simp [r,show chi 1 = 1 by decide]⟩
  have hg : draw N r ∈ grids ps N := by
    rw [grids_image hi hn]
    exact ⟨r,hr,rfl⟩
  let f : Reading ps.length := fun j => ((draw N r j).1 : ℝ)
  let g : Reading ps.length := fun j => ((draw N r j).2 : ℝ)
  have hf : f ∈ mixtures ps N := Submodule.subset_span
    ⟨(fun j => (draw N r j).1), Or.inl ⟨draw N r,hg,rfl⟩, rfl⟩
  have hgg : g ∈ mixtures ps N := Submodule.subset_span
    ⟨(fun j => (draw N r j).2), Or.inr ⟨draw N r,hg,rfl⟩, rfl⟩
  cases p
  · have he : (2*(N:ℝ)) • tensor false x =
        (weight x : ℝ) • (f + (2:ℝ) • g) := by
      funext j
      have e := congrArg (fun z : ℤ => (z:ℝ)) (read_shift hi hn hr j).1
      simp only [pairMass,show r.1 = x from rfl] at e
      push_cast at e
      have eh : tensor false x j = (weight (x+j) : ℝ) := by
        simp [tensor,axis,Census.weight]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, eh, f, g]
      exact e.symm.trans (mul_comm _ _)
    apply ((mixtures ps N).smul_mem_iff (by positivity : (2*(N:ℝ)) ≠ 0)).mp
    rw [he]
    exact (mixtures ps N).smul_mem _ ((mixtures ps N).add_mem hf
      ((mixtures ps N).smul_mem _ hgg))
  · have he : (2*(b:ℝ)) • tensor true x = f-g := by
      funext j
      have e := congrArg (fun z : ℤ => (z:ℝ)) (read_shift hi hn hr j).2
      simp only [pairDiff,show r.1 = x from rfl,show r.2 = 2*(b:ℤ) from rfl] at e
      push_cast at e
      have eh : tensor true x j = (chi (weight (x+j)) : ℝ) := by
        simp [tensor,axis,Census.weight,chi_prod]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eh, f, g]
      exact (mul_comm _ _).trans e.symm
    apply ((mixtures ps N).smul_mem_iff (by positivity : (2*(b:ℝ)) ≠ 0)).mp
    rw [he]
    exact (mixtures ps N).sub_mem hf hgg

theorem assign (s : Finset (Fin d)) (l : List ℕ) (h : s.card ≤ l.length) :
    ∃ x : Point d, weight x ∣ l.prod ∧
      (∀ i ∈ s, x i ∈ l) ∧ (∀ i ∉ s, x i = 1) := by
  induction s using Finset.induction_on generalizing l with
  | empty => exact ⟨fun _ => 1, by simp [Census.weight], by simp, by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    cases l with
    | nil => simp at h
    | cons q l =>
      obtain ⟨x,hx,hs,ht⟩ := ih l (by simpa using h)
      refine ⟨Function.update x i q,?_,?_,?_⟩
      · have eq : weight (Function.update x i q) = q * weight x := by
          unfold Census.weight
          rw [← mul_prod_erase univ (Function.update x i q) (mem_univ i),
            Function.update_self, ← mul_prod_erase univ x (mem_univ i), ht i hi, one_mul]
          exact congrArg (q * ·) (prod_congr rfl fun j hj =>
            Function.update_of_ne (mem_erase.mp hj).1 _ _)
        rw [eq,List.prod_cons]
        exact Nat.mul_dvd_mul_left q hx
      · intro j hj
        rcases mem_insert.mp hj with rfl | hjs
        · simp
        · have hji : j ≠ i := fun e => hi (e ▸ hjs)
          rw [Function.update_of_ne hji]
          exact List.mem_cons_of_mem _ (hs j hjs)
      · intro j hj
        have hji : j ≠ i := fun e => hj (mem_insert.mpr (Or.inl e))
        rw [Function.update_of_ne hji]
        exact ht j (fun hj' => hj (mem_insert.mpr (Or.inr hj')))

theorem usable_component {p t : Bool} {q : ℕ} (hq : q.Prime)
    (hu : usable p q = true) (ht : t ≠ p) : component p q t ≠ 0 := by
  cases p
  · have e : t = true := by cases t <;> simp_all
    subst t
    have h : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
    norm_num [component,dual,axis,Fintype.sum_bool]
    <;> linarith
  · have e : t = false := by cases t <;> simp_all
    subst t
    have h : q%3 ≠ 1 := by simpa [usable] using hu
    rcases (show q%3 = 0 ∨ q%3 = 2 by omega) with hq'|hq'
    · have he : (q+1)%3 = 1 := by omega
      norm_num [component,dual,axis,Fintype.sum_bool,chi,hq',he]
    · have he : (q+1)%3 = 0 := by omega
      norm_num [component,dual,axis,Fintype.sum_bool,chi,hq',he]

theorem changes_injective (p : Bool) : Function.Injective (changes (d := d) p) := by
  intro t u he
  funext i
  have h : t i ≠ p ↔ u i ≠ p := by
    simpa [changes] using (show i ∈ changes p t ↔ i ∈ changes p u by rw [he])
  cases p <;> cases h₁ : t i <;> cases h₂ : u i <;> simp_all

theorem column_mem (hi : independent ps) (hn : 0 < N) (p : Bool) (t : Mask ps.length)
    (ht : (changes p t).card ≤ cost p N) : column p t ∈ mixtures ps N := by
  suffices h : ∀ n : ℕ, ∀ u : Mask ps.length, (changes p u).card = n →
      n ≤ cost p N → column p u ∈ mixtures ps N from h _ t rfl ht
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu hle
    obtain ⟨x,hx,hon,hoff⟩ := assign (changes p u) (factors p N) (hu.le.trans hle)
    have hw : weight x ∣ N := by
      have hf : List.Sublist (factors p N) N.primeFactorsList := List.filter_sublist
      exact hx.trans (by simpa only [Nat.prod_primeFactorsList hn.ne'] using hf.prod_dvd_prod)
    have hc : coef u (tensor p x) ≠ 0 := by
      rw [coef_tensor]
      refine prod_ne_zero_iff.mpr ?_
      intro i _
      by_cases h : i ∈ changes p u
      · obtain ⟨hq,hq'⟩ := List.mem_filter.mp (hon i h)
        exact usable_component (Nat.prime_of_mem_primeFactorsList hq) hq'
          (mem_filter.mp h).2
      · have e : u i = p := by simpa [changes] using h
        rw [hoff i h,e]
        cases p <;> norm_num [component,dual,axis,Fintype.sum_bool,chi]
    let v : Mask ps.length → Reading ps.length := fun w => coef w (tensor p x) • column p w
    have lower : (∑ w ∈ univ.erase u, v w) ∈ mixtures ps N := by
      apply (mixtures ps N).sum_mem
      intro w hw'
      by_cases h : coef w (tensor p x) = 0
      · simp [v,h]
      have hsub : changes p w ⊆ changes p u := by
        intro i hi'
        by_contra hmiss
        apply h
        rw [coef_tensor]
        apply prod_eq_zero (mem_univ i)
        rw [hoff i hmiss]
        have hne := (mem_filter.mp hi').2
        cases p <;> cases ew : w i <;> simp [ew] at hne <;>
          norm_num [component,dual,axis,chi]
      have hlt : (changes p w).card < n := by
        rw [← hu]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e =>
          (mem_erase.mp hw').1 (changes_injective p e)⟩)
      exact (mixtures ps N).smul_mem _ (ih _ hlt w rfl (hlt.le.trans hle))
    have all : (∑ w, v w) = tensor p x := by
      funext j
      rw [Finset.sum_apply]
      exact (tensor_expand p x j).symm
    have sub := (mixtures ps N).sub_mem (tensor_mem hi hn p hw) lower
    rw [← all, ← sum_erase_add univ v (mem_univ u), add_sub_cancel_left] at sub
    exact ((mixtures ps N).smul_mem_iff hc).mp sub

#print axioms tensor_mem
#print axioms assign
#print axioms usable_component
#print axioms column_mem
end PrimeOrb.HelixSums29
end
