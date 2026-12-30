import LibrarianHelixPrincipal29
import LibrarianHelixRank29
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace PrimeOrb.HelixSums29
open Finset FieldTarget.CylinderThesis.Ellipse
variable {d N : ℕ} {ps : List ℕ}

def band (d N : ℕ) (p : Bool) : Finset (Mask d) :=
  univ.filter fun t => (changes p t).card ≤ cost p N

def ends (d N : ℕ) := band d N false ∪ band d N true
def overlap (d N : ℕ) := band d N false ∩ band d N true

def synth (p : Bool) (a : Mask d → ℝ) : Reading d :=
  fun j => ∑ t, a t * column p t j

def confined (s : Finset (Mask d)) (a : Mask d → ℝ) := ∀ t, t ∉ s → a t = 0

theorem row_count (d N : ℕ) :
    (ends d N).card + (overlap d N).card = D d (cost false N) + D d (cost true N) := by
  have count (p : Bool) : (band d N p).card = D d (cost p N) := by
    simpa only [Fintype.card_subtype,band] using count_masks d (cost p N) p
  rw [ends,overlap,card_union_add_card_inter,count,count]

theorem split (hi : independent ps) (hn : 0 < N)
    {f : Reading ps.length} (hf : f ∈ mixtures ps N) :
    ∃ a b : Mask ps.length → ℝ, confined (band ps.length N false) a ∧
      confined (band ps.length N true) b ∧ f = synth false a + synth true b := by
  rw [span_columns hi hn] at hf
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  let a := fun (p : Bool) (t : Mask ps.length) =>
    if h : (changes p t).card ≤ cost p N then c ⟨p,⟨t,h⟩⟩ else 0
  have ha (p : Bool) : confined (band ps.length N p) (a p) := by
    intro t ht
    have hl : ¬ (changes p t).card ≤ cost p N :=
      fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [a,hl]
  refine ⟨a false,a true,ha false,ha true,?_⟩
  have eq (p : Bool) :
      (∑ t : {t : Mask ps.length // (changes p t).card ≤ cost p N},
        c ⟨p,t⟩ • basisColumn (N := N) ⟨p,t⟩) = synth p (a p) := by
    funext j
    rw [Finset.sum_apply]
    unfold synth
    calc
      _ = ∑ t ∈ band ps.length N p, a p t * column p t j := by
        refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
        · exact fun t _ => mem_filter.mpr ⟨mem_univ _,t.property⟩
        · exact fun _ _ _ _ h => Subtype.ext h
        · exact fun t ht => ⟨⟨t,(mem_filter.mp ht).2⟩,mem_univ _,rfl⟩
        · intro t _
          simp [a,t.property,basisColumn]
      _ = _ := sum_subset (subset_univ _) fun t _ ht => by rw [ha p t ht, zero_mul]
  rw [← hc,Fintype.sum_sigma,Fintype.sum_bool,eq,eq,add_comm]

theorem confined_zero (s : Finset (Mask d)) (a : Mask d → ℝ)
    (ha : confined s a) (hz : ∀ i ∈ s, (∑ t, a t * (value i t : ℝ)) = 0) : a = 0 := by
  have h : ∀ i ∈ s, (∑ t ∈ s, a t * (value i t : ℝ)) = 0 := by
    intro i hi
    exact (sum_subset (subset_univ s) (fun t _ ht => by rw [ha t ht,zero_mul])).trans
      (hz i hi)
  funext i
  by_cases hi : i ∈ s
  · exact principal_zero s a h i hi
  · exact ha i hi

theorem collapse {f : Reading d} (a b : Mask d → ℝ)
    (ha : confined (band d N false) a) (hb : confined (band d N true) b)
    (he : f = synth false a + synth true b)
    (hz : ∀ i ∈ ends d N, f (vertex i) = 0) :
    (∀ i, f (vertex i) = 0) ∧ confined (overlap d N) a ∧ b = -a := by
  have hv (i : Mask d) : f (vertex i) = ∑ t, (a+b) t * (value i t : ℝ) := by
    rw [he]
    simp only [Pi.add_apply,synth,vertex_value,add_mul,sum_add_distrib]
  have h : a+b = 0 := by
    apply confined_zero (ends d N)
    · intro t ht
      have h1 : t ∉ band d N false := fun h => ht (mem_union.mpr (Or.inl h))
      have h2 : t ∉ band d N true := fun h => ht (mem_union.mpr (Or.inr h))
      simp [ha t h1,hb t h2]
    · exact fun i hi => (hv i).symm.trans (hz i hi)
  have hba : b = -a := eq_neg_of_add_eq_zero_left (by rw [add_comm,h])
  refine ⟨fun i => by rw [hv,h]; simp,?_,hba⟩
  intro t ht
  by_cases h1 : t ∈ band d N false
  · have h2 : t ∉ band d N true := fun h => ht (mem_inter.mpr ⟨h1,h⟩)
    simpa [hba] using hb t h2
  · exact ha t h1

#print axioms row_count
#print axioms split
#print axioms collapse
end PrimeOrb.HelixSums29
end
