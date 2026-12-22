import GreenFixedCylinder
import GreenMeanTree

noncomputable section
namespace GreenFixedPaint
open GreenMeanTree GreenWaveCell GreenSignedError Finset
variable (f : ℕ → ℝ) (U V : ℝ) (g : ℕ → ℕ)

def block (k : ℕ) := ∑ i ∈ (s U V).filter (fun i => g i = k), h U V i * f i
def coarse := ∑ k ∈ (s U V).image g, max (block f U V g k) 0

theorem compressed (k : ℕ) :
    block f U V g k = 2*Real.exp (-U/2) *
      ∑ i ∈ (s U V).filter (fun i => g i = k), GreenFixedCylinder.dz U V i * f i := by
  simp only [block,GreenFixedCylinder.width,mul_sum,mul_assoc]

theorem mass : ∑ k ∈ (s U V).image g, block f U V g k = GreenFieldEnergy.net f U V :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem g hi) (fun i => h U V i * f i)

inductive Builds (d : ℕ → ℝ) : Finset ℕ → Tree → Prop where
  | empty : Builds d ∅ (.leaf 0 0)
  | leaf (k : ℕ) : Builds d {k} (.leaf (d k) 0)
  | join {A B : Finset ℕ} {l r : Tree} (hd : Disjoint A B)
      (hl : Builds d A l) (hr : Builds d B r) : Builds d (A ∪ B) (.join l r)

theorem exists_tree (d : ℕ → ℝ) (S : Finset ℕ) : ∃ t, Builds d S t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,.empty⟩
  | @insert k S hk ih =>
    obtain ⟨t,ht⟩ := ih
    rw [← singleton_union]
    exact ⟨_,.join (disjoint_singleton_left.mpr hk) (.leaf k) ht⟩

private theorem plus (x : ℝ) : max x 0 = (|x|+x)/2 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h]; ring
  · rw [max_eq_left h,abs_of_nonneg h]; ring

theorem account {d : ℕ → ℝ} {S : Finset ℕ} {t : Tree} (ht : Builds d S t) :
    total t = ∑ i ∈ S, d i ∧ (∑ i ∈ S, max (d i) 0) = max (total t) 0 + cost t := by
  induction ht with
  | empty => simp [total,cost]
  | leaf => simp [total,cost]
  | join hd _ _ hl hr =>
    rw [total,cost,sum_union hd,sum_union hd,hl.2,hr.2,plus,plus,plus,GreenJoin.fee]
    exact ⟨congrArg₂ (· + ·) hl.1 hr.1,by ring⟩

def root (n : ℕ) := restore (layer (GreenFieldEnergy.net f U V) n)

theorem recovered (n : ℕ) {t : Tree}
    (ht : Builds (block f U V g) ((s U V).image g) t) :
    unpack (store t) (root f U V n) = t ∧
    coarse f U V g = max (root f U V n) 0 + read (store t) (root f U V n) := by
  obtain ⟨he,hp⟩ := account ht
  rw [root,restore_eq,← mass f U V g,← he,roundtrip,bill]
  exact ⟨rfl,hp⟩

theorem regroup (r : ℕ → ℕ) (k : ℕ) :
    (∑ a ∈ ((s U V).image g).filter (fun a => r a = k), block f U V g a) =
      block f U V (r ∘ g) k := by
  have he := sum_fiberwise_of_maps_to
    (show ∀ i ∈ s U V, g i ∈ (s U V).image g from fun _ hi => mem_image_of_mem g hi)
    (fun i => if r (g i) = k then h U V i * f i else 0)
  rw [sum_filter]
  unfold block
  rw [sum_filter (p := fun i => (r ∘ g) i = k)]
  change _ = ∑ i ∈ s U V, if r (g i) = k then h U V i * f i else 0
  rw [← he]
  refine sum_congr rfl fun a _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

theorem refinement (r : ℕ → ℕ) (t : ℕ → Tree)
    (ht : ∀ k ∈ (s U V).image (r ∘ g), Builds (block f U V g)
      (((s U V).image g).filter (fun a => r a = k)) (t k)) :
    coarse f U V g = coarse f U V (r ∘ g) +
      ∑ k ∈ (s U V).image (r ∘ g), cost (t k) := by
  have hm : ∀ a ∈ (s U V).image g, r a ∈ (s U V).image (r ∘ g) := by
    rintro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem (r ∘ g) hi
  unfold coarse
  rw [← sum_fiberwise_of_maps_to hm (fun a => max (block f U V g a) 0),← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨he,hp⟩ := account (ht k hk)
  rw [hp,he,regroup]

theorem fine : coarse f U V id = GreenFieldEnergy.pos f U V := by
  rw [coarse,image_id,GreenFieldEnergy.pos,cell_price]
  refine sum_congr rfl fun i hi => ?_
  simp [block,sum_filter,hi]

theorem fine_fees (t : ℕ → Tree)
    (ht : ∀ k ∈ (s U V).image g, Builds (fun i => h U V i * f i)
      ((s U V).filter (fun i => g i = k)) (t k)) :
    GreenFieldEnergy.pos f U V = coarse f U V g +
      ∑ k ∈ (s U V).image g, cost (t k) := by
  rw [GreenFieldEnergy.pos,cell_price,coarse,← sum_add_distrib,
    ← sum_fiberwise_of_maps_to
      (show ∀ i ∈ s U V, g i ∈ (s U V).image g from fun _ hi => mem_image_of_mem g hi)
      (fun i => max (h U V i * f i) 0)]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨he,hp⟩ := account (ht k hk)
  rw [hp,he,block]

#print axioms fine
#print axioms fine_fees
#print axioms compressed
#print axioms mass
#print axioms exists_tree
#print axioms account
#print axioms recovered
#print axioms regroup
#print axioms refinement
end GreenFixedPaint
