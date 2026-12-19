import TurnSites

/-!
Normalized interval heights on a finite list. Lists may be padded by
zero entries. The separation constraint applies to the nonzero entries
with a common label. Both orders enter with a factor of one half.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnLists
open Finset TurnCells TurnStack TurnSites Filter Topology

variable {ι τ : Type} [Fintype ι]

abbrev Kernel (τ : Type) := τ → τ → ℝ → ℝ

def pairSum (F : Kernel τ) (g : ι → τ) (s b : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (b i*b j/2)*F (g i) (g j) (s j - s i)

def fits (β T : ℝ) (g : ι → τ) (s b : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ s i ∧ s i + β ≤ T) ∧
  (∀ i j, i ≠ j → g i = g j → b i ≠ 0 → b j ≠ 0 → β < |s i - s j|)

def Cap (J : Kernel τ) (β T D : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (g : I → τ) (s b : I → ℝ),
    fits β T g s b → pairSum J g s b ≤ D * ∑ i, (b i)^2

def Symmetric (F : Kernel τ) : Prop := ∀ g h x, F h g (-x) = F g h x
def Gap (J : Kernel τ) (β : ℝ) : Prop := ∀ g h x, |x| ≤ 2*β → J g h x = 0

def filterPair (F : Kernel τ) (L q : ℝ) : Kernel τ := fun g h x =>
  stencil q (F g h (x-L)) (F g h x) (F g h (x+L))

def shifted (s : ι → ℝ) (L : ℝ) (a : ℕ) (i : ι) : ℝ := s i + a*L

def layers (F : Kernel τ) (g : ι → τ) (s b : ι → ℝ) (L : ℝ) (a d : ℕ) : ℝ :=
  ∑ i, ∑ j, (b i*b j/2)*F (g i) (g j) (shifted s L d j - shifted s L a i)

def term (J : Kernel τ) (g : ι → τ) (s b : ι → ℝ) (L : ℝ)
    (a : ℕ) (i : ι) (d : ℕ) (j : ι) : ℝ :=
  (b i*b j/2)*J (g i) (g j) (shifted s L d j - shifted s L a i)

theorem diagonal (F : Kernel τ) (g : ι → τ) (s b : ι → ℝ) (L : ℝ) (n : ℕ) :
    layers F g s b L n n = pairSum F g s b := by
  simp [layers,shifted,pairSum]

theorem as_blocks (F : Kernel τ) (g : ι → τ) (s b : ι → ℝ) (L q : ℝ) :
    mixed q (layers F g s b L) = block (term (filterPair F L q) g s b L) := by
  funext a d
  simp only [mixed,layers,block,term,filterPair,stencil,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he (m : ℕ) (i : ι) : shifted s L (m+1) i = shifted s L m i + L := by
    simp [shifted,add_mul,add_assoc]
  rw [he d,he a,add_sub_add_right_eq_sub,← sub_sub,add_sub_right_comm]
  ring

theorem symmetric_filter {F : Kernel τ} (hf : Symmetric F) (L q : ℝ) :
    Symmetric (filterPair F L q) := by
  intro g h x
  unfold filterPair
  rw [show -x-L = -(x+L) by ring,show -x+L = -(x-L) by ring,
      hf,hf,hf,stencil,stencil,add_comm (F g h (x+L))]

theorem two {J : Kernel τ} {β T D : ℝ} (hb : 0 < β) (hgap : Gap J β)
    (hs : Symmetric J) (cap : Cap J β T D) (hd : 0 ≤ D)
    (g h : τ) (x : ℝ) (hx : |x| + β ≤ T) : J g h x ≤ 2*D := by
  have dz (c : τ) : J c c 0 = 0 := hgap c c 0 (by rw [abs_zero]; linarith)
  by_cases h0 : |x| ≤ 2*β
  · rw [hgap g h x h0];positivity
  let t : Bool → ℝ := fun k => if k then max 0 x else max 0 (-x)
  let f : Bool → τ := fun k => if k then h else g
  have eq : t true - t false = x := by
    simp only [t,↓reduceIte,Bool.false_eq_true]
    cases le_total x 0 with
    | inl a => rw [max_eq_left a,max_eq_right (by linarith : 0 ≤ -x)];ring
    | inr a => rw [max_eq_right a,max_eq_left (by linarith : -x ≤ 0)];ring
  have back : t false - t true = -x := by linarith
  have ht : fits β T f t (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one,?_,?_⟩
    · intro i
      have h1 := le_abs_self x
      have h2 := neg_le_abs x
      have h3 := abs_nonneg x
      have ha : t i ≤ |x| := by
        cases i <;> simp only [t, Bool.false_eq_true, ↓reduceIte] <;> exact max_le h3 (by assumption)
      exact ⟨by cases i <;> exact le_max_left _ _,by linarith⟩
    · intro i j hn _ _ _
      cases i <;> cases j <;> first | contradiction | rw [back,abs_neg]; linarith | rw [eq]; linarith
  have H := cap Bool f t (fun _ => 1) ht
  simp only [pairSum,Fintype.sum_bool,sub_self,eq,back] at H
  simp [f,hs g h x,dz] at H
  linarith

end FieldTarget.CylinderThesis.TurnLists
