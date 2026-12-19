import TurnLists

/-!
A linear bound on the triangle lists already supplies the bound on all
pairs of translated copies. Only the two-interval case is needed here.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnLists
open Finset TurnStack Filter Topology

variable {ι τ : Type} [Fintype ι]

def LinearCap (J : Kernel τ) (β R : ℝ) : Prop :=
  ∀ S : ℝ, 1 ≤ S → Cap J β S (R*S)

omit [Fintype ι] in
theorem shifted_bounds {β T L : ℝ} (hl : 0 ≤ L) {s : ι → ℝ}
    (ht : ∀ i, 0 ≤ s i ∧ s i + β ≤ T)
    (a d : ℕ) (i j : ι) :
    |shifted s L d j - shifted s L a i| + β ≤ T + ((a:ℝ) + d)*L := by
  have h1 := ht i
  have h2 := ht j
  have ha : 0 ≤ (a:ℝ)*L := by positivity
  have hd : 0 ≤ (d:ℝ)*L := by positivity
  unfold shifted
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith

theorem blocks_le {J : Kernel τ} {β T L R : ℝ} (hb : 0 < β) (ht : 1 ≤ T)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (gap : Gap J β)
    (sym : Symmetric J) (cap : LinearCap J β R) (g : ι → τ) (s b : ι → ℝ)
    (pos : ∀ i, 0 ≤ b i) (loc : ∀ i, 0 ≤ s i ∧ s i + β ≤ T) (a d : ℕ) :
    block (term J g s b L) a d ≤
      (Fintype.card ι:ℝ)*(∑ i, (b i)^2)*R*(T+L)*(1+(a:ℝ)+d) := by
  let U := T + ((a:ℝ) + d)*L
  have hp : 1 ≤ U := ht.trans (le_add_of_nonneg_right (by positivity))
  have hu : 0 ≤ U := by linarith
  have hsite (i j : ι) : term J g s b L a i d j ≤
      ((b i)^2 + (b j)^2)*(R*U/2) := by
    have h0 := two hb gap sym (cap U hp) (mul_nonneg hr hu) (g i) (g j)
      _ (shifted_bounds hl loc a d i j)
    have h1 : 0 ≤ b i*b j/2 := by have := pos i; have := pos j; positivity
    calc
      _ ≤ b i*b j/2 * (2*(R*U)) := mul_le_mul_of_nonneg_left h0 h1
      _ = (2*b i*b j)*(R*U/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (b i-b j)]) (by positivity)
  have hu' : U ≤ (T+L)*(1+(a:ℝ)+d) := by
    have ht' : 0 ≤ T := by linarith
    unfold U
    nlinarith [show 0 ≤ T*a by positivity,show 0 ≤ T*d by positivity]
  calc
    _ ≤ ∑ i, ∑ j, ((b i)^2 + (b j)^2)*(R*U/2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hsite i j
    _ = (Fintype.card ι:ℝ)*(∑ i, (b i)^2)*R*U := by
      simp only [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      ring
    _ ≤ (Fintype.card ι:ℝ)*(∑ i, (b i)^2)*R*((T+L)*(1+(a:ℝ)+d)) :=
        mul_le_mul_of_nonneg_left hu' (by positivity)
    _ = _ := by ring

def Boundary (F : Kernel τ) (q L : ℝ) : Prop :=
  ∀ g h x, Tendsto (fun n : ℕ => q^n*(F g h (x-n*L) + F g h (x+n*L))) atTop (𝓝 0)

theorem boundary_sum {F : Kernel τ} {q L : ℝ} (hf : Boundary F q L)
    (g : ι → τ) (s b : ι → ℝ) :
    Tendsto (fun n => q^n*(layers F g s b L n 0 + layers F g s b L 0 n)) atTop (𝓝 0) := by
  have each (i j : ι) :
      Tendsto (fun n : ℕ => b i*b j/2*(q^n*(F (g i) (g j) (s j-s i-n*L) +
        F (g i) (g j) (s j-s i+n*L)))) atTop (𝓝 0) := by
    simpa using (hf (g i) (g j) (s j-s i)).const_mul (b i*b j/2)
  have ht := tendsto_finsetSum (univ : Finset ι) fun i _ =>
    tendsto_finsetSum (univ : Finset ι) fun j _ => each i j
  simp only [sum_const_zero] at ht
  apply ht.congr
  intro n
  simp only [layers,shifted,Nat.cast_zero,zero_mul,add_zero,
    ← sum_add_distrib,mul_sum,← sub_sub,add_sub_right_comm (s _)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

#print axioms two
#print axioms blocks_le
#print axioms boundary_sum

end FieldTarget.CylinderThesis.TurnLists
