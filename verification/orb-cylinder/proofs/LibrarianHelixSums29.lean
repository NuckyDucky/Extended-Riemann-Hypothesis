import HelixAllTraces
import HelixOrigin
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Real linear recovery of aggregate scalar traces on the Boolean cube. -/
noncomputable section
namespace PrimeOrb.HelixSums29
open Finset FieldTarget.CylinderThesis.Ellipse
open FieldTarget.CylinderThesis.Ellipse.Corners
open FieldTarget.CylinderThesis.Ellipse.Corners.Census

variable {d N : ℕ} {ps : List ℕ}
abbrev Point (d : ℕ) := Fin d → ℕ
abbrev Mask (d : ℕ) := Fin d → Bool
abbrev Reading (d : ℕ) := Point d → ℝ

def mixtures (ps : List ℕ) (N : ℕ) : Submodule ℝ (Reading ps.length) :=
  Submodule.span ℝ ((fun f : Trace ps.length => fun j => (f j : ℝ)) '' allTraces ps N)

def vertex (e : Mask d) : Point d := fun i => (e i).toNat

def size (t : Mask d) : ℕ := (univ.filter (fun i => t i = true)).card

/-- The binary rows (1,2) and (1,-1) have dual rows (1,1)/3 and (2,-1)/3. -/
def dual (t e : Bool) : ℝ := if t then (if e then -1 else 2)/3 else 1/3

def coef (t : Mask d) (f : Reading d) : ℝ :=
  ∑ e : Mask d, (∏ i, dual (t i) (e i)) * f (vertex e)

def axis (periodic : Bool) (x j : ℕ) : ℝ :=
  if periodic then (chi (x+j) : ℝ) else ((x+j : ℕ) : ℝ)

def tensor (periodic : Bool) (x : Point d) : Reading d :=
  fun j => ∏ i, axis periodic (x i) (j i)

def row (periodic t : Bool) (j : ℕ) : ℝ :=
  let v : ℝ := if t then -1 else 2
  if periodic then (if j%3 = 0 then 1 else if j%3 = 1 then v else -1-v)
  else 1 + (j : ℝ)*(v-1)

def column (periodic : Bool) (t : Mask d) : Reading d :=
  fun j => ∏ i, row periodic (t i) (j i)

def component (p : Bool) (x : ℕ) (t : Bool) : ℝ :=
  ∑ e : Bool, dual t e * axis p x e.toNat

theorem coef_tensor (p : Bool) (x : Point d) (t : Mask d) :
    coef t (tensor p x) = ∏ i, component p (x i) (t i) := by
  unfold component
  rw [Fintype.prod_sum]
  unfold coef
  apply sum_congr rfl
  intro e _
  rw [prod_mul_distrib] <;> rfl

theorem axis_expand (p : Bool) (x j : ℕ) :
    (∑ t : Bool, component p x t * row p t j) = axis p x j := by
  cases p
  · simp [component, row, dual, axis, Fintype.sum_bool]
    <;> ring
  · have h0 : j%3 = 0 → chi (x+j) = chi x := by
      intro h
      rw [← chi_mod (x+j), Nat.add_mod, h, add_zero, Nat.mod_mod, chi_mod]
    have h1 : j%3 = 1 → chi (x+j) = chi (x+1) := by
      intro h
      rw [← chi_mod (x+j), Nat.add_mod, h, ← chi_mod (x+1), Nat.add_mod x 1]
    have h2 : j%3 = 2 → (chi (x+j) : ℝ) = -(chi x : ℝ) - chi (x+1) := by
      intro h
      have eq : chi (x+j) = chi (x+2) := by
        rw [← chi_mod (x+j), Nat.add_mod, h, ← chi_mod (x+2), Nat.add_mod x 2]
      rw [eq]
      have e : chi (x+2) = -chi x - chi (x+1) := by
        unfold chi
        split_ifs <;> omega
      exact_mod_cast e
    simp only [component, row, dual, axis, Fintype.sum_bool, Bool.toNat, ite_true,
      Bool.false_eq_true, ite_false, add_zero]
    rcases (show j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 by omega) with h|h|h
    · simp [h,h0 h] <;> ring
    · simp [h,h1 h] <;> ring
    · simp [h,h2 h] <;> ring

theorem tensor_expand (p : Bool) (x j : Point d) :
    tensor p x j = ∑ t : Mask d, coef t (tensor p x) * column p t j := by
  calc
    _ = ∏ i, ∑ t : Bool, component p (x i) t * row p t (j i) :=
      prod_congr rfl fun i _ => (axis_expand p (x i) (j i)).symm
    _ = _ := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro t _
      rw [prod_mul_distrib, coef_tensor] <;> rfl

def active (x : Point d) := univ.filter (fun i => x i ≠ 1)

theorem small_six {x : Point d} (hx : weight x ∣ 6) : (active x).card ≤ 2 := by
  have h : weight x ≤ 6 := Nat.le_of_dvd (by decide) hx
  have hp : 0 < weight x := Nat.pos_of_dvd_of_pos hx (by decide)
  have pos (i : Fin d) : 0 < x i :=
    Nat.pos_of_dvd_of_pos (dvd_prod_of_mem x (mem_univ i)) hp
  have lower : 2^(active x).card ≤ weight x := by
    calc
      _ = ∏ _i ∈ active x, (2:ℕ) := by simp
      _ ≤ ∏ i ∈ active x, x i := by
        refine prod_le_prod ?_
        intro i hi
        have hpos := pos i
        have hne := (mem_filter.mp hi).2
        omega
      _ ≤ weight x := Nat.le_of_dvd hp
        ⟨∏ i ∈ (active x)ᶜ, x i, (prod_mul_prod_compl (active x) x).symm⟩
  by_contra hh
  have ht : (2:ℕ)^3 ≤ 2^(active x).card :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem coef_support {p : Bool} {x : Point d} {t : Mask d}
    (hne : coef t (tensor p x) ≠ 0) :
    (univ.filter (fun i => t i ≠ p)).card ≤ (active x).card := by
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro he
  apply hne
  rw [coef_tensor]
  apply prod_eq_zero (mem_univ i)
  rw [he]
  have h := (mem_filter.mp hi).2
  cases p <;> cases hti : t i <;> simp [hti] at h <;>
    norm_num [component, dual, axis, chi]

def recover (K : ℕ) (f : Reading d) : Reading d := fun j =>
  ∑ t : Mask d, coef t f * column (decide (K < size t)) t j

theorem recover_tensor {K : ℕ} {x : Point d} (p : Bool)
    (hx : (active x).card ≤ K) (hd : K+K < d) :
    recover K (tensor p x) = tensor p x := by
  funext j
  rw [recover, tensor_expand p x j]
  apply sum_congr rfl
  intro t _
  by_cases h : coef t (tensor p x) = 0
  · simp [h]
  have hb := (coef_support h).trans hx
  have he : decide (K < size t) = p := by
    cases p
    · have hle : size t ≤ K := by simpa [size] using hb
      simp [not_lt.mpr hle]
    · have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
        (fun i => t i = true)
      rw [card_univ, Fintype.card_fin] at hh
      change (univ.filter (fun i => ¬ t i = true)).card ≤ K at hb
      have hl : K < size t := by unfold size; omega
      simp [hl]
  rw [he]

theorem recover_add (K : ℕ) (f g : Reading d) :
    recover K (f+g) = recover K f + recover K g := by
  funext j
  simp only [recover, coef, Pi.add_apply, mul_add, sum_add_distrib, add_mul]

theorem recover_smul (K : ℕ) (r : ℝ) (f : Reading d) :
    recover K (r • f) = r • recover K f := by
  funext j
  simp only [recover, coef, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem trace_decomp (hi : independent ps) (hn : 0 < N)
    {f : Trace ps.length} (hf : f ∈ allTraces ps N) :
    ∃ (x : Point ps.length) (a u : ℝ), weight x ∣ N ∧
      (fun j => (f j : ℝ)) = a • tensor false x + u • tensor true x := by
  obtain ⟨x,a,u,hx,_,_,he⟩ := trace_model hi hn hf
  refine ⟨x,(a:ℝ)/3,(u:ℝ)/3,hx,?_⟩
  funext j
  have hh := congrArg (fun z : ℤ => (z : ℝ)) (he j)
  simp only [Census.level, Census.weight, chi_prod, Pi.add_apply] at hh
  push_cast at hh
  simp [tensor,axis]
  <;> linarith only [hh]

theorem recover_six (hi : independent ps) (hd : 4 < ps.length)
    {f : Reading ps.length} (hf : f ∈ mixtures ps 6) : recover 2 f = f := by
  unfold mixtures at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨g,hg,rfl⟩ := h
    obtain ⟨x,a,u,hx,he⟩ := trace_decomp hi (by decide : 0 < 6) hg
    change recover 2 (fun j => (g j : ℝ)) = (fun j => (g j : ℝ))
    rw [he, recover_add, recover_smul, recover_smul,
      recover_tensor false (small_six hx) hd, recover_tensor true (small_six hx) hd]
  | zero => funext j; simp [recover,coef]
  | add f g _ _ hf hg => rw [recover_add,hf,hg]
  | smul r f _ hf => rw [recover_smul,hf]

theorem binary_six (hi : independent ps) (hd : 4 < ps.length) :
    Set.InjOn (fun f : Reading ps.length => fun e : Mask ps.length => f (vertex e))
      (mixtures ps 6 : Set (Reading ps.length)) := by
  intro f hf g hg he
  have eq : recover 2 f = recover 2 g := by
    funext j
    unfold recover
    apply sum_congr rfl
    intro t _
    have hc : coef t f = coef t g :=
      sum_congr rfl fun e _ => congrArg (fun z => (∏ i, dual (t i) (e i))*z) (congrFun he e)
    rw [hc]
  exact (recover_six hi hd hf).symm.trans (eq.trans (recover_six hi hd hg))

#print axioms tensor_expand
#print axioms small_six
#print axioms recover_tensor
#print axioms trace_decomp
#print axioms recover_six
#print axioms binary_six
end PrimeOrb.HelixSums29
end
