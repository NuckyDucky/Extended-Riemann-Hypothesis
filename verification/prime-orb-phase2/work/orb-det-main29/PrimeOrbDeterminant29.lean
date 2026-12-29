import PrimeOrbTwoExtra29
import PrimeOrbResponseScan29
import PrimeOrbMinorVisible29

/-!
# Exact determinant criterion for the signed cylinder

One stroke comes from the full separator. The other detects the omitted
column. Exchange the two entire scans while preserving each internal
order. A positive exchange in one order persists in every order.
-/
noncomputable section
namespace PrimeOrb.Determinant
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Triangle.Minor PrimeOrb.ResponseArea
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {w r C : ℕ}

def Visible (C : ℕ) (t : Fin r → Term w) (p : Fin r) : Prop :=
  ∃ f, masks C t p f ∧ pairing f (read (t p)) ≠ 0

def Oriented (C : ℕ) (t : Fin r → Term w) (p : Fin r) : Prop :=
  ∃ f g, masks C t p f ∧ masks C t p g ∧ 1 ≤ area (t p) f g ∧
    ∀ σ τ : Quad w ≃ Quad w,
      2 ≤ exchange (scan (t p) f σ) (scan (t p) g τ)

def Needed (t : Fin (r+1) → Term w) (p : Fin (r+1)) : Prop :=
  (fun x => (read (t p) x : ℚ)) ∉ features (fun i x => read (t (p.succAbove i)) x)

theorem orient (t : Fin r → Term w) (p : Fin r) {f g : Quad w → ℤ}
    (hf : masks C t p f) (hg : masks C t p g) (pos : 0 < det (t p) f g) :
    Oriented C t p := by
  have h : 1 ≤ (det (t p) f g : ℝ) := by exact_mod_cast (show 1 ≤ det (t p) f g by omega)
  refine ⟨f,g,hf,hg,by rw [integer]; exact h,fun σ τ => ?_⟩
  rw [exchange_det]
  linarith

theorem visible_of_area (t : Fin r → Term w) (p : Fin r) (h : Oriented C t p) :
    Visible C t p := by
  obtain ⟨f,g,hf,hg,ar,_⟩ := h
  by_contra miss
  have a : pairing f (read (t p)) = 0 := Classical.byContradiction fun ne => miss ⟨f,hf,ne⟩
  have b : pairing g (read (t p)) = 0 := Classical.byContradiction fun ne => miss ⟨g,hg,ne⟩
  rw [integer,det,a,b] at ar
  norm_num at ar

/-- Visibility of the pivot is the entire remaining condition once
the full list has a separator of the allowed height. -/
theorem at_height (t : Fin r → Term w) (p : Fin r) (sep : Separates C t) :
    Oriented C t p ↔ Visible C t p := by
  refine ⟨visible_of_area t p,?_⟩
  rintro ⟨f,hf,hit⟩
  obtain ⟨g,small,kill,see⟩ := sep
  have hg : masks C t p g := ⟨small,fun j _ => kill j⟩
  have zero : pairing g (read (t p)) = 0 := kill p
  have nz : det (t p) f g ≠ 0 := by
    rw [det,zero,zero_mul,sub_zero]
    exact mul_ne_zero hit see
  rcases lt_or_gt_of_ne nz with neg|pos
  · apply orient t p hg hf
    unfold det at *
    omega
  · exact orient t p hf hg pos

theorem needed (t : Fin (r+1) → Term w) (p : Fin (r+1)) (h : Visible C t p) :
    Needed t p := by
  obtain ⟨f,hf,see⟩ := h
  let v := fun (i : Fin r) (x : Quad w) => (read (t (p.succAbove i)) x : ℚ)
  have orth (g) (hg : g ∈ Submodule.span ℚ (Set.range v)) :
      ∑ x, (f x : ℚ) * g x = 0 := by
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      have eq := hf.2 (p.succAbove i) (Fin.succAbove_ne _ _)
      unfold pairing at eq
      unfold v
      exact_mod_cast eq
    | zero => simp
    | add a b _ _ ih jh => simp [mul_add,sum_add_distrib,ih,jh]
    | smul z a _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(f _)) z]
      rw [← mul_sum,ih,mul_zero]
  intro dep
  apply see
  unfold pairing
  exact_mod_cast orth (fun x => (read (t p) x : ℚ)) dep

theorem exact_height (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ j, Binary (t j))
    (p : Fin (w+2)) (hc : 33 ≤ C) :
    Oriented C t p ↔ Visible C t p :=
  at_height t p (larger (TwoExtra.all hw t ht) hc)

/-- At the stated height a response triangle exists exactly for columns
outside the rational span of the rest. No independence among the rest. -/
theorem criterion (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ j, Binary (t j))
    (p : Fin (w+2)) :
    Oriented (Minor.price w) t p ↔ Needed t p := by
  have hc : 33 ≤ Minor.price w := by unfold Minor.price; split <;> omega
  rw [exact_height hw t ht p hc]
  exact ⟨needed t p,Minor.visible hw t ht p⟩

theorem small (hw : 3 ≤ w) (hu : w ≤ 13) (t : Fin (w+2) → Term w)
    (ht : ∀ j, Binary (t j)) (p : Fin (w+2)) :
    Oriented 33 t p ↔ Needed t p := by
  simpa only [Minor.price,hu,ite_true] using criterion hw t ht p

/-- Use only as many extra bits as are needed to count the columns. -/
def envelope (w : ℕ) := max 33 (2*w + 3 + Nat.clog 2 (w+2))

theorem sharp (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (w+2)) :
    Oriented (envelope w) t p ↔ Needed t p := by
  unfold envelope
  rw [exact_height hw t ht p (le_max_left _ _)]
  refine ⟨needed t p,fun h => ?_⟩
  have u := Nat.le_pow_clog (by decide : 1 < 2) (w+2)
  have v : Nat.clog 2 (w+2) ≤ w :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by have := Minor.card_le hw; omega)
  apply Minor.visible_of_bits t ht p h u
  exact le_trans (by nlinarith : (Nat.clog 2 (w+2)+2*w)*(w+1) ≤
    (2*w+3+Nat.clog 2 (w+2))*w) (Nat.mul_le_mul_right w (le_max_right ..))

theorem zero_when_redundant (t : Fin (r+1) → Term w) (p : Fin (r+1))
    (redundant : ¬ Needed t p) {f g : Quad w → ℤ} (hf : masks C t p f)
    (hg : masks C t p g) :
    area (t p) f g = 0 ∧ ∀ σ τ, exchange (scan (t p) f σ) (scan (t p) g τ) = 0 := by
  have a : pairing f (read (t p)) = 0 := by
    by_contra h
    exact redundant (needed (C:=C) t p ⟨f,hf,h⟩)
  have b : pairing g (read (t p)) = 0 := by
    by_contra h
    exact redundant (needed (C:=C) t p ⟨g,hg,h⟩)
  simp [integer,exchange_det,det,a,b]

end PrimeOrb.Determinant
end
#print axioms PrimeOrb.Determinant.at_height
#print axioms PrimeOrb.Determinant.needed
#print axioms PrimeOrb.Determinant.criterion
#print axioms PrimeOrb.Determinant.small
#print axioms PrimeOrb.Determinant.sharp
#print axioms PrimeOrb.Determinant.zero_when_redundant
