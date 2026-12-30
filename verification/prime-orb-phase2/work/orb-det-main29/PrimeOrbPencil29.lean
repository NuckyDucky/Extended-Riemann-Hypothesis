import PrimeOrbTriangleCore29

/-!
# Forcing a signed response by independent rows of a matrix pencil

Choose the right input only after constructing the common left annihilator.
The row selection may depend on the proposed ratio. Its rational basis
coefficients never multiply a mark.
-/
noncomputable section
namespace PrimeOrb.Pencil
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Rectangle
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500

variable {w r k : ℕ}

def pencil (z : Term w) (e : Label k → Label w) (a b : ℤ) :
    Matrix (Rect w k) (Rect w k) ℚ := Matrix.of fun x q =>
  ((a * read z (includeRow e x, includeRow e q) +
    b * target (includeRow e x, includeRow e q) : ℤ) : ℚ)

/-- This is the ordinary equation bill for every column except p. -/
def bill (t : Fin (r+1) → Term w) (p : Fin (r+1)) (k : ℕ) :=
  (14*w + (2*w+k)) * ∑ j : Fin r, rows (t (p.succAbove j)) k

def Fits (t : Fin (r+1) → Term w) (p : Fin (r+1)) (e : Label k → Label w)
    (a b : ℤ) : Prop :=
  0 < (pencil (t p) e a b).rank ∧ bill t p k ≤ (14*w) * (pencil (t p) e a b).rank

def Short (t : Fin (r+1) → Term w) (p : Fin (r+1)) (f : Quad w → ℤ) : Prop :=
  masks 14 t p f ∧ |pairing f (read (t p))| ≤ 2^(18*w)

/-- The mask is placed on a single right input, so only 2^(2w)
entries count against the omitted response. -/
theorem escape (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) {e : Label k → Label w} (he : Function.Injective e)
    (a b : ℤ) (fit : Fits t p e a b) :
    ∃ f, Short t p f ∧ a * pairing f (read (t p)) + b * pairing f target ≠ 0 := by
  let M := pencil (t p) e a b
  obtain ⟨J,u,hu,sp,li⟩ := exists_linearIndependent' ℚ M.row
  let := Fintype.ofInjective u hu
  have card : Fintype.card J = M.rank := by
    rw [← finrank_span_eq_card li,sp,Matrix.finrank_span_range_row]
  have big : 0 < Fintype.card J := card.symm ▸ fit.1
  have room : (14*w + (2*w+k+2*0)) * (∑ j : Fin r, rows (t (p.succAbove j)) k) ≤
      14*w*Fintype.card J := by
    rw [card]
    exact fit.2
  obtain ⟨g,hg,kill,x,nx⟩ := Rectangle.left hw e u hu big
    (fun i => t (p.succAbove i)) (fun i => bits (ht _)) (by omega : 0 < 14*w)
    (H := 2^(14*w)) (Nat.le_succ _) room
  have exists_q : ∃ q : Rect w k, ∑ i, (g i : ℚ) * M (u i) q ≠ 0 := by
    by_contra! h
    have zero : ∑ i, (g i : ℚ) • (M.row ∘ u) i = 0 := by
      ext q
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply]
      exact h q
    have := Fintype.linearIndependent_iff.mp li (fun i => (g i : ℚ)) zero x
    exact nx (by exact_mod_cast this)
  obtain ⟨q,hq⟩ := exists_q
  let loc (i : J) : Quad w := (includeRow e (u i), includeRow e q)
  have inj : Function.Injective loc := fun _ _ h => hu (includeRow_inj he (congrArg Prod.fst h))
  obtain ⟨f,hf,eq⟩ := Rectangle.place (Int.natCast_nonneg _) loc inj g hg
  have small (i : J) : |g i| ≤ 2^(14*w) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hg i
  refine ⟨f,⟨⟨fun y => ?_,fun i hi => ?_⟩,?_⟩,?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hf y
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    exact (eq _).trans (kill j q)
  · unfold pairing
    rw [eq]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : J, (2:ℤ)^(14*w) * 2^(2*w) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (small i) (CylinderTest.read_bound _ (ht p) _) (abs_nonneg _) (by positivity)
      _ ≤ 2^(2*w) * ((2:ℤ)^(14*w) * 2^(2*w)) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        have le := Fintype.card_le_of_injective (includeRow e ∘ u) ((includeRow_inj he).comp hu)
        rw [card_pair] at le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,show 2*w+(14*w+2*w) = 18*w by omega]
  · unfold pairing
    rw [eq,eq]
    intro h
    apply hq
    change (∑ i, (g i : ℚ) * ((a * read (t p) (loc i) + b * target (loc i) : ℤ) : ℚ)) = 0
    have hi : (∑ i, g i * (a * read (t p) (loc i) + b * target (loc i))) = 0 := by
      simp only [mul_add,sum_add_distrib,mul_left_comm (g _) a,mul_left_comm (g _) b,
        ← mul_sum]
      exact h
    exact_mod_cast hi

end PrimeOrb.Pencil
end
#print axioms PrimeOrb.Pencil.escape
