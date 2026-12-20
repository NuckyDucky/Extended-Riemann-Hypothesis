import PaintSecond
import EllipsePaint

/-!
Three Frobenius labels in the original quaternion paint.
The equal weight assigned to c and its inverse puts the sample at (e,c,c).
A closed triangle with fixed vertex (1,1,1) measures the signed difference.
No estimate for primes is used or concluded here.
-/
noncomputable section
namespace FieldTarget.Spire.Second.ThreeLabels
open Finset

def refPoint (s : ℝ) : Quaternion ℝ := ⟨0,s,s,s⟩
def sample (e c : ℝ) : Quaternion ℝ := ⟨0,e,c,c⟩

/-- Edges of 0 → (s,s,s) → (e,c,c) → 0. -/
def triangle (s e c : ℝ) : R :=
  stroke (refPoint s) * stroke (sample e c - refPoint s) * stroke (-sample e c)

def reading (s e c : ℝ) : Quaternion ℝ :=
  ⟨3*s^2 + e^2 + 2*c^2 - s*(e+2*c), 0, s*(e-c), s*(c-e)⟩

theorem closed (s e c : ℝ) :
    triangle s e c = jet 1 0 (reading s e c) := by
  unfold triangle
  rw [stroke_eq, Second.append, zero_add, Second.append]
  apply jet_inj.mpr
  refine ⟨rfl, by abel, ?_⟩
  apply Quaternion.ext <;> simp [refPoint, sample, reading] <;> ring

/-- In the two dual-number slots, snd.snd is twice the quadratic coefficient. -/
def signed (e c : ℝ) := (triangle 1 e c).snd.snd.imK
def even (e c : ℝ) :=
  ((triangle (-1) e c).snd.snd.re - (triangle 1 e c).snd.snd.re) / 4

theorem read_signed (e c : ℝ) : signed e c = 2*(c-e) := by
  unfold signed
  rw [closed]
  change (1:ℝ)*(c-e) + 1*(c-e) = _
  ring

theorem read_even (e c : ℝ) : even e c = e+2*c := by
  unfold even
  rw [closed, closed]
  change (((reading (-1) e c).re + (reading (-1) e c).re) -
    ((reading 1 e c).re + (reading 1 e c).re)) / 4 = _
  simp only [reading]
  ring

theorem centered (E Z b : ℝ) :
    signed (E-b) (Z/2-b) = Z-2*E ∧
    even (E-b) (Z/2-b) = E+Z-3*b := by
  rw [read_signed,read_even]
  constructor <;> ring

theorem weighted {ι : Type*} (S : Finset ι) (rho E Z : ι → ℝ) (b : ℝ) :
    signed ((∑ i ∈ S, rho i * E i)-b) ((∑ i ∈ S, rho i * Z i)/2-b) =
    ∑ i ∈ S, rho i * (Z i - 2*E i) := by
  rw [(centered _ _ _).1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem decode (e c : ℝ) :
    (even e c - signed e c)/3 = e ∧
    (2*even e c + signed e c)/6 = c := by
  rw [read_even,read_signed]
  constructor <;> ring

theorem sign_test (e c : ℝ) : e ≤ 0 ↔ even e c ≤ signed e c := by
  rw [read_even,read_signed]
  constructor <;> intro h <;> linarith

theorem energy (e c : ℝ) :
    (even e c)^2 + (signed e c)^2/2 = 3*(e^2+2*c^2) := by
  rw [read_even,read_signed]
  ring

/-- Two samples anywhere along the cancellation line. -/
theorem on_line (t u : ℝ) :
    even (-2*t) t = 0 ∧ (-2*t)*u-t*(-2*u) = 0 ∧ signed (-2*t) t = 6*t := by
  rw [read_even,read_signed]
  constructor
  · ring
  constructor <;> ring

/-- One row must work for every group. The choice of index is local. -/
theorem marking {V I J : Type*} (ok : V → Prop) (member : I → J → Prop)
    (x y : V → J → ℝ) :
    (∃ v, ok v ∧ ∀ i, ∃ j, member i j ∧ x v j ≤ 0) ↔
    (∃ v, ok v ∧ ∀ i, ∃ j, member i j ∧
      even (x v j) (y v j) ≤ signed (x v j) (y v j)) := by
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨v,hv,fun i => ?_⟩
    obtain ⟨j,hj,hx⟩ := h i
    exact ⟨j,hj,(sign_test _ _).mp hx⟩
  · rintro ⟨v,hv,h⟩
    refine ⟨v,hv,fun i => ?_⟩
    obtain ⟨j,hj,hx⟩ := h i
    exact ⟨j,hj,(sign_test _ _).mpr hx⟩

#print axioms marking

open FieldTarget.CylinderThesis.Ellipse S3Windows

/-- The argument starts with the three actual labels of the cylinder.
The six group elements are counted with their conjugation multiplicity. -/
theorem mark_of_hits (g : G) (b : ℝ) :
    signed ((hits g e : ℝ)/6-b) ((hits g (false,1) : ℝ)/6-b) =
      (S3Windows.paint g : ℝ) := by
  have h : ∀ f : G, hits f (false,1) - hits f e = 3 * S3Windows.paint f := by
    simp only [G, Prod.forall]
    decide
  have hr : (hits g (false,1) : ℝ) - hits g e = 3 * (S3Windows.paint g : ℝ) := by
    exact_mod_cast h g
  rw [read_signed]
  linarith only [hr]

/-- Correct both ellipse counts before using them at a prime power. -/
theorem ellipse_counts {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) :
    3 * corrected A p k = 2 * hits (power (byCylinder p) (k+1)) e ∧
    3 * corrected B p k = 2 * hits (power (byCylinder p) (k+1)) (false,1) := by
  constructor
  · rw [← corrected_histogram hp h k e]
    norm_num [twiceHistogram,S3Windows.parity,S3Windows.paint,S3Windows.e]
    ring
  · rw [← corrected_histogram hp h k (false,1)]
    norm_num [twiceHistogram,S3Windows.parity,S3Windows.paint]
    ring

theorem prime_power {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) (b : ℝ) :
    signed ((corrected A p k : ℝ)/4-b) ((corrected B p k : ℝ)/4-b) =
      (S3Windows.paint (power (byCylinder p) (k+1)) : ℝ) := by
  obtain ⟨h₁,h₂⟩ := ellipse_counts hp h k
  have u : 3*(corrected A p k : ℝ) =
      2*(hits (power (byCylinder p) (k+1)) e : ℝ) := by exact_mod_cast h₁
  have v : 3*(corrected B p k : ℝ) =
      2*(hits (power (byCylinder p) (k+1)) (false,1) : ℝ) := by exact_mod_cast h₂
  rw [← mark_of_hits (power (byCylinder p) (k+1)) b, read_signed, read_signed]
  linarith only [u,v]

theorem prime_window {ι : Type*} (S : Finset ι) (p k : ι → ℕ) (rho : ι → ℝ)
    (b : ℝ) (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23) :
    signed ((∑ i ∈ S, rho i * (corrected A (p i) (k i) : ℝ) / 4)-b)
           ((∑ i ∈ S, rho i * (corrected B (p i) (k i) : ℝ) / 4)-b) =
      ∑ i ∈ S, rho i * (S3Windows.paint (power (byCylinder (p i)) (k i+1)) : ℝ) := by
  have hb (x y : ℝ) : (x-b)-(y-b) = x-y := by ring
  rw [read_signed, hb, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← prime_power (hp i hi) (h i hi) (k i) 0, read_signed]
  ring

#print axioms mark_of_hits
#print axioms ellipse_counts
#print axioms prime_power
#print axioms prime_window

#print axioms closed
#print axioms read_signed
#print axioms read_even
#print axioms centered
#print axioms weighted
#print axioms decode
#print axioms sign_test
#print axioms energy
#print axioms on_line
end FieldTarget.Spire.Second.ThreeLabels
