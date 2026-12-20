import Std

/- The finite deterministic version of selecting a random sublist.
   No number field assumptions, analytic inputs or positivity of the edge weights. -/
open Std Lean.Grind
namespace EqualHeights
variable {R : Type} [CommRing R]

def setAt (x : Nat → R) (i : Nat) (z : R) : Nat → R :=
  fun j => if j = i then z else x j

def LinearEach (F : (Nat → R) → R) : Prop :=
  ∀ x i M, M * F x =
    (M - x i) * F (setAt x i 0) + x i * F (setAt x i M)

def pairSum (w : Nat → Nat → R) (x : Nat → R) (edges : List (Nat × Nat)) : R :=
  (edges.map fun (j,k) => w j k * x j * x k).sum

def mass (x : Nat → R) (indices : List Nat) : R := (indices.map x).sum

theorem pairs_linear (w : Nat → Nat → R) (edges : List (Nat × Nat))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) :
    LinearEach (fun x => pairSum w x edges) := by
  intro x i M
  induction edges with
  | nil => simp [pairSum]; grind
  | cons e es ih =>
    obtain ⟨j,k⟩ := e
    have hjk : j ≠ k := hne (j,k) (by simp)
    specialize ih (fun e he => hne e (by simp [he]))
    simp only [pairSum, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hj : j = i
    · have hk : k ≠ i := by grind
      simp only [show setAt x i 0 j = 0 by simp [setAt, hj],
        show setAt x i M j = M by simp [setAt, hj],
        show setAt x i 0 k = x k by simp [setAt, hk],
        show setAt x i M k = x k by simp [setAt, hk]]
      grind
    · by_cases hk : k = i
      · simp only [show setAt x i 0 k = 0 by simp [setAt, hk],
          show setAt x i M k = M by simp [setAt, hk],
          show setAt x i 0 j = x j by simp [setAt, hj],
          show setAt x i M j = x j by simp [setAt, hj]]
        grind
      · simp only [show setAt x i 0 k = x k by simp [setAt, hk],
          show setAt x i M k = x k by simp [setAt, hk],
          show setAt x i 0 j = x j by simp [setAt, hj],
          show setAt x i M j = x j by simp [setAt, hj]]
        grind

theorem mass_linear (indices : List Nat) :
    LinearEach (fun x : Nat → R => mass x indices) := by
  intro x i M
  induction indices with
  | nil => simp [mass]; grind
  | cons j js ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : j = i
    · simp only [show setAt x i 0 j = 0 by simp [setAt, h],
        show setAt x i M j = M by simp [setAt, h]]
      grind
    · simp only [show setAt x i 0 j = x j by simp [setAt, h],
        show setAt x i M j = x j by simp [setAt, h]]
      grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem on_box (F : (Nat → R) → R) (hf : LinearEach F) (M : R) (hp : 0 < M)
    (vertices : ∀ y, (∀ j, y j = 0 ∨ y j = M) → F y ≤ 0)
    (indices : List Nat) (x : Nat → R) (hb : ∀ j, 0 ≤ x j ∧ x j ≤ M)
    (hout : ∀ j, j ∉ indices → x j = 0 ∨ x j = M) : F x ≤ 0 := by
  induction indices generalizing x with
  | nil => exact vertices x (fun j => hout j (by simp))
  | cons i is ih =>
    have branch : ∀ z, z = 0 ∨ z = M → F (setAt x i z) ≤ 0 := by
      intro z hz
      apply ih
      · intro j
        unfold setAt
        split <;> grind
      · intro j hj
        unfold setAt
        split <;> grind
    have lo := branch 0 (Or.inl rfl)
    have hi := branch M (Or.inr rfl)
    have u := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ M - x i by grind) lo
    have v := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (hb i).1 hi
    have e := hf x i M
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_pos hp (show 0 < F x by grind)
    grind

/-- A bound on every 0/M sublist extends to all intermediate heights.
    Use D = M times the bound per vertex on the normalized sublists. -/
theorem transfer (w : Nat → Nat → R) (edges : List (Nat × Nat)) (indices : List Nat)
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) (M D : R) (hp : 0 < M)
    (vertices : ∀ y, (∀ j, y j = 0 ∨ y j = M) → pairSum w y edges ≤ D * mass y indices)
    (x : Nat → R) (hb : ∀ j, 0 ≤ x j ∧ x j ≤ M) (hout : ∀ j, j ∉ indices → x j = 0) :
    pairSum w x edges ≤ D * mass x indices := by
  let F := fun y => pairSum w y edges - D * mass y indices
  have h : LinearEach F := by
    intro y i r
    have a := pairs_linear w edges hne y i r
    have b := mass_linear (R := R) indices y i r
    unfold F
    grind
  have hw : ∀ y, (∀ j, y j = 0 ∨ y j = M) → F y ≤ 0 := by
    intro y hy
    have := vertices y hy
    unfold F
    grind
  have := on_box F h M hp hw indices x hb (fun j hj => Or.inl (hout j hj))
  unfold F at this
  grind

#print axioms transfer

def energy (x : Nat → R) (indices : List Nat) : R :=
  (indices.map fun j => x j * x j).sum

theorem square_remainder (x : Nat → R) (tail : List Nat) (M s : R) :
    0 ≤ s*s*energy x tail - 2*s*M*mass x tail + (mass (fun _ => (1 : R)) tail)*M*M := by
  induction tail with
  | nil => simp [energy, mass]; grind
  | cons j js ih =>
    have sq : 0 ≤ (s*x j - M)*(s*x j - M) := by
      by_cases h : 0 ≤ s*x j - M
      · exact OrderedRing.mul_nonneg h h
      · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
    simp only [energy, mass, List.map_cons, List.sum_cons] at ih ⊢
    grind

/-- Place a maximum first. Completing squares gives the sharp norm factor. -/
theorem norm_factor (x : Nat → R) (k : Nat) (tail : List Nat) (r : R)
    (hr : 0 ≤ r) (hn : r*r = (mass (fun _ => (1 : R)) tail) + 1) :
    2 * x k * mass x (k::tail) ≤ (1+r) * energy x (k::tail) := by
  have rem := square_remainder x tail (x k) (1+r)
  have hm : r*r*x k*x k = ((mass (fun _ => (1 : R)) tail)+1)*x k*x k := by rw [hn]
  have ee : energy x (k::tail) = x k*x k + energy x tail := by simp [energy]
  have em : mass x (k::tail) = x k + mass x tail := by simp [mass]
  have hs : 0 < 1+r := by grind
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos hs (show 0 < 2*x k*mass x (k::tail) -
    (1+r)*energy x (k::tail) by grind)
  have he : (1+r)*(2*x k*mass x (k::tail) - (1+r)*energy x (k::tail)) =
      -((1+r)*(1+r)*energy x tail - 2*(1+r)*x k*mass x tail +
      mass (fun _ => (1:R)) tail*x k*x k) := by
    rw [ee,em]
    grind
  rw [he] at this
  grind

#print axioms norm_factor

theorem list_bound (w : Nat → Nat → R) (edges : List (Nat × Nat))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) (k : Nat) (tail : List Nat)
    (x : Nat → R) (hp : 0 < x k)
    (hb : ∀ j, 0 ≤ x j ∧ x j ≤ x k) (hout : ∀ j, j ∉ k::tail → x j = 0)
    (D r : R) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hn : r*r = mass (fun _ => (1:R)) tail + 1)
    (vertices : ∀ y, (∀ j, y j = 0 ∨ y j = x k) →
       pairSum w y edges ≤ D * x k * mass y (k::tail)) :
    2 * pairSum w x edges ≤ D * (1+r) * energy x (k::tail) := by
  have h := transfer w edges (k::tail) hne (x k) (D*x k) hp vertices x hb hout
  have z := norm_factor x k tail r hr hn
  have q := OrderedRing.mul_nonneg hD
    (show 0 ≤ (1+r)*energy x (k::tail) - 2*x k*mass x (k::tail) by grind)
  grind

#print axioms list_bound
end EqualHeights

namespace HeightGrid
open EqualHeights
variable {R : Type} [CommRing R]

/-- Energy interpolated linearly between the two admissible heights at each site. -/
def chord (l u x : Nat → R) (s : List Nat) : R :=
  (s.map fun j => (l j + u j) * x j - l j * u j).sum

theorem chord_affine (l u : Nat → R) (s : List Nat) :
    LinearEach (fun y => chord l u y s) := by
  intro x i M
  induction s with
  | nil => simp [chord]; grind
  | cons j js ih =>
    simp only [chord, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : j = i
    · simp only [show setAt x i 0 j = 0 by simp [setAt,h],
        show setAt x i M j = M by simp [setAt,h]]
      grind
    · simp only [show setAt x i 0 j = x j by simp [setAt,h],
        show setAt x i M j = x j by simp [setAt,h]]
      grind

theorem at_corners (l u x : Nat → R) (s : List Nat)
    (hc : ∀ i, x i = l i ∨ x i = u i) : chord l u x s = energy x s := by
  induction s with
  | nil => simp [chord,energy]
  | cons j js ih =>
    simp only [chord,energy,List.map_cons,List.sum_cons] at ih ⊢
    rcases hc j with h | h <;> grind

theorem between (F : (Nat → R) → R) (hf : LinearEach F) (x : Nat → R)
    (i : Nat) (a b : R) :
    (b-a) * F x = (b-x i)*F (setAt x i a) + (x i-a)*F (setAt x i b) := by
  have ha := hf x i a
  have hb := hf x i b
  have hc := hf (setAt x i a) i b
  have overwrite (z : R) : setAt (setAt x i a) i z = setAt x i z := by
    funext j
    by_cases h : j = i <;> simp [setAt,h]
  rw [overwrite,overwrite,show setAt x i a i = a by simp [setAt]] at hc
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem on_grid (F : (Nat → R) → R) (hf : LinearEach F) (l u : Nat → R)
    (vertices : ∀ y, (∀ j, y j = l j ∨ y j = u j) → F y ≤ 0)
    (indices : List Nat) (x : Nat → R) (hb : ∀ j, l j ≤ x j ∧ x j ≤ u j)
    (hout : ∀ j, j ∉ indices → x j = l j ∨ x j = u j) : F x ≤ 0 := by
  induction indices generalizing x with
  | nil => exact vertices x (fun j => hout j (by simp))
  | cons i is ih =>
    by_cases h : l i = u i
    · exact ih x hb (by intro j hj; by_cases hj' : j=i <;> grind)
    have branch : ∀ z, z = l i ∨ z = u i → F (setAt x i z) ≤ 0 := by
      intro z hz
      apply ih
      · intro j
        unfold setAt
        split <;> grind
      · intro j hj
        unfold setAt
        split <;> grind
    have lo := branch (l i) (Or.inl rfl)
    have hi := branch (u i) (Or.inr rfl)
    have ul := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ u i - x i by grind) lo
    have vl := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ x i - l i by grind) hi
    have he := between F hf x i (l i) (u i)
    apply Classical.byContradiction; intro h'
    have := OrderedRing.mul_pos (show 0 < u i-l i by grind) (show 0 < F x by grind)
    grind

theorem grid_bound (w : Nat → Nat → R) (edges : List (Nat × Nat))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) (s : List Nat) (l u x : Nat → R) (D : R)
    (hb : ∀ j, l j ≤ x j ∧ x j ≤ u j)
    (hout : ∀ j, j ∉ s → x j = l j ∨ x j = u j)
    (vertices : ∀ y, (∀ j, y j = l j ∨ y j = u j) →
        pairSum w y edges ≤ D * energy y s) :
    pairSum w x edges ≤ D * chord l u x s := by
  let F := fun y => pairSum w y edges - D * chord l u y s
  have h : LinearEach F := by
    intro y i r
    have a := pairs_linear w edges hne y i r
    have b := chord_affine l u s y i r
    unfold F
    grind
  have hv : ∀ y, (∀ j, y j = l j ∨ y j = u j) → F y ≤ 0 := by
    intro y hy
    have := vertices y hy
    unfold F
    rw [at_corners l u y s hy]
    grind
  have := on_grid F h l u hv s x hb hout
  unfold F at this
  grind

#print axioms grid_bound

theorem sq_pos (z : R) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

theorem dyadic_chord (l u x : Nat → R) (s : List Nat) (δ : R)
    (steps : ∀ j, (l j = 0 ∧ u j = δ) ∨ u j = 2*l j) :
    8*chord l u x s ≤ 9*energy x s + 2*mass (fun _ => (1:R)) s*δ*δ := by
  induction s with
  | nil => simp [chord,energy,mass]; grind
  | cons j js ih =>
    have h : 8*((l j + u j)*x j-l j*u j) ≤ 9*x j*x j + 2*δ*δ := by
      rcases steps j with h | h
      · have a := sq_pos (2*x j - δ)
        have b := sq_pos (x j)
        rw [h.1,h.2]
        grind
      · have a := sq_pos (3*x j - 4*l j)
        have b := sq_pos δ
        rw [h]
        grind
    simp only [chord,energy,mass,List.map_cons,List.sum_cons] at ih ⊢
    grind

/-- The lowest height δ satisfies N δ² ≤ E after normalizing max x to one. -/
theorem dyadic_transfer (w : Nat → Nat → R) (edges : List (Nat × Nat))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) (s : List Nat) (l u x : Nat → R) (D δ : R)
    (hD : 0 ≤ D) (hδ : mass (fun _ => (1:R)) s * δ * δ ≤ energy x s)
    (steps : ∀ j, (l j = 0 ∧ u j = δ) ∨ u j = 2*l j)
    (hb : ∀ j, l j ≤ x j ∧ x j ≤ u j)
    (hout : ∀ j, j ∉ s → x j = l j ∨ x j = u j)
    (vertices : ∀ y, (∀ j, y j = l j ∨ y j = u j) →
        pairSum w y edges ≤ D * energy y s) :
    8 * pairSum w x edges ≤ 11 * D * energy x s := by
  have h := grid_bound w edges hne s l u x D hb hout vertices
  have a := dyadic_chord l u x s δ steps
  have b := OrderedRing.mul_nonneg hD
    (show 0 ≤ 11*energy x s - 8*chord l u x s by grind)
  grind

#print axioms dyadic_transfer
end HeightGrid
