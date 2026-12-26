import Mathlib

/-! A local experiment with the S₃ presentation on Hamilton quaternions.
R cycles i,j,k. C sends i,j,k to -j,-i,-k. C models a transposition,
not the standard quaternion anti-involution. -/
noncomputable section
namespace MovingFamily
open scoped Quaternion
local notation "Q" => ℍ[ℝ]

def R (q : Q) : Q := ⟨q.re,q.imK,q.imI,q.imJ⟩
def C (q : Q) : Q := ⟨q.re,-q.imJ,-q.imI,-q.imK⟩
def sphere : Set Q := {q | q*q = -1}

theorem relations (q : Q) :
    R (R (R q)) = q ∧ C (C q) = q ∧ C (R (C q)) = R (R q) := by
  obtain ⟨a,b,c,d⟩ := q
  simp [R,C]

theorem products (x y : Q) :
    R (x*y) = R x * R y ∧ C (x*y) = C x * C y := by
  constructor <;> apply Quaternion.ext <;> simp [R,C] <;> ring

theorem family : R '' sphere = sphere ∧ C '' sphere = sphere := by
  have hr : ∀ q ∈ sphere, R q ∈ sphere := by
    intro q h
    change q*q = -1 at h
    change R q * R q = -1
    rw [← (products q q).1,h]
    apply Quaternion.ext <;> simp [R]
  have hc : ∀ q ∈ sphere, C q ∈ sphere := by
    intro q h
    change q*q = -1 at h
    change C q * C q = -1
    rw [← (products q q).2,h]
    apply Quaternion.ext <;> simp [C]
  exact ⟨Set.Subset.antisymm (Set.image_subset_iff.mpr hr)
    (fun q h => ⟨R (R q),hr _ (hr _ h),(relations q).1⟩),
    Set.Subset.antisymm (Set.image_subset_iff.mpr hc)
    (fun q h => ⟨C q,hc _ h,(relations q).2.1⟩)⟩

theorem no_fixed : ¬ ∃ q ∈ sphere, R q = q ∧ C q = q := by
  rintro ⟨q,h,hr,hc⟩
  change q*q = -1 at h
  have a := congrArg (fun z : Q => z.imI) hr
  have b := congrArg (fun z : Q => z.imJ) hr
  have c := congrArg (fun z : Q => z.imK) hc
  have e := congrArg (fun z : Q => z.re) h
  simp [R,C] at a b c e
  have k : q.imK = 0 := by linarith
  have i : q.imI = 0 := by linarith
  have j : q.imJ = 0 := by linarith
  rw [i,j,k] at e
  nlinarith [sq_nonneg q.re]

def i : Q := ⟨0,1,0,0⟩
def j : Q := ⟨0,0,1,0⟩
def k : Q := ⟨0,0,0,1⟩

theorem order_detected : i ∈ sphere ∧ (i*j*k).re = -1 ∧ (k*j*i).re = 1 := by
  refine ⟨?_,?_,?_⟩
  · change i*i = -1
    apply Quaternion.ext <;> norm_num [i]
  · norm_num [i,j,k]
  · norm_num [i,j,k]

theorem ordered_invariant (x y z : Q) :
    (R x * R y * R z).re = (x*y*z).re ∧ (C x * C y * C z).re = (x*y*z).re := by
  rw [← (products x y).1, ← (products (x*y) z).1,
      ← (products x y).2, ← (products (x*y) z).2]
  exact ⟨rfl,rfl⟩

def u : Q := i-j
def v : Q := j-k
def w : Q := k-i

theorem triangle :
    R u = v ∧ R v = w ∧ R w = u ∧ C u = u ∧ C v = w ∧ C w = v ∧
    C (R u) ≠ R (C u) := by
  have h : C (R u) ≠ R (C u) := by
    intro e
    have := congrArg (fun z : Q => z.imI) e
    norm_num [R,C,u,i,j] at this
  refine ⟨?_,?_,?_,?_,?_,?_,h⟩ <;> apply Quaternion.ext <;> norm_num [u,v,w,i,j,k,R,C]

/-- The three differences form a tight frame on the sum-zero plane. -/
theorem frame (x : Q) (hx : x.imI + x.imJ + x.imK = 0) :
    (u*x).re^2 + (v*x).re^2 + (w*x).re^2 =
      3*(x.imI^2 + x.imJ^2 + x.imK^2) := by
  simp [u,v,w,i,j,k]
  linear_combination -(x.imI + x.imJ + x.imK)*hx

/-- Correlation of a transformed frame with the original frame. -/
def score (g : Q → Q) : ℝ := -((u*g u).re + (v*g v).re + (w*g w).re)/3

theorem scores : score id = 2 ∧ score R = -1 ∧ score (R ∘ R) = -1 ∧
    score C = 0 ∧ score (C ∘ R) = 0 ∧ score (C ∘ R ∘ R) = 0 := by
  norm_num [score,Function.comp_def,R,C,u,v,w,i,j,k]

def member (x : Q) := x = u ∨ x = v ∨ x = w

open Classical in
theorem pairing (x y : Q) (hx : member x) (hy : member y) :
    (x*y).re = 1 - 3 * (if y = x then (1 : ℝ) else 0) := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    norm_num [Quaternion.ext_iff,u,v,w,i,j,k]

open Classical in
theorem fixed_count (g : Q → Q) (h : ∀ x, member x → member (g x)) :
    score g = (if g u = u then 1 else 0) + (if g v = v then 1 else 0) +
      (if g w = w then 1 else 0) - 1 := by
  have hu : member u := Or.inl rfl
  have hv : member v := Or.inr (Or.inl rfl)
  have hw : member w := Or.inr (Or.inr rfl)
  unfold score
  rw [pairing _ _ hu (h _ hu), pairing _ _ hv (h _ hv), pairing _ _ hw (h _ hw)]
  ring

#print axioms pairing
#print axioms fixed_count
#print axioms relations
#print axioms products
#print axioms family
#print axioms no_fixed
#print axioms order_detected
#print axioms ordered_invariant
#print axioms triangle
#print axioms frame
#print axioms scores
end MovingFamily

