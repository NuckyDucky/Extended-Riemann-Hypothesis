import PaintOrders

/-!
Read the order of a finite list of planar samples from the old upper
triangular model. Adjoin one positive coordinate and normalize each stroke.
The two alternating sums below are taken on the list of coefficients after
extraction. No substitution into the nilpotent algebra is used.
-/
noncomputable section
namespace FieldTarget.Spire.Orders.HeightPaint
open Finset
abbrev Sample := ℝ × ℝ

def radius (s : Sample) : ℝ := Real.sqrt (1 + s.1^2 + s.2^2)
def ink (s : Sample) : H :=
  ⟨0,1 / radius s,s.1 / radius s,s.2 / radius s⟩

theorem radius_pos (s : Sample) : 0 < radius s := by
  unfold radius
  positivity

theorem height_pos (s : Sample) : 0 < (ink s).imI :=
  one_div_pos.mpr (radius_pos s)

theorem ink_ne (s : Sample) : ink s ≠ 0 := by
  intro h
  have h' := height_pos s
  rw [h] at h'
  exact lt_irrefl (0 : ℝ) h'

def plane (a : H) : Sample := (a.imJ/a.imI, a.imK/a.imI)

theorem read_ink (s : Sample) : plane (ink s) = s := by
  have h : radius s ≠ 0 := (radius_pos s).ne'
  apply Prod.ext <;> simp [plane,ink,h]

theorem square (s : Sample) : ink s * ink s = -1 := by
  have h : radius s ≠ 0 := (radius_pos s).ne'
  have r : (radius s)^2 = 1+s.1^2+s.2^2 := Real.sq_sqrt (by positivity)
  apply Quaternion.ext
  · simp [ink]
    field_simp
    nlinarith only [r]
  all_goals simp [ink]; ring

theorem no_opposite (s t : Sample) : 1 - ink s * ink t ≠ 0 := by
  intro he
  have h : ink s * ink t = 1 := (sub_eq_zero.mp he).symm
  have h' := congrArg (fun x : H => x * ink t) h
  change ink s * ink t * ink t = 1 * ink t at h'
  rw [mul_assoc,square,mul_neg_one,one_mul] at h'
  have hp := height_pos t
  rw [← h'] at hp
  change 0 < -(ink s).imI at hp
  linarith [height_pos s]

def coef : List Sample → ℕ → H
  | [], k => if k = 0 then 1 else 0
  | _ :: _, 0 => 1
  | s :: xs, k+1 => coef xs (k+1) + ink s * coef xs k

@[simp] theorem coef_zero (l : List Sample) : coef l 0 = 1 := by
  cases l <;> simp [coef]

theorem above (l : List Sample) (k : ℕ) (h : l.length < k) : coef l k = 0 := by
  induction l generalizing k with
  | nil => simp [coef,show k ≠ 0 by simpa using h.ne']
  | cons s xs ih =>
    simp only [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => rw [coef, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]

def scan (N : ℕ) : List Sample → RingN N
  | [] => 1
  | s :: xs => (1+term N 1 (ink s)) * scan N xs

theorem row {N : ℕ} (l : List Sample) (i j : Fin N) :
    scan N l i j = if i.val ≤ j.val then coef l (j.val - i.val) else 0 := by
  induction l generalizing i j with
  | nil =>
    rw [scan, Matrix.one_apply]
    simp only [coef]
    split_ifs <;> try rfl
    all_goals simp_all only [Fin.ext_iff]; omega
  | cons s xs ih =>
    rw [scan, add_mul, one_mul, Matrix.add_apply, ih, Matrix.mul_apply]
    by_cases h : i.val+1 < N
    · let m : Fin N := ⟨i.val+1,h⟩
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
      · rw [ih]
        simp only [m,term,Matrix.of_apply,ite_true]
        by_cases hij : i.val < j.val
        · rw [ite_eq_left hij.le, ite_eq_left (show i.val+1 ≤ j.val by omega),
            ite_eq_left hij.le, show j.val-i.val = (j.val-(i.val+1))+1 by omega, coef]
        · by_cases hj : i.val = j.val
          · simp [hj]
          · simp [show ¬i.val ≤ j.val by omega,show ¬i.val+1 ≤ j.val by omega]
      · intro k _ hne
        have hn : i.val+1 ≠ k.val := fun he => hne (Fin.ext he.symm)
        simp [term,hn]
    · have hz : ∑ k : Fin N, term N 1 (ink s) i k * scan N xs k j = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have hn : i.val+1 ≠ k.val := by omega
        simp [term,hn]
      rw [hz, add_zero]
      split
      · rw [show j.val-i.val = 0 by omega,coef_zero,coef_zero]
      · rfl

/-- Alternating even and odd coefficients. Multiplication by the sign is
on the right so the order of the quaternions is unchanged. -/
def even (N : ℕ) (l : List Sample) : H :=
  ∑ k ∈ range N, coef l (2*k) * (-1)^k

def odd (N : ℕ) (l : List Sample) : H :=
  ∑ k ∈ range N, coef l (2*k+1) * (-1)^k

theorem even_nil {N : ℕ} (hn : 0 < N) : even N [] = 1 := by
  unfold even
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp
  · intro k _ hk
    rw [above _ _ (by simp only [List.length_nil]; omega), zero_mul]

@[simp] theorem odd_nil (N : ℕ) : odd N [] = 0 := by
  unfold odd
  apply Finset.sum_eq_zero
  intro k _
  rw [above _ _ (by simp), zero_mul]

theorem odd_cons (N : ℕ) (s : Sample) (xs : List Sample) :
    odd N (s::xs) = odd N xs + ink s * even N xs := by
  unfold odd even
  simp only [coef, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem even_cons {N : ℕ} (s : Sample) (xs : List Sample) (h : xs.length < N) :
    even N (s::xs) = even N xs - ink s * odd N xs := by
  cases N with
  | zero => omega
  | succ n =>
    have top : odd (n+1) xs = odd n xs := by
      unfold odd
      rw [sum_range_succ, above _ (2*n+1) (by omega),zero_mul,add_zero]
    rw [top]
    unfold even odd
    rw [sum_range_succ', sum_range_succ' (fun k => coef xs (2*k)*(-1:H)^k)]
    have entry (k : ℕ) :
        coef (s::xs) (2*(k+1)) * (-1:H)^(k+1) =
        coef xs (2*(k+1)) * (-1:H)^(k+1) - ink s * (coef xs (2*k+1) * (-1:H)^k) := by
      rw [show 2*(k+1) = (2*k+1)+1 by omega, coef, pow_succ]
      simp only [mul_neg_one]
      noncomm_ring
    simp only [entry,Nat.mul_zero,coef_zero,pow_zero,mul_one,Finset.sum_sub_distrib,Finset.mul_sum]
    abel

theorem read_head {N : ℕ} (s : Sample) (xs : List Sample) (h : xs.length < N) :
    odd N (s::xs) = ink s * even N (s::xs) := by
  rw [odd_cons, even_cons _ _ h, mul_sub, ← mul_assoc, square, neg_one_mul, sub_neg_eq_add, add_comm]

theorem even_ne {N : ℕ} (xs : List Sample) (hn : xs.length < N) : even N xs ≠ 0 := by
  induction xs with
  | nil => rw [even_nil hn]; exact one_ne_zero
  | cons s xs ih =>
    simp only [List.length_cons] at hn
    rw [even_cons s xs (by omega)]
    cases xs with
    | nil => rw [odd_nil, mul_zero, sub_zero, even_nil (by omega)]; exact one_ne_zero
    | cons t ys =>
      have h : (t::ys).length < N := by omega
      rw [read_head t ys (by simp only [List.length_cons] at h; omega),
        ← mul_assoc, ← one_sub_mul]
      exact mul_ne_zero (no_opposite s t) (ih h)

theorem head_formula {N : ℕ} (s : Sample) (xs : List Sample) (h : (s::xs).length < N) :
    plane (odd N (s::xs) * (even N (s::xs))⁻¹) = s := by
  rw [read_head s xs (by simp only [List.length_cons] at h; omega),
    mul_assoc, mul_inv_cancel₀ (even_ne _ h), mul_one, read_ink]

/-- The top row suffices. Continue it by zeros beyond the matrix. -/
def terms {N : ℕ} (m : RingN N) (k : ℕ) : H :=
  if hk : k < N then m ⟨0, by omega⟩ ⟨k,hk⟩ else 0

theorem terms_scan {N : ℕ} (l : List Sample) (h : l.length < N) :
    terms (scan N l) = coef l := by
  funext k
  unfold terms
  split
  · rw [row]; simp
  · exact (above l k (by omega)).symm

/-- Remove the known left factor coefficient by coefficient. -/
def strip (s : Sample) (f : ℕ → H) : ℕ → H
  | 0 => f 0
  | k+1 => f (k+1) - ink s * strip s f k

theorem strip_cons (s : Sample) (xs : List Sample) :
    strip s (coef (s::xs)) = coef xs := by
  funext k
  induction k with
  | zero => simp [strip]
  | succ k ih => rw [strip,ih,coef,add_sub_cancel_right]

open scoped Classical in
def first (N : ℕ) (f : ℕ → H) : Option Sample :=
  let a := ∑ k ∈ range N, f (2*k) * (-1:H)^k
  let b := ∑ k ∈ range N, f (2*k+1) * (-1:H)^k
  if b = 0 then none else some (plane (b * a⁻¹))

theorem first_nil (N : ℕ) : first N (coef []) = none := by
  classical
  change (if odd N [] = 0 then none else some (plane (odd N [] * (even N [])⁻¹))) = none
  rw [odd_nil,ite_eq_left rfl]

theorem first_cons {N : ℕ} (s : Sample) (xs : List Sample) (h : (s::xs).length < N) :
    first N (coef (s::xs)) = some s := by
  classical
  have h' : odd N (s::xs) ≠ 0 := by
    rw [read_head _ _ (by simp only [List.length_cons] at h; omega)]
    exact mul_ne_zero (ink_ne s) (even_ne _ h)
  change (if odd N (s::xs) = 0 then none else
    some (plane (odd N (s::xs) * (even N (s::xs))⁻¹))) = some s
  rw [ite_eq_right h', head_formula _ _ h]

def decode (N : ℕ) : ℕ → (ℕ → H) → List Sample
  | 0, _ => []
  | n+1, f =>
    match first N f with
    | none => []
    | some s => s :: decode N n (strip s f)

theorem decode_coef {N : ℕ} (n : ℕ) (l : List Sample)
    (hn : l.length ≤ n) (h : l.length < N) :
    decode N n (coef l) = l := by
  induction n generalizing l with
  | zero =>
    have he : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [he,decode]
  | succ n ih =>
    cases l with
    | nil => simp [decode,first_nil]
    | cons s xs =>
      rw [decode,first_cons s xs h]
      simp only [strip_cons,List.cons.injEq,true_and]
      apply ih <;> simp only [List.length_cons] at hn h <;> omega

/-- The decoder knows the truncation order. The length is recovered too. -/
def readBack {N : ℕ} (m : RingN N) := decode N N (terms m)

theorem recover {N : ℕ} (l : List Sample) (h : l.length < N) :
    readBack (scan N l) = l := by
  rw [readBack,terms_scan _ h,decode_coef _ _ h.le h]

theorem equality {N : ℕ} (xs ys : List Sample) (hx : xs.length < N) (hy : ys.length < N) :
    scan N xs = scan N ys ↔ xs = ys := by
  constructor
  · intro he
    rw [← recover xs hx, ← recover ys hy, he]
  · rintro rfl
    rfl

/-- On the cancellation line it suffices to store the height of a visit and
its signed mark. The height can be the actual chord parameter. -/
abbrev Visit := ℝ × ℝ × ℝ

def mark (v : Visit) : Sample := (v.1, 2 * (v.2.2-v.2.1))
def expand (s : Sample) : Visit := (s.1, -s.2/3, s.2/6)
def onLine (v : Visit) : Prop := v.2.1 + 2*v.2.2 = 0

theorem read_visit (v : Visit) (h : onLine v) : expand (mark v) = v := by
  obtain ⟨a,x,y⟩ := v
  change x + 2*y = 0 at h
  simp only [expand,mark,Prod.mk.injEq,true_and]
  constructor <;> linarith

theorem crossings {N : ℕ} (visits : List Visit) (h : visits.length < N)
    (hp : ∀ v ∈ visits, onLine v) :
    (readBack (scan N (visits.map mark))).map expand = visits := by
  rw [recover _ (by simpa using h),List.map_map]
  exact List.map_congr_left (g := id) (fun v hv => read_visit v (hp v hv)) |>.trans
    (List.map_id visits)

/-- The same height choice distinguishes the two walks that the flat,
collinear quaternion product cannot distinguish at any order. -/
theorem two_walks {N : ℕ} (h : 3 < N) :
    scan N [(-2,1),(-4,2),(6,-3)] ≠ scan N [(-4,2),(-2,1),(6,-3)] := by
  rw [ne_eq, equality _ _ (by simpa using h) (by simpa using h)]
  norm_num

#print axioms read_visit
#print axioms crossings
#print axioms two_walks
#print axioms square
#print axioms no_opposite
#print axioms row
#print axioms even_ne
#print axioms head_formula
#print axioms terms_scan
#print axioms strip_cons
#print axioms first_nil
#print axioms first_cons
#print axioms recover
#print axioms equality
end FieldTarget.Spire.Orders.HeightPaint
