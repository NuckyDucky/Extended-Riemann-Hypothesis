import LibrarianHelixForward29

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
open Finset ArithmeticFunction
variable {d : ℕ}

def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i => i%2 + 4 * spread k (i/2)

theorem spread_lt (k i : ℕ) : spread k i < 4^k := by
  induction k generalizing i with
  | zero => simp [spread]
  | succ k ih =>
    rw [spread, pow_succ]
    have := ih (i/2)
    omega

theorem spread_pair {k i j u v : ℕ} (hi : i < 2^k) (hj : j < 2^k)
    (hu : u < 2^k) (hv : v < 2^k)
    (h : spread k i + 2*spread k j = spread k u + 2*spread k v) :
    i = u ∧ j = v := by
  induction k generalizing i j u v with
  | zero => simp only [pow_zero] at *; omega
  | succ k ih =>
    simp only [pow_succ] at hi hj hu hv
    simp only [spread] at h
    have hh := ih (i := i/2) (j := j/2) (u := u/2) (v := v/2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

def bits (d : ℕ) := (d-1).log2+1
def W (d : ℕ) := 16 * 4^(bits d)
def pad (i : Fin d) := W d + spread (bits d) i.val

theorem pad_bounds (i : Fin d) : W d ≤ pad i ∧ 16*pad i < 17*W d := by
  have := spread_lt (bits d) i.val
  unfold pad W
  omega

theorem pad_pair {i j u v : Fin d} (h : pad i + 2*pad j = pad u + 2*pad v) :
    i = u ∧ j = v := by
  have lt (a : Fin d) : a.val < 2^(bits d) := by
    unfold bits
    have := Nat.lt_log2_self (n := d-1)
    omega
  unfold pad at h
  obtain ⟨h₁,h₂⟩ := spread_pair (lt i) (lt j) (lt u) (lt v) (by omega)
  exact ⟨Fin.ext h₁,Fin.ext h₂⟩

def shape (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨
  (a = 5 ∧ b = 0) ∨ (a = 1 ∧ b = 2)

structure Profile (x : Point d) where
  i : Fin d
  j : Fin d
  ne : i ≠ j
  a : ℕ
  b : ℕ
  hs : shape a b
  coord : ∀ l, x l = if l = i then a+1 else if l = j then b+1 else 1

theorem profile_exists (hd : 2 ≤ d) {x : Point d} (hx : weight x ∣ 6) :
    Nonempty (Profile x) := by
  let S := univ.filter fun i => x i ≠ 1
  have bound : 2^S.card ≤ weight x := by
    calc
      _ = ∏ _i ∈ S, (2 : ℕ) := by simp
      _ ≤ ∏ i ∈ S, x i := by
        apply Finset.prod_le_prod
        intro i hi
        have hh := (mem_filter.mp hi).2
        have hp := Nat.pos_of_dvd_of_pos ((dvd_prod_of_mem x (mem_univ i)).trans hx)
          (by decide : 0 < 6)
        omega
      _ = weight x := by
        apply prod_subset (subset_univ S)
        intro i hi hn
        by_contra h
        exact hn (mem_filter.mpr ⟨hi,h⟩)
  have small : S.card ≤ 2 := by
    by_contra! hh
    exact (by decide : ¬ (2:ℕ)^3 ≤ 6) (by
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ S.card by omega)).trans
        (bound.trans (Nat.le_of_dvd (by decide : 0 < 6) hx)))
  obtain ⟨T,hT,_,hc⟩ := exists_subsuperset_card_eq (subset_univ S) small (by simpa using hd)
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  have out (l : Fin d) (hi : l ≠ i) (hj : l ≠ j) : x l = 1 := by
    by_contra h
    have hh := hT (show l ∈ S from mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [hi,hj] at hh
  have dv : x i * x j ∣ 6 := by
    have h : (∏ l ∈ ({i,j} : Finset (Fin d)), x l) ∣ weight x :=
      ⟨_,(prod_mul_prod_compl {i,j} x).symm⟩
    rw [prod_pair hij] at h
    exact h.trans hx
  have table : ∀ p q : Fin 7, p.val*q.val ∣ 6 →
      shape (p.val-1) (q.val-1) ∨ shape (q.val-1) (p.val-1) := by
    unfold shape
    decide +kernel
  have hb (l : Fin d) := (dvd_prod_of_mem x (mem_univ l)).trans hx
  have bp (l : Fin d) := Nat.pos_of_dvd_of_pos (hb l) (by decide : 0 < 6)
  have bl (l : Fin d) := Nat.le_of_dvd (by decide : 0 < 6) (hb l)
  rcases table ⟨x i,Nat.lt_succ_of_le (bl i)⟩ ⟨x j,Nat.lt_succ_of_le (bl j)⟩ dv with h|h
  · refine ⟨⟨i,j,hij,x i-1,x j-1,h,fun l => ?_⟩⟩
    split
    · subst l; exact (Nat.sub_add_cancel (bp i)).symm
    split
    · subst l; exact (Nat.sub_add_cancel (bp j)).symm
    exact out l (by assumption) (by assumption)
  · refine ⟨⟨j,i,hij.symm,x j-1,x i-1,h,fun l => ?_⟩⟩
    split
    · subst l; exact (Nat.sub_add_cancel (bp j)).symm
    split
    · subst l; exact (Nat.sub_add_cancel (bp i)).symm
    exact out l (by assumption) (by assumption)

def Profile.code {x : Point d} (p : Profile x) := p.a*pad p.i + p.b*pad p.j

set_option maxHeartbeats 800000 in
theorem code_unique {x y : Point d} (p : Profile x) (q : Profile y)
    (h : p.code = q.code) : x = y := by
  rcases p with ⟨i,j,_,a,b,hs,hx⟩
  rcases q with ⟨u,v,_,c,e,ht,hy⟩
  change a*pad i + b*pad j = c*pad u + e*pad v at h
  have hi := pad_bounds i
  have hj := pad_bounds j
  have hu := pad_bounds u
  have hv := pad_bounds v
  rcases hs with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases ht with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    try omega
  · funext l; simp [hx l,hy l]
  · have h₁ : i = u := (pad_pair (i := i) (j := i) (u := u) (v := u) (by omega)).1
    subst u
    funext l; simp [hx l,hy l]
  · have h₁ : i = u := (pad_pair (i := i) (j := i) (u := u) (v := u) (by omega)).1
    subst u
    funext l; simp [hx l,hy l]
  · have h₁ : i = u := (pad_pair (i := i) (j := i) (u := u) (v := u) (by omega)).1
    subst u
    funext l; simp [hx l,hy l]
  · obtain ⟨rfl,rfl⟩ := pad_pair (i := i) (j := j) (u := u) (v := v) (by omega)
    funext l; rw [hx,hy]

#print axioms spread_lt
#print axioms spread_pair
#print axioms pad_bounds
#print axioms pad_pair
#print axioms profile_exists
#print axioms code_unique
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
end
