import LibrarianHelixBounds29

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
open Finset ArithmeticFunction
variable {d m : ℕ}

def baseline (j : Point d) := ∏ i, (1+j i)

theorem baseline_pos (j : Point d) : 0 < baseline j := by
  unfold baseline
  exact prod_pos fun i _ => by omega

theorem expand_profile {x : Point d} (p : Profile x) (j : Point d) :
    ∃ c : ℕ, 0 < c ∧ baseline j = (1+j p.i)*(1+j p.j)*c ∧
      weight (x+j) = (1+j p.i+p.a)*(1+j p.j+p.b)*c := by
  let S : Finset (Fin d) := {p.i,p.j}
  refine ⟨∏ l ∈ Sᶜ, (1+j l),prod_pos (fun l _ => by omega),?_,?_⟩
  · unfold baseline
    rw [← prod_mul_prod_compl S (fun l => 1+j l)]
    unfold S
    rw [prod_pair p.ne]
  · have hc : (∏ l ∈ Sᶜ, (x+j) l) = ∏ l ∈ Sᶜ, (1+j l) := by
      apply prod_congr rfl
      intro l hl
      simp [S] at hl
      simp [p.coord l,hl.1,hl.2]
    unfold weight
    rw [← prod_mul_prod_compl S (x+j),hc]
    unfold S
    rw [prod_pair p.ne]
    simp only [Pi.add_apply,p.coord p.i,p.coord p.j,if_true,if_neg p.ne.symm]
    ring

theorem rectangle_estimate {A B X Y P Q L : ℤ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hs : X+Y ≤ 5) (ht : X*Y ≤ 2)
    (h₁ : |L-A*P| * 512 ≤ A) (h₂ : |L-B*Q| * 512 ≤ B)
    (h₃ : 512*L ≤ A*B) :
    |(A+X)*(B+Y)*L - A*B*(L+(X*P+Y*Q))| * 512 ≤ 7*(A*B) := by
  have h₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hx hb)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hy ha)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hx hy)
  have h₇ := mul_le_mul_of_nonneg_right hs (mul_nonneg ha hb)
  have h₈ := mul_le_mul_of_nonneg_right ht (mul_nonneg ha hb)
  rw [show (A+X)*(B+Y)*L - A*B*(L+(X*P+Y*Q)) =
    X*B*(L-A*P)+Y*A*(L-B*Q)+X*Y*L by ring]
  have hh := (abs_add_le (X*B*(L-A*P)+Y*A*(L-B*Q)) (X*Y*L)).trans
    (add_le_add (abs_add_le (X*B*(L-A*P)) (Y*A*(L-B*Q))) (le_refl _))
  simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg ha,
    abs_of_nonneg hb,abs_of_nonneg hl] at hh
  linarith only [hh,h₄,h₅,h₆,h₇,h₈]

theorem extend_estimate {u v r c : ℤ} (hc : 0 ≤ c)
    (h : |u-v| * 512 ≤ 7*r) : |u*c-v*c| * 512 ≤ 7*(r*c) := by
  rw [← sub_mul, abs_mul, abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_right h hc]

theorem profile_estimate {x j : Point d} (p : Profile x) (hj : Within (origin d m) j m) :
    |(weight (x+j) : ℤ)*scaleNum d m - (baseline j : ℤ)*((scaleNum d m : ℤ)+p.code)| * 512
      ≤ 7*(baseline j : ℤ) ∧ 512*(scaleNum d m : ℤ) ≤ (baseline j : ℤ) := by
  obtain ⟨c,hc,hb,hw⟩ := expand_profile p j
  have hs : p.a+p.b ≤ 5 ∧ p.a*p.b ≤ 2 := by
    rcases p.hs with h|h|h|h|h <;> simp [h.1,h.2]
  have h₃ := pair_scale hj p.i p.j
  have g := rectangle_estimate (X := (p.a : ℤ)) (Y := (p.b : ℤ))
    (A := 1+(j p.i : ℤ)) (B := 1+(j p.j : ℤ)) (L := (scaleNum d m : ℤ))
    (P := (pad p.i : ℤ)) (Q := (pad p.j : ℤ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)
    (coordinate_bounds hj p.i).2 (coordinate_bounds hj p.j).2 h₃
  rw [hw,hb,Profile.code]
  push_cast
  constructor
  · have h := extend_estimate (Int.natCast_nonneg c) g
    rw [mul_right_comm _ (c : ℤ) (scaleNum d m : ℤ),
      mul_right_comm _ (c : ℤ) ((scaleNum d m : ℤ)+_)]
    exact h
  · exact h₃.trans (le_mul_of_one_le_right (by positivity) (by omega : (1:ℤ) ≤ c))

#print axioms baseline_pos
#print axioms expand_profile
#print axioms rectangle_estimate
#print axioms extend_estimate
#print axioms profile_estimate
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
end
