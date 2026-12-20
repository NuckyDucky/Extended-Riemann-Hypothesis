import HelixTwoTurnsLower

/-! A finite list containing every scalar count rule. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- List of factors, mass coefficient and signed coefficient. -/
abbrev CountCode := List ℕ × ℤ × ℤ

def factorsOf (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter (fun b => decide (0 < b ∧ b ∣ n))

theorem factor_mem {b c : ℕ} (hn : 0 < N) (h : b*c = N) : b ∈ factorsOf N := by
  have hb : b ∣ N := ⟨c,h.symm⟩
  have hp := Nat.pos_of_dvd_of_pos hb hn
  simp [factorsOf,hb,hp,Nat.lt_succ_of_le (Nat.le_of_dvd hn hb)]

def endCoeffs (n : ℕ) : List ℤ :=
  ((factorsOf n).flatMap fun (b : ℕ) =>
    let t := 2*(b:ℤ) * chi (n/b)
    [2*t,-t]).dedup

/-- Build the possible codes recursively, taking one divisor per axis.
Only at the last step do we choose the hidden ellipse. -/
def countCodes : ℕ → ℕ → List CountCode
  | 0,n => (endCoeffs n).map fun u => ([],2*(n:ℤ),u)
  | d+1,n => (factorsOf n).flatMap fun a =>
      (countCodes d (n/a)).map fun r => (a::r.1,r.2)

theorem endCoeffs_mem {b t : ℕ} (hn : 0 < N) (h : b*t = N)
    {c : ℤ} (hc : c = 2 ∨ c = -1) :
    c*(2*(b:ℤ)*chi t) ∈ endCoeffs N := by
  apply List.mem_dedup.mpr
  refine List.mem_flatMap.mpr ⟨b,factor_mem hn h,?_⟩
  have hb : 0 < b := Nat.pos_of_dvd_of_pos ⟨t,h.symm⟩ hn
  rw [← h,Nat.mul_div_cancel_left _ hb]
  rcases hc with rfl|rfl <;> simp

theorem countCodes_mem {x : Fin d → ℕ} {b t : ℕ} (hn : 0 < N)
    (h : weight x*b*t = N) {c : ℤ} (hc : c = 2 ∨ c = -1) :
    (List.ofFn x,2*(↑(b*t):ℤ),c*(2*(b:ℤ)*chi t)) ∈ countCodes d N := by
  induction d generalizing N with
  | zero =>
    simp [weight] at h
    rw [countCodes,List.ofFn_zero]
    exact List.mem_map.mpr ⟨_,endCoeffs_mem hn h hc,by rw [h]⟩
  | succ d ih =>
    let y : Fin d → ℕ := fun i => x i.succ
    have he : x 0 * (weight y*b*t) = N := by
      simpa only [weight,y,Fin.prod_univ_succ,mul_assoc] using h
    have hp : 0 < x 0 := Nat.pos_of_dvd_of_pos ⟨_,he.symm⟩ hn
    have hd : weight y*b*t = N / x 0 := by rw [← he,Nat.mul_div_cancel_left _ hp]
    have hn' : 0 < N / x 0 := by
      rw [← hd]
      exact Nat.pos_of_mul_pos_left (he ▸ hn : 0 < x 0 * (weight y*b*t))
    rw [countCodes,List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨x 0,factor_mem hn he,List.mem_map.mpr ⟨_,ih hn' hd,rfl⟩⟩

#print axioms factor_mem
#print axioms endCoeffs_mem
#print axioms countCodes_mem
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
