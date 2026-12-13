import MeanChannels

namespace CylinderBand.Twelve
open Sieve FieldTarget CylinderWeilTrace Finset Real
noncomputable section

/-- The four actual trace columns, with the original negative k axis. -/
def traceRow (i : Label) (j : Fin 4) := M (ix i) (j,2)
def shell (y : Fin 4 → ℝ) (r : Fin 4) := 2 * ∑ j, Q r j * y j

theorem shell_energy (y : Fin 4 → ℝ) :
    (∑ r, (shell y r)^2) = 16 * ∑ j, (y j)^2 := by
  norm_num [shell,Q,Fin.sum_univ_succ]
  ring

theorem shell_row (i : Label) (r : Fin 4) :
    shell (traceRow i) r =
      if r = res i.1 then 8 * A (col i.2) 2 else 0 := by
  have h := congrArg (fun m => m r (res i.1)) q_gram
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply] at h
  unfold shell traceRow
  simp only [M,ix,Matrix.kroneckerMap_apply,← mul_assoc,← Finset.sum_mul,h]
  split <;> ring

-- Match the concrete equality used by the Euler coefficient supplier.
local instance (priority := 5000) : DecidableEq (Fin 3) := instDecidableEqFin 3

def scalar (q : RootPerm) : ℝ := -(s3StandardTrace q : ℝ)
def det (q : RootPerm) : ℝ := if Equiv.Perm.sign q = 1 then 1 else -1

theorem row_values (g : Sieve.G) :
    A (col (Sieve.paint g).2) 1 = det g.1 ∧ A (col (Sieve.paint g).2) 2 = scalar g.1 := by
  have tab : ∀ q : RootPerm,
      (s3StandardTrace q = 2 ∧ Equiv.Perm.sign q = 1) ∨
      (s3StandardTrace q = 0 ∧ Equiv.Perm.sign q ≠ 1) ∨
      (s3StandardTrace q = -1 ∧ Equiv.Perm.sign q = 1) := by
    intro q
    have h := relative_trace q 1 1
    simp only [powerMark,pow_one,ite_true,true_and] at h
    by_cases hq : q = 1
    · subst q
      left
      norm_num at h
      exact ⟨by linarith, map_one _⟩
    rw [ite_eq_right hq] at h
    split at h
    · exact Or.inr (Or.inr ⟨by linarith, by assumption⟩)
    exact Or.inr (Or.inl ⟨by linarith,by assumption⟩)
  rcases tab g.1 with ⟨h,d⟩|⟨h,d⟩|⟨h,d⟩ <;>
    norm_num [A,col,Sieve.paint,det,scalar,h,d]

/-- A full row after taking the square, cube and sixth power.
The corrected sign is the character convention on the last quaternion axis. -/
def triple (g : Sieve.G) (j : Fin 4) : ℝ × ℝ × ℝ :=
  let i := Sieve.paint g
  let m := fun k : Fin 3 => signAxis j * M (ix i) (j,k)
  (m 0,m 1,m 2)

theorem triple_eq (g : Sieve.G) (j : Fin 4) :
    triple g j =
      let u := signAxis j * Q (res g.2.val) j
      (u,u * det g.1,u * scalar g.1) := by
  have h : A (col (Sieve.paint g).2) 0 = 1 := by cases (Sieve.paint g).2 <;> rfl
  simp only [triple,M,ix,Matrix.kroneckerMap_apply,h,mul_one,
    (row_values g).1,(row_values g).2,← mul_assoc]
  rfl

theorem power_table (g : Sieve.G) (hr : g.2 ^ 2 = 1) (j : Fin 4) :
    let u := signAxis j * Q (res g.2.val) j
    let c := scalar g.1
    let d := det g.1
    triple (g^2) j = (1,1,c+d-1) ∧
    triple (g^3) j = (u,u*d,-u-u*d) ∧
    triple (g^6) j = (1,1,-2) := by
  have tab : ∀ q : RootPerm,
      Equiv.Perm.sign (q^2) = 1 ∧
      -s3StandardTrace (q^2) =
        -s3StandardTrace q + (if Equiv.Perm.sign q = 1 then 1 else -1) - 1 ∧
      Equiv.Perm.sign (q^3) = Equiv.Perm.sign q ∧
      -s3StandardTrace (q^3) = -1 - (if Equiv.Perm.sign q = 1 then 1 else -1) := by
    intro q
    have h2 := even_powerMark q 1 (by simp) 1
    have h3 := triple_powerMark q 1 (by simp) 1
    simp only [powerMark,sexticRelativeMark,degreeEightZetaMark,quadraticZetaMark,
      one_pow,ite_true,mul_one,pow_one] at h2 h3
    have hs : Equiv.Perm.sign (q^2) = 1 := by rw [map_pow,Int.units_sq]
    have hs' : Equiv.Perm.sign (q^3) = Equiv.Perm.sign q := by
      rw [pow_succ,map_mul,hs,one_mul]
    refine ⟨hs,?_,hs',?_⟩ <;> split_ifs at h2 h3 ⊢ <;> linarith
  obtain ⟨hd,hc,hd',hc'⟩ := tab g.1
  have h2 : scalar (g.1^2) = scalar g.1 + det g.1 - 1 := by
    unfold scalar det
    split_ifs at * <;> exact_mod_cast hc
  have h3 : scalar (g.1^3) = -1 - det g.1 := by
    unfold scalar det
    split_ifs at * <;> exact_mod_cast hc'
  have hu : signAxis j * Q (res (1 : ZMod 12).val) j = 1 := by
    rw [show (1 : ZMod 12).val = 1 by rfl]
    unfold signAxis
    split
    · subst j
      change (-1:ℝ) * -1 = 1
      ring
    · rename_i hj
      fin_cases j
      · exact one_mul (1:ℝ)
      · exact one_mul (1:ℝ)
      · exact one_mul (1:ℝ)
      · exact (hj rfl).elim
  have he : triple 1 j = (1,1,-2) := by
    rw [triple_eq]
    change (_ * Q (res (1 : ZMod 12).val) j,_,_) = _
    have hz : s3StandardTrace (1 : RootPerm) = 2 := by decide +kernel
    have hx : det (1 : RootPerm) = 1 := by simp [det]
    simp only [show ((1:Sieve.G).1) = 1 from rfl,show ((1:Sieve.G).2) = 1 from rfl,hu,hx,scalar,hz]
    norm_num
  have hr3 : g.2^3 = g.2 := by rw [pow_succ,hr,one_mul]
  have dd : det (g.1^2) = 1 := by simp [det,hd]
  have dd' : det (g.1^3) = det g.1 := by simp [det,hd']
  rw [sixth g hr,he]
  simp only [triple_eq,fst_power,snd_power,hr,hr3,hu,dd,dd',h2,h3,one_mul,
    Prod.mk.injEq,and_true,true_and]
  ring

/-- Four separate mod-12 scores in the same units as Step 5. -/
def siftTrace (g : Sieve.G) (k : ℕ) (j : Fin 4) :=
  four ((fun i => traceRow i j) ∘ Sieve.paint) g k

theorem sift_shell (g : Sieve.G) (hr : g.2^2=1) (k : ℕ) (r : Fin 4) :
    shell (siftTrace g k) r =
      if k.Coprime 6 ∧ r = res g.2.val then 8 * scalar g.1 else 0 := by
  by_cases hk : k.Coprime 6
  · have he : siftTrace g k = traceRow (Sieve.paint g) := by
      funext j
      rw [siftTrace,four_class _ _ hr,ite_eq_left hk]
    simp only [he,shell_row,(row_values g).2,show (Sieve.paint g).1=g.2.val from rfl]
    split_ifs <;> first | rfl | tauto
  simp [shell,siftTrace,four_class _ _ hr,hk]

/-- Direct equality to the existing four-dilation supplier, at every exponent. -/
theorem step_five (g : Sieve.G) (hr : g.2^2=1) (k : ℕ) :
    shell (siftTrace g k) 0 = (siftedPowerMark g.1 g.2 k : ℝ) := by
  have h : (0:Fin 4) = res g.2.val ↔ g.2=1 := by
    constructor
    · intro h0
      have hv : g.2.val=1 := by unfold res at h0; split_ifs at h0 <;> omega
      rw [← ZMod.natCast_zmod_val g.2,hv]
      norm_num
    · intro he
      rw [he]
      rfl
  rw [sift_shell g hr,siftedPowerMark_eq _ _ hr]
  simp only [h]
  by_cases hk : k.Coprime 6 <;> by_cases he : g.2=1 <;>
    simp [hk,he,powerMark,scalar]

end
end CylinderBand.Twelve
#print axioms CylinderBand.Twelve.shell_energy
#print axioms CylinderBand.Twelve.shell_row
#print axioms CylinderBand.Twelve.row_values
#print axioms CylinderBand.Twelve.triple_eq
#print axioms CylinderBand.Twelve.power_table
#print axioms CylinderBand.Twelve.sift_shell
#print axioms CylinderBand.Twelve.step_five
