import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OrbTowers30.Inversion
open Finset PowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]

/-- The residue of a derivative vanishes. This formulation only uses ordinary
power series and the coefficient of X^(n+1) after clearing the pole. -/
lemma const_residue (W U : A⟦X⟧) (hu : W*U = 1) (n : ℕ) :
    coeff (n+1) (derivative (X*W) * U^(n+2)) = 0 := by
  have hd := congrArg (derivative (R:=A)) hu
  simp only [Derivation.leibniz,smul_eq_mul,derivative_one] at hd
  have hwu : derivative W * U^2 = -derivative U := by
    have hh := congrArg (fun z => z * U) hd
    change (W * derivative U + U * derivative W) * U = 0*U at hh
    linear_combination hh - derivative U * hu
  have he : derivative (X*W) * U^(n+2) =
      U^(n+1) - X * (U^n * derivative U) := by
    rw [Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,pow_add,pow_succ]
    linear_combination X * U^n * hwu + U^n * U * hu
  rw [he,map_sub,coeff_succ_X_mul,sub_eq_zero]
  have hp := coeff_derivative (U^(n+1)) n
  rw [derivative_pow,Nat.add_sub_cancel,mul_assoc,coeff_natCast_mul, Nat.cast_succ] at hp
  apply mul_left_cancel₀ (show (n:A)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [hp,mul_comm]

omit [IsDomain A] [CharZero A] in
lemma zero_sub (G F : A⟦X⟧) (hg : constantCoeff G = 0) :
    constantCoeff (F.subst G) = constantCoeff F := by
  exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a:=G) hg F

/-- Formal change of variable in a coefficient. Peeling off a constant
and shifting by X reduces n at each step. -/
theorem change_variable (W U : A⟦X⟧) (hu : W*U = 1) (n : ℕ) (F : A⟦X⟧) :
    coeff n (F.subst (X*W) * (derivative (X*W) * U^(n+1))) = coeff n F := by
  have hz : constantCoeff (X*W) = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hz
  induction n generalizing F with
  | zero =>
    have hw := congrArg constantCoeff hu
    simp only [map_mul,map_one] at hw
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul,zero_sub _ _ hz,pow_one,
      Derivation.leibniz, smul_eq_mul,derivative_X,map_add,constantCoeff_X,zero_mul,
      zero_add,mul_one,hw]
  | succ n ih =>
    let T := PowerSeries.mk fun i => coeff (i+1) F
    have he : F = X*T + C (constantCoeff F) := eq_X_mul_shift_add_const F
    conv_lhs => rw [he]
    rw [subst_add hs,subst_mul hs,subst_X hs,subst_C,add_mul,map_add]
    change coeff (n+1) _ + coeff (n+1) (C (constantCoeff F) * _) = _
    rw [coeff_C_mul,const_residue W U hu n,mul_zero,add_zero]
    have hr : X * W * T.subst (X*W) * (derivative (X*W) * U^(n+1+1)) =
        X * (T.subst (X*W) * (derivative (X*W) * U^(n+1))) := by
      rw [pow_succ _ (n+1)]
      linear_combination X * T.subst (X*W) * derivative (X*W) * U^(n+1) * hu
    rw [hr,coeff_succ_X_mul,ih]
    exact coeff_mk _ _

#print axioms change_variable

/-- Lagrange inversion with strictly positive indices. D is the unit multiplying
the input coordinate, Z is its reciprocal. -/
theorem lagrange (G D Z : A⟦X⟧) (hg : constantCoeff G=0)
    (hi : (X * D).subst G = X) (hz : Z*D=1) (n r : ℕ) (hr : r ≤ n) :
    ((n+1:ℕ):A) * coeff (n+1) (G^(r+1)) =
      ((r+1:ℕ):A) * coeff (n-r) (Z^(n+1)) := by
  obtain ⟨W,rfl⟩ := X_dvd_iff.mpr hg
  let G := X*W
  have hs := HasSubst.of_constantCoeff_zero' hg
  let U := D.subst G
  rw [subst_mul hs, subst_X hs,mul_assoc] at hi
  have hwu : W*U=1 := mul_left_cancel₀ X_ne_zero (hi.trans (mul_one X).symm)
  have hzu : Z.subst G * U = 1 := by
    unfold U
    rw [← subst_mul hs,hz]
    rw [← coe_substAlgHom hs,map_one]
  have hv := change_variable W U hwu n (X^r * Z^(n+1))
  rw [subst_mul hs,subst_pow hs,subst_X hs,subst_pow hs] at hv
  have he : G^r * (Z.subst G)^(n+1) * (derivative G * U^(n+1)) =
      G^r * derivative G := by
    calc
      _ = G^r * derivative G * (Z.subst G * U)^(n+1) := by rw [mul_pow]; ring
      _ = _ := by rw [hzu,one_pow,mul_one]
  change coeff n (G^r * (Z.subst G)^(n+1) * (derivative G * U^(n+1))) = _ at hv
  rw [he,coeff_X_pow_mul',ite_eq_left hr] at hv
  have hp := coeff_derivative (G^(r+1)) n
  rw [derivative_pow,Nat.add_sub_cancel,mul_assoc,coeff_natCast_mul,hv] at hp
  rw [Nat.cast_succ, Nat.cast_succ,mul_comm _ (coeff (n+1) _)]
  simpa only [Nat.cast_succ] using hp.symm

#print axioms lagrange

section Binomial
omit [IsDomain A] [CharZero A]

noncomputable def bin (m : ℕ) : A⟦X⟧ :=
  PowerSeries.mk fun k => (-1:A)^k * ((m+k).choose k : A)

lemma bin_step (m : ℕ) : (1+X) * (bin (m+1) : A⟦X⟧) = bin m := by
  apply PowerSeries.ext
  intro k
  rw [add_mul,one_mul,map_add]
  cases k with
  | zero => simp [bin]
  | succ k =>
    rw [coeff_succ_X_mul]
    unfold bin
    rw [coeff_mk,coeff_mk,coeff_mk,show m+1+k=m+(k+1) by omega,
        show m+1+(k+1) = m+(k+1)+1 by omega, Nat.choose_succ_succ, Nat.cast_add,pow_succ]
    ring

lemma bin_first : (1+X) * (bin 0 : A⟦X⟧) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [add_mul,one_mul,map_add]
  cases k with
  | zero => simp [bin]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_one]
    simp [bin,pow_succ]

lemma bin_pow (m : ℕ) : (1+X)^(m+1) * (bin m : A⟦X⟧) = 1 := by
  induction m with
  | zero => rw [pow_one,bin_first]
  | succ m ih => rw [pow_succ,mul_assoc,bin_step,ih]

lemma inverse_bin (V Z : A⟦X⟧) (hv : constantCoeff V = 0) (hz : Z*(1+V)=1)
    (m : ℕ) : (bin m : A⟦X⟧).subst V = Z^(m+1) := by
  have hs := HasSubst.of_constantCoeff_zero' hv
  have h := congrArg (PowerSeries.substAlgHom (R:=A) hs) (bin_pow (A:=A) m)
  rw [map_mul,map_pow,map_add,map_one,coe_substAlgHom] at h
  change (1 + (X : A⟦X⟧).subst V)^(m+1) * (bin m : A⟦X⟧).subst V = 1 at h
  rw [subst_X hs] at h
  calc
    _ = (Z * (1+V))^(m+1) * (bin m : A⟦X⟧).subst V := by rw [hz,one_pow,one_mul]
    _ = _ := by rw [mul_pow,mul_assoc,h,mul_one]

lemma subst_coeff (F V : A⟦X⟧) (hv : constantCoeff V=0) (n : ℕ) :
    coeff n (F.subst V) = ∑ j ∈ range (n+1), coeff j F * coeff n (V^j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hv)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change j ∈ range (n+1)
  apply mem_range.mpr
  by_contra hn
  obtain ⟨W,hw⟩ := X_dvd_iff.mpr hv
  apply hj
  change coeff j F * coeff n (V^j) = 0
  rw [hw,mul_pow,coeff_X_pow_mul',ite_eq_right (by omega : ¬ j ≤ n),mul_zero]

noncomputable def expansion (V : A⟦X⟧) (m n : ℕ) :=
  ∑ k ∈ Icc 1 n, (-1:A)^k * ((m+k-1).choose k : A) * coeff n (V^k)

lemma inverse_coeff (V Z : A⟦X⟧) (hv : constantCoeff V = 0) (hz : Z*(1+V)=1)
    (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    coeff n (Z^m) = expansion V m n := by
  obtain _ | m := m
  · omega
  rw [← inverse_bin V Z hv hz,subst_coeff _ _ hv]
  unfold expansion
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ n+1 by omega)]
  have h0 : coeff n (1:A⟦X⟧) = 0 := by rw [coeff_one,ite_eq_right hn.ne']
  rw [sum_range_one,pow_zero,h0,mul_zero,zero_add]
  have he : Ico 1 (n+1) = Icc 1 n := by ext i; simp
  rw [he]
  apply sum_congr rfl
  intro k _
  unfold bin
  rw [coeff_mk,show m+1+k-1=m+k by omega]

end Binomial

#print axioms inverse_coeff

/-- Folded coefficients in u=t². -/
noncomputable def compress (F : A⟦X⟧) : A⟦X⟧ := PowerSeries.mk (fun m => coeff (2*m) F)
noncomputable def pairSum (G : A⟦X⟧) := compress (G + rescale (-1:A) G)
noncomputable def pairProd (G : A⟦X⟧) := compress (G * rescale (-1:A) G)

omit [IsDomain A] [CharZero A] in
lemma comp (F : A⟦X⟧) (n : ℕ) : coeff n (compress F) = coeff (2*n) F := coeff_mk _ _

omit [IsDomain A] [CharZero A] in
lemma pairCoeff (G : A⟦X⟧) (m : ℕ) :
    coeff m (pairSum G) = 2 * coeff (2*m) G := by
  unfold pairSum
  rw [comp,map_add,coeff_rescale,pow_mul,show (-1:A)^2 = 1 by ring,one_pow,one_mul,two_mul (coeff _ G)]

omit [IsDomain A] [CharZero A] in
lemma lift_pair (G : A⟦X⟧) :
    (pairSum G).subst (X^2 : A⟦X⟧) = G + rescale (-1:A) G := by
  apply PowerSeries.ext
  intro n
  rw [coeff_subst_X_pow (by decide : 2 ≠ 0),map_add,coeff_rescale]
  split
  · rename_i hd
    rw [pairCoeff,Nat.mul_div_cancel' hd]
    obtain ⟨k,rfl⟩ := hd
    rw [pow_mul,show (-1:A)^2 = 1 by ring,one_pow,one_mul,two_mul,Algebra.algebraMap_self_apply]
  · rename_i hd
    obtain ⟨k,rfl⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
    rw [pow_succ,pow_mul,show (-1:A)^2 = 1 by ring,one_pow,one_mul]
    ring

omit [IsDomain A] [CharZero A] in
lemma trace_product (G : A⟦X⟧) (m : ℕ) :
    2 * coeff m (pairProd G) =
      coeff m (pairSum G * pairSum G) - coeff m (pairSum (G^2)) := by
  have hs := HasSubst.X_pow (R:=A) (by decide : 2 ≠ 0)
  have ht : coeff (2*m) ((pairSum G * pairSum G).subst (X^2:A⟦X⟧)) =
      coeff m (pairSum G * pairSum G) := by
    rw [coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),Algebra.algebraMap_self_apply]
  rw [← ht,subst_mul hs,lift_pair]
  unfold pairProd pairSum
  rw [comp,comp,map_pow,← map_sub,two_mul,← map_add]
  congr 1
  ring

lemma lagrange_square (V G D Z : A⟦X⟧) (hv : constantCoeff V=0)
    (hg : constantCoeff G=0) (hi : (X*D).subst G = X)
    (hz : Z*D=1) (hd : D^2=1+V)
    (m : ℕ) (hm : 0 < m) (r : ℕ) (hr : r+1 < 2*m) :
    (m:A) * (2 * coeff (2*m) (G^(r+1))) =
      ((r+1:ℕ):A) * expansion V m (2*m-1-r) := by
  have ht := lagrange G D Z hg hi hz (2*m-1) r (by omega)
  have hi' : Z^2*(1+V)=1 := by rw [← hd,← mul_pow,hz,one_pow]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m),pow_mul Z 2 m,
    inverse_coeff V _ hv hi' m _ hm (by omega),Nat.cast_mul,Nat.cast_ofNat] at ht
  rw [← ht]; ring

#print axioms trace_product
#print axioms lagrange_square


lemma inverse_unit (P : A⟦X⟧) (h0 : constantCoeff P=0) (h1 : coeff 1 P=1) :
    ∃ G : A⟦X⟧, constantCoeff G=0 ∧ coeff 1 G=1 ∧ P.subst G=X ∧ G.subst P=X := by
  have hu : IsUnit (coeff 1 P) := h1.symm ▸ isUnit_one
  have hh : hu.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec,Units.val_one,h1]
  have he := coeff_one_substInvOfIsUnit P hu
  rw [hh,inv_one,Units.val_one] at he
  exact ⟨_,constantCoeff_substInvOfIsUnit P hu,he,
    subst_substInvOfIsUnit_right P h0 hu,subst_substInvOfIsUnit_left P h0 hu⟩

/-- The two formal inverse maps exist over any domain in which 2 is a unit.
The two equations with X are genuine two-sided substitution identities. -/
theorem inverse_exists (V : A⟦X⟧) (hv : constantCoeff V = 0)
    (Z : A⟦X⟧) (hz0 : coeff 0 Z = 1) (hz : (1+V)*(Z*Z)=1) :
    ∃ D G : A⟦X⟧, constantCoeff D=1 ∧ D^2=1+V ∧ Z*D=1 ∧
      constantCoeff G=0 ∧ coeff 1 G=1 ∧ (X*D).subst G=X ∧ G.subst (X*D)=X := by
  let D := (1+V)*Z
  have hd0 : constantCoeff D=1 := by
    rw [coeff_zero_eq_constantCoeff] at hz0
    simp [D,hv,hz0]
  have hd : D^2=1+V := by
    unfold D
    linear_combination (1+V)*hz
  have hi : Z*D=1 := by
    unfold D
    linear_combination hz
  have h0 : constantCoeff (X*D) = 0 := by simp
  have h1 : coeff 1 (X*D) = 1 := by rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff,hd0]
  obtain ⟨G,hg⟩ := inverse_unit (X*D) h0 h1
  exact ⟨D,G,hd0,hd,hi,hg⟩

lemma trace_first (G : A⟦X⟧) (hg : constantCoeff G = 0) (hg1 : coeff 1 G = 1) :
    coeff 1 (pairSum (G^2)) = 2 := by
  rw [pairCoeff,pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i G * coeff j G)]
  norm_num [sum_range_succ,hg1,coeff_zero_eq_constantCoeff,hg]

#print axioms inverse_exists
#print axioms trace_first
end OrbTowers30.Inversion

