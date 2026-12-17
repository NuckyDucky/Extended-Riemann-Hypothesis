import SquareSpectralEntries
import SquareSecondEndpoint

/-! The companion formula for the second carry endpoint.  The indexing is
    by zeros in the squared coordinate, with their analytic multiplicities. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.SpectralReview
open Finset Matrix NumberField EndpointReview
open DedekindZetaZeroFree.AbelianQuotient
open PrimeHorn.InnerPaint.Opening

variable (K : Type) [Field K] [NumberField K]

theorem gamma_normalization (s : ℂ) :
    zetaGammaFactor K s =
      ((|NumberField.discr K| : ℤ) : ℂ) ^ (s/2) *
        (((Real.pi:ℂ)^(-s/2))*Complex.Gamma (s/2)) ^ InfinitePlace.nrRealPlaces K *
        (2*(2*(Real.pi:ℂ))^(-s)*Complex.Gamma s) ^ InfinitePlace.nrComplexPlaces K := rfl

def freshTerm (m : ℕ) (x : ℂ) : ℂ :=
  -x * (1/4-x)^2 / (9/4-x)^(m+4)

theorem in_original_coordinate (m : ℕ) (s : ℂ) :
    freshTerm m ((s-1/2)^2) =
      -(s-1/2)^2 * s^2 * (1-s)^2 / (9/4-(s-1/2)^2)^(m+4) := by
  unfold freshTerm
  congr 1
  ring

theorem fresh_node (m : ℕ) (i : Copies K) :
    freshTerm m i.1 =
      weight (9/4) (q K i) * q K i ^ m * (1-2*q K i)^2 := by
  have hx : (9/4:ℂ) - i.1 ≠ 0 := by
    have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
    push_cast at hn
    exact sub_ne_zero.mpr (fun e => hn (e.symm ▸ is_root K i))
  have hh (y : ℂ) (hy : y ≠ 0) : -(9/4-y) * (y-2)^2/y^(m+4) =
      (y⁻¹ - 9/4 * (y⁻¹)^2) * (y⁻¹)^m * (1-2*y⁻¹)^2 := by
    simp only [pow_succ,inv_pow]
    field_simp
    ring
  have ht := hh (9/4-i.1) hx
  rw [show (9/4:ℂ)-(9/4-i.1)=i.1 by ring, show (9/4:ℂ)-i.1-2=1/4-i.1 by ring] at ht
  simpa only [freshTerm,weight,q,node,Complex.ofReal_div,Complex.ofReal_ofNat] using ht

def difference (m : ℕ) :=
  (arithmetic K m).re - (25/4:ℝ) * (arithmetic K (m+1)).re +
    13 * (arithmetic K (m+2)).re - 9 * (arithmetic K (m+3)).re

theorem fresh_series (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    HasSum (fun i : Copies K => (freshTerm m i.1 * read N p (q K i)^2).re)
      (Q (9/4) (arithmetic K) N p m - 4 * Q (9/4) (arithmetic K) N p (m+1) +
        4 * Q (9/4) (arithmetic K) N p (m+2)) := by
  have pole : Q (9/4) (arithmetic K) N p m - 4 * Q (9/4) (arithmetic K) N p (m+1) +
        4 * Q (9/4) (arithmetic K) N p (m+2) =
      Q (9/4) (atTwo K) N p m - 4 * Q (9/4) (atTwo K) N p (m+1) +
        4 * Q (9/4) (atTwo K) N p (m+2) := by
    rw [adjustment,adjustment,adjustment]
    simp only [pow_succ]
    ring
  rw [pole]
  have hs := Complex.hasSum_re (((block_series K N p m).sub
    ((block_series K N p (m+1)).mul_left ((4:ℝ):ℂ))).add
    ((block_series K N p (m+2)).mul_left ((4:ℝ):ℂ)))
  rw [Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hs
  refine hs.congr_fun fun i => ?_
  apply congrArg Complex.re
  rw [fresh_node]
  push_cast
  ring

theorem fresh_coefficient (m : ℕ) :
    HasSum (fun i : Copies K => (freshTerm m i.1).re) (difference K m) := by
  have h := fresh_series K 1 (fun _ => 1) m
  simp only [read,Finset.range_one,Finset.sum_singleton,Complex.ofReal_one,
    pow_zero, one_mul, one_pow, mul_one] at h
  convert h using 1
  simp [Q_real,difference]
  ring

theorem fresh_polynomial (N : ℕ) (p : ℕ → ℝ) :
    HasSum (fun i : Copies K => (freshTerm 0 i.1 * read N p (q K i)^2).re)
      (form (Carry.coeffForm (9/4) (arithmetic K) N 0) (Carry.freshStep p)) := by
  rw [fresh_value]
  exact fresh_series K N p 0

theorem center_vanishes (m : ℕ) : freshTerm m 0 = 0 := by simp [freshTerm]

theorem fresh_on_line (m : ℕ) (γ : ℝ) :
    (freshTerm m (-(γ:ℂ)^2)).re = γ^2 * (1/4+γ^2)^2 / (9/4+γ^2)^(m+4) := by
  have e : freshTerm m (-(γ:ℂ)^2) = ((γ^2 * (1/4+γ^2)^2 / (9/4+γ^2)^(m+4) : ℝ):ℂ) := by
    rw [freshTerm,neg_neg,sub_neg_eq_add,sub_neg_eq_add]
    push_cast
    rfl
  rw [e,Complex.ofReal_re]

theorem toy_values :
    (1/2:ℝ)^0/16 + (term 0 (-1)).re = 1/16 + 16/169 ∧
    (freshTerm 0 (-1)).re = 400/28561 := by
  have h := on_line 0 1
  have k := fresh_on_line 0 1
  norm_num at h k
  rw [h,k]
  norm_num

open ArtinPrimitiveRootsConjecture

def freshMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => difference K (i.val+j.val)

theorem fresh_form (N : ℕ) (p : ℕ → ℝ) :
    form (Carry.coeffForm (9/4) (arithmetic K) N 0) (Carry.freshStep p) =
       (fun i : Fin N => p i.val) ⬝ᵥ (freshMatrix K N *ᵥ (fun i : Fin N => p i.val)) := by
  rw [fresh_value,Q_real,Q_real,Q_real]
  simp only [← Fin.sum_univ_eq_sum_range, Matrix.mulVec, dotProduct, Finset.mul_sum,
    freshMatrix, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [difference,Nat.zero_add,show 1+i.val+j.val=i.val+j.val+1 by omega,
    show 2+i.val+j.val=i.val+j.val+2 by omega]
  ring

theorem second_iff_psd : Second K ↔ ∀ n, (freshMatrix K n).PosSemidef := by
  rw [second_iff_fresh]
  constructor
  · intro h N
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr ?_,?_⟩
    · ext i j
      simp [freshMatrix,add_comm]
    intro x
    let p := fun i : ℕ => if hi : i < N then x ⟨i,hi⟩ else 0
    have H := h N p
    rw [fresh_form] at H
    simpa [p,star_trivial] using H
  · intro h N p
    rw [fresh_form]
    simpa only [star_trivial] using (h N).dotProduct_mulVec_nonneg (fun i : Fin N => p i.val)

theorem field_iff_psd : DedekindZetaRH K ↔ ∀ n, (freshMatrix K n).PosSemidef :=
  (field_iff_second K).trans (second_iff_psd K)

theorem statement_iff_psd : ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L] (n : ℕ), (freshMatrix L n).PosSemidef :=
  ⟨fun h L _ _ => (field_iff_psd L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_psd L).mpr (h L))⟩

open Filter Topology

/-- A single reflected pair at height one, evaluated through the same
coefficient definition used for the field. -/
def model (x : ℂ) := (x+1)/(x-1/4)

theorem model_coeff (n : ℕ) :
    sequence model (9/4) n = (((1/(13/4)^(n+1) - 1/2^(n+1)) : ℝ) : ℂ) := by
  apply (Newton.from_series (L := slope model (9/4))
    (c := fun k => (((1/(13/4)^(k+1) - 1/2^(k+1)) : ℝ) : ℂ)) ?_).2
  have ha := Newton.geom (by norm_num : (0:ℝ) < 13/4) 1
  have hb := Newton.geom (by norm_num : (0:ℝ) < 2) 1
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, 13/4-z ≠ 0 ∧ 2-z ≠ 0 := by
    exact ((continuous_const.sub continuous_id).continuousAt.eventually_ne
      (by norm_num : (13/4:ℂ)-0 ≠ 0)).and ((continuous_const.sub continuous_id).continuousAt.eventually_ne
      (by norm_num : (2:ℂ)-0 ≠ 0))
  filter_upwards [ha,hb,hnear] with z h k hn
  have H : slope model (9/4) z = 1/(13/4-z)-1/(2-z) := by
    have u := (hasDerivAt_id' ((9/4:ℂ)-z)).add_const (1:ℂ)
    have v := (hasDerivAt_id' ((9/4:ℂ)-z)).sub_const (1/4:ℂ)
    have e : (9/4:ℂ)-z+1 = 13/4-z := by ring
    have g : (9/4:ℂ)-z-1/4 = 2-z := by ring
    have he := e.symm ▸ hn.1
    have hg := g.symm ▸ hn.2
    rw [slope]
    push_cast
    change logDeriv ((fun x : ℂ => x+1) / (fun x : ℂ => x-1/4)) _ = _
    rw [logDeriv_div (f:=fun x : ℂ => x+1) (g:=fun x : ℂ => x-1/4) (9/4-z)
        he hg u.differentiableAt v.differentiableAt,
      logDeriv_apply,logDeriv_apply,u.deriv,v.deriv]
    simp only [e,g]
  rw [H]
  have hh := h.sub k
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] at hh
  simpa only [Complex.ofReal_sub,Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_one,sub_mul] using hh

theorem model_values :
    let c := fun j => (sequence model (9/4) j).re
    c 0 - 9/4*c 1 = 1/16 + 16/169 ∧
    c 0 - 25/4*c 1 + 13*c 2 - 9*c 3 = 400/28561 := by
  norm_num [model_coeff]
#print axioms model_values

#print axioms second_iff_psd
#print axioms statement_iff_psd
#print axioms gamma_normalization
#print axioms fresh_coefficient
#print axioms fresh_polynomial
#print axioms toy_values
end FieldTarget.NewtonReview.SquareTest.SpectralReview
end
