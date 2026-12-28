import LiuOneWeight
import OrbSingle

/-! One positive linear combination for an arbitrary embedded field.
The numerator agrees with LiuOneWeight on a Galois field away from
ramification. We count fixing elements even for a nonnormal subfield. -/
noncomputable section
namespace PrimeOrb.Embedded
open Filter Real FieldTarget NumberField
open FieldTarget.PrimePairs FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    (i : k →+* K) {t : ℝ}

def normal (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] (t : ℝ) : ℝ :=
  (Module.finrank ℚ K : ℝ) * (1 - t / (Module.finrank ℚ k:ℝ))

def coefficient (t : ℝ) (g : Gal(K/ℚ)) : ℝ :=
  (1 - t * (if ∀ x, g (i x) = i x then 1 else 0)) / normal k K t

theorem normal_pos (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    (ht : 0 ≤ t) (hu : t < 1) : 0 < normal k K t := by
  have hk : (1:ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := k)
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (sub_pos.mpr ((div_le_self ht hk).trans_lt hu))

theorem coefficient_pos (ht : 0 ≤ t) (hu : t < 1) (g : Gal(K/ℚ)) :
    0 < coefficient i t g := by
  refine div_pos ?_ (normal_pos k K ht hu)
  split <;> simp [hu]

variable [IsGalois ℚ K] [Fintype Gal(K/ℚ)]

theorem mass_one (ht : 0 ≤ t) (hu : t < 1) : ∑ g, coefficient i t g = 1 := by
  let : Fintype (Layer i) := Fintype.ofFinite _
  let S := Finset.univ.filter (fun g : Gal(K/ℚ) => ∀ x, g (i x) = i x)
  have hS : (∑ g : Gal(K/ℚ), if ∀ x, g (i x) = i x then (1:ℝ) else 0) =
      1 + (Fintype.card (Layer i):ℝ) := by
    have sub : (∑ _g ∈ S.erase 1, (1:ℝ)) = ∑ _g : Layer i, (1:ℝ) :=
      Finset.sum_subtype (p := fun g => (∀ x, g (i x) = i x) ∧ g ≠ 1)
        (S.erase 1) (by simp [S,and_comm]) (fun _ => (1:ℝ))
    rw [← Finset.sum_filter,← Finset.add_sum_erase S _ (show (1 : Gal(K/ℚ)) ∈ S by simp [S]),
      sub,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hd : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  simp only [coefficient,←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,hS,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hd]
  rw [div_eq_one_iff_eq (normal_pos k K ht hu).ne',normal]
  have rank : (Module.finrank ℚ k:ℝ) * ((Fintype.card (Layer i):ℝ)+1) =
      (Module.finrank ℚ K:ℝ) := by exact_mod_cast AxisLayer.degree i
  have hk : (Module.finrank ℚ k:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [← rank]
  field_simp
  ring

def weight (t : ℝ) (p : Nat.Primes) : ℝ :=
  ∑ g, coefficient i t g * primeWeight g p

def residue (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    (t : ℝ) (f F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((t:ℂ) * orderPerDegree k f z - orderPerDegree ℚ F z) / (normal k K t:ℂ)

variable {f F : ℂ → ℂ}

theorem analytic (ht : 0 ≤ t) (hu : t < 1)
    (hf : IsContinuation k f) (hF : IsContinuation ℚ F) :
    PrimeAnalytic (weight i t) (residue k K t f F) (Module.finrank ℚ K) := by
  have hn : (normal k K t:ℂ) ≠ 0 := by exact_mod_cast (normal_pos k K ht hu).ne'
  constructor
  · have a := OrbitAnalyticTurn.fixed i hf
    have b := OrbitAnalyticTurn.fixed (algebraMap ℚ K) hF
    have h := (b.add (a.mul (-(t:ℂ)))).mul (normal k K t:ℂ)⁻¹
    have e : (fun z => (normal k K t:ℂ)⁻¹ *
        (-orderPerDegree ℚ F z + -(t:ℂ) * -orderPerDegree k f z)) =
        residue k K t f F := by
      funext z
      unfold residue
      ring
    rw [e] at h
    apply h.congr_cofinite
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [weight,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [ite_eq_left (show ∀ x, g (algebraMap ℚ K x) = algebraMap ℚ K x from g.commutes)]
    by_cases hg : ∀ x, g (i x) = i x <;> simp [coefficient,hg]
    ring
  · intro z hz
    have a := OrbitAnalyticTurn.boundary hf z hz
    have b := OrbitAnalyticTurn.boundary hF z hz
    rw [residue,div_eq_iff hn]
    by_cases e : z = 1
    · rw [ite_eq_left e] at a b ⊢
      rw [neg_eq_iff_eq_neg.mp a,neg_eq_iff_eq_neg.mp b,normal]
      simp only [Module.finrank_self,Nat.cast_one,Complex.ofReal_mul,Complex.ofReal_sub,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
      have hd : (Module.finrank ℚ K:ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
      rw [←mul_assoc,div_mul_cancel₀ _ hd]
      ring
    · rw [ite_eq_right e] at a b ⊢
      rw [neg_eq_zero.mp a,neg_eq_zero.mp b]
      ring
  · intro p
    exact Finset.sum_nonneg (fun g _ => mul_nonneg (coefficient_pos i ht hu g).le
      (primeWeight_nonneg _ _))
  · intro p
    calc
      _ ≤ ∑ g, coefficient i t g * (log p.val / p.val) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (primeWeight_le _ _)
          (coefficient_pos i ht hu g).le
      _ = _ := by rw [← Finset.sum_mul,mass_one i ht hu,one_mul]

theorem sign (K : Type) [Field K] [NumberField K] (ht : 0 ≤ t) (hu : t < 1)
    (hf : IsContinuation k f) (hF : IsContinuation ℚ F)
    (x : ℝ) (hx : 1/2 < x) (hy : x < 1) :
    0 ≤ (residue k K t f F x).re := by
  have hn : (x : ℂ) ≠ 1 := by exact_mod_cast hy.ne
  have h : meromorphicZeta F x ≠ 0 := by
    rw [hF.meromorphicZeta_eq_riemannZeta hn]
    exact CylinderDyadic.real_nonzero (by linarith : 0 < x) hy
  have he : orderPerDegree ℚ F x = 0 := by
    simp [orderPerDegree,WithTop.untop₀_eq_zero,hF.order_ne_top,
      (hF.meromorphicNFAt _).meromorphicOrderAt_eq_zero_iff,h]
  rw [residue,he,sub_zero,Complex.div_ofReal_re,Complex.re_ofReal_mul]
  exact div_nonneg (mul_nonneg ht (order_nonneg hf hy)) (normal_pos k K ht hu).le

theorem detect (K : Type) [Field K] [NumberField K] (ht : 0 ≤ t) (hu : t < 1)
    (hi : Irrational t) {z : ℂ} (hf : IsContinuation k f) (hz : f z = 0) (F : ℂ → ℂ) :
    residue k K t f F z ≠ 0 := by
  apply div_ne_zero _ (by exact_mod_cast (normal_pos k K ht hu).ne' : (normal k K t:ℂ) ≠ 0)
  intro he
  have hx := sub_eq_zero.mp he
  have hne := order_detects hf hz
  let m := (meromorphicOrderAt (meromorphicZeta f) z).untop₀
  let n := (meromorphicOrderAt (meromorphicZeta F) z).untop₀
  have eq : (t : ℂ) = ((n:ℂ) * (Module.finrank ℚ k : ℂ)) / (m : ℂ) := by
    rw [← eq_div_iff hne] at hx
    rw [hx, orderPerDegree,orderPerDegree,Module.finrank_self,Nat.cast_one,div_one,div_div_eq_mul_div]
  apply hi.ne_rational (n * (Module.finrank ℚ k : ℤ)) m
  apply Complex.ofReal_injective
  push_cast
  exact eq

theorem field (ht : 0 ≤ t) (hu : t < 1) (hi : Irrational t)
    (test : LiuLayer.BandCap (weight i t) (Module.finrank ℚ K)) :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH k := by
  apply RelativeERH.from_right
  intro f hf z hl hz zero
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  have h := analytic i ht hu hf hF
  exact detect K ht hu hi hf zero F
    (LiuLayer.vanish h (sign K ht hu hf hF) (LiuLayer.smooth_of_band h test) hl hz)

theorem one (test : Single.Quiet (Module.finrank ℚ K) (weight i LiuOneWeight.θ)) :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH k :=
  field i LiuOneWeight.range.1.le (LiuOneWeight.range.2.trans_lt (by norm_num))
    LiuOneWeight.irrational (Single.to_band test)

#print axioms coefficient_pos
#print axioms mass_one
#print axioms analytic
#print axioms sign
#print axioms detect
#print axioms field
#print axioms one
end PrimeOrb.Embedded
