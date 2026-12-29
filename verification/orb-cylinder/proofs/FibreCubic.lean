import LiuOpposite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A cubic witness for orbit recovery after removing all fibre means. -/
noncomputable section
namespace FieldTarget.FibreCubic
open Finset

variable {ι κ : Type*} {u : ℝ}

/-- Sharp skewness bound, using the actual peak rather than a norm bound. -/
theorem skew (s : Finset ι) (f : ι → ℝ) (hu : 1 < u)
    (hc : (s.card : ℝ) = u + 1) (hz : ∑ i ∈ s, f i = 0)
    (p : ι) (hp : p ∈ s) (hm : ∀ i ∈ s, f i ≤ f p) :
    u * (∑ i ∈ s, f i ^ 3) ≤ (u - 1) * f p * ∑ i ∈ s, f i ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hp0 : 0 ≤ f p := by
    have h := sum_le_sum hm
    rw [hz, sum_const, nsmul_eq_mul, hc] at h
    exact nonneg_of_mul_nonneg_right h (by linarith)
  have hsq := single_le_sum (f := fun i => (u * f i + f p)^2)
    (fun _ _ => sq_nonneg _) hp
  have expand (x : ℝ) : (u * x + f p)^2 =
      u^2 * x^2 + (2*u*f p)*x + (f p)^2 := by ring
  simp_rw [expand] at hsq
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hz, sum_const,
    nsmul_eq_mul, hc] at hsq
  have hb : (u+1)*(f p)^2 ≤ u * ∑ i ∈ s, f i^2 := by
    apply le_of_mul_le_mul_left _ hu0
    linarith
  have hcube := sum_nonneg (s := s) (f := fun i => (f p - f i) * (u * f i + f p)^2)
    (fun i hi => mul_nonneg (sub_nonneg.mpr (hm i hi)) (sq_nonneg _))
  have expand3 (x : ℝ) : (f p - x) * (u * x + f p)^2 =
      (f p)^3 + ((2*u-1)*(f p)^2)*x + ((u^2-2*u)*f p)*x^2 - u^2*x^3 := by ring
  simp_rw [expand3] at hcube
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hz, sum_const, nsmul_eq_mul, hc] at hcube
  apply le_of_mul_le_mul_left _ hu0
  linarith [mul_le_mul_of_nonneg_left hb hp0]

variable [Fintype ι] [DecidableEq κ] (k : ι → κ)
def fibre (p : ι) := univ.filter (fun i => k i = k p)
def Uniform (u : ℝ) := ∀ p, ((fibre k p).card : ℝ) = u + 1
def Centred (z : ι → ℝ) := ∀ p, ∑ i ∈ fibre k p, z i = 0

theorem global_skew (hu : 1 < u) (hc : Uniform k u) {z : ι → ℝ} (hz : Centred k z)
    (p : ι) (hm : ∀ i, z i ≤ z p) :
    u * (∑ i, z i ^ 3) ≤ (u - 1) * z p * ∑ i, z i ^ 2 := by
  have maps : ∀ i ∈ (univ : Finset ι), k i ∈ univ.image k :=
    fun i hi => mem_image_of_mem k hi
  rw [← sum_fiberwise_of_maps_to maps (fun i => z i ^ 3),
      ← sum_fiberwise_of_maps_to maps (fun i => z i ^ 2), mul_sum, mul_sum]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  obtain ⟨q, hq, hmax⟩ := exists_max_image (fibre k a) z
    ⟨a, by simp [fibre]⟩
  refine (skew (fibre k a) z hu (hc a) (hz a) q hq hmax).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm q) (by linarith)) (sum_nonneg fun _ _ => sq_nonneg _)

variable [DecidableEq ι]
def spike (u : ℝ) (p i : ι) : ℝ :=
  (if i = p then u+1 else 0) - (if k i = k p then 1 else 0)

theorem pairing (p : ι) {f : ι → ℝ} (hf : Centred k f) :
    ∑ i, f i * spike k u p i = (u+1) * f p := by
  simp only [spike, mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true, ← sum_filter]
  rw [show ∑ i ∈ univ.filter (fun i => k i = k p), f i = 0 from hf p]
  ring

theorem spike_centred (hc : Uniform k u) (p : ι) : Centred k (spike k u p) := by
  intro q
  rw [show (∑ i ∈ fibre k q, spike k u p i) = _ from
    sum_sub_distrib (s := fibre k q) (f := fun i => if i = p then u+1 else 0)
      (g := fun i => if k i = k p then (1 : ℝ) else 0)]
  rw [sum_ite_eq', show (∑ i ∈ fibre k q, if k i = k p then (1:ℝ) else 0) =
    ∑ _i ∈ fibre k q, if k q = k p then (1:ℝ) else 0 from
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]]
  rw [sum_const, nsmul_eq_mul, hc]
  by_cases h : k q = k p <;> simp [fibre, h, eq_comm]

theorem distance (hc : Uniform k u) (p : ι) {z : ι → ℝ} (hz : Centred k z) :
    ∑ i, (z i - spike k u p i)^2 =
      (∑ i, z i^2) + u*(u+1) - 2*(u+1)*z p := by
  have hh := pairing k (u := u) p (spike_centred k hc p)
  simp only [← sq, spike, ite_true] at hh
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [pairing k p hz]
  simp only [spike]
  linarith

/-- A one-sided robust inverse, sharp uniformly over the number of fibres. -/
theorem stability [Nonempty ι] (hu : 1 < u) (hc : Uniform k u)
    {z : ι → ℝ} (hz : Centred k z) (he : (∑ i, z i^2) ≤ u*(u+1)) :
    ∃ p, (u-1) * (∑ i, (z i - spike k u p i)^2) ≤
      2 * ((u-1)*u*(u+1) - ∑ i, z i^3) := by
  obtain ⟨p, _, hm⟩ := exists_max_image univ z univ_nonempty
  have h := global_skew k hu hc hz p (fun i => hm i (mem_univ i))
  have hp : 0 ≤ z p := by
    have hsum : (∑ i ∈ fibre k p, z i) ≤ ∑ _i ∈ fibre k p, z p :=
      sum_le_sum fun i _ => hm i (mem_univ i)
    rw [hz p, sum_const, nsmul_eq_mul, hc p] at hsum
    exact nonneg_of_mul_nonneg_right hsum (by linarith)
  have hu' : 0 < u := by linarith
  have hl : (∑ i, z i^3) ≤ (u-1)*(u+1)*z p := by
    apply le_of_mul_le_mul_left _ hu'
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (u-1) * z p by
      exact mul_nonneg (by linarith) hp)]
  refine ⟨p, ?_⟩
  rw [distance k hc p hz]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ u-1 by linarith)]

theorem rigidity [Nonempty ι] (hu : 1 < u) (hc : Uniform k u)
    {z : ι → ℝ} (hz : Centred k z) (he : (∑ i, z i^2) ≤ u*(u+1))
    (ht : (u-1)*u*(u+1) ≤ ∑ i, z i^3) : ∃ p, z = spike k u p := by
  obtain ⟨p, hp⟩ := stability k hu hc hz he
  have h : (∑ i, (z i - spike k u p i)^2) ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < u-1 by linarith)
    linarith
  refine ⟨p, funext fun i => ?_⟩
  have hi := single_le_sum (f := fun j => (z j - spike k u p j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans h) (sq_nonneg _)))

section Family
variable {α : Type*} [Fintype α]

def mix (A : α → ι → ℝ) (w : α → ℝ) (i : ι) : ℝ := ∑ a, w a * A a i
def gram (A : α → ι → ℝ) (a b : α) := ∑ i, A a i * A b i

omit [DecidableEq ι] in
theorem mix_pair (A : α → ι → ℝ) (w : α → ℝ) (a : α) :
    ∑ i, A a i * mix A w i = ∑ b, w b * gram A a b := by
  simp only [mix, gram, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
theorem mix_centred {A : α → ι → ℝ} (h : ∀ a, Centred k (A a)) (w : α → ℝ) :
    Centred k (mix A w) := by
  intro p
  unfold mix
  rw [sum_comm]
  exact sum_eq_zero fun a _ => by rw [← mul_sum, h a p, mul_zero]

/-- Arbitrary row families. An upper bound on one weighted Gram entry and a
lower bound on one cubic contraction expose an actual column. -/
theorem expose [Nonempty ι] (hu : 1 < u) (hc : Uniform k u)
    {A : α → ι → ℝ} (hA : ∀ a, Centred k (A a)) (w : α → ℝ)
    (he : (∑ i, mix A w i ^ 2) ≤ u*(u+1))
    (ht : (u-1)*u*(u+1) ≤ ∑ i, mix A w i ^ 3) :
    ∃ p, ∀ a, (u+1) * A a p = ∑ b, w b * gram A a b := by
  obtain ⟨p, hp⟩ := rigidity k hu hc (mix_centred k hA w) he ht
  refine ⟨p, fun a => ?_⟩
  rw [← mix_pair, hp, pairing k p (hA a)]
end Family


section Translate
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (q : G → κ)

def rows (f : G → ℝ) (a x : G) := f (a*x)
def corr (f : G → ℝ) (a : G) := ∑ x, f x * f (a*x)
omit [DecidableEq G] in
theorem gram_rows (f : G → ℝ) (a b : G) :
    gram (rows f) a b = corr f (b * a⁻¹) := by
  unfold gram rows corr
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x => by simp [mul_assoc]

omit [Group G] [DecidableEq G] in
theorem mix_norm (A : G → G → ℝ) (w : G → ℝ) :
    (∑ i, mix A w i ^ 2) = ∑ a, w a * ∑ b, w b * gram A a b := by
  simp_rw [← mix_pair]
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset G))
    (f := fun a i => w a * (A a i * mix A w i))]
  exact sum_congr rfl fun i _ => by
    simp_rw [← mul_assoc, ← sum_mul]
    rw [sq]
    rfl

/-- A linear certificate for a known template. The last equation checks
whether the projection actually reaches the required peak. -/
theorem synthesise (hc : Uniform q u)
    {f : G → ℝ} (hf : ∀ a, Centred q (rows f a)) (w : G → ℝ)
    (hg : ∀ a, (∑ b, w b * corr f (b*a⁻¹)) = (u+1) * f a)
    (hn : ∑ a, w a * f a = u) :
    mix (rows f) w = spike q u 1 := by
  have he : (∑ i, mix (rows f) w i ^ 2) = (u+1)*u := by
    rw [mix_norm]
    simp_rw [gram_rows, hg]
    calc
      _ = (u+1) * ∑ a, w a * f a := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [hn]
  have h1 : mix (rows f) w 1 = u := by simp [mix, rows, hn]
  have h := distance q hc 1 (mix_centred q hf w)
  rw [he,h1] at h
  funext i
  have hi := single_le_sum (f := fun j => (mix (rows f) w j - spike q u 1 j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- One scalar cubic probe in addition to the ordinary pair correlations. -/
theorem recover (hu : 1 < u) (hc : Uniform q u)
    {f g : G → ℝ} (hf : ∀ a, Centred q (rows f a)) (hg : ∀ a, Centred q (rows g a))
    (w : G → ℝ) (hw : mix (rows f) w = spike q u 1)
    (hp : corr f = corr g)
    (ht : (u-1)*u*(u+1) ≤ ∑ i, mix (rows g) w i ^ 3) :
    ∃ c, ∀ a, g (a*c) = f a := by
  have hgram : gram (rows g) = gram (rows f) := by
    funext a b
    rw [gram_rows, gram_rows, hp]
  have he : (∑ i, mix (rows g) w i ^ 2) ≤ u*(u+1) := by
    rw [mix_norm, hgram, ← mix_norm, hw]
    have hs := pairing q (u := u) 1 (spike_centred q hc 1)
    simp only [← sq] at hs
    rw [hs]
    simp only [spike, ite_true]
    exact le_of_eq (by ring)
  obtain ⟨c, h⟩ := expose q hu hc hg w he ht
  refine ⟨c, fun a => ?_⟩
  have hh := h a
  rw [hgram, ← mix_pair, hw, pairing q 1 (hf a)] at hh
  simp only [rows, mul_one] at hh
  exact mul_left_cancel₀ (show u+1 ≠ 0 by linarith) hh
end Translate

section Cylinder
open LiuTriangles

theorem eight_triangles : Uniform key 2 := by
  intro p
  have h := LiuTriangles.fibre p
  have he : (∑ i, avg p i) = ((fibre key p).card : ℝ) * (1/3) := by
    rw [← nsmul_eq_mul, ← sum_const]
    simp only [fibre, sum_filter, avg, Matrix.of_apply, eq_comm]
  linarith

theorem kernel_spike (p i : G) : K p i = -8 * spike key 2 p i := by
  rw [relative]
  simp only [Matrix.smul_apply, smul_eq_mul, proj, Matrix.sub_apply, Matrix.one_apply,
    avg, Matrix.of_apply, spike, @eq_comm _ i p, @eq_comm _ (key i) (key p)]
  split_ifs <;> norm_num

/-- The original normalisation of the cylinder kernel is retained. -/
theorem cylinder_stability {z : G → ℝ} (hz : Centred key z)
    (he : (∑ i, z i ^ 2) ≤ 384) :
    ∃ p, (∑ i, (z i - K p i)^2) ≤ 768 + (∑ i, z i ^ 3) / 4 := by
  let t : G → ℝ := fun i => (-1/8)*z i
  have hcent : Centred key t := by
    intro p
    unfold t
    rw [← mul_sum, hz p, mul_zero]
  have hs : (∑ i, t i^2) ≤ 2 * (2+1) := by
    simp only [t, mul_pow, ← mul_sum]
    linarith
  obtain ⟨p, hp⟩ := stability key (by norm_num : (1:ℝ) < 2) eight_triangles hcent hs
  refine ⟨p, ?_⟩
  have hd (i : G) : (t i - spike key 2 p i)^2 = (1/64)*(z i - K p i)^2 := by
    rw [kernel_spike]
    unfold t
    ring
  simp_rw [hd] at hp
  rw [← mul_sum] at hp
  simp only [t, mul_pow, ← mul_sum] at hp
  linarith
end Cylinder
end FieldTarget.FibreCubic

#print axioms FieldTarget.FibreCubic.stability
#print axioms FieldTarget.FibreCubic.synthesise
#print axioms FieldTarget.FibreCubic.recover
#print axioms FieldTarget.FibreCubic.cylinder_stability
