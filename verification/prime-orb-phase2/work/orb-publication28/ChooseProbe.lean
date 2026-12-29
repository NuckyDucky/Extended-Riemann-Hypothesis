import Batteries.Tactic.OpenPrivate
import AxisFejer


/-!
# Repeated Fejér weights

I keep a single small kernel on each coordinate and take p powers
of its double. Positivity is needed only on a box with radius
(2p+1)m. Each application of AxisFejer.gain pays m² on average.
-/
noncomputable section
namespace PrimeOrb.Kernel
open Finset FieldTarget.AxisFejer
open private FieldTarget.AxisFejer.split FieldTarget.AxisFejer.first
  FieldTarget.AxisFejer.bump FieldTarget.AxisFejer.zero_mode from AxisFejer
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

variable {C I : Type} [Fintype C] [Fintype I]
variable {m p n : ℕ}

def shift (x t : C → ℝ) (z : ℤ) := fun c => x c + (z:ℝ) * t c

theorem one (f x t : C → ℝ) (hn : 0 < n) (r : ℕ)
    (nn : ∀ z : ℤ, |z| ≤ ((r+n:ℕ):ℤ) → 0 ≤ reading f (shift x t z))
    (z : ℤ) (hz : |z| ≤ (r:ℤ)) :
    reading f (shift x t z) ≤ reading (fun c => f c * kernel n (t c)) (shift x t z) := by
  rw [FieldTarget.AxisFejer.split]
  have h (a) (ha : a ∈ range n) (b) (hb : b ∈ range n) :
      0 ≤ reading f (fun c => shift x t z c + ((a:ℝ)-b) * t c) := by
    have h' := nn (z+a-b) (by simp only [mem_range] at ha hb; rw [abs_le] at hz ⊢; omega)
    convert h' using 2
    funext c
    unfold shift
    push_cast
    ring
  refine le_trans ?_ (FieldTarget.AxisFejer.first hn (fun a ha => sum_nonneg (h a ha)))
  refine le_trans ?_ (FieldTarget.AxisFejer.first hn (h 0 (mem_range.mpr hn)))
  simp

def raise (m p : ℕ) (f t : C → ℝ) (c : C) := f c * kernel (2*m) (t c)^p

theorem powers (f x t : C → ℝ) (hm : 0 < m) (p r : ℕ)
    (nn : ∀ z : ℤ, |z| ≤ ((r+p*(2*m):ℕ):ℤ) → 0 ≤ reading f (shift x t z))
    (z : ℤ) (hz : |z| ≤ (r:ℤ)) :
    reading f (shift x t z) ≤ reading (raise m p f t) (shift x t z) := by
  induction p generalizing r z with
  | zero => rw [show raise m 0 f t = f by funext c; simp [raise]]
  | succ p ih =>
    have orig (y : ℤ) (hy : |y| ≤ ((r+2*m:ℕ):ℤ)) :=
      ih (r+2*m) (by rw [show r+2*m+p*(2*m) = r+(p+1)*(2*m) by ring]; exact nn) y hy
    have pos (y : ℤ) (hy : |y| ≤ ((r+2*m:ℕ):ℤ)) :
        0 ≤ reading (raise m p f t) (shift x t y) :=
      (nn y (by rw [Nat.succ_mul]; omega)).trans (orig y hy)
    have eq : raise m (p+1) f t = fun c => raise m p f t c * kernel (2*m) (t c) := by
      funext c
      simp [raise,pow_succ,mul_assoc]
    rw [eq]
    exact (orig z (by omega)).trans (one _ x t (by omega : 0 < 2*m) r pos z hz)

def factor (m p : ℕ) (y : ℝ) := kernel (2*m) y ^ p * kernel m y

theorem step (f x t : C → ℝ) (hm : 0 < m)
    (nn : ∀ z : ℤ, |z| ≤ (((2*p+1)*m:ℕ):ℤ) → 0 ≤ reading f (shift x t z)) :
    reading f x ≤ reading (fun c => f c * factor m p (t c)) x := by
  have orig (y : ℤ) (hy : |y| ≤ (m:ℤ)) :=
    powers f x t hm p m (by rw [show m+p*(2*m)=(2*p+1)*m by ring]; exact nn) y hy
  have pos (y : ℤ) (hy : |y| ≤ ((0+m:ℕ):ℤ)) : 0 ≤ reading (raise m p f t) (shift x t y) := by
    simp only [zero_add] at hy
    exact (nn y (by rw [Nat.add_mul,one_mul]; omega)).trans (orig y hy)
  have h := (orig 0 (by simp)).trans (one _ x t hm 0 pos 0 (by simp))
  rw [show shift x t 0 = x by funext c; simp [shift]] at h
  simpa [raise,factor,mul_assoc] using h

/-- Gain relative to a table with just its small kernel. -/
theorem iterate (f t : C → ℝ) (hm : 0 < m)
    (nn : ∀ z : ℤ, |z| ≤ (((2*p+1)*m:ℕ):ℤ) →
      0 ≤ reading f (fun c => (z:ℝ) * t c)) :
    ((m:ℝ)^2)^p * (∑ c, f c * kernel m (t c)) ≤ ∑ c, f c * factor m p (t c) := by
  induction p with
  | zero => simp [factor]
  | succ p ih =>
    have cap : (2*(p+1)+1)*m = 3*m+p*(2*m) := by ring
    rw [cap] at nn
    have h := ih (fun z hz => nn z (by rw [show (2*p+1)*m = m+p*(2*m) by ring] at hz; omega))
    have g : ∀ z : ℤ, |z| ≤ 3*(m:ℤ) →
        0 ≤ reading (raise m p f t) (fun c => (z:ℝ) * t c) := by
      intro z hz
      have good (a : ℤ) (ha : |a| ≤ ((3*m+p*(2*m):ℕ):ℤ)) :
          0 ≤ reading f (shift (fun _ => 0) t a) := by
        unfold shift
        simpa using nn a ha
      have q := (good z (by omega)).trans (powers f _ t hm p (3*m) good z (by omega))
      unfold shift at q
      simpa using q
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    convert gain (raise m p f t) t g using 1
    · simp [raise,factor,mul_assoc]
    · apply sum_congr rfl
      intro c _
      unfold raise factor weight
      rw [pow_succ]
      ring

def batch (m p : ℕ) (t : I → C → ℝ) (s : Finset I) (c : C) :=
  ∏ i ∈ s, factor m p (t i c)

omit [Fintype C] [Fintype I] in
theorem nonnegative (m p : ℕ) (t : I → C → ℝ) (s : Finset I) (c : C) :
    0 ≤ batch m p t s c :=
  prod_nonneg fun _ _ => mul_nonneg (pow_nonneg (kernel_nonneg _ _) _) (kernel_nonneg _ _)

def Ready (m p : ℕ) (t : I → C → ℝ) : Prop :=
  ∀ k : I → ℤ, (∀ i, |k i| ≤ (((2*p+1)*m:ℕ):ℤ)) →
    0 ≤ reading (fun _ => 1) (mode t k)

variable {t : I → C → ℝ}

theorem layers (pos : Ready m p t) (hm : 0 < m)
    (s : Finset I) (k : I → ℤ) (hk : ∀ i, |k i| ≤ (((2*p+1)*m:ℕ):ℤ))
    (hz : ∀ i ∈ s, k i = 0) :
    reading (fun _ => 1) (mode t k) ≤ reading (batch m p t s) (mode t k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => rw [show batch m p t ∅ = fun _ => 1 by funext c; simp [batch]]
  | @insert i s hi ih =>
    have eq : batch m p t (insert i s) = fun c => batch m p t s c * factor m p (t i c) := by
      funext c
      rw [batch,prod_insert hi,mul_comm]
      rfl
    rw [eq]
    refine (ih _ hk (fun j h => hz j (mem_insert_of_mem h))).trans (step _ _ _ hm ?_)
    intro z h
    have bnd (j : I) : |(k + (Pi.single i z : I → ℤ)) j| ≤ (((2*p+1)*m:ℕ):ℤ) := by
      by_cases eq : j = i
      · subst j
        simpa [hz i (mem_insert_self ..)] using h
      · simpa [Pi.single_apply,eq] using hk j
    unfold shift
    rw [← FieldTarget.AxisFejer.bump]
    apply (pos _ bnd).trans
    refine ih _ bnd ?_
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [ne,hz j (mem_insert_of_mem hj)]

theorem total (pos : Ready m p t) (hm : 0 < m) :
    (Fintype.card C:ℝ) ≤ ∑ c, batch m p t univ c := by
  have h := layers pos hm univ 0 (by simp) (by simp)
  rw [FieldTarget.AxisFejer.zero_mode,plain,plain] at h
  simpa using h

end PrimeOrb.Kernel
end
#print axioms PrimeOrb.Kernel.one
#print axioms PrimeOrb.Kernel.powers
#print axioms PrimeOrb.Kernel.step
#print axioms PrimeOrb.Kernel.iterate
#print axioms PrimeOrb.Kernel.layers
#print axioms PrimeOrb.Kernel.total


/-!
# Picking one row of the sample table

Where a coordinate is too far from its nearest integer, the large
kernel is at most a quarter of the gain on that coordinate. Sum
over coordinates after raising this ratio to the p-th power.
-/
noncomputable section
namespace PrimeOrb.Kernel
open Finset FieldTarget.AxisFejer
open private FieldTarget.AxisFejer.bump FieldTarget.AxisFejer.zero_mode from AxisFejer
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {C I : Type} [Fintype C] [Fintype I]
variable {m p : ℕ} {t : I → C → ℝ}

theorem quarter (hm : 0 < m) (x : ℝ) (bad : (m:ℝ)⁻¹ < |x - round x|) :
    4 * kernel (2*m) x ≤ (m:ℝ)^2 := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h : (4:ℝ) ≤ (m:ℝ)*‖turn x-1‖ := by
    have e := (inv_lt_iff_one_lt_mul₀ hm').mp bad
    linarith only [e,mul_le_mul_of_nonneg_left (chord x) hm'.le]
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2)
    (kernel_nonneg (2*m) x)
  rw [mul_pow] at u
  linarith only [u,mul_le_mul_of_nonneg_left (cap (2*m) x) (sq_nonneg (m:ℝ))]

def base (m p : ℕ) (t : I → C → ℝ) (i : I) (c : C) : ℝ :=
  ((m:ℝ)^2)^p * (batch m p t (univ.erase i) c * kernel m (t i c))

omit [Fintype C] in
theorem base_nn (m p : ℕ) (t : I → C → ℝ) (i : I) (c : C) :
    0 ≤ base m p t i c :=
  mul_nonneg (by positivity) (mul_nonneg (nonnegative ..) (kernel_nonneg ..))

theorem budget (pos : Ready m p t) (hm : 0 < m) (i : I) :
    ∑ c, base m p t i c ≤ ∑ c, batch m p t univ c := by
  let s := (univ : Finset I).erase i
  let f := batch m p t s
  have eq (c) : batch m p t univ c = f c * factor m p (t i c) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  have nn (k : ℤ) (hk : |k| ≤ (((2*p+1)*m:ℕ):ℤ)) :
      0 ≤ reading f (fun c => (k:ℝ) * t i c) := by
    have bnd (j : I) : |(Pi.single i k : I → ℤ) j| ≤ (((2*p+1)*m:ℕ):ℤ) := by
      by_cases hj : j = i
      · simpa [hj] using hk
      · simp [hj]
    have h := (pos _ bnd).trans (layers pos hm s _ bnd (by
      intro j hj
      simp [(mem_erase.mp hj).1]))
    have ed := FieldTarget.AxisFejer.bump t 0 i k
    simp only [zero_add,FieldTarget.AxisFejer.zero_mode] at ed
    rw [← ed]
    exact h
  simp_rw [eq,base]
  rw [← Finset.mul_sum]
  exact iterate f (t i) hm nn

omit [Fintype C] in
theorem expensive (hm : 0 < m) (p : ℕ) (i : I) (c : C)
    (bad : (m:ℝ)⁻¹ < |t i c - round (t i c)|) :
    4^p * batch m p t univ c ≤ base m p t i c := by
  have eq : batch m p t univ c =
      batch m p t (univ.erase i) c * factor m p (t i c) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [eq,base,factor]
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (kernel_nonneg _ _))
    (quarter hm _ bad) p
  rw [mul_pow] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right h
    (mul_nonneg (nonnegative _ _ _ _ _) (kernel_nonneg _ _)))
  exact le_of_eq (by ring)

theorem choose [Nonempty C] (pos : Ready m p t) (hm : 0 < m)
    (size : Fintype.card I < 4^p) :
    ∃ c, ∀ i, |t i c - round (t i c)| ≤ (m:ℝ)⁻¹ := by
  have positive : 0 < ∑ c, batch m p t univ c :=
    lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos) (total pos hm)
  by_contra! fail
  have h : ∀ c, (4:ℝ)^p * batch m p t univ c ≤ ∑ i, base m p t i c := by
    intro c
    obtain ⟨i,hi⟩ := fail c
    exact (expensive hm p i c hi).trans (single_le_sum (f := fun i => base m p t i c)
      (fun _ _ => base_nn ..) (mem_univ i))
  have z := sum_le_sum (s := univ) (fun c _ => h c)
  rw [← Finset.mul_sum,sum_comm] at z
  have r := z.trans (sum_le_sum fun i _ => budget pos hm i)
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  exact r.not_gt (mul_lt_mul_of_pos_right (by exact_mod_cast size) positive)

end PrimeOrb.Kernel
end
#print axioms PrimeOrb.Kernel.quarter
#print axioms PrimeOrb.Kernel.budget
#print axioms PrimeOrb.Kernel.expensive
#print axioms PrimeOrb.Kernel.choose
