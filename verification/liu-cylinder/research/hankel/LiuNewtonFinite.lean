import LiuNewtonRational
import LiuNewtonField
import LiuNewtonTurns

/-! The all-field statement is equivalent to finite positive sums on
rational primes at arbitrarily late real centres. One stride and one
prime cutoff work simultaneously for the whole finite list. -/
noncomputable section
namespace FieldTarget.Newton
open Filter Topology Metric NumberField ArtinPrimitiveRootsConjecture
open scoped Classical
open NewtonReview

def through (U : ℕ) : Finset Nat.Primes :=
  (Finset.range (U+1)).preimage (fun p : Nat.Primes => p.val) (show Function.Injective (fun p : Nat.Primes => p.val) from Nat.Primes.coe_nat_injective).injOn

@[simp] theorem mem_through {U : ℕ} {p : Nat.Primes} : p ∈ through U ↔ p.val ≤ U := by
  exact Finset.mem_preimage.trans (Finset.mem_range.trans Nat.lt_succ_iff)

theorem through_tendsto : Tendsto through atTop atTop := by
  refine tendsto_atTop.mpr fun P => eventually_atTop.mpr ⟨P.sup Subtype.val,?_⟩
  intro U h p hp
  exact mem_through.mpr ((Finset.le_sup (f:=Subtype.val) hp).trans h)

variable (K : Type) [Field K] [NumberField K]

def cutoffSum (B U : ℕ) (a : ℝ) (n : ℕ) :=
  ∑ p ∈ through U, primeEntry K B a n p

theorem cutoff_le (B U : ℕ) {a : ℝ} (ha : 1 < a) (n : ℕ) :
    cutoffSum K B U a n ≤ b K a n := by
  have hs := rational_sum K B ha n
  have h := hs.summable.sum_le_tsum (through U) (fun p _ => prime_nonneg K B a n p)
  rw [hs.tsum_eq] at h
  exact h.trans (sub_le_self _ (omitted_nonneg K B a n))

theorem cutoff_limit (B : ℕ) {a : ℝ} (ha : 1 < a) (n : ℕ) :
    Tendsto (fun U => cutoffSum K B U a n) atTop
      (𝓝 (b K a n - omitted K B a n)) :=
  (show Tendsto (fun P : Finset Nat.Primes => ∑ p ∈ P, primeEntry K B a n p)
    atTop _ from rational_sum K B ha n).comp through_tendsto

def Pass (B U : ℕ) (a R : ℝ) (m : ℕ) : Prop :=
  1/(a-1)^m - 1/R^m < cutoffSum K B U a (m-1)

/-- This is a finite test for each N. The prefix B may grow arbitrarily
with N, specified before the stride and cutoff are chosen. -/
def Lists (B : ℕ → ℕ) (a R : ℝ) : Prop :=
  ∀ N : ℕ, ∃ t : ℕ, N < t ∧ ∃ U : ℕ, B N < U ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ N → Pass K (B N) U a R (k*(6*t))

theorem lists_of_closed (B : ℕ → ℕ) {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s)
    {a R : ℝ} (ha : 1 < a) (hR : 0 < R) (he : 1/2 < a-R)
    (hn : ∀ z ∈ closedBall (a:ℂ) R, F z ≠ 0) : Lists K B a R := by
  intro N
  have hs := (scaled_error hf (expansion K hf hm ha) hR hn).sub
    (omitted_small K (B N) hR he)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (hs.eventually
    (lt_mem_nhds (by norm_num : (-1:ℝ) < 0-0)))
  let t := N+n₀+1
  have ht : N < t := by unfold t; omega
  have h (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      ∀ᶠ U : ℕ in atTop, Pass K (B N) U a R (k*(6*t)) := by
    let m := k*(6*t)
    have hh : 6*t ≤ m := Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hk).1
    have hp : 1 ≤ m := by unfold t at *; omega
    have hl := h₀ (m-1) (by unfold t at *; omega)
    change -1 < R^(m-1+1)*error K a (m-1) - R^(m-1+1)*omitted K (B N) a (m-1) at hl
    rw [error,Nat.sub_add_cancel hp,← mul_sub] at hl
    have hlim : 1/(a-1)^m - 1/R^m < b K a (m-1) - omitted K (B N) a (m-1) := by
      have hl' := (div_lt_iff₀' (by positivity : 0 < R^m)).mpr hl
      rw [neg_div] at hl'
      linarith only [hl']
    exact (cutoff_limit K (B N) ha (m-1)).eventually (lt_mem_nhds hlim)
  obtain ⟨U,hU,hu⟩ := ((eventually_gt_atTop (B N)).and
    ((eventually_all_finset (Finset.Icc 1 N)).mpr h)).exists
  exact ⟨t,ht,U,hU,fun k h₁ h₂ => hu k (Finset.mem_Icc.mpr ⟨h₁,h₂⟩)⟩

theorem batches_of_lists {B : ℕ → ℕ} {a R : ℝ} (ha : 1 < a) (h : Lists K B a R) :
    Batches (error K a) R := by
  refine ⟨1,fun N => ?_⟩
  obtain ⟨t,ht,U,_,hu⟩ := h N
  refine ⟨6*t,by omega,fun k hk hk' => ?_⟩
  have hh := (hu k hk hk').trans_le (cutoff_le K (B N) U ha _)
  have hp : 1 ≤ k*(6*t) := Nat.mul_pos hk (by omega)
  rw [error,Nat.sub_add_cancel hp,Nat.cast_one]
  linarith only [hh]

def FiniteTest (B : ℕ → ℕ) : Prop :=
  ∃ᶠ j : ℕ in atTop, Lists K B (center j) (radius j)

theorem field_iff_finite (B : ℕ → ℕ) : DedekindZetaRH K ↔ FiniteTest K B := by
  apply criterion
  · intro F hf hm j hj s hz
    have ha := (geometry j).1
    exact disk_of_batches hf (PrimeEdge.closed_right K hf hm (s:=center j) ha.le)
      (expansion K hf hm ha) (batches_of_lists K ha hj) s hz
  · intro F hf hm j hn
    obtain ⟨ha,hR,_,he⟩ := geometry j
    exact lists_of_closed K B hf hm ha hR (by linarith) hn

theorem finite_iff_fixed_order (B : ℕ → ℕ) : FiniteTest K B ↔ PaintBlock.fixedOrder K :=
  (field_iff_finite K B).symm.trans (PaintBlock.field_iff_aligned K)

theorem statement_iff_finite (B : ℕ → ℕ) : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (K : Type) [Field K] [NumberField K], FiniteTest K B := by
  exact ⟨fun h K _ _ => (field_iff_finite K B).mp ((PaintBlock.entire_iff_field K).mp (h K)),
    fun h K _ _ => (PaintBlock.entire_iff_field K).mpr ((field_iff_finite K B).mpr (h K))⟩

/-- The parallel rotation argument works with one fixed positive stride
per disk, including the three original turns. -/
theorem field_iff_progression (k : ℕ → ℕ) (hk : ∀ j, 0 < k j) :
    DedekindZetaRH K ↔
      ∃ᶠ j : ℕ in atTop, Progression (error K (center j)) (radius j) (k j) := by
  apply criterion
  · intro F hf hm j hj s hs
    have ha := (geometry j).1
    exact disk_of_progression (hk j) hf (PrimeEdge.closed_right K hf hm (s:=center j) ha.le)
      (geometry j).2.1 (expansion K hf hm ha) hj hs
  · intro F hf hm j hn
    obtain ⟨ha,hR,_⟩ := geometry j
    obtain ⟨M,hM⟩ := lower_of_closed hf (expansion K hf hm ha) hR hn
    exact ⟨M,fun n _ => hM n⟩

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.field_iff_progression
#print axioms FieldTarget.Newton.statement_iff_finite
#print axioms FieldTarget.Newton.finite_iff_fixed_order
