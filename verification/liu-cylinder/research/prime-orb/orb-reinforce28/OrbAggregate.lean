import OrbCommon
import AggregateReceiver

/-! Pointwise choice of a nonnegative mixture is allowed at the dilation.
Weights indexed separately by the primes would be a different condition. -/
noncomputable section
namespace OrbArithmetic.Common
open Filter Real NumberField AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    {ι : Type} [Fintype ι]

def blend (g : ι → Gal(K/ℚ)) (a : ι → ℝ) (p : Nat.Primes) : ℝ :=
  ∑ i, a i * primeWeight (g i) p

theorem read_blend (g : ι → Gal(K/ℚ)) (a : ι → ℝ) (D : Band) (x : ℝ) :
    D.weight x (blend g a) = ∑ i, a i * D.weight x (primeWeight (g i)) := by
  simp only [Band.weight,blend,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A convex combination can be chosen after seeing the common point. -/
theorem Dip.mix {s : Scale q P} {F : ℝ} (h : Dip K s F) :
    ∃ u ∈ s.H.carrier, ∀ (ι : Type) [Fintype ι] (g : ι → Gal(K/ℚ)) (a : ι → ℝ),
      (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 →
      s.core.weight (u/s.X) (blend g a) < log q / Module.finrank ℚ K + F/s.m := by
  obtain ⟨u,mem,small⟩ := h
  refine ⟨u,mem,?_⟩
  intro ι _ g a pos one
  obtain ⟨i,hi⟩ : ∃ i, 0 < a i := by
    by_contra! no
    have hzero := Finset.sum_nonpos (s := Finset.univ) (fun i _ => no i)
    linarith only [one,hzero]
  rw [read_blend]
  calc
    _ < ∑ i, a i * (log q / Module.finrank ℚ K + F/s.m) :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (small (g j)).le (pos j))
        ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (small (g i)) hi⟩
    _ = _ := by rw [← Finset.sum_mul,one,one_mul]

theorem Dip.average {s : Scale q P} (h : Dip K s s.b) (hq : 1 < q) (g : ι → Gal(K/ℚ)) :
    ¬ BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K)
      (avgW fun i => primeWeight (g i)) := by
  intro ex
  rcases isEmpty_or_nonempty ι with h0 | hn
  · obtain ⟨u,mem,_⟩ := h
    have e := ex u mem
    have eq : s.core.weight (u / Xval s.b s.m) (avgW fun i => primeWeight (g i)) = 0 := by
      simp [Band.weight,avgW]
    rw [eq] at e
    have hlog : 0 < log (q:ℝ) := log_pos (by exact_mod_cast hq)
    have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
    have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
    exact (not_le_of_gt (add_pos_of_nonneg_of_pos
      (div_nonneg hlog.le (Nat.cast_nonneg _)) (div_pos hb hm))) e
  · obtain ⟨u,mem,ok⟩ := h.mix
    have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have norm : (∑ _i : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
    have low := ok ι g (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun _ => by positivity) norm
    have eq : (avgW fun i => primeWeight (g i)) =
        blend g (fun _ => (Fintype.card ι : ℝ)⁻¹) := by
      funext p
      rw [avgW,blend,Finset.mul_sum]
    have high := ex u mem
    rw [eq] at high
    exact low.not_ge high

/-- A conditional implication. It uses no supplier of simultaneous price control. -/
theorem via_dip (base : 1 < q)
    (dips : ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P, Dip K s s.b) :
    AggregateNoExcess K := by
  let : Fintype (S K) := Fintype.ofFinite _
  refine ⟨q,base,fun P => ?_⟩
  filter_upwards [dips P] with s dip
  exact dip.average base (fun i : S K => i.val)

variable [IsGalois ℚ K]

theorem fixed (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P,
      ¬ BandExcess s.b s.m Q.q s.H s.core (Module.finrank ℚ K) (derivedAverage K) := by
  let : Fintype (S K) := Fintype.ofFinite _
  filter_upwards [at_base Q hq P] with s dip
  exact dip.average Q.prime_q.one_lt (fun i : S K => i.val)

theorem supported (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    AggregateNoExcess K := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  exact ⟨Q.q,Q.prime_q.one_lt,fixed Q hq.le⟩

theorem apply_receiver (sel : SelectionEngine) (round : RoundStatement)
    (ha : FrobAnalytic K) (hord : OrderIdentity K)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ} (hl : 1 / 2 < z.re) (hu : z.re < 1) :
    f z ≠ 0 :=
  zero_free_of_aggregate sel round ha hord (supported K) hf hl hu

#print axioms read_blend
#print axioms Dip.mix
#print axioms Dip.average
#print axioms via_dip
#print axioms fixed
#print axioms supported
#print axioms apply_receiver
end OrbArithmetic.Common
