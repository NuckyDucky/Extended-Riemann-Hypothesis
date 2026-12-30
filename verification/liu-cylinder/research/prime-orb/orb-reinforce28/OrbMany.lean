import StripHorizon
import OrbAggregate
import FrobeniusConjugacy

/-! Count only the conjugacy classes actually used by an average.
The cutoffs precede the choice of scale parameters. -/
noncomputable section
namespace OrbArithmetic.Common
open Filter Real NumberField MeasureTheory FieldTarget AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
open OrbArithmetic.Windows OrbArithmetic.Points OrbArithmetic.Rungs
open PrimeOrb.Strips
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    {ι : Type} {s : Scale q P} {F W : ℝ}

abbrev imageOf (g : ι → Gal(K/ℚ)) :=
  Set.range fun i => ConjClasses.mk (g i)

def count (g : ι → Gal(K/ℚ)) := Nat.card (imageOf g)

theorem selected_volume (g : ι → Gal(K/ℚ)) (hw : 0 ≤ W)
    (cap : ∀ i, volume (spike s (Module.finrank ℚ K) (primeWeight (g i)) F) ≤
      ENNReal.ofReal W) :
    volume (⋃ i, spike s (Module.finrank ℚ K) (primeWeight (g i)) F) ≤
      ENNReal.ofReal (W * count g) := by
  let : Fintype (imageOf g) := Fintype.ofFinite _
  choose r hr using fun t : imageOf g => t.property
  let U : imageOf g → Set ℝ := fun t => spike s (Module.finrank ℚ K) (primeWeight (g (r t))) F
  have sub : (⋃ i, spike s (Module.finrank ℚ K) (primeWeight (g i)) F) ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    let t : imageOf g := ⟨ConjClasses.mk (g i),i,rfl⟩
    have eq : ConjClasses.mk (g (r t)) = ConjClasses.mk (g i) := hr t
    obtain ⟨u,e⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
    rw [← e,PrimePairs.FrobeniusConjugacy.primeWeight_conj] at hi
    exact Set.mem_iUnion.mpr ⟨t,hi⟩
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le volume U).trans ?_)
  refine le_trans (Finset.sum_le_sum (fun t _ => cap (r t))) ?_
  have cnt : Fintype.card (imageOf g) = count g := Nat.card_eq_fintype_card.symm
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cnt,ENNReal.ofReal_mul hw,
    ENNReal.ofReal_natCast,mul_comm]

theorem selected (g : ι → Gal(K/ℚ)) (hw : 0 ≤ W)
    (cap : ∀ i, volume (spike s (Module.finrank ℚ K) (primeWeight (g i)) F) ≤
      ENNReal.ofReal W) (wide : W * count g < s.H.logLength) :
    ∃ u ∈ s.H.carrier, ∀ i,
      s.core.weight (u/s.X) (primeWeight (g i)) < log q / Module.finrank ℚ K + F/s.m := by
  by_contra no
  have sub : (fun z : ℝ => z + log s.X) ⁻¹' logs s.H ⊆
      ⋃ i, spike s (Module.finrank ℚ K) (primeWeight (g i)) F := by
    intro z hz
    have mem : exp (z+log s.X) ∈ s.H.carrier := hz
    rw [exp_add,exp_log s.X_pos] at mem
    by_contra outside
    apply no
    refine ⟨_,mem,fun i => ?_⟩
    rw [mul_div_cancel_right₀ _ s.X_pos.ne']
    apply lt_of_not_ge
    intro hg
    apply outside
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    exact ⟨(le_div_iff₀ s.X_pos).mpr (s.regH.subset mem).2,hg⟩
  have a := (measure_mono (μ := volume) sub).trans (selected_volume g hw cap)
  rw [measure_preimage_add_right,volume_logs,ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ W * count g by positivity)] at a
  exact wide.not_ge a

theorem selected_average [Fintype ι] (g : ι → Gal(K/ℚ)) (hq : 1 < q)
    (hw : 0 ≤ W) (cap : Actual K s F W) (fits : F ≤ s.b)
    (wide : W * count g < s.H.logLength) :
    ¬ BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K)
      (avgW fun i => primeWeight (g i)) := by
  intro ex
  obtain ⟨u,mem,low⟩ := selected g hw (fun i => (cap (g i)).1.le) wide
  have e := ex u mem
  rcases isEmpty_or_nonempty ι with h0 | hn
  · have eq : s.core.weight (u / Xval s.b s.m) (avgW fun i => primeWeight (g i)) = 0 := by
      simp [Band.weight,avgW]
    rw [eq] at e
    have hlog : 0 < log (q:ℝ) := log_pos (by exact_mod_cast hq)
    have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
    have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
    exact (not_le_of_gt (add_pos_of_nonneg_of_pos
      (div_nonneg hlog.le (Nat.cast_nonneg _)) (div_pos hb hm))) e
  · have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have eq : (avgW fun i => primeWeight (g i)) =
        blend g (fun _ => (Fintype.card ι : ℝ)⁻¹) := by
      funext p
      rw [avgW,blend,Finset.mul_sum]
    rw [eq,read_blend] at e
    apply (not_lt_of_ge e)
    calc
      _ < ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ *
          (log q / Module.finrank ℚ K + F/s.m) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun i _ => mul_lt_mul_of_pos_left (low i) (by positivity))
      _ = log q / Module.finrank ℚ K + F/s.m := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right fits (Nat.cast_nonneg _))

variable [IsGalois ℚ K]

theorem swept_family (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (L : ℝ), 0 < C ∧ ∀ k : ℕ, ∀ R W : ℝ, 1 ≤ R →
      (Thin.overhead Q k+R)*(Module.finrank ℚ K) < W →
      Sweep.amount (Module.finrank ℚ K) 1 2 R < k * log Q.q/100 - L →
      ∃ B D : ℕ, ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b →
        (log s.m)^D ≤ s.b → ∀ (ι : Type) [Fintype ι] (g : ι → Gal(K/ℚ)),
        W * count g < s.H.logLength →
        ¬ BandExcess s.b s.m Q.q s.H s.core (Module.finrank ℚ K)
          (avgW fun i => primeWeight (g i)) := by
  obtain ⟨C,L,hc,cut⟩ := swept Q hq
  refine ⟨C,L,hc,fun k R W hr hw paid => ?_⟩
  obtain ⟨B,D,h⟩ := cut k R W hr hw paid
  have hp : 0 < R := by linarith
  have ho := Thin.overhead_pos Q k
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have w := lt_trans (by positivity) hw
  refine ⟨B,D,?_⟩
  intro P s hb hs ι _ g wide
  obtain ⟨fit,cap,_⟩ := h s hb hs
  exact selected_average g Q.prime_q.one_lt w.le cap (by linarith only [fit]) wide

theorem swept_aggregate (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    AggregateNoExcess K := by
  let : Fintype (S K) := Fintype.ofFinite _
  let g : S K → Gal(K/ℚ) := Subtype.val
  obtain ⟨C,L,_,h⟩ := swept_family Q hq
  let p := Sweep.amount (Module.finrank ℚ K) 1 2 1
  have hq' : 0 < log (Q.q:ℝ) := log_pos (by exact_mod_cast Q.prime_q.one_lt)
  obtain ⟨k,hk⟩ := exists_nat_gt ((p+L)/(log Q.q/100))
  have price : p < k * log Q.q/100 - L := by
    have t := (div_lt_iff₀ (show 0 < log (Q.q:ℝ)/100 by positivity)).mp hk
    linarith only [t]
  let W := (Thin.overhead Q k+1)*(Module.finrank ℚ K)+1
  obtain ⟨B,D,late⟩ := h k 1 W le_rfl (lt_add_one _) price
  refine ⟨Q.q,Q.prime_q.one_lt,fun P => ?_⟩
  have ev := ((isLittleO_pow_log_id_atTop (n := D)).const_mul_left
    ((P.J:ℝ)^D)).bound one_pos
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    Scale.tendsto_b_real.eventually ev,length_grows Q.q P (W * count g)] with s hb hd wide
  refine late s hb ?_ (S K) g wide
  rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hd

#print axioms selected_volume
#print axioms selected
#print axioms selected_average
#print axioms swept_family
#print axioms swept_aggregate
end OrbArithmetic.Common
