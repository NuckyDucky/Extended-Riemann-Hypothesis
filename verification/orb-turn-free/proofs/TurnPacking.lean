import TurnMean

/-!
# Packing intervals of persistent prime excess

The base q stays fixed. The two bounds on the number of intervals
in RegularH may be replaced by a conclusion on every band whose
constituent intervals have a prescribed minimum log length.
-/

noncomputable section
namespace PrimeOrb.TurnPacking
open Filter Real Finset MeasureTheory FieldTarget AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Peak OrbArithmetic.Points
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {b m q J d : ℕ} {G : Band} {a : ℝ}
local notation "K₀" => Discriminant23GaloisField

theorem length_cap (bp : 2 ≤ b) (bm : b ≤ m)
    (sub : G.carrier ⊆ Set.Icc (1/(b:ℝ)) b)
    (len : ∀ i ∈ G.intervals, a ≤ log i.2 - log i.1) :
    (G.card:ℝ) * a ≤ 2 * log m := by
  have br : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have pos := zero_lt_one.trans_le br
  have shape : logs G ⊆ Set.Icc (-log b) (log b) := by
    intro v hv
    obtain ⟨lo,hi⟩ := sub (show exp v ∈ G.carrier from hv)
    rw [one_div,← exp_log pos,← exp_neg] at lo
    exact ⟨exp_le_exp.mp lo,(le_log_iff_exp_le pos).mpr hi⟩
  have bound := measureReal_mono (μ := volume) shape (by simp)
  rw [real_logs,Real.volume_real_Icc_of_le (neg_le_self (log_nonneg br))] at bound
  calc
    _ = ∑ _ ∈ G.intervals, a := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
    _ ≤ G.logLength := Finset.sum_le_sum len
    _ ≤ 2 * log m := by
      linarith only [bound,log_le_log pos (show (b:ℝ) ≤ m by exact_mod_cast bm)]

def Sparse (q d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ J : ℕ, 100000 ≤ J → ∀ a η : ℝ, 0 < a → 0 < η →
    ∀ᶠ b : ℕ in atTop, ∀ m u : ℕ, 2 ≤ b → m = b^J → m = q^u →
      ∀ L T G : Band, RegularL b m q L T →
        G.carrier ⊆ Set.Icc (1/(b:ℝ)) b →
        (∀ i ∈ G.intervals, a ≤ log i.2 - log i.1) →
        BandExcess b m q G T d w → (G.card:ℝ) < η * log m

def Dips (q d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
    ¬ BandExcess s.b s.m q s.H s.core d w

variable {w : Nat.Primes → ℝ}

theorem sparse_iff : Dips q d w ↔ Sparse q d w := by
  constructor
  · intro h J hj a η pa pe
    let c := min η (a/2)
    have cp : 0 < c := lt_min pe (by positivity)
    have ca : c ≤ a/2 := min_le_right _ _
    let P : ScaleParams := ⟨J,hj,c,cp⟩
    have ev := h P
    rw [Scale.large,eventually_comap] at ev
    filter_upwards [ev] with b hb m u bp eq pow L T G reg sub len bad
    by_contra! many
    have bm : b ≤ m := by
      rw [eq]
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ J)
    have lm : 0 ≤ log m := log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hl : c * log m ≤ G.card :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) lm).trans many
    have hu : (G.card:ℝ) ≤ c⁻¹ * log m := by
      rw [← div_eq_inv_mul,le_div_iff₀ cp]
      have card := mul_le_mul_of_nonneg_left ca (Nat.cast_nonneg G.card (α := ℝ))
      linarith only [card,length_cap bp bm sub len]
    have hg : RegularH b m P.c G :=
      ⟨sub,hl,hu,fun i hi => le_trans (show c ≤ a by linarith) (len i hi)⟩
    let s : Scale q P := ⟨b,m,u,bp,eq,pow,L,T,G,reg,hg⟩
    exact hb s rfl bad
  · intro h P
    have ev := h P.J P.J_large P.c P.c P.c_pos P.c_pos
    filter_upwards [Scale.tendsto_b.eventually ev] with s hs
    intro bad
    exact (hs s.m s.u s.b_ge s.m_eq s.m_pow s.L s.core s.H s.regL
      s.regH.subset s.regH.length bad).not_ge s.regH.le_card

theorem aggregate_iff :
    AggregateNoExcess K₀ ↔ ∃ q : ℕ, 1 < q ∧ Sparse q 6 (derivedAverage K₀) := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  exact exists_congr fun q => and_congr_right fun _ => sparse_iff

variable {P : ScaleParams}

def failures (s : Scale q P) (d : ℕ) (w : Nat.Primes → ℝ) : Finset (ℝ × ℝ) :=
  s.H.intervals.filter fun i =>
    ∀ t ∈ Set.Icc i.1 i.2,
      log q / d + (s.b:ℝ) / s.m ≤ s.core.weight (t / s.X) w

theorem almost_all (h : Dips q d w) (P : ScaleParams) {η : ℝ} (pe : 0 < η) :
    ∀ᶠ s in Scale.large q P, ((failures s d w).card:ℝ) < η * log s.m := by
  have ev := sparse_iff.mp h P.J P.J_large P.c η P.c_pos pe
  filter_upwards [Scale.tendsto_b.eventually ev] with s hs
  have sub : failures s d w ⊆ s.H.intervals := Finset.filter_subset ..
  let G : Band := ⟨failures s d w,fun i hi => s.H.pos i (sub hi),
    fun i hi => s.H.lt i (sub hi),fun i hi j hj => s.H.separated i (sub hi) j (sub hj)⟩
  have inside : G.carrier ⊆ s.H.carrier := by
    intro t ht
    obtain ⟨i,hi,hx⟩ := G.mem_carrier.mp ht
    exact s.H.mem_carrier.mpr ⟨i,sub hi,hx⟩
  refine hs s.m s.u s.b_ge s.m_eq s.m_pow s.L s.core G s.regL
    (inside.trans s.regH.subset) (fun i hi => s.regH.length i (sub hi)) ?_
  intro t ht
  obtain ⟨i,hi,hx⟩ := G.mem_carrier.mp ht
  change i ∈ failures s d w at hi
  exact (Finset.mem_filter.mp hi).2 t hx

theorem almost_all_iff : Dips q d w ↔
    ∀ P : ScaleParams, ∀ η : ℝ, 0 < η →
      ∀ᶠ s in Scale.large q P, ((failures s d w).card:ℝ) < η * log s.m := by
  refine ⟨fun h P _ e => almost_all h P e, ?_⟩
  intro h P
  filter_upwards [h P P.c P.c_pos] with s hs
  intro bad
  have eq : failures s d w = s.H.intervals :=
    Finset.filter_true_of_mem (fun i hi t ht => bad t (s.H.interval_subset hi ht))
  rw [eq] at hs
  exact hs.not_ge s.regH.le_card

#print axioms length_cap
#print axioms sparse_iff
#print axioms aggregate_iff
#print axioms almost_all
#print axioms almost_all_iff
end PrimeOrb.TurnPacking
end
