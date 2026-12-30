import TurnFront

noncomputable section
namespace PrimeOrb.Signed30
open Filter Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- A prime missing at u remains absent on a neighborhood. Finitely many such
neighborhoods suffice, while the primes already present cannot gain weight. -/
theorem local_read (F : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (pw : ∀ p, 0 ≤ w p) {C : Set ℝ} (closed : IsClosed C) (u : ℝ) :
    ∀ᶠ v in 𝓝 u, readMass F w shift C v ≤ readMass F w shift C u := by
  have good : ∀ᶠ v in 𝓝 u, ∀ p ∈ F, v + shift p ∈ C → u + shift p ∈ C := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hp : u + shift p ∈ C
    · exact Eventually.of_forall fun _ _ => hp
    have op : IsOpen ((fun v : ℝ => v + shift p) ⁻¹' Cᶜ) :=
      closed.isOpen_compl.preimage (continuous_id.add continuous_const)
    filter_upwards [op.mem_nhds (show u ∈ (fun v : ℝ => v + shift p) ⁻¹' Cᶜ from hp)]
      with v hv using fun h => (hv h).elim
  filter_upwards [good] with v hv
  rw [read_eq,read_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => pw p)
  intro p hp
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h1,hv p h1 h2⟩

theorem fixed_read {u l : ℝ} (hu : u ∈ logs s.H) (lo : l ≤ u - log s.X) :
    readMass (upTo (log s.b - l)) turn loc (logs s.core) (u - log s.X) =
      Paper.turnMass s (exp u) := by
  rw [read_forward (s.regL.core_subset.trans s.regL.subset) turn lo,
    Paper.turn_band _ _ hu,exp_sub,exp_log s.X_pos,Band.weight,Band.weight,Finset.mul_sum]
  rfl

theorem local_upper {u : ℝ} (hu : u ∈ logs s.H) :
    ∀ᶠ v in 𝓝 u, v ∈ logs s.H → Paper.turnMass s (exp v) ≤ Paper.turnMass s (exp u) := by
  let l := u - log s.X - 1
  have lu : l < u - log s.X := by unfold l; linarith
  have closed : IsClosed (logs s.core) := s.core.isCompact.isClosed.preimage continuous_exp
  have hh := local_read (upTo (log s.b - l)) turn loc positive_turn closed (u-log s.X)
  have co : Tendsto (fun v : ℝ => v-log s.X) (𝓝 u) (𝓝 (u-log s.X)) :=
    (continuous_id.sub continuous_const).continuousAt
  filter_upwards [co.eventually hh,co.eventually (lt_mem_nhds lu)] with v hv hl
  intro h
  rw [← fixed_read s h (le_of_lt hl),← fixed_read s hu lu.le]
  exact hv

/-- Includes the two boundary cases of a closed component of D. -/
theorem short_component {u δ : ℝ} (hu : u ∈ logs s.H) (hd : 0 < δ) :
    ∃ l r : ℝ, Set.Icc l r ⊆ logs s.H ∧ l < r ∧ r-l < δ ∧
      ∀ v ∈ Set.Icc l r, Paper.turnMass s (exp v) ≤ Paper.turnMass s (exp u) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (local_upper s hu)
  obtain ⟨i,hi,h⟩ := s.H.mem_carrier.mp (show exp u ∈ s.H.carrier from hu)
  have a := s.H.pos i hi
  have b := a.trans (s.H.lt i hi)
  have ab := log_lt_log a (s.H.lt i hi)
  have au := (log_le_iff_le_exp a).mpr h.1
  have ub := (le_log_iff_exp_le b).mpr h.2
  let t := min (δ/3) (ε/2)
  have tp : 0 < t := lt_min (by linarith) (by linarith)
  have td : t ≤ δ/3 := min_le_left _ _
  have te : t ≤ ε/2 := min_le_right _ _
  let l := max (log i.1) (u-t)
  let r := min (log i.2) (u+t)
  have sub : Set.Icc l r ⊆ logs s.H := by
    intro v hv
    exact s.H.interval_subset hi
      ⟨(log_le_iff_le_exp a).mp ((le_max_left _ _).trans hv.1),
       (le_log_iff_exp_le b).mp (hv.2.trans (min_le_left _ _))⟩
  have ll : u-t ≤ l := le_max_right _ _
  have rr : r ≤ u+t := min_le_right _ _
  refine ⟨l,r,sub,max_lt (lt_min ab (by linarith)) (lt_min (by linarith) (by linarith)),
    by linarith,fun v hv => ?_⟩
  have mem : v ∈ Metric.ball u ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hv.1,hv.2]
  exact hball mem (sub hv)

/-- Proposition 23.1 for an arbitrary threshold, at each individual scale. -/
theorem signedeq (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    (∃ u ∈ logs s.H, Paper.turnMass s (exp u) < A) ↔
    ∃ l r : ℝ, Set.Icc l r ⊆ logs s.H ∧ 0 < r-l ∧ r-l < δ ∧
       discrepancy s l r < (r-l)*(A-s.core.logLength) := by
  constructor
  · rintro ⟨u,hu,hA⟩
    obtain ⟨l,r,sub,lr,small,cap⟩ := short_component s hu hd
    have inside := Set.Ioc_subset_Icc_self.trans sub
    refine ⟨l,r,sub,sub_pos.mpr lr,small,?_⟩
    have upper := setIntegral_mono_on (area_eq s lr.le inside).1
      (integrableOn_const (C := Paper.turnMass s (exp u))
        (by simp : volume (Set.Ioc l r) ≠ ⊤))
      measurableSet_Ioc (fun v hv => cap v (Set.Ioc_subset_Icc_self hv))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le lr.le] at upper
    rw [signed_identity s lr.le inside]
    linarith only [upper,mul_lt_mul_of_pos_left hA (sub_pos.mpr lr)]
  · rintro ⟨l,r,sub,hpos,_,below⟩
    obtain ⟨y,hy,low⟩ := signed_dip s (sub_pos.mp hpos) (Set.Ioc_subset_Icc_self.trans sub) below
    exact ⟨y,sub ⟨hy.1.le,hy.2.le⟩,low⟩

#print axioms local_read
#print axioms fixed_read
#print axioms local_upper
#print axioms short_component
#print axioms signedeq
#print axioms PrimeOrb.TurnMean.signed_dip
end PrimeOrb.Signed30
