import TurnIntegral
import TurnClass
import OrbitFrobChebotarev
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation

run_cmd do
  let env ← Lean.getEnv
  let blocked := env.header.moduleNames.filter fun n =>
    let s := n.toString
    s.startsWith "OAI." && (s.contains "Tensor" || s.contains "Price")
  unless blocked.isEmpty do
    throwError "Forbidden imports {blocked}"
  Lean.logInfo m!"Checked {env.header.moduleNames.size} imported modules for OAI Tensor and Price paths."

/-!
Uniform logarithmic averages for the single sextic turn.
The specialization below follows TurnOwn.fixed_band and OrbitFrob.split_window.
The integral argument uses Peak.interchange and follows the integration pattern
of WidthArea. The scale and prime interfaces are from OpenAI math, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace PrimeOrb.TurnMean
open Filter Real NumberField FieldTarget FieldTarget.PrimePairs.RelativeSelector
open AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open MeasureTheory Finset
open scoped Topology Classical ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option linter.concreteInstances false
local notation "K₀" => Discriminant23GaloisField
variable {q : ℕ} {P : ScaleParams}

def turn (p : Nat.Primes) : ℝ := 6 * derivedAverage K₀ p

lemma positive_turn (p : Nat.Primes) : 0 ≤ turn p := by
  obtain ⟨x,hx⟩ := Paper.one_turn
  rw [turn,hx]
  exact mul_nonneg (by norm_num) (primeWeight_nonneg _ _)

def primesAt (x a b : ℝ) :=
  OrbitFrob.segment (exp (-x)) (exp b) \ OrbitFrob.segment (exp (-x)) (exp a)

lemma primesAt_iff {x a b : ℝ} {p : Nat.Primes} :
    p ∈ primesAt x a b ↔ x+a < loc p ∧ loc p ≤ x+b := by
  rw [primesAt,Finset.mem_sdiff,OrbitFrob.mem_segment (exp_pos _),
    OrbitFrob.mem_segment (exp_pos _),not_le]
  have pos := mul_pos (exp_pos (-x)) (ppos p)
  rw [← log_le_log_iff pos (exp_pos b),← log_lt_log_iff (exp_pos a) pos,
    log_mul (exp_pos _).ne' (ppos p).ne',log_exp,log_exp,log_exp,loc]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]

theorem translated {a b : ℝ} (ab : a < b) :
    Tendsto (fun x => ∑ p ∈ primesAt x a b, turn p) atTop (𝓝 (b-a)) := by
  have nz : Nonempty (Layer Sextic.inc) := Fintype.card_pos_iff.mp (by
    rw [Sextic.count]; decide)
  obtain ⟨f,hf,_⟩ := existsContinuation K₀
  obtain ⟨F,hF,_⟩ := existsContinuation (discriminant23QuadraticSubfield : Type)
  obtain ⟨x,hx⟩ := Paper.one_turn
  have an := AxisLayer.analytic Sextic.inc hf hF nz
  rw [← Sextic.mean23,hx,discriminant23_galois_field_finrank] at an
  have lim := OrbitFrob.normalized (by decide) an (exp_pos a) (exp_lt_exp.mpr ab)
  rw [log_exp,log_exp] at lim
  have ht : Tendsto (fun z => exp (-z)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ => exp_pos _⟩
  simpa only [Function.comp_def,primesAt,turn,hx,Nat.cast_ofNat] using lim.comp ht

/-- Switch the two endpoint conventions by squeezing between fixed windows. -/
theorem fixed_cut {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ x in atTop, |cut turn (x+d) - cut turn x - d| ≤ e := by
  let u := min (d/2) (e/2)
  have up : 0 < u := by unfold u; positivity
  have ud : u < d := (min_le_left _ _).trans_lt (by linarith only [hd])
  have ue : u < e := (min_le_right _ _).trans_lt (by linarith only [he])
  have lo := translated (a := 0) (b := d-u) (by linarith only [ud])
  have hi := translated (a := -u) (b := d) (by linarith only [hd,up])
  filter_upwards [lo.eventually (lt_mem_nhds (show d-e < d-u-0 by linarith only [ue])),
    hi.eventually (gt_mem_nhds (show d-(-u) < d+e by linarith only [ue]))] with x a b
  have eq : ∑ p ∈ lower (x+d) \ lower x, turn p = cut turn (x+d) - cut turn x :=
    sum_sdiff_eq_sub fun _ h => mem_lower.mpr
      ((mem_lower.mp h).trans_le (le_add_of_nonneg_right hd.le))
  have l : primesAt x 0 (d-u) ⊆ lower (x+d) \ lower x := by
    intro p hp
    rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt]
    obtain ⟨i,j⟩ := primesAt_iff.mp hp
    constructor <;> linarith only [i,j,up]
  have r : lower (x+d) \ lower x ⊆ primesAt x (-u) d := by
    intro p hp
    rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt] at hp
    exact primesAt_iff.mpr ⟨by linarith only [hp.2,up],hp.1.le⟩
  rw [← eq,abs_le]
  have L := a.le.trans (sum_le_sum_of_subset_of_nonneg l (fun p _ _ => positive_turn p))
  have R := (sum_le_sum_of_subset_of_nonneg r (fun p _ _ => positive_turn p)).trans b.le
  constructor <;> linarith only [L,R]

/-- A common additive remainder for every length, including length zero.
Only one fixed step is needed. The residual step is bounded by positivity. -/
theorem all_cuts {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) :
    ∃ Z : ℝ, ∀ x ≥ Z, ∀ h : ℝ, 0 ≤ h →
      |cut turn (x+h) - cut turn x - h| ≤ δ*h + (1+δ)*d := by
  obtain ⟨Z,step⟩ := eventually_atTop.1 (fixed_cut hd (mul_pos hδ hd))
  refine ⟨Z,fun x hx h hh => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (h/d)
  have bound := (div_lt_iff₀ hd).mp hn
  clear hn
  induction n generalizing x h with
  | zero => simp only [Nat.cast_zero,zero_mul] at bound; exact (hh.not_gt bound).elim
  | succ n ih =>
    have st := abs_le.mp (step x hx)
    by_cases small : h ≤ d
    · have m := cut_mono positive_turn
      have a := m (show x ≤ x+h by linarith only [hh])
      have b := m (show x+h ≤ x+d by linarith only [small])
      rw [abs_le]
      constructor <;> linarith only [a,b,small,hh,st.2,mul_pos hδ hd,mul_nonneg hδ.le hh]
    · rw [Nat.cast_succ] at bound
      have rest := abs_le.mp (ih (x+d) (by linarith only [hx,hd]) (h-d)
        (by linarith only [small]) (by linarith only [bound]))
      rw [show x+d+(h-d) = x+h by ring] at rest
      rw [abs_le]
      constructor <;> linarith only [rest.1,rest.2,st.1,st.2]

theorem uniform_cuts {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ Z : ℝ, ∀ x ≥ Z, ∀ h ≥ c,
      |cut turn (x+h) - cut turn x - h| ≤ ε*h := by
  have dp : 0 < 1+ε/2 := by positivity
  obtain ⟨Z,all⟩ := all_cuts (half_pos he)
    (show 0 < (ε/2*c)/(1+ε/2) by positivity)
  refine ⟨Z,fun x hx h hh => (all x hx h (hc.le.trans hh)).trans ?_⟩
  rw [mul_div_cancel₀ _ dp.ne']
  linarith only [mul_le_mul_of_nonneg_left hh he.le]

#print axioms uniform_cuts

variable {T : Band} {l r b : ℝ}

/-- Exact error transfer. This also permits using a quantitative supplier later. -/
theorem transfer (sub : T.carrier ⊆ Set.Icc (1/b) b) (lr : l ≤ r)
    {w : Nat.Primes → ℝ} {D E : ℝ}
    (h : ∀ v ∈ logs T, |cut w (v-l) - cut w (v-r) - D| ≤ E) :
    |(∫ z in Set.Ioc l r, T.weight (exp z) w) - T.logLength * D| ≤ T.logLength * E := by
  obtain ⟨_,intg,eq⟩ := interchange sub l r w
  have local_bound (v : ℝ) (hv : v ∈ logs T) :
      D-E ≤ slice w l r v ∧ slice w l r v ≤ D+E := by
    rw [Peak.slice,between_sum w (exp_pos _) (exp_le_exp.mpr (sub_le_sub_left lr _)),
      log_exp,log_exp]
    obtain ⟨a,c⟩ := abs_le.mp (h v hv)
    constructor <;> linarith only [a,c]
  have lo := setIntegral_mono_on
    (integrableOn_const (C := D-E) (finite_logs T)) intg (logs_measurable T)
    (fun v hv => (local_bound v hv).1)
  have hi := setIntegral_mono_on intg
    (integrableOn_const (C := D+E) (finite_logs T)) (logs_measurable T)
    (fun v hv => (local_bound v hv).2)
  rw [setIntegral_const,real_logs,smul_eq_mul] at lo hi
  rw [eq,abs_le]
  constructor <;> linarith only [lo,hi]

theorem area_bound {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ Z : ℝ, ∀ {b : ℝ} {T : Band}, T.carrier ⊆ Set.Icc (1/b) b →
      ∀ l r : ℝ, c ≤ r-l → (∀ v ∈ logs T, Z ≤ v-r) →
      |(∫ z in Set.Ioc l r, T.weight (exp z) turn) - T.logLength * (r-l)| ≤
        T.logLength * (ε * (r-l)) := by
  obtain ⟨Z,tail⟩ := uniform_cuts he hc
  refine ⟨Z,fun {_} {_} sub l r width high => transfer sub
    (sub_nonneg.mp (hc.le.trans width)) ?_⟩
  intro v hv
  have a := tail (v-r) (high v hv) (r-l) width
  rwa [show v-r+(r-l) = v-l by ring] at a

theorem core_le (s : Scale q P) : s.core.logLength ≤ log q := by
  rw [← s.regL.fundamental.length,← real_logs,← real_logs]
  exact measureReal_mono (Set.preimage_mono s.regL.core_subset) (finite_logs s.L)

lemma high_slice (s : Scale q P) {v y : ℝ} (hv : v ∈ logs s.core) (hy : exp y ≤ s.b) :
    log s.b ≤ v-(y-log s.X) := by
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  have ml : 0 ≤ log (s.m : ℝ) := log_nonneg (by exact_mod_cast s.m_pos)
  have bl : 0 ≤ log (s.b : ℝ) := log_nonneg (by exact_mod_cast s.b_pos)
  have lo := (s.regL.subset (s.regL.core_subset hv)).1
  change 1/(s.b:ℝ) ≤ exp v at lo
  rw [one_div,← exp_log bp,← exp_neg] at lo
  have hi := (le_log_iff_exp_le bp).mpr hy
  rw [s.X_eq,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [exp_le_exp.mp lo,hi,ml,bl]

/-- Translate without any loss at the endpoints. -/
theorem area_eq (s : Scale q P) (lr : l ≤ r) (inside : Set.Ioc l r ⊆ logs s.H) :
    IntegrableOn (fun y => Paper.turnMass s (exp y)) (Set.Ioc l r) ∧
    (∫ y in Set.Ioc l r, Paper.turnMass s (exp y)) =
      ∫ z in Set.Ioc (l-log s.X) (r-log s.X), s.core.weight (exp z) turn := by
  let f := fun z => s.core.weight (exp z) turn
  have eq : Set.EqOn (fun y => f (y-log s.X)) (fun y => Paper.turnMass s (exp y))
      (Set.Ioc l r) := by
    intro y hy
    dsimp only [f]
    rw [Paper.turn_band _ _ (inside hy),exp_sub,exp_log s.X_pos,
      Band.weight,Band.weight,Finset.mul_sum]
    rfl
  have sub := s.regL.core_subset.trans s.regL.subset
  have le : l-log s.X ≤ r-log s.X := by linarith only [lr]
  have intg : IntervalIntegrable f volume (l-log s.X) (r-log s.X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mpr (interchange sub _ _ turn).1
  have tr := intg.comp_sub_right (log s.X)
  rw [sub_add_cancel,sub_add_cancel] at tr
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le lr).mp tr).congr_fun eq
    measurableSet_Ioc,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc eq,
    ← intervalIntegral.integral_of_le lr,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le le]

/-- The cutoff precedes q, the scale parameters, the core and both endpoints. -/
theorem uniform_mean {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ B : ℕ, ∀ {q : ℕ} {P : ScaleParams} (s : Scale q P), B ≤ s.b →
      ∀ l r : ℝ, c ≤ r-l → Set.Ioc l r ⊆ logs s.H →
      |(∫ y in Set.Ioc l r, Paper.turnMass s (exp y)) / (r-l) - s.core.logLength| ≤
        ε * s.core.logLength := by
  obtain ⟨Z,area⟩ := area_bound he hc
  obtain ⟨B,hB⟩ := exists_nat_gt (exp Z)
  refine ⟨B,fun {_} {_} s hb l r width inside => ?_⟩
  have pos := hc.trans_le width
  have lr := sub_pos.mp pos
  have endpt := (s.regH.subset (inside (show r ∈ Set.Ioc l r from ⟨lr,le_rfl⟩))).2
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have high : Z ≤ log s.b := (le_log_iff_exp_le bp).mpr (hB.le.trans (Nat.cast_le.mpr hb))
  have w : r-log s.X-(l-log s.X) = r-l := by ring
  have est := area (s.regL.core_subset.trans s.regL.subset) (l-log s.X) (r-log s.X)
    (by rwa [w]) (fun v hv => high.trans (high_slice s hv endpt))
  rw [w] at est
  rw [(area_eq s lr.le inside).2,div_sub' pos.ne',
    mul_comm (r-l) s.core.logLength,abs_div,abs_of_pos pos,
    div_le_iff₀ pos]
  exact est.trans_eq (by ring)

#print axioms transfer
#print axioms uniform_mean

/-- Markov on the interior, stated without a measurability assumption on f. -/
lemma low_volume {f : ℝ → ℝ} (lr : l < r) (hi : IntegrableOn f (Set.Ioc l r))
    (hn : ∀ y ∈ Set.Ioc l r, 0 ≤ f y) {A u : ℝ} (ha : 0 < A)
    (hm : (∫ y in Set.Ioc l r, f y) / (r-l) ≤ A-u) :
    (r-l)*u/A ≤ volume.real ({y | f y < A} ∩ Set.Ioo l r) := by
  have nn : 0 ≤ᵐ[volume.restrict (Set.Ioo l r)] f :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy =>
      hn y (Set.Ioo_subset_Ioc_self hy))
  have bound := mul_meas_ge_le_integral_of_nonneg nn
    (hi.mono_set Set.Ioo_subset_Ioc_self) A
  rw [measureReal_restrict_apply' measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc] at bound
  have both := measureReal_union_le (μ := volume) ({y | f y < A} ∩ Set.Ioo l r)
    ({y | A ≤ f y} ∩ Set.Ioo l r)
  have eq : ({y | f y < A} ∩ Set.Ioo l r) ∪ ({y | A ≤ f y} ∩ Set.Ioo l r) =
      Set.Ioo l r := by
    ext y
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,← or_and_right,
      lt_or_ge,true_and]
  rw [eq,Real.volume_real_Ioo_of_le lr.le] at both
  rw [div_le_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left both ha.le,bound,(div_le_iff₀ (sub_pos.mpr lr)).mp hm]

/-- At fixed q, low points occupy a positive fraction in every sufficiently wide interval. -/
theorem uniform_low (q : ℕ) (hq : 1 < q) {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ B : ℕ, ∀ {P : ScaleParams} (s : Scale q P), B ≤ s.b →
      ∀ l r : ℝ, c ≤ r-l → Set.Ioc l r ⊆ logs s.H →
      (r-l)*(η/2)/(log q+η) ≤
        volume.real ({y | Paper.turnMass s (exp y) < log q+η} ∩ Set.Ioo l r) := by
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have hp := div_pos (half_pos hη) hq'
  obtain ⟨B,mean⟩ := uniform_mean hp hc
  refine ⟨B,fun {_} s hb l r width inside => ?_⟩
  have lr := sub_pos.mp (hc.trans_le width)
  apply low_volume lr (area_eq s lr.le inside).1 _ (add_pos hq' hη)
  · have est := (abs_le.mp (mean s hb l r width inside)).2.trans
      (mul_le_mul_of_nonneg_left (core_le s) hp.le)
    rw [div_mul_cancel₀ _ hq'.ne'] at est
    linarith only [est,core_le s]
  · intro y hy
    rw [Paper.turn_band s _ (inside hy),Band.weight,Finset.mul_sum]
    exact sum_nonneg fun p _ => positive_turn p

theorem uniform_dip (q : ℕ) (hq : 1 < q) {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ B : ℕ, ∀ {P : ScaleParams} (s : Scale q P), B ≤ s.b →
      ∀ l r : ℝ, c ≤ r-l → Set.Ioc l r ⊆ logs s.H →
      ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q+η := by
  obtain ⟨B,low⟩ := uniform_low q hq hη hc
  refine ⟨B,fun {_} s hb l r width inside => ?_⟩
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have pos := (div_pos (mul_pos (hc.trans_le width) (half_pos hη))
    (add_pos hq' hη)).trans_le (low s hb l r width inside)
  by_contra! no
  have eq : {y | Paper.turnMass s (exp y) < log q+η} ∩ Set.Ioo l r = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => (no y hy.2).not_gt hy.1
  simp [eq] at pos

#print axioms uniform_low
#print axioms uniform_dip

/-- Every component has an interior dip when regularity is bounded below. -/
theorem components (q : ℕ) (hq : 1 < q) {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ B : ℕ, ∀ {P : ScaleParams} (s : Scale q P), B ≤ s.b → c ≤ P.c →
      ∀ i ∈ s.H.intervals, ∃ u ∈ Set.Ioo i.1 i.2, Paper.turnMass s u < log q+η := by
  obtain ⟨B,dip⟩ := uniform_dip q hq hη hc
  refine ⟨B,fun {_} s hb cp i hi => ?_⟩
  have a := s.H.pos i hi
  have b := a.trans (s.H.lt i hi)
  have sub : Set.Ioc (log i.1) (log i.2) ⊆ logs s.H := by
    intro y hy
    exact s.H.interval_subset hi ⟨((log_lt_iff_lt_exp a).mp hy.1).le,
      (le_log_iff_exp_le b).mp hy.2⟩
  obtain ⟨y,hy,small⟩ := dip s hb _ _ (cp.trans (s.regH.length i hi)) sub
  exact ⟨exp y,⟨(log_lt_iff_lt_exp a).mp hy.1,(lt_log_iff_exp_lt b).mp hy.2⟩,small⟩

#print axioms components

/-- Signed excess of the reversed half-open prime slices over the core. -/
def discrepancy (s : Scale q P) (l r : ℝ) : ℝ :=
  ∫ v in logs s.core, Peak.slice turn (l-log s.X) (r-log s.X) v - (r-l)

/-- Exact normalization, with no positivity or length threshold beyond l ≤ r. -/
theorem signed_identity (s : Scale q P) (lr : l ≤ r) (inside : Set.Ioc l r ⊆ logs s.H) :
    discrepancy s l r =
      (∫ y in Set.Ioc l r, Paper.turnMass s (exp y)) - s.core.logLength * (r-l) := by
  obtain ⟨_,intg,eq⟩ := interchange (s.regL.core_subset.trans s.regL.subset)
    (l-log s.X) (r-log s.X) turn
  rw [discrepancy,integral_sub intg (integrableOn_const (finite_logs s.core)),
    setIntegral_const,smul_eq_mul,real_logs,(area_eq s lr inside).2,eq]

/-- For a strict dip it suffices to control the signed integral, at any scale.
The missing core length contributes to the allowance. -/
theorem signed_dip (s : Scale q P) (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    {A : ℝ} (below : discrepancy s l r < (r-l)*(A-s.core.logLength)) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < A := by
  by_contra! high
  have lower := setIntegral_mono_on
    (integrableOn_const (C := A) (by simp : volume (Set.Ioo l r) ≠ ⊤))
    ((area_eq s lr.le inside).1.mono_set Set.Ioo_subset_Ioc_self)
    measurableSet_Ioo high
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le lr.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc] at lower
  rw [signed_identity s lr.le inside] at below
  linarith only [below,lower]

theorem fixed_parameters (q : ℕ) (hq : 1 < q) (P : ScaleParams) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in Scale.large q P, ∃ u ∈ s.H.carrier, Paper.turnMass s u < log q+η := by
  obtain ⟨B,each⟩ := components q hq hη P.c_pos
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B)] with s hb
  have ml : 0 < log s.m := log_pos (by exact_mod_cast (show 1 < s.m from s.m_ge))
  have card : 0 < s.H.intervals.card := Nat.cast_pos.mp
    ((mul_pos P.c_pos ml).trans_le s.regH.le_card)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp card
  obtain ⟨u,hu,low⟩ := each s hb le_rfl i hi
  exact ⟨u,s.H.interval_subset hi (Set.Ioo_subset_Icc_self hu),low⟩

#print axioms signed_identity
#print axioms signed_dip
#print axioms fixed_parameters
end PrimeOrb.TurnMean

