import TurnFront

/- The filtering and trim construction follows OrbArithmetic.Varying.regular
in TurnGeometry. Charging omitted cells and retained cells separately inside
the same sum saves the second copy of the error and permits the full count. -/
noncomputable section
namespace PrimeOrb.Keep30
open Real Finset FieldTarget AxisInterior
open private shift from AxisTrim
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000

open Set Finset
/- Variant of AxisTrim.trim retaining closed middle segments. -/
theorem shave (L : Band) {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (hl : ∀ I ∈ L.intervals, 1/b ≤ I.1)
    (hw : ∀ I ∈ L.intervals, 2*δ < I.2-I.1) :
    ∃ C : Band, C.carrier ⊆ L.carrier ∧
      (∀ x ∈ C.carrier, Deep L (δ/2) x) ∧
      L.logLength - L.card * (2*b*δ) ≤ C.logLength ∧
      ∀ i ∈ L.intervals, ∀ x, i.1+δ ≤ x → x ≤ i.2-δ → x ∈ C.carrier := by
  let f (I : ℝ × ℝ) := (if Deep L δ I.1 then I.1 else I.1+δ,
    if Deep L δ I.2 then I.2 else I.2-δ)
  have left (I : ℝ × ℝ) : I.1 ≤ (f I).1 ∧ (f I).1 ≤ I.1 + δ := by
    dsimp only [f]
    split <;> constructor <;> linarith only [hd]
  have right (I : ℝ × ℝ) : I.2-δ ≤ (f I).2 ∧ (f I).2 ≤ I.2 := by
    dsimp only [f]
    split <;> constructor <;> linarith only [hd]
  have width (I) (hi : I ∈ L.intervals) : (f I).1 < (f I).2 := by
    linarith only [(left I).2,(right I).1,hw I hi]
  have apart (I) (hi : I ∈ L.intervals) (J) (hj : J ∈ L.intervals) (hne : I ≠ J) :
      (f I).2 ≤ (f J).1 ∨ (f J).2 ≤ (f I).1 :=
    (L.separated _ hi _ hj hne).imp
      (fun h => (right I).2.trans (h.trans (left J).1))
      (fun h => (right J).2.trans (h.trans (left I).1))
  have inj : Set.InjOn f L.intervals := by
    intro I hi J hj eq
    by_contra h
    rcases apart I hi J hj h with h'|h'
    · rw [eq] at h'
      exact (width J hj).not_ge h'
    · rw [eq] at h'
      exact (width J hj).not_ge h'
  let C : Band := {
    intervals := L.intervals.image f
    pos := by
      intro a ha
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
      exact (L.pos I hi).trans_le (left I).1
    lt := by
      intro a ha
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
      exact width I hi
    separated := by
      intro a ha b hb' hne
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hb'
      exact apart I hi J hj (fun e => hne (congrArg f e)) }
  refine ⟨C,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,h⟩ := C.mem_carrier.mp hx
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
    exact L.interval_subset hi ⟨(left I).1.trans h.1,h.2.trans (right I).2⟩
  · intro x hx y hy
    obtain ⟨a,ha,h⟩ := C.mem_carrier.mp hx
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h1,h2⟩ := abs_le.mp hy
    rcases le_or_gt y I.1 with hyl|hyl
    · have hl' : Deep L δ I.1 := by
        by_contra hn
        have hle := h.1
        simp only [f,ite_eq_right hn] at hle
        linarith only [hle,h1,hyl,hd]
      exact hl' y (abs_le.mpr ⟨by linarith only [h1,hd,(left I).1,h.1],
        by linarith only [hyl,hd]⟩)
    rcases le_or_gt I.2 y with hyr|hyr
    · have hr' : Deep L δ I.2 := by
        by_contra hn
        have hle := h.2
        simp only [f,ite_eq_right hn] at hle
        linarith only [hle,h2,hyr,hd]
      exact hr' y (abs_le.mpr ⟨by linarith only [hyr,hd],
        by linarith only [h2,hd,(right I).2,h.2]⟩)
    exact interior_maximal (Ioo_subset_Icc_self.trans (L.interval_subset hi))
      isOpen_Ioo ⟨hyl,hyr⟩
  · have loss (I) (hi : I ∈ L.intervals) :
        log I.2 - log I.1 - 2*b*δ ≤ log (f I).2 - log (f I).1 := by
      have h₁ := shift hb hd.le (hl I hi) (left I).1 (left I).2
      have h₂ := shift hb hd.le (((hl I hi).trans (left I).1).trans (width I hi).le)
        (right I).2 (by linarith only [(right I).1])
      linarith only [h₁,h₂]
    have h := Finset.sum_le_sum loss
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    unfold Band.logLength
    dsimp only [C]
    rwa [sum_image inj]
  · intro i hi x lo up
    exact C.mem_carrier.mpr ⟨f i,Finset.mem_image_of_mem f hi,(left i).2.trans lo,
      up.trans (right i).1⟩

theorem discard (L : Band) {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (hl : ∀ i ∈ L.intervals, 1/b ≤ i.1) :
    ∃ C : Band, C.carrier ⊆ L.carrier ∧
      (∀ x ∈ C.carrier, Deep L (δ/2) x) ∧
      L.logLength - L.card * (2*b*δ) ≤ C.logLength ∧
      ∀ i ∈ L.intervals, ∀ x, i.1+δ < x → x < i.2-δ → x ∈ C.carrier := by
  let I := L.intervals.filter (fun i => 2*δ < i.2-i.1)
  have sub : I ⊆ L.intervals := Finset.filter_subset ..
  let T : Band := ⟨I,fun i hi => L.pos _ (sub hi),fun i hi => L.lt _ (sub hi),
    fun i hi j hj => L.separated _ (sub hi) _ (sub hj)⟩
  have holds : T.carrier ⊆ L.carrier := by
    intro x hx
    obtain ⟨i,hi,h⟩ := T.mem_carrier.mp hx
    exact L.mem_carrier.mpr ⟨i,sub hi,h⟩
  obtain ⟨C,hc,deep,len,keep⟩ := shave T hd hb (fun i hi => hl _ (sub hi))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨C,hc.trans holds,fun x hx y hy => interior_mono holds (deep x hx y hy),?_,?_⟩
  rotate_left
  ·
    intro i hi x lo up
    exact keep _ (Finset.mem_filter.mpr ⟨hi,by linarith⟩) _ lo.le up.le
  apply le_trans _ len
  change (∑ i ∈ L.intervals, (log i.2 - log i.1)) -
    (L.intervals.card:ℝ) * (2*b*δ) ≤
    (∑ i ∈ I, (log i.2 - log i.1)) - (I.card:ℝ) * (2*b*δ)
  have form (F : Finset (ℝ × ℝ)) :
      (∑ i ∈ F, (log i.2 - log i.1)) - (F.card:ℝ)*(2*b*δ) =
      ∑ i ∈ F, (log i.2 - log i.1 - 2*b*δ) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  rw [form,form]
  unfold I
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro i hi
  split
  · exact le_rfl
  next low =>
    have h := shift hb (by positivity : 0 ≤ 2*δ) (hl i hi) (L.lt _ hi).le
      (by linarith only [low])
    linarith only [h]

/-- The full m^100 count, without imposing a lower bound on cell widths. -/
theorem regular {b m q : ℕ} (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b) (count : L.card ≤ m^100)
    (loss : 4*(b:ℝ)*L.card/(m:ℝ)^100 ≤ 1/(m:ℝ)^3) :
    ∃ C : Band, RegularL b m q L C ∧
      L.logLength - C.logLength ≤ 4*(b:ℝ)*L.card/(m:ℝ)^100 ∧
      ∀ i ∈ L.intervals, ∀ x, i.1+2/(m:ℝ)^100 < x → x < i.2-2/(m:ℝ)^100 → x ∈ C.carrier := by
  have hl (i) (hi : i ∈ L.intervals) : 1/(b:ℝ) ≤ i.1 :=
    (dom (L.interval_subset hi ⟨le_rfl,(L.lt i hi).le⟩)).1
  obtain ⟨C,sub,deep,len,keep⟩ := discard L (by positivity : 0 < 2 / (m:ℝ)^100) hb hl
  have eq : (L.card:ℝ)*(2*b*(2/(m:ℝ)^100)) = 4*(b:ℝ)*L.card/(m:ℝ)^100 := by ring
  rw [eq] at len
  refine ⟨C,⟨dom,count,fund,sub,?_,?_⟩,by linarith only [len],keep⟩
  · intro x hx y hy
    exact deep _ hx _ (hy.trans_eq (by ring))
  · rw [fund.length] at len
    exact (sub_le_sub_left loss _).trans len


#print axioms regular
end PrimeOrb.Keep30

namespace PrimeOrb.Keep30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
theorem physical_margin {x b M : ℝ} (bp : 0 < b) (mp : 0 < M)
    (low : -log b ≤ x) :
    3/M^100 ≤ exp (x+3*b/M^100) - exp x := by
  have h := exp_le_exp.mpr low
  rw [exp_neg,exp_log bp] at h
  have h₁ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3*b/M^100)
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (3*b/M^100)) (exp_pos x).le
  have eq : b⁻¹ * (3*b/M^100) = 3/M^100 := by field_simp
  rw [exp_add]
  linarith only [h₁,h₂,eq]

def extended (b m X r h : ℝ) (p : Nat.Primes) :=
  (exp (r-log X + loc p - h - 3*b/m^100), exp (r-log X + loc p + 3*b/m^100))

/-- In logarithmic form these are exactly the inequalities defining
the retained prime range. -/
theorem retained {b m X r h d : ℝ} (p : Nat.Primes) (bp : 0 < b) (mp : 0 < m)
    (low : log X-r-log b + h+4*b/m^100 ≤ loc p)
    (hi : loc p ≤ log X-r-log b+d-4*b/m^100) (width : d ≤ 2*log b) :
    1/b ≤ (extended b m X r h p).1 ∧ (extended b m X r h p).2 ≤ b := by
  have e : 3*b/m^100 ≤ 4*b/m^100 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  change 1/b ≤ exp _ ∧ exp _ ≤ b
  rw [one_div,← exp_log bp,← exp_neg,exp_le_exp,exp_le_exp,exp_log bp]
  constructor <;> linarith

/-- One trim works for every position, including both closed endpoints,
and every member of a retained prime list. -/
theorem survive {b m q : ℕ} (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b) (count : L.card ≤ m^100)
    (loss : 4*(b:ℝ)*L.card/(m:ℝ)^100 ≤ 1/(m:ℝ)^3)
    (X r h : ℝ) (P : Finset Nat.Primes)
    (protect : ∀ p ∈ P, extended b m X r h p ∈ L.intervals) :
    ∃ C : Band, RegularL b m q L C ∧
      ∀ v ∈ Set.Icc (r-h) r, (∑ p ∈ P, turn p) ≤ C.weight (exp (v-log X)) turn := by
  obtain ⟨C,reg,_,keep⟩ := regular hb hm L fund dom count loss
  refine ⟨C,reg,?_⟩
  intro v hv
  rw [Band.weight]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => positive_turn p)
  intro p hp
  have mem := protect _ hp
  let A := r-log X+loc p-h-3*(b:ℝ)/(m:ℝ)^100
  let B := r-log X+loc p
  have edge : 1/(b:ℝ) ≤ exp A :=
    (dom (L.interval_subset mem ⟨le_rfl,(L.lt _ mem).le⟩)).1
  rw [one_div,← exp_log hb,← exp_neg,exp_le_exp] at edge
  have ab : A ≤ B := by
    unfold A B
    have e : 0 < 3*(b:ℝ)/(m:ℝ)^100 := by positivity
    linarith [hv.1,hv.2]
  have lo := physical_margin hb hm edge
  have hi := physical_margin hb hm (edge.trans ab)
  have lt : 2/(m:ℝ)^100 < 3/(m:ℝ)^100 :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  apply C.mem_primes.mpr
  rw [show exp (v-log X)*(p.val:ℝ) = exp (v-log X + loc p) by rw [exp_add,loc,exp_log (ppos p)]]
  apply keep _ mem
  · change exp A + _ < _
    have e : A+3*(b:ℝ)/(m:ℝ)^100 ≤ v-log X+loc p := by unfold A; linarith [hv.1]
    exact lt_of_lt_of_le (by linarith only [lt,lo]) (exp_le_exp.mpr e)
  · change _ < exp (B+3*(b:ℝ)/(m:ℝ)^100) - _
    have e : v-log X+loc p ≤ B := by unfold B; linarith [hv.2]
    exact lt_of_le_of_lt (exp_le_exp.mpr e) (by linarith only [lt,hi])
#print axioms retained
#print axioms survive
end PrimeOrb.Keep30


namespace PrimeOrb.Keep30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
/- Period deficit comparison and visibility calculation from Trim30,
specialized below to a single mixture over all test windows. -/
def visible (b X : ℝ) :=
  (upTo (log X + 2*log b)).filter fun p => log X - 2*log b ≤ loc p

theorem actual {b : ℝ} (bp : 0 < b) (X : ℝ) (B : Band)
    (dom : B.carrier ⊆ Set.Icc (1/b) b) {v : ℝ} (lo : -log b ≤ v) (hi : v ≤ log b) :
    readMass (visible b X) turn (fun p => loc p-log X) (logs B) v =
      B.weight (exp (v-log X)) turn := by
  rw [← read_forward dom turn (show -log b-log X ≤ v-log X by linarith),read_eq,read_eq]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [visible,Finset.mem_filter,mem_upTo]
  rw [show v+(loc p-log X) = v-log X+loc p by ring]
  constructor
  · rintro ⟨⟨a,_⟩,h⟩
    exact ⟨by linarith only [a],h⟩
  · rintro ⟨a,h⟩
    have low := (dom (show exp (v-log X+loc p) ∈ B.carrier from h)).1
    rw [one_div,← exp_log bp,← exp_neg] at low
    have le := exp_le_exp.mp low
    exact ⟨⟨by linarith only [a],by linarith only [le,hi]⟩,h⟩
/-- Count nonnegative deficits instead of invoking almost-everywhere uniqueness.
Coverage supplies one lift for each residue, and extra copies only add cost. -/
theorem upper {q : ℕ} (q1 : 1 < (q:ℝ)) (R : ℝ)
    (L : Band) (fund : L.Fundamental q) (slab : logs L ⊆ Set.Icc (-R) R)
    (g u : ℝ → ℝ) (W : ℝ) (cap : ∀ x ∈ logs L, g x ≤ W)
    (gi : IntegrableOn g (logs L)) (ui : IntegrableOn u (Set.Ioc 0 (log q)))
    (best : ∀ᵐ x ∂volume, x ∈ Set.Ioc 0 (log q) → ∀ k : ℤ, x+k*log q ∈ logs L →
      g (x+k*log q) ≤ u x) :
    (∫ x in logs L, g x) ≤ (∫ x in Set.Ioc 0 (log q), u x) := by
  let Q := log q
  have qp : 0 < Q := log_pos q1
  let D := (logs L).indicator (fun x => W-g x)
  have di : Integrable D :=
    (integrable_indicator_iff (logs_measurable L)).mpr
      ((integrableOn_const (C := W) (finite_logs L)).sub gi)
  have dp (x) : 0 ≤ D x := by
    unfold D
    by_cases hx : x ∈ logs L
    · rw [Set.indicator_of_mem hx]; exact sub_nonneg.mpr (cap x hx)
    · rw [Set.indicator_of_notMem hx]
  let K := Finset.Icc ⌊(-R-Q)/Q⌋ ⌈R/Q⌉
  let I := fun k : ℤ => Set.Ioc (0+k*Q) (Q+k*Q)
  have dis : (K : Set ℤ).PairwiseDisjoint I := by
    intro k _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h (a b : ℤ) (lt : a < b) : Q + a*Q ≤ 0 + b*Q := by
      have ord : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      linarith only [mul_le_mul_of_nonneg_right ord qp.le]
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact hy.1.not_ge (hx.2.trans (h k j lt))
    · exact hx.1.not_ge (hy.2.trans (h j k lt))
  have it (k : ℤ) : IntegrableOn (fun x => D (x+k*Q)) (Set.Ioc 0 Q) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le qp.le).mp
    exact (IntervalIntegrable.comp_add_right_iff (f := D) (c := (k:ℝ)*Q)).mpr
      di.intervalIntegrable
  obtain ⟨cover,len⟩ := fund
  have point : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 Q), W-u x ≤ ∑ k ∈ K, D (x+k*Q) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [best] with x bx
    intro hx
    obtain ⟨k,hk⟩ := cover _ (exp_pos x)
    have qq := zero_lt_one.trans q1
    have mem : x + k*Q ∈ logs L := by
      change exp (x + k*log q) ∈ L.carrier
      rw [exp_add,← log_zpow,exp_log (zpow_pos qq _)]
      exact hk
    obtain ⟨a,b⟩ := slab mem
    have kk : k ∈ K := by
      apply Finset.mem_Icc.mpr
      constructor
      · have low : (-R-Q)/Q ≤ (k:ℝ) := (div_le_iff₀ qp).mpr (by linarith [hx.2])
        exact_mod_cast ((Int.floor_le _).trans low)
      · have high : (k:ℝ) ≤ R/Q := (le_div_iff₀ qp).mpr (by linarith [hx.1])
        exact_mod_cast (high.trans (Int.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : ℤ => D (x+j*Q))
      (fun j _ => dp _) kk)
    unfold D
    rw [Set.indicator_of_mem mem]
    exact sub_le_sub_left (bx hx k mem) _
  have h := integral_mono_ae
    ((integrableOn_const (C := W) (by simp : volume (Set.Ioc 0 Q) ≠ ⊤)).sub ui)
    (integrable_finsetSum K (fun k _ => it k)) point
  have full : (∫ x in ⋃ k ∈ K, I k, D x) ≤ ∫ x, D x :=
    setIntegral_le_integral di (Filter.Eventually.of_forall dp)
  rw [integral_biUnion_finset K (fun k _ => show MeasurableSet (I k) from measurableSet_Ioc)
        dis (fun _ _ => di.integrableOn)] at full
  have shift (k : ℤ) : (∫ x in Set.Ioc 0 Q, D (x+k*Q)) = ∫ y in I k, D y := by
    rw [← intervalIntegral.integral_of_le qp.le,intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le (show 0+k*Q ≤ Q+k*Q by linarith)]
  change (∫ x in Set.Ioc 0 Q, W-u x) ≤ ∫ x in Set.Ioc 0 Q, ∑ k ∈ K, D (x+k*Q) at h
  rw [integral_finsetSum K (fun k _ => it k)] at h
  simp_rw [shift] at h
  have final := h.trans full
  unfold D at final
  rw [integral_indicator (logs_measurable L),
      integral_sub (integrableOn_const (C := W) (by simp : volume (Set.Ioc 0 Q) ≠ ⊤)) ui,
      integral_sub (integrableOn_const (C := W) (finite_logs L)) gi,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
      Real.volume_real_Ioc_of_le qp.le,real_logs,len,sub_zero] at final
  dsimp [Q] at final
  linarith only [final]
def score (X l r : ℝ) (C : Band) := ∫ x in Set.Ioc l r, C.weight (exp (x-log X)) turn

def price (b X l r : ℝ) (x : ℝ) :=
  readMass (visible b X) turn (fun p => -(loc p-log X)) (Set.Ioc l r) x

theorem dual {q : ℕ} (q1 : 1 < (q:ℝ)) {b : ℝ} (hb : 0 < b) (X : ℝ)
    {ι : Type} [Fintype ι] (l r w : ι → ℝ) (pw : ∀ i, 0 ≤ w i)
    (ll : ∀ i, -log b ≤ l i) (rr : ∀ i, r i ≤ log b)
    (L C : Band) (fund : L.Fundamental q) (dom : L.carrier ⊆ Set.Icc (1/b) b)
    (sub : C.carrier ⊆ L.carrier)
    (u : ℝ → ℝ) (ui : IntegrableOn u (Set.Ioc 0 (log q)))
    (best : ∀ x ∈ Set.Ioc 0 (log q), ∀ k : ℤ, x+k*log q ∈ Set.Icc (-log b) (log b) →
      (∑ i, w i * price b X (l i) (r i) (x+k*log q)) ≤ u x) :
    (∑ i, w i * score X (l i) (r i) C) ≤ ∫ x in Set.Ioc 0 (log q), u x := by
  let g := fun x => ∑ i, w i * price b X (l i) (r i) x
  let W := ∑ p ∈ visible b X, turn p
  have slab : logs L ⊆ Set.Icc (-log b) (log b) := by
    intro x hx
    obtain ⟨lo,hi⟩ := dom (show exp x ∈ L.carrier from hx)
    rw [one_div,← exp_log hb,← exp_neg] at lo
    exact ⟨exp_le_exp.mp lo,(le_log_iff_exp_le hb).mpr hi⟩
  have int (T : Band) (i : ι) : IntegrableOn
      (fun x => w i * price b X (l i) (r i) x) (logs T) :=
    (read_int _ _ _ (finite_logs T) measurableSet_Ioc).const_mul _
  have gi : IntegrableOn g (logs L) := integrable_finsetSum _ (fun i _ => int L i)
  have pos (x : ℝ) : 0 ≤ g x := by
    refine sum_nonneg fun i _ => mul_nonneg (pw i) ?_
    rw [price,read_eq]
    exact sum_nonneg fun p _ => positive_turn p
  have cap (x) (_ : x ∈ logs L) : g x ≤ ∑ i, w i * W := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pw i)
    rw [price,read_eq]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h |>.1) (fun p _ _ => positive_turn p)
  have eq (i : ι) : score X (l i) (r i) C = ∫ x in logs C, price b X (l i) (r i) x := by
    have e : (∫ x in Set.Ioc (l i) (r i), readMass (visible b X) turn
        (fun p => loc p-log X) (logs C) x) = score X (l i) (r i) C :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
        actual hb X C (sub.trans dom) ((ll i).trans hx.1.le) (hx.2.trans (rr i)))
    rw [← e,Peak.swap _ _ _ measurableSet_Ioc (logs_measurable C) (by simp) (finite_logs C)]
    rfl
  have rep : (∑ i, w i * score X (l i) (r i) C) = ∫ x in logs C, g x := by
    unfold g
    rw [integral_finsetSum univ (fun i _ => int C i)]
    exact sum_congr rfl fun i _ => by rw [eq,integral_const_mul]
  rw [rep]
  refine (setIntegral_mono_set gi (Eventually.of_forall pos) ?_).trans
    (upper q1 _ L fund slab g u _ cap gi ui (Eventually.of_forall fun x hx k hk =>
      best x hx k (slab hk)))
  exact Eventually.of_forall fun x hx => sub hx
#print axioms dual
end PrimeOrb.Keep30


namespace PrimeOrb.Keep30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

/-- Any mixture bounds every simultaneously achieved normalized level.
No finite-family cardinality or scale growth restriction is required. -/
theorem many_upper {q : ℕ} (q1 : 1 < (q:ℝ)) {b : ℝ} (hb : 0 < b) (X : ℝ)
    {ι : Type} [Fintype ι] (l r d t wt : ι → ℝ) (pw : ∀ i, 0 ≤ wt i)
    (sumone : ∑ i, wt i = 1) (len : ∀ i, l i < r i) (pd : ∀ i, 0 < d i)
    (ll : ∀ i, -log b ≤ l i) (rr : ∀ i, r i ≤ log b)
    (L C : Band) (fund : L.Fundamental q) (dom : L.carrier ⊆ Set.Icc (1/b) b)
    (sub : C.carrier ⊆ L.carrier)
    (u : ℝ → ℝ) (ui : IntegrableOn u (Set.Ioc 0 (log q)))
    (best : ∀ x ∈ Set.Ioc 0 (log q), ∀ k : ℤ, x+k*log q ∈ Set.Icc (-log b) (log b) →
      (∑ i, wt i / ((r i-l i)*d i) * price b X (l i) (r i) (x+k*log q)) ≤ u x)
    (A : ℝ) (level : ∀ i, A ≤ (score X (l i) (r i) C / (r i-l i)-t i)/d i) :
    A ≤ (∫ x in Set.Ioc 0 (log q), u x) - ∑ i, wt i*t i/d i := by
  let w := fun i => wt i / ((r i-l i)*d i)
  have ww (i) : 0 ≤ w i := div_nonneg (pw i) (mul_pos (sub_pos.mpr (len i)) (pd i)).le
  have cost := dual q1 hb X l r w ww ll rr L C fund dom sub u ui best
  rw [le_sub_iff_add_le]
  refine le_trans ?_ cost
  calc
    _ = (∑ i, wt i*A)+(∑ i, wt i*t i/d i) := by rw [← Finset.sum_mul,sumone,one_mul]
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mul_le_mul_of_nonneg_left (level i) (pw i)
      refine (add_le_add_left h _).trans_eq ?_
      unfold w
      have a := sub_pos.mpr (len i)
      have c := pd i
      field_simp
      <;> ring
#print axioms many_upper
end PrimeOrb.Keep30


namespace PrimeOrb.Keep30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

/- The finite set of available lifts follows Mesh30.legal_point. -/
theorem legal_point {Q R : ℝ} (qp : 0 < Q) (wide : Q ≤ 2*R) (g : ℝ → ℝ) (x : ℝ) :
    ∃ k : ℤ, x+k*Q ∈ Set.Icc (-R) R ∧
      ∀ j : ℤ, x+j*Q ∈ Set.Icc (-R) R → g (x+j*Q) ≤ g (x+k*Q) := by
  let K := Finset.Icc ⌈(-R-x)/Q⌉ ⌊(R-x)/Q⌋
  have crit (j : ℤ) : j ∈ K ↔ x+j*Q ∈ Set.Icc (-R) R := by
    unfold K
    rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ qp,le_div_iff₀ qp,Set.mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have ne : K.Nonempty := by
    let k := ⌈(-R-x)/Q⌉
    have low := (div_le_iff₀ qp).mp (Int.le_ceil ((-R-x)/Q))
    have hi := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((-R-x)/Q)) qp
    rw [add_mul,div_mul_cancel₀ _ qp.ne'] at hi
    exact ⟨k,(crit k).mpr (by unfold k; constructor <;> linarith)⟩
  obtain ⟨k,hk,h⟩ := exists_max_image K (fun j : ℤ => g (x+j*Q)) ne
  exact ⟨k,(crit k).mp hk,fun j hj => h j ((crit j).mpr hj)⟩

theorem measurable_max {Q R : ℝ} (qp : 0 < Q) (wide : Q ≤ 2*R) (g : ℝ → ℝ)
    (gm : Measurable g) (W : ℝ) (cap : ∀ x, 0 ≤ g x ∧ g x ≤ W) :
    ∃ u : ℝ → ℝ, IntegrableOn u (Set.Ioc 0 Q) ∧
      ∀ x, IsGreatest {y | ∃ k : ℤ, x+k*Q ∈ Set.Icc (-R) R ∧ y = g (x+k*Q)} (u x) := by
  choose k ok best using legal_point qp wide g
  let u := fun x => g (x+k x*Q)
  refine ⟨u,?_,fun x => ⟨⟨k x,ok x,rfl⟩,?_⟩⟩
  · have um : Measurable u := by
      apply measurable_of_Ioi
      intro y
      have eq : u ⁻¹' Set.Ioi y = ⋃ j : ℤ, (fun x : ℝ => x+j*Q) ⁻¹'
          (Set.Icc (-R) R ∩ (g ⁻¹' Set.Ioi y)) := by
        ext x
        constructor
        · intro h
          exact Set.mem_iUnion.mpr ⟨k x,ok x,h⟩
        · intro h
          obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
          exact lt_of_lt_of_le (show y < g (x+j*Q) from hj.2) (best _ _ hj.1)
      rw [eq]
      exact MeasurableSet.iUnion fun _ =>
        (measurableSet_Icc.inter (gm measurableSet_Ioi)).preimage (measurable_id.add_const _)
    refine Integrable.mono' (integrableOn_const (C := W) (by simp : volume (Set.Ioc 0 Q) ≠ ⊤))
      um.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ u x from (cap _).1)]
    exact (cap _).2
  · rintro _ ⟨j,hj,rfl⟩
    exact best _ _ hj
#print axioms measurable_max

theorem mixture {q : ℕ} (q1 : 1 < (q:ℝ)) {b : ℝ} (hb : 0 < b) (X : ℝ)
    (wide : log q ≤ 2*log b)
    {ι : Type} [Fintype ι] (l r d t wt : ι → ℝ) (pw : ∀ i, 0 ≤ wt i)
    (sumone : ∑ i, wt i = 1) (len : ∀ i, l i < r i) (pd : ∀ i, 0 < d i)
    (ll : ∀ i, -log b ≤ l i) (rr : ∀ i, r i ≤ log b) :
    ∃ u : ℝ → ℝ, IntegrableOn u (Set.Ioc 0 (log q)) ∧
      (∀ x, IsGreatest {y | ∃ k : ℤ, x+k*log q ∈ Set.Icc (-log b) (log b) ∧
        y = ∑ i, wt i / ((r i-l i)*d i) * price b X (l i) (r i) (x+k*log q)} (u x)) ∧
      ∀ L C : Band, L.Fundamental q → L.carrier ⊆ Set.Icc (1/b) b → C.carrier ⊆ L.carrier →
      ∀ A : ℝ, (∀ i, A ≤ (score X (l i) (r i) C / (r i-l i)-t i)/d i) →
      A ≤ (∫ x in Set.Ioc 0 (log q), u x) - ∑ i, wt i*t i/d i := by
  let w := fun i => wt i / ((r i-l i)*d i)
  have ww (i) : 0 ≤ w i := div_nonneg (pw i) (mul_pos (sub_pos.mpr (len i)) (pd i)).le
  let W := ∑ p ∈ visible b X, turn p
  let g := fun x => ∑ i, w i * price b X (l i) (r i) x
  have gm : Measurable g := by
    apply Finset.measurable_fun_sum
    intro i _
    apply Measurable.const_mul
    unfold price readMass
    exact Finset.measurable_fun_sum _ fun p _ =>
      measurable_const.indicator (Peak.meas measurableSet_Ioc _)
  have cap (x) : 0 ≤ g x ∧ g x ≤ ∑ i, w i * W := by
    constructor
    · refine sum_nonneg fun i _ => mul_nonneg (ww i) ?_
      rw [price,read_eq]
      exact sum_nonneg fun p _ => positive_turn p
    · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ww i)
      rw [price,read_eq]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h |>.1) (fun p _ _ => positive_turn p)
  obtain ⟨u,ui,high⟩ := measurable_max (log_pos q1) wide g gm _ cap
  refine ⟨u,ui,high,?_⟩
  intro L C fund dom sub A level
  exact many_upper q1 hb X l r d t wt pw sumone len pd ll rr L C fund dom sub u ui
    (fun x _ j hj => (high x).2 ⟨j,hj,rfl⟩) A level
#print axioms mixture
end PrimeOrb.Keep30



namespace PrimeOrb.Keep30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

variable {q : ℕ} {P : ScaleParams} {ι : Type} [Nonempty ι]
  (s : Scale q P) (l r d t : ι → ℝ)

def levels : Set ℝ :=
  {A | ∃ L C : Band, RegularL s.b s.m q L C ∧
    ∀ i, A ≤ (score s.X (l i) (r i) C / (r i-l i)-t i)/d i}

def prices : Set ℝ :=
  {Y | ∃ (n : ℕ) (f : Fin n → ι) (w : Fin n → ℝ) (u : ℝ → ℝ),
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ IntegrableOn u (Set.Ioc 0 (log q)) ∧
    (∀ x, IsGreatest {y | ∃ k : ℤ, x+k*log q ∈ Set.Icc (-log s.b) (log s.b) ∧
      y = ∑ j, w j / ((r (f j)-l (f j))*d (f j)) *
        price s.b s.X (l (f j)) (r (f j)) (x+k*log q)} (u x)) ∧
    Y = (∫ x in Set.Ioc 0 (log q), u x) - ∑ j, w j*t (f j)/d (f j)}

/-- The upper side of (manyerror), for an arbitrary family, with the value
written as a supremum of jointly feasible levels. -/
theorem weak_duality (q1 : 1 < (q:ℝ)) (wide : log q ≤ 2*log s.b)
    (len : ∀ i, l i < r i) (pd : ∀ i, 0 < d i)
    (ll : ∀ i, -log s.b ≤ l i) (rr : ∀ i, r i ≤ log s.b)
    {g H : ℝ} (gp : 0 < g) (hp : 0 ≤ H) (hd : ∀ i, g ≤ (r i-l i)*d i)
    (ht : ∀ i, t i ≤ H) :
    0 ≤ sInf (prices s l r d t) - sSup (levels s l r d t) := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have e : (levels s l r d t).Nonempty := by
    refine ⟨-(2*log s.b*H/g),s.L,s.core,s.regL,?_⟩
    intro i
    have pos : 0 ≤ score s.X (l i) (r i) s.core := by
      refine setIntegral_nonneg measurableSet_Ioc fun x _ => ?_
      rw [Band.weight]
      exact sum_nonneg fun p _ => positive_turn p
    have val := div_nonneg pos (sub_pos.mpr (len i)).le
    have dc : H ≤ (2*log s.b*H/g)*d i := by
      rw [div_mul_eq_mul_div,le_div_iff₀ gp]
      calc
        _ ≤ H*((r i-l i)*d i) := mul_le_mul_of_nonneg_left (hd i) hp
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left
            (show r i-l i ≤ 2*log s.b by linarith [ll i,rr i]) (mul_nonneg hp (pd i).le)
          linarith
    rw [le_div_iff₀ (pd i),neg_mul]
    linarith only [val,dc,ht i]
  have ne : (prices s l r d t).Nonempty := by
    let f := fun _ : Fin 1 => Classical.arbitrary ι
    let w := fun _ : Fin 1 => (1:ℝ)
    have pos (i) : 0 ≤ w i := zero_le_one
    have total : ∑ i, w i = 1 := by simp [w]
    obtain ⟨u,ui,high,_⟩ := mixture q1 bp s.X wide (l ∘ f) (r ∘ f) (d ∘ f) (t ∘ f) w pos total
      (fun i => len _) (fun i => pd _) (fun i => ll _) (fun i => rr _)
    exact ⟨_,1,f,w,u,pos,total,ui,high,rfl⟩
  have bound (A) (ha : A ∈ levels s l r d t) (Y) (hy : Y ∈ prices s l r d t) : A ≤ Y := by
    obtain ⟨L,C,reg,level⟩ := ha
    obtain ⟨n,f,w,u,pos,total,ui,high,rfl⟩ := hy
    exact many_upper q1 bp s.X (l ∘ f) (r ∘ f) (d ∘ f) (t ∘ f) w pos total
      (fun i => len _) (fun i => pd _) (fun i => ll _) (fun i => rr _)
      L C reg.fundamental reg.subset reg.core_subset u ui
      (fun x _ j hj => (high x).2 ⟨j,hj,rfl⟩) A (fun j => level (f j))
  exact sub_nonneg.mpr (csSup_le e fun A ha => le_csInf ne (bound A ha))
#print axioms weak_duality
end PrimeOrb.Keep30

