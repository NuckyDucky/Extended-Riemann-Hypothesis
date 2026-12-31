import TurnFront
/- Local scale algebra follows TurnSlack.half_factor. Core containment follows
TurnSquare.core_subset. Translation uses TurnIntegral.read_back and TurnMean.area_eq
with variable end points and the finite positive part instead of a uniform bound. -/
noncomputable section
namespace PrimeOrb.Dyadic30
open Filter Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def lowerY := log s.X - 2*log s.b
def upperY := log s.X + 2*log s.b
def start (r : ℝ) := -log s.b + (log s.X-r)
def mass (v : ℝ) := s.core.weight (exp (v-log s.X)) turn
def excess (h x : ℝ) := max (Peak.slice turn (-h) 0 x - h) 0

/-- Any certified upper bound on the printed one-scale maximum can be used. -/
def Dyadic (h D : ℝ) : Prop :=
  ∀ y ∈ Set.Icc (lowerY s) (upperY s-h),
    exp (y/2) * (∫ v in Set.Ioc y (upperY s-h), excess h v) ≤ D

theorem intExcess (h y Y : ℝ) : IntegrableOn (excess h) (Set.Icc y (Y-h)) := by
  have eq : Set.EqOn (readMass (upTo Y) turn (fun p => -loc p) (Set.Ioc (-h) 0))
      (Peak.slice turn (-h) 0) (Set.Icc y (Y-h)) := by
    intro x hx
    rw [read_eq,Peak.slice]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans ?_
    rw [mem_upTo,Set.mem_Ioc,betweenPrimes,Finset.mem_sdiff,mem_lower,mem_lower,
      log_exp,log_exp,not_lt]
    constructor
    · rintro ⟨_,a,c⟩
      constructor <;> linarith only [a,c]
    · rintro ⟨a,c⟩
      refine ⟨?_,?_,?_⟩ <;> linarith only [a,c,hx.2]
  have vol : volume (Set.Icc y (Y-h)) ≠ ⊤ := by simp
  have i := (read_int _ _ _ vol measurableSet_Ioc).congr_fun eq measurableSet_Icc
  exact (i.sub (integrableOn_const (C := h) vol)).pos_part

theorem core_sub : logs s.core ⊆ Set.Icc (-log s.b) (log s.b) := by
  intro v hv
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  obtain ⟨lo,hi⟩ := s.regL.subset (s.regL.core_subset (show exp v ∈ s.core.carrier from hv))
  rw [one_div,← exp_log bp,← exp_neg] at lo
  exact ⟨exp_le_exp.mp lo,(le_log_iff_exp_le bp).mpr hi⟩

theorem mass_int (l r : ℝ) (lr : l ≤ r) :
    IntervalIntegrable (mass s) volume l r ∧
    (∫ v in l..r, mass s v) - s.core.logLength * (r-l) = discrepancy s l r := by
  obtain ⟨i,j,eq⟩ := interchange (s.regL.core_subset.trans s.regL.subset)
    (l-log s.X) (r-log s.X) turn
  have ord : l-log s.X ≤ r-log s.X := by linarith
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le ord).mpr i
  have ht := h.comp_sub_right (log s.X)
  rw [sub_add_cancel,sub_add_cancel] at ht
  refine ⟨ht,?_⟩
  unfold mass
  rw [intervalIntegral.integral_comp_sub_right (f := fun z : ℝ => s.core.weight (exp z) turn) (log s.X), intervalIntegral.integral_of_le ord, eq,
    discrepancy,integral_sub j (integrableOn_const (finite_logs s.core)),setIntegral_const,
    smul_eq_mul, real_logs]

theorem dyadic_piece (l r D : ℝ) (lr : l ≤ r) (ll : -log s.b ≤ l) (rr : r ≤ log s.b)
    (bd : Dyadic s (r-l) D) :
    discrepancy s l r ≤ exp (-(start s r)/2) * D := by
  let z := log s.X-r
  let a := -log s.b
  let b := upperY s - (r-l) - z
  have rb : log s.b ≤ b := by unfold b upperY z; linarith
  have ab : a ≤ b := by unfold a; linarith
  have lo : lowerY s ≤ a+z := by unfold lowerY a z; linarith
  have hi : b+z = upperY s - (r-l) := sub_add_cancel _ _
  have d := bd (a+z) ⟨lo,by linarith⟩
  rw [← hi, ← le_div_iff₀' (exp_pos _),div_eq_inv_mul,← exp_neg] at d
  have intg := intExcess (r-l) (a+z) (upperY s)
  rw [← hi] at intg
  have jt := (intervalIntegrable_iff_integrableOn_Icc_of_le (show a+z ≤ b+z by linarith)).mpr intg
  have hi' : IntervalIntegrable (fun v => excess (r-l) (v+z)) volume a b :=
    (IntervalIntegrable.comp_add_right_iff (f := excess (r-l)) (c := z)).mpr jt
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le ab).mp hi'
  have sub : logs s.core ⊆ Set.Icc a b := fun v hv =>
    ⟨(core_sub s hv).1,(core_sub s hv).2.trans rb⟩
  have bound := setIntegral_mono_set hj
    (ae_of_all _ fun v => show 0 ≤ excess (r-l) (v+z) from le_max_right _ _) (ae_of_all _ sub)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le (show a+z ≤ b+z by linarith)] at bound
  rw [neg_div]
  refine le_trans ?_ (bound.trans d)
  have j := (interchange (s.regL.core_subset.trans s.regL.subset)
    (l-log s.X) (r-log s.X) turn).2.1
  apply integral_mono (j.sub (integrableOn_const (C := r-l) (finite_logs s.core))) (hj.mono_set sub)
  intro v
  change Peak.slice turn (l-log s.X) (r-log s.X) v - (r-l) ≤ max (Peak.slice turn (-(r-l)) 0 (v+z) - (r-l)) 0
  refine le_trans ?_ (le_max_left _ _)
  simp only [Peak.slice,z,sub_zero]
  rw [show v-(r-log s.X) = v+(log s.X-r) by ring,
      show v-(l-log s.X) = v+(log s.X-r)- -(r-l) by ring]

#print axioms intExcess
#print axioms mass_int
#print axioms dyadic_piece

def tail (y : ℝ) := (upTo (upperY s)).filter (fun p => y ≤ loc p)

def TailBound (W : ℝ) : Prop :=
  0 ≤ W ∧ ∀ p ∈ tail s (lowerY s), √(p.val : ℝ) * ∑ j ∈ tail s (loc p), turn j ≤ W

theorem tail_bound {W y : ℝ} (bd : TailBound s W) (yl : lowerY s ≤ y) :
    ∑ p ∈ tail s y, turn p ≤ exp (-y/2) * W := by
  by_cases ne : (tail s y).Nonempty
  · obtain ⟨p,hp,minimal⟩ := Finset.exists_min_image (tail s y) loc ne
    obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
    have eq : tail s y = tail s (loc p) := by
      ext j
      exact ⟨fun hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,minimal j hj⟩,
        fun hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
          hp2.trans (Finset.mem_filter.mp hj).2⟩⟩
    have cap := bd.2 p (Finset.mem_filter.mpr ⟨hp1,yl.trans hp2⟩)
    have root : exp (loc p / 2) = √(p.val : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (ppos p)]
      unfold loc
      congr 1
      ring
    rw [eq,neg_div,exp_neg,← div_eq_inv_mul,le_div_iff₀' (exp_pos _)]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr (by linarith : y/2 ≤ loc p/2)).trans_eq root)
      (Finset.sum_nonneg (fun j _ => positive_turn j))) cap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
    exact mul_nonneg (exp_pos _).le bd.1

theorem mass_le_tail {W v r : ℝ} (bd : TailBound s W)
    (lo : -log s.b ≤ v) (hi : v ≤ r) (rr : r ≤ log s.b) :
    mass s v ≤ exp (-(start s r)/2)*W := by
  have yl : lowerY s ≤ start s r := by unfold lowerY start; linarith
  refine le_trans ?_ (tail_bound s bd yl)
  unfold mass
  rw [← read_forward (s.regL.core_subset.trans s.regL.subset) turn
    (le_refl (v - log s.X)),read_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => positive_turn p)
  intro p hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
  have up := mem_upTo.mp hp1
  have dn := (core_sub s hp2).1
  exact Finset.mem_filter.mpr ⟨mem_upTo.mpr (by unfold upperY; linarith),
    by unfold start; linarith⟩

theorem tail_piece (l r W : ℝ) (lr : l ≤ r) (ll : -log s.b ≤ l) (rr : r ≤ log s.b)
    (bd : TailBound s W) :
    discrepancy s l r ≤ exp (-(start s r)/2) * ((r-l)*W) := by
  obtain ⟨i,e⟩ := mass_int s l r lr
  have h := setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le lr).mp i)
    (integrableOn_const (C := exp (-(start s r)/2)*W)
      (by simp : volume (Set.Ioc l r) ≠ ⊤))
    measurableSet_Ioc (fun v hv => mass_le_tail s bd (ll.trans hv.1.le) hv.2 rr)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le lr] at h
  rw [← e,intervalIntegral.integral_of_le lr]
  linarith only [h,mul_nonneg (logLength_nonneg s.core) (sub_nonneg.mpr lr)]

theorem half_factor (r : ℝ) :
    exp (-(start s r)/2) = exp ((r-log s.b)/2) / ((s.m:ℝ)*(s.b:ℝ)^49) := by
  have bp := s.b_pos
  have mp := s.m_pos
  have pos : 0 < (s.m:ℝ)*(s.b:ℝ)^49 := by positivity
  rw [eq_div_iff pos.ne',← exp_log pos,← exp_add]
  congr 1
  rw [start,s.X_eq,log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  ring

#print axioms tail_bound
#print axioms mass_le_tail
#print axioms tail_piece
#print axioms half_factor

def total : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => p.1 + total ps

def bill : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => p.2 + exp (-p.1/2) * bill ps

def Valid (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ (Dyadic s p.1 p.2 ∨ ∃ W, TailBound s W ∧ p.2 = p.1 * W)

theorem total_nonneg (ps : List (ℝ × ℝ)) (ok : ∀ p ∈ ps, Valid s p) :
    0 ≤ total ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact add_nonneg (ok p (by simp)).1.le (ih (fun q h => ok q (by simp [h])))

/-- The positive-part and tail bounds can be mixed in arbitrary order.
In particular the list may be any given terminating binary expansion
with the extra positive remainder placed anywhere. -/
theorem finiteU (ps : List (ℝ × ℝ)) (ok : ∀ p ∈ ps, Valid s p)
    (l r : ℝ) (len : r-l = total ps) (ll : -log s.b ≤ l) (rr : r ≤ log s.b) :
    (∫ v in l..r, mass s v) - s.core.logLength * (r-l) ≤
      exp ((r-log s.b)/2) / ((s.m:ℝ)*(s.b:ℝ)^49) * bill ps := by
  induction ps generalizing r with
  | nil =>
    have e : r = l := sub_eq_zero.mp len
    simp [e,bill]
  | cons p ps ih =>
    have good := ok p (by simp)
    have rest : ∀ q ∈ ps, Valid s q := fun q h => ok q (by simp [h])
    let t := r-p.1
    have e : r-t = p.1 := by unfold t; ring
    have tr : t ≤ r := by linarith [good.1]
    rw [total] at len
    have len' : t-l = total ps := by linarith
    have lt' : l ≤ t := by linarith [total_nonneg s ps rest]
    have a := ih rest t len' (tr.trans rr)
    have b : discrepancy s t r ≤ exp (-(start s r)/2) * p.2 := by
      rcases good.2 with d|⟨W,w,k⟩
      · exact dyadic_piece s t r p.2 tr (ll.trans lt') rr (by rw [e]; exact d)
      · rw [k,← e]
        exact tail_piece s t r W tr (ll.trans lt') rr w
    rw [← (mass_int s t r tr).2,half_factor] at b
    rw [show (t-log s.b)/2 = (r-log s.b)/2 + -p.1/2 by linarith,exp_add] at a
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (mass_int s l t lt').1 (mass_int s t r tr).1, bill]
    simp only [div_eq_mul_inv] at a b ⊢
    linarith only [a,b]

theorem finite_average (ps : List (ℝ × ℝ)) (ok : ∀ p ∈ ps, Valid s p)
    (l r : ℝ) (lr : l < r) (len : r-l = total ps) (ll : -log s.b ≤ l) (rr : r ≤ log s.b) :
    (r-l) * ((∫ v in Set.Ioc l r, mass s v)/(r-l) - s.core.logLength) ≤
      exp ((r-log s.b)/2) / ((s.m:ℝ)*(s.b:ℝ)^49) * bill ps := by
  have h := finiteU s ps ok l r len ll rr
  rw [intervalIntegral.integral_of_le lr.le] at h
  rw [mul_sub,mul_div_cancel₀ _ (sub_pos.mpr lr).ne',mul_comm (r-l)]
  exact h
#print axioms finiteU
#print axioms finite_average
end PrimeOrb.Dyadic30

namespace PrimeOrb.Dyadic30
open Real MeasureTheory
open PrimeOrb.TurnMean
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

theorem maximum_D (h : ℝ) (fit : lowerY s ≤ upperY s - h) :
    ∃ y ∈ Set.Icc (lowerY s) (upperY s-h),
      Dyadic s h (exp (y/2) * (∫ v in Set.Ioc y (upperY s-h), excess h v)) := by
  have ii : IntegrableOn (excess h) (Set.uIcc (lowerY s) (upperY s-h)) := by
    rw [Set.uIcc_of_le fit]
    exact intExcess h _ _
  have continuous := intervalIntegral.continuousOn_primitive_interval_left ii
  rw [Set.uIcc_of_le fit] at continuous
  have e : Continuous (fun y : ℝ => exp (y/2)) := Real.continuous_exp.comp (continuous_id.div_const _)
  obtain ⟨y,hy,hh⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr fit)
    (e.continuousOn.mul continuous)
  refine ⟨y,hy,fun z hz => ?_⟩
  have hzy : exp (z/2) * (∫ v in z..upperY s-h, excess h v) ≤
      exp (y/2) * (∫ v in y..upperY s-h, excess h v) := hh hz
  rw [intervalIntegral.integral_of_le hz.2,intervalIntegral.integral_of_le hy.2] at hzy
  exact hzy

theorem maximum_W :
    ∃ W, TailBound s W ∧ (W = 0 ∨ ∃ p ∈ tail s (lowerY s),
        W = √(p.val : ℝ) * ∑ j ∈ tail s (OrbArithmetic.Sharp.loc p), turn j) := by
  let score := fun p : Nat.Primes =>
    √(p.val : ℝ) * ∑ j ∈ tail s (OrbArithmetic.Sharp.loc p), turn j
  by_cases ne : (tail s (lowerY s)).Nonempty
  · obtain ⟨p,hp,hi⟩ := Finset.exists_max_image _ score ne
    exact ⟨score p, ⟨mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun j _ =>
      positive_turn j)),hi⟩,Or.inr ⟨p,hp,rfl⟩⟩
  · exact ⟨0,⟨le_rfl,fun p hp => (ne ⟨p,hp⟩).elim⟩,Or.inl rfl⟩

#print axioms maximum_D
#print axioms maximum_W
end PrimeOrb.Dyadic30


namespace PrimeOrb.Collision30
open Real
theorem logGap (a b : ℕ) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (ne : a ≠ b)
    (Z : ℝ) (hz : (a : ℝ) ≤ Z) :
    1 / (Z+1) ≤ |log (a : ℝ) - log (b : ℝ)| := by
  have aux (x y : ℝ) (px : 0 < x) (py : 0 < y) (h : x+1 ≤ y) :
      1/(x+1) ≤ log y - log x := by
    have hx : 0 < x+1 := by linarith
    calc
      1/(x+1) = 1 - ((x+1)/x)⁻¹ := by rw [inv_div]; field_simp; ring
      _ ≤ log ((x+1)/x) := Real.one_sub_inv_le_log_of_pos (div_pos hx px)
      _ ≤ _ := by rw [Real.log_div hx.ne' px.ne']; linarith [Real.log_le_log hx h]
  rcases lt_or_gt_of_ne ne with h|h
  · have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    exact (one_div_le_one_div_of_le (by linarith : 0 < (a : ℝ) + 1) (by linarith : (a : ℝ)+1 ≤ Z+1)).trans
      ((aux _ _ ha hb hab).trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · have hba : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    exact (one_div_le_one_div_of_le (by linarith : 0 < (b : ℝ) + 1) (by linarith : (b : ℝ)+1 ≤ Z+1)).trans
      ((aux _ _ hb ha hba).trans (le_abs_self _))

/-- Equality of cross-products with the extra multiple from the period. -/
theorem identify {p r u v q k : ℕ}
    (hp : Nat.Prime p) (hr : Nat.Prime r) (hu : Nat.Prime u) (hv : Nat.Prime v)
    (pr : p ≠ r) (uv : u ≠ v) (hq : 1 < q) (qp : q < p) (qv : q < v)
    (he : p * v = r * u * q^k) : p = u ∧ r = v ∧ k = 0 := by
  have div (x : ℕ) (hx : Nat.Prime x) (qx : q < x) (dv : x ∣ p*v) : x = r ∨ x = u := by
    rw [he] at dv
    rcases hx.dvd_mul.mp dv with a|a
    · rcases hx.dvd_mul.mp a with b|b
      · exact Or.inl (((Nat.dvd_prime hr).mp b).resolve_left hx.ne_one)
      · exact Or.inr (((Nat.dvd_prime hu).mp b).resolve_left hx.ne_one)
    · exact (qx.not_ge (Nat.le_of_dvd (by omega) (hx.dvd_of_dvd_pow a))).elim
  have pu := (div p hp qp (dvd_mul_right _ _)).resolve_left pr
  have vr := (div v hv qv (dvd_mul_left _ _)).resolve_right (Ne.symm uv)
  refine ⟨pu,vr.symm,?_⟩
  rw [pu,vr,mul_comm u r] at he
  have hh : q ^ k = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr.pos hu.pos)
    (by rw [← he,mul_one])
  by_contra h
  have big := Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ k by omega)
  rw [pow_one,hh] at big
  omega

/-- The weighted seam may only see one ordered pair for a fixed endpoint.
The direction is chosen so that the difference in period indices is nonnegative. -/
theorem isolated {p r u v q k : ℕ}
    (hp : Nat.Prime p) (hr : Nat.Prime r) (hu : Nat.Prime u) (hv : Nat.Prime v)
    (pr : p ≠ r) (uv : u ≠ v) (hq : 1 < q) (qp : q < p) (qv : q < v)
    (Z a : ℝ) (pz : (p : ℝ) ≤ Z) (vz : (v : ℝ) ≤ Z)
    (small : 6*a < 1/(Z^2+1))
    (close : |log ((p:ℝ)/r) - log ((u:ℝ)/v) - k*log q| ≤ 6*a) :
    p = u ∧ r = v ∧ k = 0 := by
  apply identify hp hr hu hv pr uv hq qp qv
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have rp : (0:ℝ) < r := by exact_mod_cast hr.pos
  have up : (0:ℝ) < u := by exact_mod_cast hu.pos
  have vp : (0:ℝ) < v := by exact_mod_cast hv.pos
  have qq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have cap : ((p*v : ℕ) : ℝ) ≤ Z^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul pz vz vp.le (pp.le.trans pz)
  by_contra ne
  have gap := logGap (p*v) (r*u*q^k) (by push_cast; exact mul_pos pp vp) (by push_cast; exact mul_pos (mul_pos rp up) (pow_pos qq _)) ne (Z^2) cap
  push_cast at gap
  rw [log_mul pp.ne' vp.ne',log_mul (mul_pos rp up).ne' (pow_pos qq _).ne',
    log_mul rp.ne' up.ne',log_pow] at gap
  rw [log_div pp.ne' rp.ne',log_div up.ne' vp.ne'] at close
  refine (not_lt_of_ge gap) ?_
  rw [show log p + log v - (log r + log u + k*log q) =
    log p - log r - (log u - log v) - k*log q by ring]
  exact close.trans_lt small

#print axioms identify
#print axioms isolated
end PrimeOrb.Collision30



namespace PrimeOrb.Dyadic30
open Real MeasureTheory Paper
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

set_option maxRecDepth 7600
set_option maxHeartbeats 1400000
theorem slab_mass (v : ℝ) (hv : v ≤ log s.b) :
    mass s v = Paper.turnMass s (exp v) := by
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have xp : 0 < (s.X : ℝ) := s.X_pos
  have upper := (le_log_iff_exp_le bp).mp hv
  rw [mass,exp_sub,exp_log xp,Band.weight,Paper.turnMass]
  refine Finset.sum_congr rfl fun p hp => ?_
  have lo := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
  have top : s.X ≤ (s.b:ℝ)^2 * p.val := by
    have t : 1/(s.b:ℝ) ≤ s.b / s.X * p.val :=
      lo.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right upper xp.le)
        (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div,div_le_div_iff₀ bp xp] at t
    linarith
  have low : s.m^2 * s.b^98 ≤ p.val := by
    rw [s.X_eq] at top
    have c := (mul_le_mul_iff_right₀ (pow_pos bp 2)).mp
      (show (s.b:ℝ)^2 * ((s.m:ℝ)^2*(s.b:ℝ)^98) ≤ (s.b:ℝ)^2 * p.val by
        convert top using 1; ring)
    exact_mod_cast c
  have lb : 2^5 ≤ s.b^98 :=
    (Nat.pow_le_pow_left s.b_ge 5).trans (Nat.pow_le_pow_right s.b_pos (by decide))
  have h : 2^5 ≤ p.val := lb.trans ((Nat.le_mul_of_pos_left _ (pow_pos s.m_pos 2)).trans low)
  rw [turn,turn_prime p (by omega) (label p) rfl,defect_eq]
  ring
#print axioms slab_mass
end PrimeOrb.Dyadic30

namespace PrimeOrb.Dyadic30
open Real
open scoped Classical

def digit (j : ℕ) : ℝ := 1/(2:ℝ)^j

theorem binary (k n : ℕ) (cap : n ≤ 2^k) :
    ∃ js : List ℕ, js.Nodup ∧ (∀ j ∈ js, j ≤ k) ∧
      (js.map digit).sum = (n:ℝ)/(2:ℝ)^k := by
  induction k generalizing n with
  | zero =>
    norm_num at cap
    rcases (show n=0 ∨ n=1 by omega) with h|h
    · exact ⟨[],by simp [h]⟩
    · exact ⟨[0],by simp [digit,h]⟩
  | succ k ih =>
    rw [pow_succ] at cap
    obtain ⟨js,nd,le,e⟩ := ih (n/2) (by omega)
    have h : ∀ j ∈ js, j ≤ k+1 := fun j hj => (le j hj).trans (Nat.le_succ _)
    by_cases even : n%2=0
    · have eq : (n:ℝ) = ((n/2:ℕ):ℝ)*2 := by exact_mod_cast (show n = n/2*2 by omega)
      refine ⟨js,nd,h,?_⟩
      rw [e,pow_succ,eq]
      field_simp
    · have eq : (n:ℝ) = ((n/2:ℕ):ℝ)*2 + 1 := by exact_mod_cast (show n = n/2*2+1 by omega)
      have notin : k+1 ∉ js := fun hj => (Nat.not_succ_le_self k) (le _ hj)
      refine ⟨(k+1)::js,List.nodup_cons.mpr ⟨notin,nd⟩,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|mem
        · exact le_rfl
        · exact h j mem
      · rw [List.map_cons,List.sum_cons,e,eq,digit,pow_succ]
        field_simp
        ring

def rest (k : ℕ) (h : ℝ) := h - (⌊(2:ℝ)^k*h⌋₊:ℝ)/(2:ℝ)^k

theorem expansion (k : ℕ) (h : ℝ) (hp : 0 < h) (cap : h ≤ 1) :
    0 ≤ rest k h ∧ rest k h < digit k ∧
    ∃ js : List ℕ, js.Nodup ∧ (∀ j ∈ js, j ≤ k) ∧
      (js.map digit).sum + rest k h = h := by
  have p : 0 < (2:ℝ)^k := by positivity
  have lo := Nat.floor_le (mul_pos p hp).le
  have hi := Nat.lt_floor_add_one ((2:ℝ)^k*h)
  have hc : ⌊(2:ℝ)^k*h⌋₊ ≤ 2^k := by
    exact_mod_cast (show (⌊(2:ℝ)^k*h⌋₊:ℝ) ≤ (2:ℝ)^k by
      linarith [mul_le_mul_of_nonneg_left cap p.le])
  obtain ⟨js,nd,hj,e⟩ := binary k _ hc
  unfold rest
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ p).mpr (by linarith)),?_,js,nd,hj,?_⟩
  · unfold digit
    rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ p]
    linarith
  · rw [← e]; ring

def key (p : ℝ × ℝ) := p.2 / (1 - exp (-p.1/2))
def cheaper (p q : ℝ × ℝ) := key p ≤ key q
instance : DecidableRel cheaper := fun p q => inferInstanceAs (Decidable (key p ≤ key q))
instance : IsTrans (ℝ × ℝ) cheaper := ⟨fun _ _ _ a b => le_trans a b⟩
instance : Std.Total cheaper := ⟨fun p q => le_total (key p) (key q)⟩

theorem move_front (p : ℝ × ℝ) (xs ys : List (ℝ × ℝ)) (pp : 0 < p.1)
    (low : ∀ q ∈ xs, 0 < q.1 ∧ cheaper p q) :
    bill (p :: (xs ++ ys)) ≤ bill (xs ++ p :: ys) := by
  induction xs with
  | nil => exact le_rfl
  | cons q xs ih =>
    obtain ⟨qp,c⟩ := low q (by simp)
    have a : 0 < 1-exp (-p.1/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    have b : 0 < 1-exp (-q.1/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    have cc := (div_le_div_iff₀ a b).mp c
    have rem := mul_le_mul_of_nonneg_left (ih (fun j hj => low j (by simp [hj])))
      (exp_pos (-q.1/2)).le
    simp only [List.cons_append,bill] at rem ⊢
    linarith only [cc,rem]

theorem min_order (xs ys : List (ℝ × ℝ)) (sort : xs.Pairwise cheaper)
    (pos : ∀ p ∈ xs, 0 < p.1) (perm : xs.Perm ys) : bill xs ≤ bill ys := by
  induction xs generalizing ys with
  | nil =>
    have h := perm.symm.eq_nil
    rw [h]
  | cons p xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp (show p ∈ p::xs by simp))
    have tail : xs.Perm (l ++ r) := (perm.trans List.perm_middle).cons_inv
    obtain ⟨low,ss⟩ := List.pairwise_cons.mp sort
    have pp := pos p (by simp)
    have px : ∀ q ∈ xs, 0 < q.1 := fun q hq => pos q (by simp [hq])
    refine le_trans ?_ (move_front p l r pp (fun q hq => ?_))
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (ih _ ss px tail) (exp_pos _).le) _
    · have mem := tail.mem_iff.mpr (List.mem_append.mpr (Or.inl hq))
      exact ⟨px q mem,low q mem⟩
#print axioms expansion
#print axioms min_order
end PrimeOrb.Dyadic30

namespace PrimeOrb.Dyadic30
open Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def pieces (js : List ℕ) (D : ℕ → ℝ) (δ W : ℝ) :=
  js.map (fun j => (digit j,D j)) ++ (if 0 < δ then [(δ,δ*W)] else [])

theorem total_sum (ps : List (ℝ × ℝ)) : total ps = (ps.map Prod.fst).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [total,List.map_cons,List.sum_cons,ih]

theorem fits (j : ℕ) : lowerY s ≤ upperY s - digit j := by
  have pb : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have t := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < s.b by linarith)
  have u := one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) pb
  rw [one_div,one_div] at u
  have dd : digit j ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < 2^j)).mpr (one_le_pow₀ (by norm_num))
  unfold lowerY upperY
  linarith

theorem prices : ∃ D : ℕ → ℝ, ∀ j, Dyadic s (digit j) (D j) ∧
    ∃ y ∈ Set.Icc (lowerY s) (upperY s-digit j),
      D j = exp (y/2) * (∫ v in Set.Ioc y (upperY s-digit j), excess (digit j) v) := by
  choose y hy hd using fun j => maximum_D s (digit j) (fits s j)
  exact ⟨fun j => exp (y j/2) * (∫ v in Set.Ioc (y j) (upperY s-digit j), excess (digit j) v),
    fun j => ⟨hd j,y j,hy j,rfl⟩⟩

/-- All binary digits and the remainder use the actual core. For every permutation
the same bound holds, and every sorted permutation minimizes the bill. -/
theorem printed (k : ℕ) (l r : ℝ) (lr : l < r) (cap : r-l ≤ 1)
    (ll : -log s.b ≤ l) (rr : r ≤ log s.b)
    (D : ℕ → ℝ) (W : ℝ) (bd : ∀ j, Dyadic s (digit j) (D j)) (tailCap : TailBound s W) :
    ∃ js : List ℕ, js.Nodup ∧ (∀ j ∈ js, j ≤ k) ∧
      (js.map digit).sum + rest k (r-l) = r-l ∧
      let ps := pieces js D (rest k (r-l)) W
      (∃ opt, List.Perm opt ps ∧ opt.Pairwise cheaper) ∧
      (∀ ys, List.Perm ys ps →
        (r-l) * ((∫ v in Set.Ioc l r, Paper.turnMass s (exp v))/(r-l) - s.core.logLength) ≤
          exp ((r-log s.b)/2) / ((s.m:ℝ)*(s.b:ℝ)^49) * bill ys ∧
        ∀ opt, List.Perm opt ps → opt.Pairwise cheaper → bill opt ≤ bill ys) := by
  obtain ⟨nn,_,js,nd,le,e⟩ := expansion k (r-l) (sub_pos.mpr lr) cap
  refine ⟨js,nd,le,e,?_⟩
  let δ := rest k (r-l)
  let ps := pieces js D δ W
  have len : total ps = r-l := by
    rw [total_sum]
    by_cases p : 0 < δ
    · change (js.map digit).sum + δ = r-l at e
      simpa [ps,pieces,p,List.map_map,Function.comp_def] using e
    · have z : δ = 0 := le_antisymm (le_of_not_gt p) nn
      change (js.map digit).sum + δ = r-l at e
      rw [z,add_zero] at e
      simpa [ps,pieces,z,List.map_map,Function.comp_def] using e
  have good : ∀ p ∈ ps, Valid s p := by
    intro p hp
    unfold ps pieces at hp
    rcases List.mem_append.mp hp with hd|ht
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
      exact ⟨by change 0 < digit j; unfold digit; positivity,Or.inl (bd j)⟩
    · split at ht
      · next h =>
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨h,Or.inr ⟨W,tailCap,rfl⟩⟩
      · simp at ht
  refine ⟨⟨ps.insertionSort cheaper, List.perm_insertionSort _ _, List.pairwise_insertionSort _ _⟩,?_⟩
  intro ys hy
  constructor
  · have ly : r-l = total ys := by
      rw [← len,total_sum,total_sum]
      exact (hy.symm.map _).sum_eq
    have eq := setIntegral_congr_fun (μ := volume) measurableSet_Ioc
      (show Set.EqOn (mass s) (fun v => Paper.turnMass s (exp v)) (Set.Ioc l r) from
        fun v hv => slab_mass s v (hv.2.trans rr))
    rw [← eq]
    exact finite_average s ys (fun p hp => good p (hy.mem_iff.mp hp)) l r lr ly ll rr
  · intro opt ho hs
    exact min_order opt ys hs (fun p hp => (good p (ho.mem_iff.mp hp)).1) (ho.trans hy.symm)
#print axioms prices
#print axioms printed
end PrimeOrb.Dyadic30
namespace PrimeOrb.SignedGrid30
open Real MeasureTheory PrimeOrb.TurnMean OrbArithmetic.Points
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- A negative finite-mixture test gives an interior witness on the actual scale.
The weights may depend on the whole family. No endpoint of D is discarded. -/
theorem negative {ι : Type} [Fintype ι] (l r w : ι → ℝ) (A : ℝ)
    (inside : ∀ i, Set.Icc (l i) (r i) ⊆ logs s.H)
    (len : ∀ i, l i < r i) (pos : ∀ i, 0 ≤ w i)
    (neg : ∑ i, w i * ((∫ v in Set.Ioc (l i) (r i), Paper.turnMass s (exp v)) /
      (r i-l i) - A) < 0) :
    ∃ i, ∃ y ∈ Set.Ioo (l i) (r i), y ∈ logs s.H ∧ Paper.turnMass s (exp y) < A := by
  by_contra bad
  refine neg.not_ge (Finset.sum_nonneg fun i _ => mul_nonneg (pos i) ?_)
  rw [sub_nonneg,le_div_iff₀ (sub_pos.mpr (len i))]
  have sub := Set.Ioc_subset_Icc_self.trans (inside i)
  by_contra! low
  have small : discrepancy s (l i) (r i) < (r i-l i)*(A-s.core.logLength) := by
    rw [signed_identity s (len i).le sub]
    linarith
  obtain ⟨y,hy,h⟩ := signed_dip s (len i) sub small
  exact bad ⟨i,y,hy,inside i ⟨hy.1.le,hy.2.le⟩,h⟩
#print axioms negative
end PrimeOrb.SignedGrid30
