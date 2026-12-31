import TurnFront

/- The filtering and trim construction follows OrbArithmetic.Varying.regular
in TurnGeometry. Charging omitted cells and retained cells separately inside
the same sum saves the second copy of the error and permits the full count. -/
noncomputable section
namespace PrimeOrb.Trim30
open Real Finset FieldTarget AxisInterior
open private shift from AxisTrim
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000

theorem discard (L : Band) {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (hl : ∀ i ∈ L.intervals, 1/b ≤ i.1) :
    ∃ C : Band, C.carrier ⊆ L.carrier ∧
      (∀ x ∈ C.carrier, Deep L (δ/2) x) ∧
      L.logLength - L.card * (2*b*δ) ≤ C.logLength := by
  let I := L.intervals.filter (fun i => 2*δ < i.2-i.1)
  have sub : I ⊆ L.intervals := Finset.filter_subset ..
  let T : Band := ⟨I,fun i hi => L.pos _ (sub hi),fun i hi => L.lt _ (sub hi),
    fun i hi j hj => L.separated _ (sub hi) _ (sub hj)⟩
  have holds : T.carrier ⊆ L.carrier := by
    intro x hx
    obtain ⟨i,hi,h⟩ := T.mem_carrier.mp hx
    exact L.mem_carrier.mpr ⟨i,sub hi,h⟩
  obtain ⟨C,hc,deep,len,_⟩ := trim T hd hb (fun i hi => hl _ (sub hi))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨C,hc.trans holds,fun x hx y hy => interior_mono holds (deep x hx y hy),?_⟩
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
      L.logLength - C.logLength ≤ 4*(b:ℝ)*L.card/(m:ℝ)^100 := by
  have hl (i) (hi : i ∈ L.intervals) : 1/(b:ℝ) ≤ i.1 :=
    (dom (L.interval_subset hi ⟨le_rfl,(L.lt i hi).le⟩)).1
  obtain ⟨C,sub,deep,len⟩ := discard L (by positivity : 0 < 2 / (m:ℝ)^100) hb hl
  have eq : (L.card:ℝ)*(2*b*(2/(m:ℝ)^100)) = 4*(b:ℝ)*L.card/(m:ℝ)^100 := by ring
  rw [eq] at len
  refine ⟨C,⟨dom,count,fund,sub,?_,?_⟩,by linarith only [len]⟩
  · intro x hx y hy
    exact deep _ hx _ (hy.trans_eq (by ring))
  · rw [fund.length] at len
    exact (sub_le_sub_left loss _).trans len

#print axioms discard
#print axioms regular
end PrimeOrb.Trim30
namespace PrimeOrb.Trim30
open MeasureTheory Real Finset
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxRecDepth 7600
set_option maxHeartbeats 1500000

theorem read_bounds (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) {A B : Set ℝ}
    (mA : MeasurableSet A) (mB : MeasurableSet B)
    (a : volume A ≠ ⊤) :
    0 ≤ (∫ x in A, readMass P turn d B x) ∧
    (∫ x in A, readMass P turn d B x) ≤ (∑ p ∈ P, turn p)*volume.real A := by
  constructor
  · exact setIntegral_nonneg mA (fun x _ => by
      rw [read_eq]
      exact sum_nonneg fun p _ => positive_turn p)
  · have cap := setIntegral_mono_on (read_int P turn d a mB)
      (integrableOn_const (C := ∑ p ∈ P, turn p) a) mA (by
        intro x _
        rw [read_eq]
        exact sum_le_sum_of_subset_of_nonneg (fun _ h => (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h |>.1) (fun p _ _ => positive_turn p))
    rw [setIntegral_const,smul_eq_mul,mul_comm] at cap
    exact cap

/-- Simultaneous control by window width and removed logarithmic length. -/
theorem lost (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (L C : Band)
    (sub : C.carrier ⊆ L.carrier) {l r t : ℝ} (lr : l ≤ r)
    (loss : L.logLength - C.logLength ≤ t) :
    let F := fun T : Band => ∫ x in Set.Ioc l r, readMass P turn d (logs T) x
    0 ≤ F L - F C ∧ F L - F C ≤ (∑ p ∈ P, turn p)*min (r-l) t := by
  intro F
  let A := Set.Ioc l r
  have fa : volume A ≠ ⊤ := by unfold A; simp
  have ma : MeasurableSet A := measurableSet_Ioc
  have pos : 0 ≤ ∑ p ∈ P, turn p := sum_nonneg fun p _ => positive_turn p
  have f0 : 0 ≤ F C := (read_bounds P d ma (logs_measurable C) fa).1
  have f1 : F L ≤ (∑ p ∈ P, turn p)*volume.real (Set.Ioc l r) :=
    (read_bounds P d ma (logs_measurable L) fa).2
  rw [Real.volume_real_Ioc_of_le lr] at f1
  have ss : logs C ⊆ logs L := fun _ h => sub h
  have eq : F L - F C =
      ∫ v in logs L \ logs C, readMass P turn (fun p => -d p) A v := by
    unfold F
    rw [Peak.swap P turn d ma (logs_measurable L) fa (finite_logs L),
        Peak.swap P turn d ma (logs_measurable C) fa (finite_logs C),
        setIntegral_sdiff (logs_measurable C) (read_int _ _ _ (finite_logs L) ma) ss]
  have ff := measure_ne_top_of_subset (Set.sdiff_subset : logs L \ logs C ⊆ logs L) (finite_logs L)
  have h := read_bounds P (fun p => -d p) ((logs_measurable L).diff (logs_measurable C)) ma ff
  rw [← eq,measureReal_sdiff ss (logs_measurable C) (finite_logs L),real_logs,real_logs] at h
  rw [mul_min_of_nonneg _ _ pos]
  exact ⟨h.1,le_min (by linarith only [f0,f1]) (h.2.trans (mul_le_mul_of_nonneg_left loss pos))⟩
/-- One regular core works for all finite prime lists, all address shifts, and
all windows. Specialize to Z₀ ≤ p ≤ Z₁ and d(p) = log p − log X₀. -/
theorem core_trim {b m q : ℕ} (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b) (count : L.card ≤ m^100)
    (loss : 4*(b:ℝ)*L.card/(m:ℝ)^100 ≤ 1/(m:ℝ)^3) :
    ∃ C : Band, RegularL b m q L C ∧
    ∀ (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (l r : ℝ), l ≤ r →
      let F := fun T : Band => ∫ x in Set.Ioc l r, readMass P turn d (logs T) x
      0 ≤ F L - F C ∧ F L - F C ≤
        (∑ p ∈ P, turn p)*min (r-l) (4*(b:ℝ)*L.card/(m:ℝ)^100) := by
  obtain ⟨C,hC,cost⟩ := regular hb hm L fund dom count loss
  exact ⟨C,hC,fun P d _ _ lr => lost P d L C hC.core_subset lr cost⟩
#print axioms read_bounds
#print axioms lost
#print axioms core_trim
end PrimeOrb.Trim30
namespace PrimeOrb.Trim30
open Real Finset MeasureTheory
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxRecDepth 7600
set_option maxHeartbeats 1400000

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

theorem all_windows {b m q : ℕ} (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b) (count : L.card ≤ m^100)
    (loss : 4*(b:ℝ)*L.card/(m:ℝ)^100 ≤ 1/(m:ℝ)^3) :
    ∃ C : Band, RegularL b m q L C ∧
    ∀ (X l r : ℝ), -log b ≤ l → l ≤ r → r ≤ log b →
      let F := fun T : Band => ∫ x in Set.Ioc l r, T.weight (exp (x-log X)) turn
      0 ≤ F L - F C ∧ F L - F C ≤
        (∑ p ∈ visible b X, turn p)*min (r-l) (4*(b:ℝ)*L.card/(m:ℝ)^100) := by
  obtain ⟨C,hC,all⟩ := core_trim hb hm L fund dom count loss
  refine ⟨C,hC,?_⟩
  intro X l r ll lr rr F
  have eq (T : Band) (sub : T.carrier ⊆ Set.Icc (1/(b:ℝ)) b) :
      (∫ x in Set.Ioc l r,
        readMass (visible b X) turn (fun p => loc p-log X) (logs T) x) = F T :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
      actual hb X T sub (ll.trans hx.1.le) (hx.2.trans rr))
  have h := all (visible b X) (fun p => loc p-log X) l r lr
  dsimp only at h
  rw [eq L dom,eq C (hC.core_subset.trans dom)] at h
  exact h
#print axioms actual
#print axioms all_windows
end PrimeOrb.Trim30
namespace PrimeOrb.Trim30
open Real Finset MeasureTheory
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxRecDepth 7600
set_option maxHeartbeats 1500000

def score (X l r : ℝ) (B : Band) := ∫ x in Set.Ioc l r, B.weight (exp (x-log X)) turn

theorem score_mono {b : ℝ} (hb : 0 < b) (X l r : ℝ)
    (ll : -log b ≤ l) (lr : l ≤ r) (rr : r ≤ log b)
    (L C : Band) (dom : L.carrier ⊆ Set.Icc (1/b) b) (sub : C.carrier ⊆ L.carrier) :
    score X l r C ≤ score X l r L := by
  have eq (T : Band) (h : T.carrier ⊆ Set.Icc (1/b) b) :
      (∫ x in Set.Ioc l r, readMass (visible b X) turn (fun p => loc p-log X) (logs T) x) =
        score X l r T :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
      actual hb X T h (ll.trans hx.1.le) (hx.2.trans rr))
  have e := (lost (visible b X) (fun p => loc p-log X) L C sub lr
    (le_refl (L.logLength - C.logLength))).1
  dsimp only at e
  rw [eq L dom,eq C (sub.trans dom)] at e
  exact sub_nonneg.mp e

/-- Exact supremum comparison in (trimineq) given the untrimmed optimizer.
N is any certified upper bound on the number of intervals in that optimizer. -/
theorem trimineq {b m q N : ℕ} (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (X l r : ℝ) (ll : -log b ≤ l) (lr : l ≤ r) (rr : r ≤ log b)
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b) (cnt : L.card ≤ N) (count : N ≤ m^100)
    (loss : 4*(b:ℝ)*N/(m:ℝ)^100 ≤ 1/(m:ℝ)^3)
    (best : ∀ T : Band, T.Fundamental q → T.carrier ⊆ Set.Icc (1/(b:ℝ)) b →
      score X l r T ≤ score X l r L) :
    let F := {z : ℝ | ∃ A C : Band, RegularL b m q A C ∧ z = score X l r C}
    0 ≤ score X l r L - sSup F ∧ score X l r L - sSup F ≤
      (∑ p ∈ visible b X, turn p) * min (r-l) (4*(b:ℝ)*N/(m:ℝ)^100) := by
  intro F
  have small : 4*(b:ℝ)*L.card/(m:ℝ)^100 ≤ 4*(b:ℝ)*N/(m:ℝ)^100 := by gcongr
  obtain ⟨C,hC,all⟩ := all_windows hb hm L fund dom (cnt.trans count) (small.trans loss)
  have mem : score X l r C ∈ F := ⟨L,C,hC,rfl⟩
  have upper : ∀ z ∈ F, z ≤ score X l r L := by
    rintro _ ⟨A,T,h,rfl⟩
    exact (score_mono hb X l r ll lr rr A T h.subset h.core_subset).trans
      (best A h.fundamental h.subset)
  have sup := le_csSup (show BddAbove F from ⟨_,upper⟩) mem
  refine ⟨sub_nonneg.mpr (csSup_le ⟨_,mem⟩ upper),?_⟩
  exact (sub_le_sub_left sup _).trans ((all X l r ll lr rr).2.trans
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl small)
      (sum_nonneg fun p _ => positive_turn p)))
#print axioms score_mono
#print axioms trimineq
end PrimeOrb.Trim30

/- Arbitrary widths, including cells too short to survive the trim.
Lift construction adapted from OrbitPair.make/pair in the comparison archive. -/
namespace PrimeOrb.Mesh30
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 7600

theorem cover {n : ℕ} {Q : ℝ} (qp : 0 < Q)
    (c : ℕ → ℝ) (start : c 0 = 0) (finish : c n = Q) (x : ℝ) :
    ∃ (i : Fin n) (k : ℤ), c i ≤ x-k*Q ∧ x-k*Q ≤ c (i.val+1) := by
  let k := ⌊x/Q⌋
  have a : k*Q ≤ x := (le_div_iff₀ qp).mp (Int.floor_le _)
  have b : x < ((k:ℝ)+1)*Q := (div_lt_iff₀ qp).mp (Int.lt_floor_add_one _)
  have step (j : ℕ) (h : x-k*Q < c j) :
      ∃ i : ℕ, i < j ∧ c i ≤ x-k*Q ∧ x-k*Q ≤ c (i+1) := by
    induction j with
    | zero => linarith
    | succ j ih =>
      by_cases l : x-k*Q < c j
      · obtain ⟨i,ij,lo,hi⟩ := ih l
        exact ⟨i,by omega,lo,hi⟩
      · exact ⟨j,by omega,le_of_not_gt l,h.le⟩
  obtain ⟨i,hi,lo,up⟩ := step n (by linarith)
  exact ⟨⟨i,hi⟩,k,lo,up⟩

/-- Any one legal lift for each consecutive cell gives a fundamental band.
The cuts need no quantitative lower width. -/
theorem make {q b n : ℕ} (hq : 1 < (q:ℝ)) (hb : 0 < (b:ℝ))
    (c : ℕ → ℝ) (start : c 0 = 0) (finish : c n = log q)
    (mono : ∀ i j : ℕ, i < j → j ≤ n → c i < c j)
    (k : Fin n → ℤ)
    (legal : ∀ i : Fin n, -log b ≤ c i + k i*log q ∧
      c (i.val+1) + k i*log q ≤ log b) :
    ∃ L : Band, L.Fundamental q ∧ L.carrier ⊆ Set.Icc (1/(b:ℝ)) b ∧ L.card = n ∧
      ∀ x : ℝ, exp x ∈ L.carrier ↔
        ∃ i : Fin n, c i+k i*log q ≤ x ∧ x ≤ c (i.val+1)+k i*log q := by
  let Q := log q
  have qp : 0 < Q := log_pos hq
  let lo := fun i : Fin n => c i + k i*Q
  let hi := fun i : Fin n => c (i.val+1) + k i*Q
  have ord (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) : c i ≤ c j := by
    rcases ij.eq_or_lt with e|e
    · rw [e]
    · exact (mono i j e jn).le
  have width (i : Fin n) : lo i < hi i :=
    add_lt_add_left (mono _ _ (Nat.lt_succ_self i.val) i.isLt) _
  have ahead (i j : Fin n) (lt : k i < k j) : hi i ≤ lo j := by
    have low : 0 ≤ c j := by rw [← start]; exact ord 0 j (Nat.zero_le _) j.isLt.le
    have high : c (i.val+1) ≤ Q := (ord _ n i.isLt le_rfl).trans_eq finish
    have diff : (k i : ℝ)+1 ≤ k j := by exact_mod_cast (show k i + 1 ≤ k j by omega)
    unfold hi lo
    linarith [mul_le_mul_of_nonneg_right diff qp.le]
  have dis {i j : Fin n} (ne : i ≠ j) : hi i ≤ lo j ∨ hi j ≤ lo i := by
    rcases lt_trichotomy (k i) (k j) with e|e|e
    · exact Or.inl (ahead i j e)
    · unfold hi lo
      rw [e]
      rcases lt_or_gt_of_ne ne with h|h
      · exact Or.inl (add_le_add_left (ord (i.val+1) j.val h j.isLt.le) _)
      · exact Or.inr (add_le_add_left (ord (j.val+1) i.val h i.isLt.le) _)
    · exact Or.inr (ahead j i e)
  let f : Fin n ↪ ℝ × ℝ := ⟨fun i => (exp (lo i),exp (hi i)),by
    intro i j eq
    have e := exp_injective (show exp (lo i) = exp (lo j) from congrArg Prod.fst eq)
    by_contra ne
    rcases dis ne with h|h <;> linarith [width i,width j]⟩
  let L : Band := {
    intervals := univ.map f
    pos := by
      intro I h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact exp_pos _
    lt := by
      intro I h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact exp_lt_exp.mpr (width i)
    separated := by
      intro I h J h' ne
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h'
      exact (dis (fun eq : i=j => ne (congrArg f eq))).imp exp_le_exp.mpr exp_le_exp.mpr }
  have read (x : ℝ) : exp x ∈ L.carrier ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i := by
    constructor
    · intro hx
      obtain ⟨I,hI,h⟩ := L.mem_carrier.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hI
      exact ⟨i,exp_le_exp.mp h.1, exp_le_exp.mp h.2⟩
    · rintro ⟨i,a,b'⟩
      exact L.mem_carrier.mpr ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,
        exp_le_exp.mpr a, exp_le_exp.mpr b'⟩
  refine ⟨L,⟨?_,?_⟩,?_,?_,read⟩
  · intro x hx
    obtain ⟨i,j,a,b'⟩ := cover qp c start finish (log x)
    have qq : 0 < (q:ℝ) := by linarith
    have jp := zpow_pos qq (k i-j)
    refine ⟨k i-j,?_⟩
    rw [← exp_log (mul_pos hx jp),read,log_mul hx.ne' jp.ne',log_zpow,Int.cast_sub]
    refine ⟨i,?_⟩
    unfold lo hi
    unfold Q at a b' ⊢
    constructor <;> linarith only [a,b']
  · change (∑ I ∈ univ.map f, (log I.2-log I.1)) = log q
    rw [sum_map]
    change (∑ i : Fin n, (log (exp (hi i))-log (exp (lo i)))) = log q
    simp only [log_exp,hi,lo,add_sub_add_right_eq_sub]
    rw [Fin.sum_univ_eq_sum_range (fun i => c (i+1)-c i) n,sum_range_sub,finish,start,sub_zero]
  · intro x hx
    have px := L.pos_of_mem hx
    rw [← exp_log px] at hx ⊢
    obtain ⟨i,a,b'⟩ := (read _).mp hx
    constructor
    · rw [one_div,← exp_log hb,← exp_neg]
      exact exp_le_exp.mpr ((legal i).1.trans a)
    · exact (le_log_iff_exp_le hb).mp (b'.trans (legal i).2)
  · change (univ.map f).card = n
    rw [card_map,card_univ,Fintype.card_fin]
#print axioms cover
#print axioms make
end PrimeOrb.Mesh30
namespace PrimeOrb.Mesh30
open Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
set_option maxHeartbeats 1500000
set_option maxRecDepth 7600

/-- One core for all tests, even on an arbitrarily fine irregular mesh. -/
theorem pair {q b n m : ℕ} (hq : 1 < (q:ℝ)) (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (c : ℕ → ℝ) (start : c 0 = 0) (finish : c n = log q)
    (mono : ∀ i j : ℕ, i < j → j ≤ n → c i < c j)
    (k : Fin n → ℤ)
    (legal : ∀ i : Fin n, -log b ≤ c i + k i*log q ∧
      c (i.val+1) + k i*log q ≤ log b)
    (count : n ≤ m^100) (small : 4*(b:ℝ)*n/(m:ℝ)^100 ≤ 1/(m:ℝ)^3) :
    ∃ L C : Band, RegularL b m q L C ∧ L.card = n ∧
      (∀ x : ℝ, exp x ∈ L.carrier ↔
        ∃ i : Fin n, c i+k i*log q ≤ x ∧ x ≤ c (i.val+1)+k i*log q) ∧
      ∀ X l r : ℝ, -log b ≤ l → l ≤ r → r ≤ log b →
        0 ≤ score X l r L - score X l r C ∧ score X l r L - score X l r C ≤
        (∑ p ∈ visible b X, turn p)*min (r-l) (4*(b:ℝ)*n/(m:ℝ)^100) := by
  obtain ⟨L,f,d,h,read⟩ := make hq hb c start finish mono k legal
  obtain ⟨C,reg,bound⟩ := all_windows hb hm L f d (h.trans_le count) (by rw [h]; exact small)
  rw [h] at bound
  exact ⟨L,C,reg,h,read,bound⟩
#print axioms pair
end PrimeOrb.Mesh30

namespace PrimeOrb.Mesh30
open Finset Real MeasureTheory
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 7600

/-- Closing each cell changes only null boundary sets. Endpoint values may
differ from both interior readings. -/
theorem cell_sum {n : ℕ} (L : Band) (lo hi price : Fin n → ℝ)
    (read : ∀ x : ℝ, exp x ∈ L.carrier ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i)
    (width : ∀ i, lo i ≤ hi i)
    (sep : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (f : ℝ → ℝ) (constant : ∀ i x, x ∈ Set.Ioo (lo i) (hi i) → f x = price i) :
    (∫ x in logs L, f x) = ∑ i, (hi i-lo i)*price i := by
  let u := fun i => Set.Ioo (lo i) (hi i)
  let t := fun i => Set.Icc (lo i) (hi i)
  have eq : logs L = ⋃ i ∈ (univ : Finset (Fin n)), t i := by
    ext x
    simp [logs,read,t]
  have aeEq : (⋃ i ∈ (univ : Finset (Fin n)), u i) =ᵐ[volume]
      ⋃ i ∈ (univ : Finset (Fin n)), t i :=
    ae_eq_set_biUnion univ.countable_toSet (fun _ _ => Ioo_ae_eq_Icc)
  have dis : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint u := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases sep i j ne with h|h
    · exact hx.2.not_ge (h.trans hy.1.le)
    · exact hy.2.not_ge (h.trans hx.1.le)
  have intg (i) : IntegrableOn f (u i) := by
    have v : volume (u i) ≠ ⊤ := by simp [u]
    exact (integrableOn_const (C := price i) v).congr_fun
      (fun x hx => (constant i x hx).symm) measurableSet_Ioo
  rw [eq, Measure.restrict_congr_set aeEq.symm,
    integral_biUnion_finset univ (fun i _ => show MeasurableSet (u i) from measurableSet_Ioo)
      dis (fun i _ => intg i)]
  refine sum_congr rfl fun i _ => ?_
  have same : Set.EqOn f (fun _ => price i) (u i) := fun x hx => constant i x hx
  rw [setIntegral_congr_fun measurableSet_Ioo same,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioo_of_le (width i)]

/-- Actual prime average integrated over a union of closed lifted cells,
with a value supplied only in each open cell. -/
theorem attained {n : ℕ} {b : ℝ} (hb : 0 < b) (X l r : ℝ)
    (ll : -log b ≤ l) (rr : r ≤ log b) (L : Band)
    (dom : L.carrier ⊆ Set.Icc (1/b) b)
    (lo hi price : Fin n → ℝ)
    (read : ∀ x : ℝ, exp x ∈ L.carrier ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i)
    (width : ∀ i, lo i ≤ hi i)
    (sep : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (constant : ∀ i x, x ∈ Set.Ioo (lo i) (hi i) →
        readMass (visible b X) turn (fun p => -(loc p-log X)) (Set.Ioc l r) x = price i) :
    score X l r L = ∑ i, (hi i-lo i)*price i := by
  let d := fun p => loc p-log X
  have eq : (∫ x in Set.Ioc l r, readMass (visible b X) turn d (logs L) x) = score X l r L :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
      actual hb X L dom (ll.trans hx.1.le) (hx.2.trans rr))
  rw [← eq,Peak.swap _ _ _ measurableSet_Ioc (logs_measurable L) (by simp) (finite_logs L)]
  exact cell_sum L lo hi price read width sep _ constant
#print axioms cell_sum
#print axioms attained
end PrimeOrb.Mesh30
namespace PrimeOrb.Mesh30
open MeasureTheory Real Finset
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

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
#print axioms upper
end PrimeOrb.Mesh30
namespace PrimeOrb.Mesh30
open MeasureTheory Real Finset
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600

def f (b X l r v : ℝ) :=
  readMass (visible b X) turn (fun p => -(loc p-log X)) (Set.Ioc l r) v

theorem score_upper {q : ℕ} (q1 : 1 < (q:ℝ)) {b : ℝ} (hb : 0 < b) (X l r : ℝ)
    (ll : -log b ≤ l) (rr : r ≤ log b)
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/b) b)
    (u : ℝ → ℝ) (ui : IntegrableOn u (Set.Ioc 0 (log q)))
    (best : ∀ x ∈ Set.Ioc 0 (log q), ∀ k : ℤ, x+k*log q ∈ Set.Icc (-log b) (log b) →
      f b X l r (x+k*log q) ≤ u x) :
    score X l r L ≤ ∫ x in Set.Ioc 0 (log q), u x := by
  let d := fun p => loc p-log X
  have eq : (∫ x in Set.Ioc l r, readMass (visible b X) turn d (logs L) x) = score X l r L :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
      actual hb X L dom (ll.trans hx.1.le) (hx.2.trans rr))
  rw [← eq,Peak.swap _ _ _ measurableSet_Ioc (logs_measurable L) (by simp) (finite_logs L)]
  have slab : logs L ⊆ Set.Icc (-log b) (log b) := by
    intro x hx
    obtain ⟨lo,hi⟩ := dom (show exp x ∈ L.carrier from hx)
    rw [one_div,← exp_log hb,← exp_neg] at lo
    exact ⟨exp_le_exp.mp lo,(le_log_iff_exp_le hb).mpr hi⟩
  refine upper q1 _ L fund slab (f b X l r) u (∑ p ∈ visible b X, turn p) ?_
    (read_int _ _ _ (finite_logs L) measurableSet_Ioc) ui (Filter.Eventually.of_forall fun x hx k hk => best x hx k (slab hk))
  intro x _
  rw [f,read_eq]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h |>.1) (fun p _ _ => positive_turn p)
#print axioms score_upper
end PrimeOrb.Mesh30

namespace PrimeOrb.Mesh30
open MeasureTheory Real Finset
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

theorem period_index {x Q a b : ℝ} (x0 : 0 < x) (xQ : x < Q) (a0 : 0 ≤ a) (bQ : b ≤ Q)
    (k j : ℤ) (lo : a+j*Q ≤ x+k*Q) (hi : x+k*Q ≤ b+j*Q) : k = j := by
  have qp := x0.trans xQ
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · have e : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right e qp.le]
  · have e : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right e qp.le]

/-- Once the maximizing lifts on open cells are given, the untrimmed
envelope is attained and all regular pairs satisfy the printed gap. -/
theorem envelope {q b n m : ℕ} (hq : 1 < (q:ℝ)) (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (X l r : ℝ) (ll : -log b ≤ l) (lr : l ≤ r) (rr : r ≤ log b)
    (c : ℕ → ℝ) (start : c 0 = 0) (finish : c n = log q)
    (mono : ∀ i j : ℕ, i < j → j ≤ n → c i < c j)
    (k : Fin n → ℤ)
    (legal : ∀ i : Fin n, -log b ≤ c i + k i*log q ∧
      c (i.val+1) + k i*log q ≤ log b)
    (count : n ≤ m^100) (small : 4*(b:ℝ)*n/(m:ℝ)^100 ≤ 1/(m:ℝ)^3)
    (u : ℝ → ℝ) (ui : IntegrableOn u (Set.Ioc 0 (log q)))
    (best : ∀ x ∈ Set.Ioc 0 (log q), ∀ j : ℤ, x+j*log q ∈ Set.Icc (-log b) (log b) →
      f b X l r (x+j*log q) ≤ u x)
    (win : ∀ i : Fin n, ∀ x ∈ Set.Ioo (c i) (c (i.val+1)), u x ≤ f b X l r (x+k i*log q)) :
    let V := ∫ x in Set.Ioc 0 (log q), u x
    let F := {z : ℝ | ∃ A C : Band, RegularL b m q A C ∧ z = score X l r C}
    (∃ L : Band, L.Fundamental q ∧ L.carrier ⊆ Set.Icc (1/(b:ℝ)) b ∧
      L.card = n ∧ score X l r L = V) ∧
    0 ≤ V - sSup F ∧ V - sSup F ≤
      (∑ p ∈ visible b X, turn p)*min (r-l) (4*(b:ℝ)*n/(m:ℝ)^100) := by
  intro V F
  obtain ⟨L,fund,dom,card,read⟩ := make hq hb c start finish mono k legal
  have slab : logs L ⊆ Set.Icc (-log b) (log b) := by
    intro x hx
    obtain ⟨lo,hi⟩ := dom (show exp x ∈ L.carrier from hx)
    rw [one_div,← exp_log hb,← exp_neg] at lo
    exact ⟨exp_le_exp.mp lo,(le_log_iff_exp_le hb).mpr hi⟩
  let endpoints := (Finset.range (n+1)).image c
  have high : ∀ᵐ x ∂volume, x ∈ Set.Ioc 0 (log q) → ∀ j : ℤ, x+j*log q ∈ logs L →
      -f b X l r (x+j*log q) ≤ -u x := by
    filter_upwards [endpoints.finite_toSet.countable.ae_notMem volume] with x hx
    intro hxq j hj
    have ne (i : ℕ) (hi : i ≤ n) : x ≠ c i :=
      fun e => hx (mem_image.mpr ⟨i,mem_range.mpr (by omega),e.symm⟩)
    obtain ⟨i,a,d⟩ := (read _).mp hj
    have bot : 0 ≤ c i := by
      rcases Nat.eq_zero_or_pos i.val with e|e
      · rw [e,start]
      · rw [← start]; exact (mono _ _ e i.isLt.le).le
    have top : c (i.val+1) ≤ log q := by
      rcases (show i.val+1 ≤ n from i.isLt).eq_or_lt with h|h
      · rw [h,finish]
      · exact (mono _ n h le_rfl).le.trans_eq finish
    have lt : x < log q := lt_of_le_of_ne hxq.2 (by rw [← finish]; exact ne _ le_rfl)
    have eq := period_index hxq.1 lt bot top j (k i) a d
    rw [eq] at a d ⊢
    exact neg_le_neg (win i x ⟨lt_of_le_of_ne (by linarith) (ne i i.isLt.le).symm,
      lt_of_le_of_ne (by linarith) (ne _ i.isLt)⟩)
  have fi : IntegrableOn (f b X l r) (logs L) := read_int _ _ _ (finite_logs L) measurableSet_Ioc
  have low := upper hq _ L fund slab (fun x => -f b X l r x) (fun x => -u x) 0
    (by intro x _; rw [f,read_eq]; exact neg_nonpos.mpr (sum_nonneg fun p _ => positive_turn p))
    fi.neg ui.neg high
  rw [integral_neg,integral_neg,neg_le_neg_iff] at low
  have eq : (∫ x in Set.Ioc l r, readMass (visible b X) turn (fun p => loc p-log X) (logs L) x) =
      score X l r L := setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
        actual hb X L dom (ll.trans hx.1.le) (hx.2.trans rr))
  rw [Peak.swap _ _ _ measurableSet_Ioc (logs_measurable L) (by simp) (finite_logs L)] at eq
  have val : score X l r L = V := le_antisymm
    (score_upper hq hb X l r ll rr L fund dom u ui best) (low.trans_eq eq)
  refine ⟨⟨L,fund,dom,card,val⟩,?_⟩
  rw [← val]
  exact trimineq hb hm X l r ll lr rr L fund dom card.le count small
    (fun T tf td => (score_upper hq hb X l r ll rr T tf td u ui best).trans_eq val.symm)
#print axioms envelope
end PrimeOrb.Mesh30


namespace PrimeOrb.Mesh30
open Real Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-- All residues of a finite jump set, with the period seam. -/
theorem cuts (Q : ℝ) (qp : 0 < Q) (S : Finset ℝ) :
    ∃ (n : ℕ) (c : ℕ → ℝ), n ≤ S.card+1 ∧ c 0 = 0 ∧ c n = Q ∧
       (∀ i j, i < j → j ≤ n → c i < c j) ∧
       ∀ (i : Fin n) (j : ℤ) (x : ℝ), x ∈ Set.Ioo (c i) (c (i.val+1)) → x+j*Q ∉ S := by
  let ρ := fun x : ℝ => x - ⌊x/Q⌋*Q
  let T := insert 0 (insert Q (S.image ρ))
  have t0 : 0 ∈ T := by simp [T]
  have tq : Q ∈ T := by simp [T]
  have span (x) (h : x ∈ T) : 0 ≤ x ∧ x ≤ Q := by
    simp only [T,mem_insert,mem_image] at h
    rcases h with rfl|rfl|⟨y,_,rfl⟩
    · exact ⟨le_rfl,qp.le⟩
    · exact ⟨qp.le,le_rfl⟩
    · unfold ρ
      have a := (le_div_iff₀ qp).mp (Int.floor_le (y/Q))
      have b := (div_lt_iff₀ qp).mp (Int.lt_floor_add_one (y/Q))
      constructor <;> linarith
  let n := T.card-1
  have hT : T.card = n+1 := by
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨0,t0⟩)
    unfold n; omega
  let e := T.orderEmbOfFin hT
  let c := fun i : ℕ => if hi : i ≤ n then e ⟨i,by omega⟩ else 0
  have cc (i : Fin (n+1)) : c i = e i := by
    simp [c,show i.val ≤ n by omega]
  have onto (x) (h : x ∈ T) : ∃ i : Fin (n+1), c i = x := by
    have hr : x ∈ Set.range e := by rw [show Set.range e = T from range_orderEmbOfFin _ hT]; exact h
    obtain ⟨i,hi⟩ := hr
    exact ⟨i,(cc i).trans hi⟩
  have mono (i j : ℕ) (ij : i < j) (jn : j ≤ n) : c i < c j := by
    simp only [c,dif_pos (show i ≤ n by omega),dif_pos jn]
    exact e.strictMono ij
  have weak (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) : c i ≤ c j := by
    rcases ij.eq_or_lt with eq|eq
    · rw [eq]
    · exact (mono _ _ eq jn).le
  have bound (i : ℕ) (hi : i ≤ n) : 0 ≤ c i ∧ c i ≤ Q := by
    apply span
    rw [show c i = e ⟨i,by omega⟩ from cc ⟨i,by omega⟩]
    exact orderEmbOfFin_mem _ _ _
  have count : n ≤ S.card+1 := by
    have h := card_insert_le 0 (insert Q (S.image ρ))
    have g := card_insert_le Q (S.image ρ)
    have f : (S.image ρ).card ≤ S.card := card_image_le
    change T.card ≤ _ at h
    omega
  refine ⟨n,c,count,?_,?_,mono,?_⟩
  · obtain ⟨i,eq⟩ := onto _ t0
    exact le_antisymm ((weak _ _ (Nat.zero_le i.val) (by omega)).trans_eq eq) (bound 0 (by omega)).1
  · obtain ⟨i,eq⟩ := onto _ tq
    exact le_antisymm (bound n le_rfl).2 (eq.symm.trans_le (weak _ _ (by omega) le_rfl))
  · intro i j x hx jump
    have xp := (bound i i.isLt.le).1.trans_lt hx.1
    have xq := hx.2.trans_le (bound (i.val+1) i.isLt).2
    have fl : ⌊(x+j*Q)/Q⌋ = j := by
      rw [Int.floor_eq_iff,le_div_iff₀ qp,div_lt_iff₀ qp]
      constructor <;> linarith
    have hxT : x ∈ T := by
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨_,jump,by unfold ρ; rw [fl]; ring⟩
    obtain ⟨t,ht⟩ := onto x hxT
    by_cases a : t.val ≤ i.val
    · exact hx.1.not_ge (ht.symm.trans_le (weak _ _ a i.isLt.le))
    · exact hx.2.not_ge ((weak (i.val+1) t.val (by omega) (by omega)).trans_eq ht)
#print axioms cuts
end PrimeOrb.Mesh30
namespace PrimeOrb.Mesh30
open Real Finset MeasureTheory
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

def jumps (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (R l r : ℝ) :=
  insert (-R) (insert R ((P.image fun p => d p+l) ∪ (P.image fun p => d p+r)))

theorem jumps_count (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (R l r : ℝ) :
    (jumps P d R l r).card ≤ 2*P.card + 2 := by
  let A := P.image fun p => d p+l
  let B := P.image fun p => d p+r
  have a : A.card ≤ P.card := card_image_le
  have b : B.card ≤ P.card := card_image_le
  have u := card_union_le A B
  have x := card_insert_le R (A ∪ B)
  have y := card_insert_le (-R) (insert R (A ∪ B))
  change (insert (-R) (insert R (A ∪ B))).card ≤ _
  omega

theorem addr (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (l r a b : ℝ)
    (clean : ∀ p ∈ P, d p+l ∉ Set.Ioo a b ∧ d p+r ∉ Set.Ioo a b)
    (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    readMass P turn (fun p => -d p) (Set.Ioc l r) x =
    readMass P turn (fun p => -d p) (Set.Ioc l r) y := by
  rw [read_eq,read_eq]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter,Set.mem_Ioc]
  apply and_congr_right
  intro hp
  obtain ⟨hl,hr⟩ := clean p hp
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · by_contra! h
      exact hl ⟨by linarith [hy.1],by linarith [hx.2]⟩
    · by_contra! h
      exact hr ⟨by linarith [hx.1],by linarith [hy.2]⟩
  · rintro ⟨lo,hi⟩
    constructor
    · by_contra! h
      exact hl ⟨by linarith [hx.1],by linarith [hy.2]⟩
    · by_contra! h
      exact hr ⟨by linarith [hy.1],by linarith [hx.2]⟩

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
#print axioms addr
#print axioms legal_point
end PrimeOrb.Mesh30
namespace PrimeOrb.Mesh30
open Real Finset MeasureTheory
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

theorem winner (P : Finset Nat.Primes) (d : Nat.Primes → ℝ) (l r Q R a b : ℝ)
    (qp : 0 < Q) (wide : Q ≤ 2*R) (ab : a < b)
    (clean : ∀ (j : ℤ) x, x ∈ Set.Ioo a b → x+j*Q ∉ jumps P d R l r) :
    let g := readMass P turn (fun p => -d p) (Set.Ioc l r)
    ∃ k : ℤ, (-R ≤ a + k*Q ∧ b+k*Q ≤ R) ∧
    ∀ x ∈ Set.Ioo a b, g (x+k*Q) = g ((a+b)/2+k*Q) ∧
      ∀ j : ℤ, x+j*Q ∈ Set.Icc (-R) R → g (x+j*Q) ≤ g (x+k*Q) := by
  intro g
  have gap (j : ℤ) (y) (hy : y ∈ jumps P d R l r) : y ∉ Set.Ioo (a+j*Q) (b+j*Q) := by
    intro mem
    exact clean j (y-j*Q) ⟨by linarith [mem.1],by linarith [mem.2]⟩ (by rw [sub_add_cancel]; exact hy)
  have inside (x : ℝ) (hx : x ∈ Set.Ioo a b) (j : ℤ) (hj : x+j*Q ∈ Set.Icc (-R) R) :
      -R ≤ a+j*Q ∧ b+j*Q ≤ R := by
    constructor
    · by_contra! h
      exact gap j (-R) (by simp [jumps]) ⟨h,by linarith [hx.2,hj.1]⟩
    · by_contra! h
      exact gap j R (by simp [jumps]) ⟨by linarith [hx.1,hj.2],h⟩
  let mid := (a+b)/2
  have center : mid ∈ Set.Ioo a b := by unfold mid; constructor <;> linarith
  have const (x : ℝ) (hx : x ∈ Set.Ioo a b) (j : ℤ) : g (x+j*Q) = g (mid+j*Q) := by
    refine addr P d l r (a+j*Q) (b+j*Q) ?_ _ _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith [center.1],by linarith [center.2]⟩
    intro p hp
    constructor
    · apply gap j
      exact mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inl (mem_image.mpr ⟨p,hp,rfl⟩))))
    · apply gap j
      exact mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inr (mem_image.mpr ⟨p,hp,rfl⟩))))
  obtain ⟨k,ok,best⟩ := legal_point qp wide g mid
  refine ⟨k,inside mid center k ok,fun x hx => ⟨const x hx k,?_⟩⟩
  intro j hj
  obtain ⟨s,t⟩ := inside x hx j hj
  rw [const x hx j,const x hx k]
  exact best j ⟨by linarith [center.1],by linarith [center.2]⟩
#print axioms winner
end PrimeOrb.Mesh30

namespace PrimeOrb.Mesh30
open Real Finset MeasureTheory
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
theorem automatic {q b m : ℕ} (hq : 1 < (q:ℝ)) (hb : 0 < (b:ℝ)) (hm : 0 < (m:ℝ))
    (X l r : ℝ) (ll : -log b ≤ l) (lr : l ≤ r) (rr : r ≤ log b)
    (wide : log q ≤ 2*log b)
    (count : 2*(visible b X).card+3 ≤ m^100)
    (small : 4*(b:ℝ)*(2*((visible b X).card:ℝ)+3)/(m:ℝ)^100 ≤ 1/(m:ℝ)^3) :
    ∃ (u : ℝ → ℝ) (n : ℕ), n ≤ 2*(visible b X).card+3 ∧
      (∀ x, IsGreatest {y | ∃ j : ℤ, x+j*log q ∈ Set.Icc (-log b) (log b) ∧
        y = f b X l r (x+j*log q)} (u x)) ∧ IntegrableOn u (Set.Ioc 0 (log q)) ∧
      (let V := ∫ x in Set.Ioc 0 (log q), u x
       let F := {z : ℝ | ∃ A C : Band, RegularL b m q A C ∧ z = score X l r C}
       (∃ L : Band, L.Fundamental q ∧ L.carrier ⊆ Set.Icc (1/(b:ℝ)) b ∧
          L.card = n ∧ score X l r L = V) ∧
       0 ≤ V - sSup F ∧ V - sSup F ≤
         (∑ p ∈ visible b X, turn p)*min (r-l) (4*(b:ℝ)*n/(m:ℝ)^100)) := by
  let d := fun p : Nat.Primes => loc p-log X
  have qp := log_pos hq
  obtain ⟨n,c,cn,start,finish,mono,clean⟩ := cuts _ qp (jumps (visible b X) d (log b) l r)
  have hn : n ≤ 2*(visible b X).card+3 := by
    have := jumps_count (visible b X) d (log b) l r
    omega
  choose k legal win using fun i : Fin n => winner (visible b X) d l r (log q) (log b)
    (c i) (c (i.val+1)) qp wide (mono _ _ (Nat.lt_succ_self _) i.isLt) (clean i)
  choose j ok best using fun x => legal_point qp wide (f b X l r) x
  let u := fun x => f b X l r (x+j x*log q)
  have eq (i : Fin n) (x : ℝ) (hx : x ∈ Set.Ioo (c i) (c (i.val+1))) :
      u x = f b X l r (x+k i*log q) := by
    obtain ⟨lo,hi⟩ := legal i
    exact le_antisymm ((win i x hx).2 _ (ok x)) (best x _ ⟨lo.trans (add_le_add_left hx.1.le _),
      (add_le_add_left hx.2.le _).trans hi⟩)
  have step (a : ℕ) (ha : a ≤ n) : IntegrableOn u (Set.Ioc (c 0) (c a)) := by
    induction a with
    | zero => simp
    | succ a ih =>
      let i : Fin n := ⟨a,ha⟩
      let z := f b X l r ((c a+c (a+1))/2+k i*log q)
      have p : IntegrableOn u (Set.Ioo (c a) (c (a+1))) := by
        have t : IntegrableOn (fun _ : ℝ => z) (Set.Ioo (c a) (c (a+1))) :=
          integrableOn_const (by simp)
        exact t.congr_fun (fun x hx => ((eq i x hx).trans (win i x hx).1).symm) measurableSet_Ioo
      have t : IntegrableOn u (Set.Ioc (c a) (c (a+1))) :=
        (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp p
      apply ((ih (by omega)).union t).mono_set
      intro x hx
      by_cases le : x ≤ c a
      · exact Or.inl ⟨hx.1,le⟩
      · exact Or.inr ⟨lt_of_not_ge le,hx.2⟩
  have ui : IntegrableOn u (Set.Ioc 0 (log q)) := by simpa [start,finish] using step n le_rfl
  refine ⟨u,n,hn,fun x => ⟨⟨j x,ok x,rfl⟩,?_⟩,ui,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact best x a ha
  · refine envelope hq hb hm X l r ll lr rr c start finish mono k legal (hn.trans count)
      (le_trans ?_ small) u ui (fun x _ => best x) (fun i x hx => (eq i x hx).le)
    have hn' : (n:ℝ) ≤ 2*((visible b X).card:ℝ)+3 := by exact_mod_cast hn
    gcongr
#print axioms automatic
end PrimeOrb.Mesh30


namespace PrimeOrb.Mesh30
open Real Finset MeasureTheory
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.Trim30
open scoped Classical
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
theorem size :
    2*(visible s.b s.X).card+3 ≤ s.m^100 ∧
    4*(s.b:ℝ)*(2*((visible s.b s.X).card:ℝ)+3)/(s.m:ℝ)^100 ≤ 1/(s.m:ℝ)^3 := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have power : s.b^102 ≤ s.m := by rw [s.m_eq]; exact Nat.pow_le_pow_right s.b_pos (le_trans (by decide) P.J_large)
  have bm : s.b ≤ s.m := (by simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ 102 by decide) : s.b ≤ s.b^102).trans power
  have card : (visible s.b s.X).card ≤ s.m^3 := by
    have sub : (visible s.b s.X).image (fun p => p.val) ⊆ Finset.Icc 1 (s.m^3) := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      have a : p.val ≤ s.m^2*s.b^102 := by
        have le : log (p.val:ℝ) ≤ log ((s.m:ℝ)^2*(s.b:ℝ)^102) := by
          have hp1 : p ∈ upTo (log s.X + 2*log s.b) := (mem_filter.mp hp).1
          refine (mem_upTo.mp hp1).trans_eq ?_
          rw [s.X_eq,log_mul (by positivity) (by positivity),log_pow,log_pow,
            log_mul (by positivity) (by positivity),log_pow,log_pow]
          push_cast
          ring
        exact_mod_cast (log_le_log_iff (ppos p) (by positivity : 0 < (s.m:ℝ)^2*(s.b:ℝ)^102)).mp le
      exact Finset.mem_Icc.mpr ⟨p.property.pos,a.trans ((Nat.mul_le_mul_left _ power).trans_eq
        (pow_succ s.m 2).symm)⟩
    have h := Finset.card_le_card sub
    have inj : Function.Injective (fun p : Nat.Primes => p.val) := fun _ _ e => Subtype.ext e
    rw [Finset.card_image_of_injective _ inj,Nat.card_Icc] at h
    omega
  have lo : 5 ≤ s.m^3 := (show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left s.m_ge _)
  have n : 2*(visible s.b s.X).card+3 ≤ s.m^6 := by
    rw [show 6 = 3+3 by decide,pow_add]
    exact le_trans (show _ ≤ 5*s.m^3 by omega) (Nat.mul_le_mul_right _ lo)
  refine ⟨n.trans (Nat.pow_le_pow_right s.m_pos (by decide)),?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have four : 4 ≤ s.m^2 := Nat.pow_le_pow_left s.m_ge 2
  have bound : 4*s.b*(2*(visible s.b s.X).card+3)*s.m^3 ≤ s.m^100 := by
    calc
      _ ≤ s.m^2*s.m*s.m^6*s.m^3 := by gcongr
      _ = s.m^12 := by ring
      _ ≤ _ := Nat.pow_le_pow_right s.m_pos (by decide)
  exact_mod_cast bound
#print axioms size
theorem scale_envelope (hq : 1 < (q:ℝ)) (l r : ℝ)
    (ll : -log s.b ≤ l) (lr : l ≤ r) (rr : r ≤ log s.b) (wide : log q ≤ 2*log s.b) :
    ∃ (u : ℝ → ℝ) (n : ℕ), n ≤ 2*(visible s.b s.X).card+3 ∧
      (∀ x, IsGreatest {y | ∃ j : ℤ, x+j*log q ∈ Set.Icc (-log s.b) (log s.b) ∧
        y = f s.b s.X l r (x+j*log q)} (u x)) ∧ IntegrableOn u (Set.Ioc 0 (log q)) ∧
      (let V := ∫ x in Set.Ioc 0 (log q), u x
       let F := {z : ℝ | ∃ A C : Band, RegularL s.b s.m q A C ∧ z = score s.X l r C}
       (∃ L : Band, L.Fundamental q ∧ L.carrier ⊆ Set.Icc (1/(s.b:ℝ)) s.b ∧
          L.card = n ∧ score s.X l r L = V) ∧
       0 ≤ V - sSup F ∧ V - sSup F ≤
         (∑ p ∈ visible s.b s.X, turn p)*min (r-l) (4*(s.b:ℝ)*n/(s.m:ℝ)^100)) := by
  exact automatic hq (by exact_mod_cast s.b_pos) (by exact_mod_cast s.m_pos)
    s.X l r ll lr rr wide (size s).1 (size s).2
#print axioms scale_envelope
end PrimeOrb.Mesh30



