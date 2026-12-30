import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

noncomputable section
namespace OrbWidth
open Finset Real Set
open scoped Classical
set_option maxHeartbeats 800000

def feasible (J B c : ℝ) : Prop := 0 < c ∧ ⌈c*J*B⌉₊ ≤ ⌊2*B/c⌋₊
theorem small {J B c : ℝ} (hj : 100000 ≤ J) (hb : 0 < B) (h : feasible J B c) :
    c ≤ √(2/J) ∧ c < 1 := by
  have cj := h.1
  have j : 0 < J := by linarith
  have t := (Nat.le_ceil (c*J*B)).trans ((Nat.cast_le.mpr h.2).trans
    (Nat.floor_le (by positivity : 0 ≤ 2*B/c)))
  have r : c^2*J ≤ 2 := by
    apply le_of_mul_le_mul_right _ hb
    linarith [(le_div_iff₀ cj).mp t]
  exact ⟨Real.le_sqrt_of_sq_le ((le_div_iff₀ j).mpr r),by
    by_contra! e
    linarith [le_mul_of_one_le_left j.le (one_le_pow₀ e (n:=2))]⟩

def delta (p : ℝ) := (1-1/p)*log p/p
def tilt := √2/4
def liu (n a p : ℝ) := ((1-tilt*a)/(2*(1-tilt/n)))*delta p
def turn (C : ℕ → Prop) (p : ℕ) := if p ≠ 23 ∧ C p then delta p/2 else 0
theorem delta_bound {p : ℝ} (hp : 1 ≤ p) : 0 ≤ delta p ∧ delta p ≤ log p / p := by
  have h := Real.log_nonneg hp
  have pp : 0 < p := by linarith
  unfold delta
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le one_pos hp |>.trans (by norm_num))) h) pp.le,
    div_le_div_of_nonneg_right (mul_le_of_le_one_left h (by linarith [one_div_pos.mpr pp])) pp.le⟩

theorem liu_bound {p n a : ℝ} (hp : 1 ≤ p) (hn : 1 ≤ n) (ha : a ∈ Icc (0:ℝ) 1) :
    0 ≤ liu n a p ∧ liu n a p ≤ log p / p := by
  have h : tilt < 1/2 := by unfold tilt; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have u : 0 ≤ tilt := by unfold tilt; positivity
  have l := div_le_self u hn
  have d : 0 < 2*(1-tilt/n) := by linarith
  have a0 := mul_nonneg u ha.1
  have b : 0 ≤ 1-tilt*a := by linarith [mul_le_of_le_one_right u ha.2]
  have e := delta_bound hp
  exact ⟨mul_nonneg (div_nonneg b d.le) e.1, (mul_le_of_le_one_left e.1
    ((div_le_one d).mpr (by linarith))).trans e.2⟩

theorem turn_bound (C : ℕ → Prop) (p : ℕ) (hp : 1 ≤ p) :
    0 ≤ turn C p ∧ turn C p ≤ log p / p := by
  obtain ⟨a,b⟩ := delta_bound (p:=(p:ℝ)) (by exact_mod_cast hp)
  unfold turn
  split <;> constructor <;> linarith

/-- Coordinates x = log(p/Z), h = B-log u, y = x-h. The relation reg
    is a parameter so that no relaxation of the class of admissible bands
    is needed. Only finitely many candidate primes enter this scale. -/
structure Frame where
  n : ℕ
  B : ℝ
  W : ℝ
  D : ℝ
  ε : ℝ
  c : ℝ
  Z : ℝ
  np : 1 ≤ n
  wp : 0 < W
  dp : 1 ≤ D
  bp : exp 1 ≤ B
  grid : B = n*W
  ep : 0 ≤ ε
  es : ε ≤ 1
  cp : 0 < c
  zp : 0 < Z
  primes : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ p ∈ primes, 0 ≤ w p
  reg : Set ℝ → Set ℝ → Prop
  support : ∀ E H, reg E H → E ⊆ Ico 0 (2*B) ∧ H ⊆ Icc 0 (2*B) ∧ H.Nonempty

namespace Frame
variable (s : Frame)
def U := log (1/(s.c*s.Z))
def P (x : ℝ) := min (2*s.B) (max 0 x)
def x (p : ℕ) := log (p/s.Z)
def mass (S : Set ℝ) := ∑ p ∈ s.primes, if s.x p ∈ S then s.w p else 0
def read (E : Set ℝ) (h : ℝ) := s.mass {z | z-h ∈ E}
def levels := {v : ℝ | ∃ E H, s.reg E H ∧ ∀ h ∈ H, v ≤ s.read E h}
def F := sSup s.levels
def Interval := ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 4*s.B →
  |s.mass (Ico l r) - (r-l)/s.D| ≤ s.ε

theorem dpos : 0 < s.D := one_pos.trans_le s.dp
theorem bpos : 0 < s.B := (exp_pos _).trans_le s.bp
theorem Wle : s.W ≤ s.B := by
  rw [s.grid]; exact le_mul_of_one_le_left s.wp.le (by exact_mod_cast s.np)

theorem mass_mono {S T : Set ℝ} (h : S ⊆ T) : s.mass S ≤ s.mass T := by
  apply sum_le_sum
  intro i hi
  split_ifs with a b b
  · exact le_rfl
  · exact False.elim (b (h a))
  · exact s.pos i hi
  · exact le_rfl

theorem price_nonneg (E : Set ℝ) (h : ℝ) : 0 ≤ s.read E h := by
  unfold read mass
  exact sum_nonneg fun i hi => by split <;> first | exact s.pos i hi | exact le_rfl

theorem ceiling (int : s.Interval) {v : ℝ} (hv : v ∈ s.levels) :
    v ≤ 2*s.B/s.D + s.ε := by
  obtain ⟨E,H,r,l⟩ := hv
  obtain ⟨e,h,⟨t,ht⟩⟩ := s.support E H r
  obtain ⟨t0,t1⟩ := h ht
  have g := (abs_le.mp (int t (t+2*s.B) t0 (by linarith [s.bpos]) (by linarith))).2
  rw [add_sub_cancel_left] at g
  refine (l t ht).trans ((s.mass_mono (T:=Ico t (t+2*s.B)) ?_).trans (by linarith))
  intro z hz
  obtain ⟨a,b⟩ := e (show z-t ∈ E from hz)
  exact ⟨by linarith,by linarith⟩

theorem attain (int : s.Interval) {v : ℝ} (hv : v ∈ s.levels) : v ≤ s.F :=
  le_csSup ⟨_,fun _ h => s.ceiling int h⟩ hv

/-- A trimmed fundamental interval suffices, independently of the shape of H. -/
def Baseline := ∃ E H δ, s.reg E H ∧ 0 ≤ δ ∧ 2*δ ≤ s.W ∧ 2*δ ≤ s.ε ∧
  Ico δ (s.W-δ) ⊆ E

theorem baseline (int : s.Interval) (base : s.Baseline) :
    s.W/s.D - 2*s.ε ∈ s.levels := by
  obtain ⟨E,H,t,r,tp,tw,te,f⟩ := base
  refine ⟨E,H,r,fun h hh => ?_⟩
  obtain ⟨a,b⟩ := (s.support E H r).2.1 hh
  have v := (abs_le.mp (int (h+t) (h+s.W-t) (by linarith) (by linarith)
    (by linarith [s.Wle,s.bpos]))).1
  rw [show h+s.W-t-(h+t) = s.W-2*t by ring,sub_div] at v
  refine le_trans ?_ (s.mass_mono (S:=Ico (h+t) (h+s.W-t)) (T:={z | z-h ∈ E}) ?_)
  · linarith [div_le_self (by linarith : 0 ≤ 2*t) s.dp]
  · rintro z ⟨l,u⟩; exact f ⟨by linarith,by linarith⟩

#print axioms small
#print axioms liu_bound
#print axioms turn_bound
#print axioms ceiling
#print axioms baseline


/-- Cost of discarded addresses is paid once, uniformly over dilations. -/
def Retain (r L : ℝ) := ∃ E H S, s.reg E H ∧ s.mass S ≤ L ∧
  ∀ h ∈ H, ∀ z ∈ Ico (0:ℝ) r, z ∉ S → z-h ∈ E

theorem retained (int : s.Interval) {r L : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 2*s.B)
    (hr : s.Retain r L) : r/s.D - s.ε - L ≤ s.F := by
  obtain ⟨E,H,S,g,loss,h⟩ := hr
  refine s.attain int ⟨E,H,g,fun t ht => ?_⟩
  have m : s.mass (Ico 0 r) ≤ s.read E t + s.mass S := by
    unfold read mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have a := s.pos i hi
    by_cases b : s.x i ∈ S
    · rw [if_pos b]; split_ifs <;> linarith
    rw [if_neg b,add_zero]
    split_ifs with c d d
    · exact le_rfl
    · exact False.elim (d (h t ht _ c b))
    · exact a
    · exact le_rfl
  have g0 := (abs_le.mp (int 0 r le_rfl r0 (by linarith [s.bpos]))).1
  rw [sub_zero] at g0
  linarith

theorem discretize (n : ℕ) {w : ℝ} (p : 0 < w) (z : ℝ) :
    ∃ a : ℕ, a ≤ n ∧ (a = 0 ∨ a*w ≤ z) ∧ min (n*w) (max 0 z) ≤ a*w+w := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,.inl rfl,(min_le_left _ _).trans ?_⟩
    simp [p.le]
  | succ n ih =>
    by_cases e : ((n+1:ℕ):ℝ)*w ≤ z
    · exact ⟨_,le_rfl,.inr e,(min_le_left _ _).trans (le_add_of_nonneg_right p.le)⟩
    rcases le_total (n*w) z with b|b
    · refine ⟨n,by omega,.inr b,(min_le_right _ _).trans (max_le (by positivity) ?_)⟩
      push_cast at e
      linarith
    obtain ⟨a,h,b',f⟩ := ih
    exact ⟨a,by omega,b',(min_le_right _ _).trans
      ((le_min (max_le (by positivity) b) le_rfl).trans f)⟩

/-- The old rescaling gives every second shell. -/
def EvenShells := ∀ a : ℕ, 1 ≤ a → a ≤ s.n → 4*s.c*s.Z*exp (2*a*s.W) ≤ 1 →
  s.Retain (2*a*s.W) 0

theorem saturation (int : s.Interval) (base : s.Baseline) (ev : s.EvenShells)
    (tiny : s.c ≤ 1/(4*(s.Z*exp (2*s.B)))) :
    |s.F - 2*s.B/s.D| ≤ s.ε := by
  have p := s.zp
  have e := (le_div_iff₀ (by positivity : 0 < 4*(s.Z*exp (2*s.B)))).mp tiny
  have g := ev s.n s.np le_rfl
  rw [mul_assoc (2:ℝ),← s.grid] at g
  have h := s.retained int (by linarith [s.bpos] : 0 ≤ 2*s.B) le_rfl (g (by linarith))
  have t : s.F ≤ 2*s.B/s.D + s.ε :=
    csSup_le ⟨_,s.baseline int base⟩ (fun _ a => s.ceiling int a)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms retained
#print axioms discretize
#print axioms saturation

theorem Fnonneg (int : s.Interval) (base : s.Baseline) : 0 ≤ s.F := by
  obtain ⟨E,H,t,g,_⟩ := base
  exact s.attain int ⟨E,H,g,fun h _ => s.price_nonneg E h⟩

theorem admits {r T : ℝ} (p : 0 < T) (h : r ≤ s.U+log T-log 4) :
    4*s.c*s.Z*exp r ≤ T := by
  have c := s.cp
  have z := s.zp
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_sub,Real.exp_add,U,Real.exp_log (by positivity),
    Real.exp_log p,Real.exp_log (by norm_num : (0:ℝ) < 4)] at h'
  field_simp at h'
  linarith

theorem clip_shift {r ξ : ℝ} (h : 0 ≤ ξ) : s.P r ≤ s.P (r-ξ) + ξ := by
  unfold P
  rcases le_total (2*s.B) (max 0 (r-ξ)) with g|g
  · rw [min_eq_left g]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right h)
  · rw [min_eq_right g]
    exact (min_le_right _ _).trans (max_le (by linarith [le_max_left 0 (r-ξ)])
      (by linarith [le_max_right 0 (r-ξ)]))

theorem lower_even (int : s.Interval) (base : s.Baseline) (ev : s.EvenShells) :
    s.P s.U/s.D - ((2*s.W+log 4)/s.D + s.ε) ≤ s.F := by
  obtain ⟨a,an,h,r⟩ := discretize s.n (by linarith [s.wp] : 0 < 2*s.W) (s.U-log 4)
  rw [show (s.n:ℝ)*(2*s.W) = 2*s.B by rw [s.grid]; ring] at r
  have c := s.clip_shift (r:=s.U) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  have k : s.P s.U ≤ 2*(a:ℝ)*s.W+(2*s.W+log 4) := by unfold P at c ⊢; linarith
  have l : 2*(a:ℝ)*s.W/s.D - s.ε ≤ s.F := by
    by_cases e : a = 0
    · simp only [e,Nat.cast_zero,mul_zero,zero_mul,zero_div]
      linarith [s.Fnonneg int base,s.ep]
    have f := s.admits one_pos (r:=2*(a:ℝ)*s.W) (by rw [Real.log_one]; linarith [h.resolve_left e])
    have w := s.wp
    have g := ev a (by omega) an
    try push_cast at g
    have m := s.retained int (by positivity : 0 ≤ 2*(a:ℝ)*s.W)
      (by rw [s.grid,← mul_assoc]; gcongr) (g f)
    simpa using m
  have d := div_le_div_of_nonneg_right k s.dpos.le
  rw [add_div] at d
  linarith

def AllShells (L : ℝ) := ∀ l : ℕ, 2 ≤ l → l ≤ 2*s.n →
  4*s.c*s.Z*exp ((l:ℝ)*s.W) ≤ s.B → s.Retain ((l:ℝ)*s.W) L

theorem lower_all (int : s.Interval) (base : s.Baseline) {L : ℝ} (lp : 0 ≤ L)
    (all : s.AllShells L) :
    s.P (s.U+log s.B)/s.D - ((2*s.W+log 4)/s.D + s.ε + L) ≤ s.F := by
  let z := s.U+log s.B
  obtain ⟨a,an,h,r⟩ := discretize (2*s.n) s.wp (z-log 4)
  rw [show ((2*s.n:ℕ):ℝ)*s.W = 2*s.B by push_cast; rw [s.grid]; ring] at r
  have c := s.clip_shift (r:=z) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  have k : s.P z ≤ (a:ℝ)*s.W+s.W+log 4 := by unfold P at c ⊢; linarith
  by_cases a2 : 2 ≤ a
  · have f := s.admits s.bpos (h.resolve_left (by omega))
    have w := s.wp
    have m := s.retained int (by positivity : 0 ≤ (a:ℝ)*s.W)
      (by rw [s.grid,← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast an) w.le) (all a a2 an f)
    have d := div_le_div_of_nonneg_right (show s.P z ≤ a*s.W+(2*s.W+log 4) by linarith) s.dpos.le
    rw [add_div] at d
    change s.P z/s.D - _ ≤ _
    linarith
  · have b := mul_le_of_le_one_left s.wp.le (show (a:ℝ) ≤ 1 by exact_mod_cast (by omega : a ≤ 1))
    have d := div_le_div_of_nonneg_right (show s.P z ≤ 2*s.W+log 4 by linarith) s.dpos.le
    change s.P z/s.D - _ ≤ _
    linarith [s.Fnonneg int base,s.ep]

#print axioms admits
#print axioms lower_even
#print axioms lower_all

/-- Linear averaging over the chosen log interval inside H. Positive comparison
    needs to hold only on H. The actual interval mean only needs to act on the
    finite-valued functions used here, so we also allow finitely supported means. -/
structure Mean (H : Set ℝ) where
  A : (ℝ → ℝ) →ₗ[ℝ] ℝ
  const : ∀ v, A (fun _ => v) = v
  mono : ∀ f g, (∀ h ∈ H, f h ≤ g h) → A f ≤ A g

def low (E : Set ℝ) (r h : ℝ) := s.mass {z | z-h ∈ E ∧ z < r}
def middle (E : Set ℝ) (r t h : ℝ) := s.mass {z | z-h ∈ E ∧ r ≤ z ∧ z < t}
def high (E : Set ℝ) (r h : ℝ) := s.mass {z | z-h ∈ E ∧ r ≤ z}

theorem split (E : Set ℝ) (r : ℝ) : s.read E = s.low E r + s.high E r := by
  funext h
  simp only [Pi.add_apply,read,low,high,mass,mem_setOf_eq,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases a : s.x p < r
  · simp [a,not_le.mpr a]
  · simp [a,le_of_not_gt a]

theorem split_high (E : Set ℝ) {r t : ℝ} (rt : r ≤ t) :
    s.high E r = s.middle E r t + s.high E t := by
  funext h
  simp only [Pi.add_apply,high,middle,mass,mem_setOf_eq,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases a : s.x p < t
  · simp [a,not_le.mpr a]
  · simp [a,le_of_not_gt a,rt.trans (le_of_not_gt a)]

theorem low_cap (int : s.Interval) {E H : Set ℝ} (reg : s.reg E H) (r : ℝ)
    (m : Mean H) : m.A (s.low E r) ≤ max 0 r/s.D + s.ε := by
  have u := s.support E H reg
  let a := min (4*s.B) (max 0 r)
  have a0 : 0 ≤ a := le_min (by linarith [s.bpos]) (le_max_left _ _)
  have g := (abs_le.mp (int 0 a le_rfl a0 (min_le_left _ _))).2
  rw [sub_zero] at g
  have k := div_le_div_of_nonneg_right (show a ≤ max 0 r from min_le_right _ _) s.dpos.le
  refine le_trans (m.mono _ (fun _ => s.mass (Ico 0 a)) ?_) ?_
  · intro h hh
    apply s.mass_mono
    rintro z ⟨e,b⟩
    obtain ⟨t,v⟩ := u.1 e
    obtain ⟨j,l⟩ := u.2.1 hh
    exact ⟨by linarith,lt_min (by linarith) (b.trans_le (le_max_right _ _))⟩
  · rw [m.const]; linarith

theorem clip_upper (int : s.Interval) (base : s.Baseline) {r T : ℝ} (tp : 0 ≤ T)
    (h : ∀ E H, s.reg E H → ∃ m : Mean H, m.A (s.high E r) ≤ T) :
    s.F ≤ s.P r/s.D + s.ε + T := by
  apply csSup_le ⟨_,s.baseline int base⟩
  intro v hv
  rcases le_total (2*s.B) (max 0 r) with a|a
  · rw [P,min_eq_left a]; exact (s.ceiling int hv).trans (le_add_of_nonneg_right tp)
  rw [P,min_eq_right a]
  obtain ⟨E,H,g,vh⟩ := hv
  obtain ⟨m,mh⟩ := h E H g
  have l := m.mono (fun _ => v) (s.read E) vh
  rw [m.const,s.split E r,map_add] at l
  exact l.trans (add_le_add (s.low_cap int g r m) mh)

/-- Power mean after summing over the dyadic slabs. Constants include
    the total log length and the absolute factor in the number of slabs. -/
def Moment (R C v : ℝ) :=
  let k := ⌈log R⌉₊
  v^k ≤ R*(C*k)^k

theorem from_moment {R C v : ℝ} (hr : 1 < R) (hc : 0 ≤ C) (hm : Moment R C v) :
    v ≤ exp 1 * C * (1+log R) := by
  let k := ⌈log R⌉₊
  have t := log_pos hr
  have p : 0 < k := Nat.ceil_pos.mpr t
  have l : log R ≤ k := Nat.le_ceil _
  have u : (k:ℝ) < log R + 1 := Nat.ceil_lt_add_one t.le
  have a : R ≤ exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (Real.log_le_iff_le_exp (by linarith : 0 < R)).mp l
  have f : v ≤ exp 1 * (C*k) := by
    by_contra! e
    have r := pow_lt_pow_left₀ e (by positivity) p.ne'
    rw [mul_pow] at r
    exact r.not_ge ((show v^k ≤ R*(C*k)^k from hm).trans
      (mul_le_mul_of_nonneg_right a (by positivity)))
  rw [← mul_assoc] at f
  exact f.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def Tail (j C v : ℝ) :=
  let a := max 0 (s.U + 2*log s.B - j - 1)
  (max 0 (v-s.W/s.D))^2 * (s.c*s.Z*exp (j+a)) ≤ C^2*s.B^2

theorem from_tail {j C v : ℝ} (hc : 0 ≤ C) (ht : s.Tail j C v) :
    v ≤ s.W/s.D + 2*C := by
  let a := max 0 (s.U+2*log s.B-j-1)
  have c := s.cp
  have z := s.zp
  have b := s.bpos
  have p : s.B^2 ≤ 4*(s.c*s.Z*exp (j+a)) := by
    have l : s.U+2*log s.B ≤ 1+(j+a) := by
      linarith [show s.U+2*log s.B-j-1 ≤ a from le_max_right _ _]
    have k := Real.exp_le_exp.mpr l
    rw [Real.exp_add,Real.exp_add 1,show 2*log s.B = log s.B+log s.B by ring,Real.exp_add (log s.B), U,Real.exp_log (by positivity),
      Real.exp_log b] at k
    field_simp at k
    nlinarith [mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4)
      (by positivity : 0 ≤ s.c*s.Z*exp (j+a))]
  have e := mul_le_mul_of_nonneg_left p (sq_nonneg C)
  have h : (max 0 (v-s.W/s.D))^2 ≤ (2*C)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s.c*s.Z*exp (j+a))
    change (max 0 (v-s.W/s.D))^2 * (s.c*s.Z*exp (j+a)) ≤ C^2*s.B^2 at ht
    linarith
  by_contra! q
  exact (pow_lt_pow_left₀ (by linarith [le_max_right 0 (v-s.W/s.D)] :
    2*C < max 0 (v-s.W/s.D)) (by positivity) (by decide : (2:ℕ) ≠ 0)).not_ge h

#print axioms low_cap
#print axioms clip_upper
#print axioms from_moment
#print axioms from_tail

def Sieve (C : ℝ) := ∀ E H, s.reg E H → ∃ m : Mean H,
    Moment s.B C (m.A (s.high E (s.U + 300*log s.B)))

def Signed (C : ℝ) := ∀ E H, s.reg E H → ∃ (m : Mean H) (j : ℝ),
    Moment (log s.B) C (m.A (s.middle E (s.U+log s.B) (s.U+2*log s.B))) ∧
    s.Tail j C (m.A (s.high E (s.U + 2*log s.B)))

theorem elementary (int : s.Interval) (base : s.Baseline) (ev : s.EvenShells)
    {C : ℝ} (cp : 0 ≤ C) (sieve : s.Sieve C) :
    |s.F - s.P s.U/s.D| ≤ ((2*s.W+log 4)/s.D + 301 + 2*exp 1*C)*log s.B := by
  have b : 1 < s.B := (Real.one_lt_exp_iff.mpr one_pos).trans_le s.bp
  have l : 1 ≤ log s.B := by simpa using Real.log_le_log (exp_pos _) s.bp
  have lp : 0 < log s.B := by linarith
  have t := s.clip_upper int base (r:=s.U+300*log s.B)
    (by positivity : 0 ≤ exp 1*C*(1+log s.B)) (by
      intro E H g
      obtain ⟨m,mh⟩ := sieve E H g
      exact ⟨m,from_moment b cp mh⟩)
  have a := s.clip_shift (r:=s.U+300*log s.B) (by positivity : 0 ≤ 300*log s.B)
  rw [add_sub_cancel_right] at a
  have d := div_le_div_of_nonneg_right a s.dpos.le
  rw [add_div] at d
  have e := div_le_self (by positivity : 0 ≤ 300*log s.B) s.dp
  have r : 0 ≤ (2*s.W+log 4)/s.D :=
    div_nonneg (add_nonneg (by linarith [s.wp]) (log_nonneg (by norm_num))) s.dpos.le
  have y := le_mul_of_one_le_right r l
  have z := le_mul_of_one_le_right (by positivity : 0 ≤ exp 1*C) l
  have g := s.lower_even int base ev
  apply abs_le.mpr
  constructor <;> linarith [s.es,show 0 ≤ exp 1*C by positivity]

theorem shifted (int : s.Interval) (base : s.Baseline) {L C : ℝ} (lp : 0 ≤ L)
    (all : s.AllShells L) (cp : 0 ≤ C) (sg : s.Signed C) (b : 1 < log s.B) :
    s.P (s.U+log s.B)/s.D - ((2*s.W+log 4)/s.D + 1 + L) ≤ s.F ∧
    s.F ≤ s.P (s.U+log s.B)/s.D +
      (1 + s.W/s.D + 2*C + exp 1*C)*(1 + log (log s.B)) := by
  have pp := log_pos b
  have w := div_nonneg s.wp.le s.dpos.le
  have t := s.clip_upper int base (r:=s.U+log s.B)
    (by positivity : 0 ≤ exp 1*C*(1+log (log s.B)) + (s.W/s.D + 2*C)) (by
      intro E H g
      obtain ⟨m,j,mh,tail⟩ := sg E H g
      refine ⟨m,?_⟩
      rw [s.split_high E (show s.U+log s.B ≤ s.U+2*log s.B by linarith),map_add]
      exact add_le_add (from_moment b cp mh) (s.from_tail cp tail))
  exact ⟨by linarith [s.lower_all int base lp all,s.es],
    by linarith [s.es,mul_nonneg w pp.le,mul_nonneg cp pp.le]⟩

theorem narrow (int : s.Interval) (base : s.Baseline) (ev : s.EvenShells)
    {X : ℝ} (hx : X = s.Z*exp (2*s.B)) :
    s.W/s.D - 2*s.ε ≤ s.F ∧
    (s.c ≤ 1/(4*X) → |s.F-2*s.B/s.D| ≤ s.ε) := by
  subst X
  exact ⟨s.attain int (s.baseline int base),s.saturation int base ev⟩

#print axioms elementary
#print axioms shifted
#print axioms narrow

/-- The finite set of active subsets makes the infimum a genuine minimum. -/
def active (E : Set ℝ) (h : ℝ) := s.primes.filter (fun p => s.x p - h ∈ E)

theorem minimum {E H : Set ℝ} (g : s.reg E H) :
    ∃ h ∈ H, ∀ k ∈ H, s.read E h ≤ s.read E k := by
  let sets := s.primes.powerset.filter fun S => ∃ h ∈ H, s.active E h = S
  have mem (h : ℝ) (hh : h ∈ H) : s.active E h ∈ sets :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h,hh,rfl⟩
  obtain ⟨t,ht⟩ := (s.support E H g).2.2
  obtain ⟨S,hS,d⟩ := exists_min_image sets (fun S => ∑ p ∈ S, s.w p) ⟨_,mem t ht⟩
  obtain ⟨h,hh,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨h,hh,fun k hk => ?_⟩
  simpa only [active,sum_filter,read,mass,mem_setOf_eq] using d _ (mem k hk)

/-- Actual dilation response. b = exp B and X = Z exp(2B). -/
def realRead (X : ℝ) (core : Set ℝ) (u : ℝ) :=
  ∑ p ∈ s.primes, if u*p/X ∈ core then s.w p else 0

def imageE (B : ℝ) (core : Set ℝ) := (fun y => B+log y) '' core
def imageH (B : ℝ) (H : Set ℝ) := (fun u => B-log u) '' H

theorem read_eq {X u : ℝ} (hx : X = s.Z*exp (2*s.B)) (up : 0 < u)
    (pr : ∀ p ∈ s.primes, 0 < p) {core : Set ℝ} (co : ∀ t ∈ core, 0 < t) :
    s.read (imageE s.B core) (s.B-log u) = s.realRead X core u := by
  refine sum_congr rfl fun p hp => ?_
  have pp : 0 < (p:ℝ) := by exact_mod_cast pr p hp
  have z := s.zp
  have xp : 0 < X := by rw [hx]; positivity
  have a : s.x p - (s.B-log u) = s.B+log (u*p/X) := by
    rw [x,Real.log_div pp.ne' z.ne',Real.log_div (by positivity) xp.ne',
      Real.log_mul up.ne' pp.ne',hx,Real.log_mul z.ne' (by positivity),Real.log_exp]
    ring
  have equ : s.x p - (s.B-log u) ∈ imageE s.B core ↔ u*p/X ∈ core := by
    rw [a]
    constructor
    · rintro ⟨v,hv,e⟩
      have eq : log v = log (u*p/X) := add_left_cancel e
      have h := congrArg Real.exp eq
      rw [Real.exp_log (co v hv),Real.exp_log (by positivity : 0 < u*p/X)] at h
      rwa [← h]
    · exact fun h => ⟨_,h,rfl⟩
  simp only [mem_setOf_eq,equ]

def values (X : ℝ) (R : Set ℝ → Set ℝ → Prop) := {v : ℝ |
  ∃ E H, R E H ∧ ∃ u ∈ H, s.realRead X E u = v ∧ ∀ t ∈ H, v ≤ s.realRead X E t}

/-- R may quantify over auxiliary witnesses such as the untrimmed band. -/
theorem supremum {X : ℝ} (hx : X = s.Z*exp (2*s.B))
    (pr : ∀ p ∈ s.primes, 0 < p) (R : Set ℝ → Set ℝ → Prop)
    (pos : ∀ E H, R E H → (∀ y ∈ E, 0 < y) ∧ (∀ u ∈ H, 0 < u))
    (reg : ∀ A J, s.reg A J ↔ ∃ E H, R E H ∧ A = imageE s.B E ∧ J = imageH s.B H)
    (int : s.Interval) (base : s.Baseline) :
    sSup (s.values X R) = s.F := by
  have a : s.values X R ⊆ s.levels := by
    rintro v ⟨E,H,g,u,hu,_,h⟩
    obtain ⟨e,t⟩ := pos E H g
    refine ⟨_,_,(reg _ _).mpr ⟨E,H,g,rfl,rfl⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    change v ≤ s.read _ (s.B-log j)
    rw [s.read_eq hx (t j hj) pr e]
    exact h j hj
  have b (v : ℝ) (hv : v ∈ s.levels) : ∃ z ∈ s.values X R, v ≤ z := by
    obtain ⟨A,J,g,h⟩ := hv
    obtain ⟨E,H,r,rfl,rfl⟩ := (reg A J).mp g
    obtain ⟨e,t⟩ := pos E H r
    obtain ⟨j,⟨u,hu,rfl⟩,m⟩ := s.minimum g
    refine ⟨_,⟨E,H,r,u,hu,rfl,fun y hy => ?_⟩,?_⟩
    · rw [← s.read_eq hx (t u hu) pr e,← s.read_eq hx (t y hy) pr e]
      exact m _ ⟨y,hy,rfl⟩
    · rw [← s.read_eq hx (t u hu) pr e]
      exact h _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,_⟩ := b _ (s.baseline int base)
  have bd : BddAbove (s.values X R) := ⟨_,fun _ h => s.ceiling int (a h)⟩
  refine le_antisymm (csSup_le ⟨_,hv⟩ (fun _ h => s.attain int (a h)))
    (csSup_le ⟨_,s.baseline int base⟩ ?_)
  intro y hy
  obtain ⟨q,hq,w⟩ := b y hy
  exact w.trans (le_csSup bd hq)

#print axioms minimum
#print axioms read_eq
#print axioms supremum


theorem geom_budget {r : ℝ} (rp : 0 ≤ r) (rh : r ≤ 1/2) (n : ℕ) :
    (∑ i ∈ Finset.range n, r^(n-1-i)) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ]
    have f : (∑ i ∈ Finset.range n, r^(n+1-1-i)) =
        r * (∑ i ∈ Finset.range n, r^(n-1-i)) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have l := mem_range.mp hi
      rw [show n+1-1-i = n-1-i+1 by omega,pow_succ']
    rw [f,show n+1-1-n = 0 by omega,pow_zero]
    linarith [mul_le_mul_of_nonneg_left h rp]

theorem subadd (n : ℕ) (G : ℕ → Set ℝ) :
    s.mass (⋃ i ∈ Finset.range n, G i) ≤ ∑ i ∈ Finset.range n, s.mass (G i) := by
  unfold mass
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have w := s.pos p hp
  split
  next h =>
    obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp h
    exact le_trans (by rw [if_pos m]) (single_le_sum
      (f:=fun j => if s.x p ∈ G j then s.w p else 0)
      (fun j _ => by split <;> first | exact w | exact le_rfl) hi)
  next => exact sum_nonneg fun i hi => by split <;> first | exact w | exact le_rfl

/-- Addresses lost at the ends of shells form D. The other exceptional
    sets are grouped by the two shell indices in the pair sieve. -/
def Deletions (r M : ℝ) := ∀ l : ℕ, 2 ≤ l → l ≤ 2*s.n →
    4*s.c*s.Z*exp ((l:ℝ)*s.W) ≤ (⌊log s.Z⌋₊:ℝ) →
    ∃ E H D, ∃ G : ℕ → ℕ → Set ℝ, s.reg E H ∧ s.mass D ≤ M ∧
      (∀ j < l, ∀ i < j, s.mass (G j i) ≤ M*r^(l-1-j)*r^(j-1-i)) ∧
      ∀ h ∈ H, ∀ z ∈ Ico 0 ((l:ℝ)*s.W), z ∉ D →
        (∀ j < l, ∀ i < j, z ∉ G j i) → z-h ∈ E

theorem all_from_deletions {r M : ℝ} (rp : 0 ≤ r) (rh : r ≤ 1/2) (mp : 0 ≤ M)
    (floor : s.B ≤ (⌊log s.Z⌋₊:ℝ)) (del : s.Deletions r M) : s.AllShells (5*M) := by
  intro l lp ln fit
  obtain ⟨E,H,D,G,g,dm,m,h⟩ := del l lp ln (fit.trans floor)
  let A (j : ℕ) := ⋃ i ∈ Finset.range j, G j i
  let S := ⋃ j ∈ Finset.range l, A j
  refine ⟨E,H,D ∪ S,g,?_,?_⟩
  · have b (j) (hj : j ∈ Finset.range l) : s.mass (A j) ≤ (2*M)*r^(l-1-j) := by
      refine (s.subadd j (G j)).trans ((sum_le_sum (s:=Finset.range j)
        fun i hi => m j (mem_range.mp hj) i (mem_range.mp hi)).trans ?_)
      rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left (geom_budget rp rh j)
        (by positivity : 0 ≤ M*r^(l-1-j))]
    have a : s.mass S ≤ 4*M := by
      refine (s.subadd l A).trans ((sum_le_sum b).trans ?_)
      rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left (geom_budget rp rh l) mp]
    refine le_trans (b:=s.mass D + s.mass S) ?_ (by linarith)
    unfold mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    simp only [mem_union]
    have w := s.pos p hp
    by_cases f : s.x p ∈ D <;> by_cases k : s.x p ∈ S <;> simp [f,k,w]
  · intro u hu z hz ex
    exact h u hu z hz (fun e => ex (.inl e)) fun j hj i hi e =>
      ex (.inr (mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,e⟩⟩))

#print axioms geom_budget
#print axioms all_from_deletions

end Frame

inductive Row where
  | intrinsic (degree : ℕ) (count : ℕ → ℕ) (pos : 1 ≤ degree) (bound : ∀ p, count p ≤ degree)
  | cubic (threeCycle : ℕ → Prop)

def Row.denom : Row → ℝ
  | .intrinsic .. => 2
  | .cubic _ => 6
def Row.weight : Row → ℕ → ℝ
  | .intrinsic n f _ _, p => liu n ((f p:ℝ)/n) p
  | .cubic C, p => turn C p

theorem Row.bounds (r : Row) {p : ℕ} (h : p.Prime) :
    1 ≤ r.denom ∧ 0 ≤ r.weight p ∧ r.weight p ≤ log p / p := by
  cases r with
  | intrinsic n f pn hf =>
    have a : (1:ℝ) ≤ n := by exact_mod_cast pn
    exact ⟨by norm_num [denom],liu_bound (by exact_mod_cast h.one_lt.le) a
      ⟨by positivity, (div_le_one (by linarith : 0 < (n:ℝ))).mpr (by exact_mod_cast hf p)⟩⟩
  | cubic C => exact ⟨by norm_num [denom],turn_bound C p h.one_lt.le⟩

namespace Frame
variable (s : Frame)
structure Scale (q J : ℕ) (r : Row) (K : ℝ) : Prop where
  prime : q.Prime
  large : 1000000 ≤ q
  depth : 100000 ≤ J
  Wq : s.W = log q
  Bq : s.B = log ((q:ℝ)^s.n)
  Zq : s.Z = (((q:ℝ)^s.n)^J)^2 * ((q:ℝ)^s.n)^100 / ((q:ℝ)^s.n)^2
  toll : s.ε = K / (((q:ℝ)^s.n)^J * ((q:ℝ)^s.n)^48)
  fits : feasible J s.B s.c
  denominator : s.D = r.denom
  weights : s.w = r.weight
  primes : ∀ p, p ∈ s.primes ↔ p.Prime ∧ s.Z ≤ p ∧ (p:ℝ) ≤ s.Z*exp (4*s.B)

variable {s} {q J : ℕ} {r : Row} {K : ℝ}

theorem Scale.identity (h : s.Scale q J r K) :
    s.Z * exp (2*s.B) = (((q:ℝ)^s.n)^J)^2 * ((q:ℝ)^s.n)^100 ∧
    s.c ≤ √(2/(J:ℝ)) ∧ s.c < 1 := by
  refine ⟨?_,small (by exact_mod_cast h.depth) s.bpos h.fits⟩
  have e : 0 < (q:ℝ) := by exact_mod_cast h.prime.pos
  rw [h.Zq,h.Bq,two_mul,Real.exp_add,Real.exp_log (by positivity),← sq]
  exact div_mul_cancel₀ _ (by positivity)

theorem Scale.real_reading (h : s.Scale q J r K) {u : ℝ}
    (hu : u ∈ Icc (1/exp s.B) (exp s.B))
    {core : Set ℝ} (he : core ⊆ Ico (1/exp s.B) (exp s.B))
    {p : ℕ} (hp : p.Prime) (hit : u*p/(s.Z*exp (2*s.B)) ∈ core) :
    p ∈ s.primes := by
  obtain ⟨l,b⟩ := he hit
  have e := exp_pos s.B
  have z := s.zp
  have v : 0 < u := (by positivity : 0 < 1/exp s.B).trans_le hu.1
  rw [two_mul,Real.exp_add] at l b
  rw [div_le_div_iff₀ e (by positivity)] at l
  rw [div_lt_iff₀ (by positivity)] at b
  have d := mul_le_mul_of_nonneg_right hu.2 (Nat.cast_nonneg (α:=ℝ) p)
  have g := mul_le_mul_of_nonneg_right ((div_le_iff₀ e).mp hu.1) (Nat.cast_nonneg (α:=ℝ) p)
  refine (h.primes p).mpr ⟨hp,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < exp s.B * exp s.B)
    linarith [mul_le_mul_of_nonneg_right d e.le]
  · rw [show 4*s.B = (s.B+s.B)+(s.B+s.B) by ring,Real.exp_add,Real.exp_add]
    linarith [mul_lt_mul_of_pos_right b e]

/-- Uniform estimates at any admissible c. C,L,K are fixed before the
    scale and width. The three implications retain their separate inputs. -/
theorem Scale.transition (h : s.Scale q J r K) (int : s.Interval) (base : s.Baseline)
    (ev : s.EvenShells) {C L : ℝ} (cp : 0 ≤ C) (lp : 0 ≤ L)
    (b : 1 < log s.B) :
    let X := (((q:ℝ)^s.n)^J)^2 * ((q:ℝ)^s.n)^100
    (s.Sieve C → |s.F - s.P s.U/s.D| ≤
      ((2*s.W+log 4)/s.D + 301 + 2*exp 1*C)*log s.B) ∧
    (s.AllShells L → s.Signed C →
      s.P (s.U+log s.B)/s.D - ((2*s.W+log 4)/s.D + 1 + L) ≤ s.F ∧
      s.F ≤ s.P (s.U+log s.B)/s.D +
        (1 + s.W/s.D + 2*C + exp 1*C)*(1 + log (log s.B))) ∧
    s.W/s.D - 2*s.ε ≤ s.F ∧
    (s.c ≤ 1/(4*X) → |s.F-2*s.B/s.D| ≤ s.ε) :=
  ⟨s.elementary int base ev cp,fun a g => s.shifted int base lp a cp g b,
    s.narrow int base ev h.identity.1.symm⟩

#print axioms Row.bounds
#print axioms Scale.identity
#print axioms Scale.real_reading
#print axioms Scale.transition
end Frame

namespace Frame
variable (s : Frame)

/-- The tangent inequality for integral powers avoids division by the mean. -/
theorem tangent {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (k : ℕ) :
    x^k + (k:ℝ)*x^(k-1)*(y-x) ≤ y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _|n
    · norm_num <;> linarith
    have g := mul_le_mul_of_nonneg_left ih yp
    have h := mul_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*x^n) (sq_nonneg (y-x))
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ] at g ⊢
    linarith

theorem jensen {H : Set ℝ} (m : Mean H) (f : ℝ → ℝ) (fp : ∀ t ∈ H, 0 ≤ f t) (k : ℕ) :
    (m.A f)^k ≤ m.A (fun t => (f t)^k) := by
  let x := m.A f
  have p : 0 ≤ x := by
    have a := m.mono (fun _ => 0) f fp
    rwa [m.const] at a
  have b := m.mono ((fun _ => x^k) + ((k:ℝ)*x^(k-1)) • (f - fun _ => x))
    (fun t => (f t)^k) (fun t ht => tangent p (fp t ht) k)
  rw [map_add,m.const,map_smul,map_sub,m.const,show m.A f = x from rfl,
    sub_self,smul_zero,add_zero] at b
  exact b

/-- The translated local averages may be normalized by padding the core
    to length max(1,W) with zero values. Only their first and kth moments
    are needed. The underlying row is a finite step function. -/
def Slabs (R C v : ℝ) := ∃ (G : Set ℝ) (m : Mean G) (f : ℝ → ℝ),
    (∀ t ∈ G, 0 ≤ f t) ∧ v = max 1 s.W * m.A f ∧
    m.A (fun t => (f t)^⌈log R⌉₊) ≤ R * (C*⌈log R⌉₊)^⌈log R⌉₊

theorem moment_of_slabs {R C v : ℝ} (a : s.Slabs R C v) :
    Moment R (max 1 s.W*C) v := by
  obtain ⟨G,m,f,h,rfl,b⟩ := a
  let k := ⌈log R⌉₊
  change (max 1 s.W * m.A f)^k ≤ R * (max 1 s.W*C*k)^k
  rw [mul_pow,mul_assoc (max 1 s.W) C (k:ℝ),mul_pow (max 1 s.W),mul_left_comm R]
  exact mul_le_mul_of_nonneg_left ((jensen m f h k).trans b)
    (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)) _)

def restricted (E : Set ℝ) (a h : ℝ) :=
  s.mass {z | z-h ∈ E ∧ a ≤ z-h}

def Square {H : Set ℝ} (m : Mean H) (E : Set ℝ) (C j : ℝ) :=
  let a := max 0 (s.U+2*log s.B-j-1)
  (∀ h ∈ H, h ≤ j+1) ∧
  s.c * m.A (fun h => (max 0 (s.restricted E a h-s.W/s.D))^2) *
    (s.Z*exp (j+a)) ≤ C^2*s.B^2

theorem tail_of_square {E H G : Set ℝ} {j C : ℝ} (r : s.reg E H)
    (m : Mean G) (sub : G ⊆ H) (sq : s.Square m E C j) :
    s.Tail j C (m.A (s.high E (s.U+2*log s.B))) := by
  let t := s.U+2*log s.B
  let a := max 0 (t-j-1)
  let f := fun h => max 0 (s.restricted E a h-s.W/s.D)
  have p : ∀ h ∈ G, 0 ≤ f h := fun _ _ => le_max_left _ _
  have l : m.A (s.high E t - fun _ => s.W/s.D) ≤ m.A f := by
    apply m.mono
    intro h hh
    change s.high E t h - s.W/s.D ≤ max 0 (s.restricted E a h-s.W/s.D)
    refine le_trans ?_ (le_max_right _ _)
    refine sub_le_sub ?_ le_rfl
    apply s.mass_mono
    rintro z ⟨e,b⟩
    exact ⟨e,max_le ((s.support E H r).1 e).1 (by linarith [sq.1 h hh])⟩
  rw [map_sub,m.const] at l
  have q := m.mono (fun _ => 0) f p
  rw [m.const] at q
  have y := (pow_le_pow_left₀ (le_max_left _ _) (max_le q l) 2).trans (jensen m f p 2)
  have c := s.cp
  have z := s.zp
  have b := mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ s.c*s.Z*exp (j+a))
  refine b.trans ?_
  rw [mul_assoc s.c s.Z,mul_left_comm _ s.c,← mul_assoc]
  exact sq.2

#print axioms jensen
#print axioms moment_of_slabs
#print axioms tail_of_square

def Mean.extend {G H : Set ℝ} (m : Mean G) (h : G ⊆ H) : Mean H :=
  ⟨m.A,m.const,fun f g b => m.mono _ _ fun t ht => b t (h ht)⟩

def HighSlabs (C : ℝ) := ∀ E H, s.reg E H → ∃ m : Mean H,
    s.Slabs s.B C (m.A (s.high E (s.U+300*log s.B)))

def TwoCuts (C : ℝ) := ∀ E H, s.reg E H →
    ∃ (j : ℝ) (m : Mean (Icc j (j+s.c))), Icc j (j+s.c) ⊆ H ∧
    s.Slabs (log s.B) C (m.A (s.middle E (s.U+log s.B) (s.U+2*log s.B))) ∧
    s.Square m E (max 1 s.W*C) j

theorem sieve_of_slabs {C : ℝ} (h : s.HighSlabs C) : s.Sieve (max 1 s.W*C) := by
  intro E H r
  obtain ⟨m,g⟩ := h E H r
  exact ⟨m,s.moment_of_slabs g⟩

theorem signed_of_cuts {C : ℝ} (h : s.TwoCuts C) : s.Signed (max 1 s.W*C) := by
  intro E H r
  obtain ⟨j,m,g,l,z⟩ := h E H r
  exact ⟨m.extend g,j,s.moment_of_slabs l,s.tail_of_square r m g z⟩

def PhysicalInterval := ∀ x y : ℝ, s.Z ≤ x → x ≤ y → y ≤ s.Z*exp (4*s.B) →
    |s.mass {t | s.Z*exp t ∈ Ico x y} - log (y/x)/s.D| ≤ s.ε

theorem interval_of_physical (h : s.PhysicalInterval) : s.Interval := by
  intro l r lp lr rb
  have z := s.zp
  have b := h (s.Z*exp l) (s.Z*exp r)
    (le_mul_of_one_le_right z.le (Real.one_le_exp_iff.mpr lp))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr lr) z.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rb) z.le)
  have e : {t | s.Z*exp t ∈ Ico (s.Z*exp l) (s.Z*exp r)} = Ico l r := by
    ext t
    simp [mul_le_mul_iff_right₀ z,mul_lt_mul_iff_right₀ z]
  rw [e,Real.log_div (by positivity) (by positivity),
    Real.log_mul z.ne' (exp_pos r).ne',Real.log_mul z.ne' (exp_pos l).ne',
    Real.log_exp,Real.log_exp,add_sub_add_left_eq_sub] at b
  exact b

variable {s} {q J : ℕ} {r : Row} {K : ℝ}

theorem Scale.floor (h : s.Scale q J r K) : s.B ≤ (⌊log s.Z⌋₊:ℝ) := by
  have u : 0 < (q:ℝ) := by exact_mod_cast h.prime.pos
  have v : log s.Z = 2*((J:ℝ)*s.B)+100*s.B-2*s.B := by
    rw [h.Zq,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),h.Bq]
    simp only [Real.log_pow]
    norm_num
  have a : 1 < s.B := (Real.one_lt_exp_iff.mpr one_pos).trans_le s.bp
  linarith [Nat.lt_floor_add_one (log s.Z),mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) s.bpos.le]

theorem Scale.deletions (h : s.Scale q J r K) {M : ℝ} (mp : 0 ≤ M)
    (g : s.Deletions (1/q) M) : s.AllShells (5*M) := by
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast h.prime.two_le
  exact s.all_from_deletions (by positivity)
    (one_div_le_one_div_of_le (by norm_num) q2) mp h.floor g

theorem Scale.width (h : s.Scale q J r K) (int : s.PhysicalInterval)
    (base : s.Baseline) (ev : s.EvenShells) {C M : ℝ} (cp : 0 ≤ C) (mp : 0 ≤ M)
    (b : 1 < log s.B) :
    let X := (((q:ℝ)^s.n)^J)^2 * ((q:ℝ)^s.n)^100
    let A := max 1 s.W*C
    (s.HighSlabs C → |s.F - s.P s.U/s.D| ≤
      ((2*s.W+log 4)/s.D + 301 + 2*exp 1*A)*log s.B) ∧
    (s.Deletions (1/q) M → s.TwoCuts C →
      s.P (s.U+log s.B)/s.D - ((2*s.W+log 4)/s.D + 1 + 5*M) ≤ s.F ∧
      s.F ≤ s.P (s.U+log s.B)/s.D +
        (1 + s.W/s.D + 2*A + exp 1*A)*(1 + log (log s.B))) ∧
    s.W/s.D - 2*s.ε ≤ s.F ∧
    (s.c ≤ 1/(4*X) → |s.F-2*s.B/s.D| ≤ s.ε) := by
  have wp := s.wp
  obtain ⟨x,y,z⟩ := h.transition (s.interval_of_physical int) base ev
    (by positivity : 0 ≤ max 1 s.W*C) (by positivity : 0 ≤ 5*M) b
  exact ⟨fun g => x (s.sieve_of_slabs g),fun g t => y (h.deletions mp g) (s.signed_of_cuts t),z⟩

#print axioms sieve_of_slabs
#print axioms signed_of_cuts
#print axioms interval_of_physical
#print axioms Scale.floor
#print axioms Scale.deletions
#print axioms Scale.width
end Frame
end OrbWidth
end

