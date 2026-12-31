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
end Frame
end OrbWidth
end

