import OrbStripLaw

/-!
## The full cost of all moving level comparisons

The slope takes steps of size x. The physical strip has log length
2yx. Its normalized length v is that length divided by the degree.
Only v pays for additional height. The two geometric series below
allow the width and slope parameters to be chosen separately.
-/

noncomputable section
namespace PrimeOrb.Strips.Sweep
open Real
set_option maxHeartbeats 1600000

variable {x y v a b R : ℝ}

def span (y x : ℝ) := length y x + log (16/unit x)
def series (A v x : ℝ) (j : ℕ) :=
  tail v j * (A + j*x + x*exp (-v)/unit v) / unit v
def reserve (y x v R : ℝ) (j : ℕ) :=
  exp (1-R) * (series (span y x) v x j + series (span y x) (v+x) x j) / 2
def amount (y x v R : ℝ) := reserve y x v R 0
def payment (y x v R : ℝ) (j : ℕ) :=
  4*exp (-((R + j*v)-1))*tilt x j*(span y x + j*x)

lemma span_pos (hy : 0 < y) (hx : 0 < x) : 0 < span y x := by
  have p : 1 < 16 / unit x := by
    rw [lt_div_iff₀ (pos_unit hx),one_mul,unit]
    linarith only [exp_pos (-x)]
  exact add_pos (by unfold length; positivity) (log_pos p)

lemma series_pos (ha : 0 < a) (hv : 0 < v) (hx : 0 < x) (j : ℕ) :
    0 < series a v x j := by
  have := pos_unit hv
  have := pos_tail v j
  unfold series
  positivity

lemma reserve_pos (hy : 0 < y) (hx : 0 < x) (hv : 0 < v) (R : ℝ) (j : ℕ) :
    0 < reserve y x v R j := by
  have p := span_pos hy hx
  exact half_pos (mul_pos (exp_pos _) (add_pos (series_pos p hv hx j)
    (series_pos p (add_pos hv hx) hx j)))

lemma series_step (A : ℝ) (hv : 0 < v) (x : ℝ) (j : ℕ) :
    series A v x j - series A v x (j+1) = tail v j*(A + j*x) := by
  have nz := (pos_unit hv).ne'
  unfold series
  rw [tail_succ]
  push_cast
  field_simp
  unfold unit
  ring

lemma step (y x : ℝ) (hx : 0 < x) (hv : 0 < v) (R : ℝ) (j : ℕ) :
    reserve y x v R j - reserve y x v R (j+1) = payment y x v R j := by
  have f := series_step (span y x) hv x j
  have g := series_step (span y x) (add_pos hv hx) x j
  have eq : tail (v+x) j = tail v j * tail x j := by
    rw [tail,tail,tail,mul_add,exp_add]
  have fee : exp (-((R + j*v)-1)) = exp (1-R)*tail v j := by
    rw [tail,← exp_add]
    congr 1
    ring
  rw [eq] at g
  rw [reserve,reserve,payment,fee,tilt]
  linarith only [congrArg (fun t => exp (1-R)*t) f,congrArg (fun t => exp (1-R)*t) g]

lemma width (hy : 0 < y) (hx : 0 < x) (j : ℕ) (hb : 0 < b) :
    log ((left y x j b+(b-left y x j b)/2) / left y x j b) ≤ span y x + j*x := by
  have hp := left_pos y j hx hb
  have lo := left_le j hy hx hb
  have hu := pos_unit hx
  have ht := pos_tail x j
  have er := pos_ratio y x
  have eq : b / left y x j b = (16 / unit x) / (ratio y x * tail x j) := by
    rw [left,drop]
    field_simp
  calc
    _ ≤ log (b / left y x j b) :=
      log_le_log (div_pos (add_pos_of_pos_of_nonneg hp (div_nonneg (sub_nonneg.mpr lo) (by norm_num))) hp)
        (div_le_div_of_nonneg_right (by linarith only [lo]) hp.le)
    _ = _ := by
      rw [eq,log_div (by positivity) (by positivity),log_mul er.ne' ht.ne',
        ratio,tail,log_exp,log_exp,span]
      ring

lemma charge (hy : 0 < y) (hx : 0 < x) (j : ℕ) (hb : 0 < b) (n : ℕ) (v R : ℝ) :
    4*exp (-((R+j*v)-1))*n*tilt x j *
      log ((left y x j b+(b-left y x j b)/2) / left y x j b)
    ≤ payment y x v R j*n := by
  have t : 0 < tilt x j := by linarith only [tilt_low j x]
  refine (mul_le_mul_of_nonneg_left (width hy hx j hb)
    (by positivity : 0 ≤ 4*exp (-((R+j*v)-1))*n*tilt x j)).trans_eq ?_
  unfold payment
  ring

#print axioms reserve_pos
#print axioms step
#print axioms width
#print axioms charge
end PrimeOrb.Strips.Sweep
