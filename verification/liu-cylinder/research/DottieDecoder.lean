import DottieWinding
/-!
An explicit inverse for the propagated square-zero coefficient, given
the ordinary exponent. Only the initial common landing is needed to
regenerate the later ordinary exponents.
-/
noncomputable section
namespace FieldTarget.Spire.Wind
open NormedSpace

def divisor (x : H) : ℝ := 4 * Quaternion.normSq x.im

theorem triple (x h : H) :
    bracket x (bracket (bracket x h) x) = divisor x • bracket x h := by
  apply Quaternion.ext <;> simp [bracket,divisor, Quaternion.normSq_def'] <;> ring

theorem scale_bracket (x h : H) :
    bracket (exp x) h = rate x • bracket x h := by
  rw [← bracket_im x h,← bracket_im (exp x),Quaternion.im_exp]
  unfold bracket rate
  rw [smul_mul_assoc,mul_smul_comm,smul_sub]

theorem tag_relation (x h : H) :
    bracket x (exp (box x h)).snd = rate x • bracket x h := by
  rw [← scale_bracket]
  unfold bracket
  exact sub_eq_sub_iff_add_eq_add.mpr (tag_comm x h)

theorem transport (x h t : H) (hc : bracket x (h - bracket t x) = 0) :
    (exp (box x h)).snd - bracket t (exp x) = exp x * (h - bracket t x) := by
  let +nondep : NormedAlgebra ℚ D := .restrictScalars ℚ ℝ D
  let v := h - bracket t x
  have cv : v*x = x*v := (sub_eq_zero.mp hc).symm
  have hs : SemiconjBy (box 1 t) (box x v) (box x h) := by
    apply TrivSqZeroExt.ext
    · change 1*x = x*1
      simp
    · rw [DualNumber.snd_mul,DualNumber.snd_mul]
      change 1*v+t*x = x*t+h*1
      rw [one_mul,mul_one]
      unfold v bracket
      abel
  have e := hs.exp_right.eq
  rw [dual_exp x v cv] at e
  have q := congrArg TrivSqZeroExt.snd e
  rw [DualNumber.snd_mul,DualNumber.snd_mul,project] at q
  change 1*(exp x*v)+t*exp x = exp x*t+(exp (box x h)).snd*1 at q
  rw [one_mul,mul_one] at q
  change _ = exp x*v
  unfold bracket
  rw [sub_sub_eq_add_sub,sub_eq_iff_eq_add,add_comm,← q]

def rotation (x s : H) : H := (divisor x)⁻¹ • ((rate x)⁻¹ • bracket x s)

def decode (x s : H) : H :=
  let t := rotation x s
  (exp x)⁻¹ * (s - bracket t (exp x)) + bracket t x

theorem decode_exp (x h : H) (hi : (exp x).im ≠ 0) :
    decode x (exp (box x h)).snd = h := by
  have hm : (exp x).im = rate x • x.im := Quaternion.im_exp _
  rw [hm] at hi
  have hn : rate x ≠ 0 := fun e => hi (by rw [e,zero_smul])
  have hx : x.im ≠ 0 := fun e => hi (by rw [e,smul_zero])
  have hd : divisor x ≠ 0 := by
    rw [divisor,Quaternion.normSq_eq_norm_mul_self]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))
  let t := rotation x (exp (box x h)).snd
  have ht : t = (divisor x)⁻¹ • bracket x h := by
    unfold t rotation
    rw [tag_relation,inv_smul_smul₀ hn]
  have hc : bracket x (h - bracket t x) = 0 := by
    have a : bracket x (h - bracket t x) = bracket x h - bracket x (bracket t x) := by
      unfold bracket
      rw [mul_sub,sub_mul]
      abel
    rw [a,ht]
    have b (s : ℝ) (p q : H) : bracket (s • p) q = s • bracket p q := by
      unfold bracket
      rw [smul_mul_assoc,mul_smul_comm,smul_sub]
    have c (s : ℝ) (p q : H) : bracket p (s • q) = s • bracket p q := by
      unfold bracket
      rw [mul_smul_comm,smul_mul_assoc,smul_sub]
    rw [b,c,triple,inv_smul_smul₀ hd,sub_self]
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  dsimp only [decode]
  rw [transport x h t hc, inv_mul_cancel_left₀ (isUnit_exp x).ne_zero,sub_add_cancel]

def unleg (L z : H) (s : D) : D := box z (L⁻¹ * decode (L*z) s.snd)

theorem unleg_exp (L : H) (h : L ≠ 0) (p : D) (hi : (exp (L*p.fst)).im ≠ 0) :
    unleg L p.fst (exp (plain L * p)) = p := by
  have eq : plain L*p = box (L*p.fst) (L*p.snd) := by
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul]
      change L*p.snd+0*p.fst = L*p.snd
      simp
  rw [eq,unleg,decode_exp _ _ hi,inv_mul_cancel_left₀ h]
  rfl

def oneBack (L : H) (z : H × H) (p : State) : State :=
  (unleg (-L) z.1 p.2, unleg L z.2 p.1)

theorem reverse_step (L : H) (h : L ≠ 0) (p : State)
    (hi : outside L (step L (shadow p))) :
    oneBack L (shadow p) (next L p) = p :=
  Prod.ext (unleg_exp (-L) (neg_ne_zero.mpr h) p.1 (nonreal L _ hi.2))
    (unleg_exp L h p.2 (nonreal L _ hi.1))

/-- The ordinary trajectory is recomputed from its first landing. -/
def backward (L : H) : ℕ → H × H → State → State
  | 0, _, p => p
  | n+1, z, p => oneBack L z (backward L n (step L z) p)

theorem backward_next (L : H) (h : L ≠ 0) (n : ℕ) (p : State)
    (hi : outside L ((step L)^[n] (shadow p))) :
    backward L n (shadow p) ((next L)^[n] p) = p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have pre (m : ℕ) (z : H × H) (h' : outside L ((step L)^[m] z)) : outside L z := by
      induction m with
      | zero => exact h'
      | succ m im =>
        rw [Function.iterate_succ_apply'] at h'
        exact im (prior (Commute.refl L) _ h')
    rw [Function.iterate_succ_apply] at hi
    rw [backward,Function.iterate_succ_apply,← next_shadow,ih (next L p) (by rw [next_shadow];exact hi)]
    exact reverse_step L h p (pre n _ hi)

/-- Inputs are L, delay, ordinary first landing and final painted pair. -/
def reconstruct (L : H) (n : ℕ) (z : H × H) (p : State) : H × H :=
  undo L (backward L n z p)

theorem reconstruct_record (L : H) (h : L ≠ 0) (n : ℕ) (x : H × H)
    (hi : outside L ((step L)^[n] (step L x))) :
    reconstruct L n (step L x) (record L n x) = x := by
  have hs : shadow (lifted L x) = step L x := ordinary L x
  rw [reconstruct,record,← hs,backward_next L h n _ (by rw [hs];exact hi),undo_lifted h]

/-- A quarter-turn exponent in the indicated directions. -/
def quarter := Real.pi/2
def jx : H := ⟨0,0,quarter,0⟩
def kx : H := ⟨0,0,0,quarter⟩
def axisK : H := ⟨0,0,0,1⟩
def spin : H := ⟨0,0,-quarter/2,0⟩

theorem exp_quarter (x : H) (hr : x.re = 0)
    (hn : Quaternion.normSq x.im = quarter^2) : exp x = quarter⁻¹ • x := by
  have ha : 0 < quarter := by unfold quarter; positivity
  have hh : ‖x.im‖ = quarter := by
    rw [Quaternion.normSq_eq_norm_mul_self] at hn
    nlinarith [norm_nonneg x.im]
  have hx : x.im = x := by simpa [hr] using Quaternion.re_add_im x
  rw [Quaternion.exp_eq,hr,hh,hx,quarter,Real.sin_pi_div_two,Real.cos_pi_div_two]
  simp

theorem exp_jx : exp jx = axisJ := by
  rw [exp_quarter jx rfl (by simp [Quaternion.normSq_def',jx])]
  have ha : quarter ≠ 0 := by unfold quarter; positivity
  apply Quaternion.ext <;> simp [jx,axisJ,ha]

theorem exp_kx : exp kx = axisK := by
  rw [exp_quarter kx rfl (by simp [Quaternion.normSq_def',kx])]
  have ha : quarter ≠ 0 := by unfold quarter; positivity
  apply Quaternion.ext <;> simp [kx,axisK,ha]

theorem neg_kx : exp (-kx) = -axisK := by
  rw [exp_quarter (-kx) (by simp [kx]) (by simp [Quaternion.normSq_def',kx])]
  have ha : quarter ≠ 0 := by unfold quarter; positivity
  apply Quaternion.ext <;> simp [kx,axisK,ha]

theorem pure_rotation (x t : H) :
    exp (box x (bracket t x)) = box (exp x) (bracket t (exp x)) := by
  apply TrivSqZeroExt.ext
  · exact project _
  · have h := transport x (bracket t x) t (by simp [bracket])
    rw [sub_self,mul_zero] at h
    exact sub_eq_zero.mp h

theorem common_start :
    plain (param quarter) * exp (paint jx) = box kx (bracket spin kx) := by
  rw [paint,dual_exp _ _ rfl,exp_jx]
  apply TrivSqZeroExt.ext
  · change param quarter * axisJ = kx
    apply Quaternion.ext <;> simp [param,axisJ,kx]
  · rw [DualNumber.snd_mul]
    change param quarter*(axisJ*jx)+0*axisJ = bracket spin kx
    apply Quaternion.ext <;> simp [param,axisJ,kx,jx,spin,bracket]; ring

theorem opposite :
    exp (plain (-param quarter) * exp (paint jx)) =
      -exp (plain (param quarter) * exp (paint jx)) := by
  rw [show plain (-param quarter) = -plain (param quarter) by apply TrivSqZeroExt.ext; exact rfl; exact (show -(0:H) = 0 by simp).symm,
    neg_mul,common_start]
  have h : -box kx (bracket spin kx) = box (-kx) (bracket spin (-kx)) := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -bracket spin kx = bracket spin (-kx)
      simp [bracket]
      abel
  rw [h,pure_rotation,pure_rotation,exp_kx,neg_kx]
  apply TrivSqZeroExt.ext
  · rfl
  · change bracket spin (-axisK) = -bracket spin axisK
    simp [bracket]
    abel

theorem collision :
    let L := param quarter
    let z := exp (paint jx)
    [L,-L] ≠ [-L,L] ∧ follow [L,-L] z = follow [-L,L] z ∧
      (follow [L,-L] z).fst = axisJ ∧ ¬Commute L axisJ := by
  intro L z
  have ha : 0 < quarter := by unfold quarter; positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have e := congrArg (fun q : H => q.imI) (List.cons.inj h).1
    simp [L,param] at e
    linarith
  · simp only [follow,z,L,opposite]
    rw [show plain (-param quarter) = -plain (param quarter) by apply TrivSqZeroExt.ext; exact rfl; exact (show -(0:H) = 0 by simp).symm,
      neg_mul,mul_neg]
  · simp only [follow,z,L,common_start,pure_rotation,exp_kx,project]
    change exp (-param quarter * axisK) = axisJ
    rw [show -param quarter * axisK = jx by
      apply Quaternion.ext <;> simp [param,axisK,jx],exp_jx]
  · intro h
    have e := congrArg (fun q : H => q.imK) h.eq
    simp [L,param,axisJ] at e
    linarith

/-- A second experiment. Scale the landed j instead of its logarithm.
This keeps the same visible seed and the same visible orbit. -/
theorem resolve_collision :
    let L := param quarter
    follow [L,-L] (paint axisJ) ≠ follow [-L,L] (paint axisJ) := by
  intro L
  have step1 (M : H) : plain M * paint axisJ = paint (M*axisJ) := by
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul]
      change M*axisJ+0*axisJ = M*axisJ
      simp
  have h1 : L*axisJ = kx := by
    apply Quaternion.ext <;> simp [L,param,axisJ,kx]
  have first : plain (-L)*exp (paint kx) = box jx (param (quarter^2)) := by
    rw [paint,dual_exp _ _ rfl,exp_kx]
    apply TrivSqZeroExt.ext
    · change -L * axisK = jx
      apply Quaternion.ext <;> simp [L,param,axisK,jx]
    · rw [DualNumber.snd_mul]
      change -L * (axisK * kx) + 0 * axisK = param (quarter^2)
      apply Quaternion.ext <;> simp [L,param,kx,axisK]; ring
  have second : plain L*exp (paint (-kx)) = box jx (param (-(quarter^2))) := by
    rw [paint,dual_exp _ _ rfl,neg_kx]
    apply TrivSqZeroExt.ext
    · change L * -axisK = jx
      apply Quaternion.ext <;> simp [L,param,axisK,jx]
    · rw [DualNumber.snd_mul]
      change L * (-axisK * -kx) + 0 * -axisK = param (-(quarter^2))
      apply Quaternion.ext <;> simp [L,param,kx,axisK]; ring
  intro he
  simp only [follow,step1,neg_mul,h1,first,second] at he
  have hj : (exp jx).im ≠ 0 := by
    rw [exp_jx]
    intro h
    exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun q : H => q.imJ) h)
  have c := congrArg (fun q : H => q.imI) (keep _ _ _ hj he)
  change quarter^2 = -(quarter^2) at c
  linarith [show 0 < quarter^2 by unfold quarter; positivity]

end FieldTarget.Spire.Wind
end
#print axioms FieldTarget.Spire.Wind.decode_exp
#print axioms FieldTarget.Spire.Wind.reconstruct_record
#print axioms FieldTarget.Spire.Wind.collision
#print axioms FieldTarget.Spire.Wind.resolve_collision
