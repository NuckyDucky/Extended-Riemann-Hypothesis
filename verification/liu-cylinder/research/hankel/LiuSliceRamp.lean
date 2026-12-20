import LiuSliceFlux

/-!
Four scale derivatives for the two explicit branches of Liu's weight.
The final function is a positive-part ramp.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Real

def small (a b c x : ℝ) := a*x+b*x^2+c*x^3
def large (u v w x : ℝ) := u+(v*log x+w)/x
def cut (a b c u v w x : ℝ) :=
  if x ≤ 1 then small a b c x else large u v w x

theorem small_deriv (a b c x : ℝ) : HasDerivAt (small a b c) (a+2*b*x+3*c*x^2) x := by
  have h := hasDerivAt_id' x
  have hd := ((h.const_mul a).add ((h.pow 2).const_mul b)).add ((h.pow 3).const_mul c)
  apply hd.congr_deriv
  norm_num
  ring

theorem large_deriv (u v w : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (large u v w) ((v-(v*log x+w))/x^2) x := by
  have hd := ((((hasDerivAt_log hx.ne').const_mul v).add_const w).div
    (hasDerivAt_id' x) hx.ne').const_add u
  apply hd.congr_deriv
  field_simp

theorem cut_flow {a b c u v w k : ℝ}
    (h : a+b+c = u+w)
    (h' : (1-k)*a+(2-k)*b+(3-k)*c = -k*u + v - (1+k)*w) :
    Flow k (cut a b c u v w)
      (cut ((1-k)*a) ((2-k)*b) ((3-k)*c) (-k*u) (-(1+k)*v) (v-(1+k)*w)) := by
  apply Flow.glue
  · simp [small,large,h]
  · intro x hx
    apply (small_deriv _ _ _ _).congr_deriv
    unfold small
    field_simp
    ring
  · intro x hx
    apply (large_deriv _ _ _ hx).congr_deriv
    unfold large
    field_simp
    ring
  · simp only [small,large,log_one,mul_zero,zero_add,div_one,mul_one,one_pow]
    linarith only [h']

def first := cut 6 (-4/3) 0 12 (-4) (-22/3)
def second := cut (-6) 0 0 (-24) 12 18
def third := cut 0 0 0 24 (-24) (-24)
def ramp (x : ℝ) := if x ≤ 1 then (0 : ℝ) else 24-24/x

theorem flow_three : Flow 3 (fun x => -F x) first := by
  have hf : (fun x => -F x) = cut (-3) (4/3) (-1/4) (-4) 1 (25/12) := by
    funext x
    unfold F cut
    split <;> simp only [low, high, small, large] <;> ring
  rw [hf]
  have hr := cut_flow (a := -3) (b := 4/3) (c := -1/4) (u := -4) (v := 1)
    (w := 25/12) (k := 3) (by norm_num) (by norm_num)
  norm_num [first] at hr ⊢
  exact hr

theorem flow_two : Flow 2 first second := by
  have hr := cut_flow (a := 6) (b := -4/3) (c := 0) (u := 12) (v := -4) (w := -22/3)
    (k := 2) (by norm_num) (by norm_num)
  norm_num [first,second] at hr ⊢
  exact hr

theorem flow_one : Flow 1 second third := by
  have hr := cut_flow (a := -6) (b := 0) (c := 0) (u := -24) (v := 12) (w := 18)
    (k := 1) (by norm_num) (by norm_num)
  norm_num [second,third] at hr ⊢
  exact hr

theorem flow_inv : Flow (-1) third ramp := by
  have hf : ramp = cut 0 0 0 24 0 (-24) := by
    funext x
    simp only [ramp,cut,small,large,zero_mul,zero_add]
    split <;> ring
  rw [hf]
  have hr := cut_flow (a := 0) (b := 0) (c := 0) (u := 24) (v := -24) (w := -24)
    (k := -1) (by norm_num) (by norm_num)
  norm_num [third] at hr ⊢
  exact hr

#print axioms cut_flow
#print axioms flow_three
#print axioms flow_two
#print axioms flow_one
#print axioms flow_inv
end Scott.Endpoint.Slice
