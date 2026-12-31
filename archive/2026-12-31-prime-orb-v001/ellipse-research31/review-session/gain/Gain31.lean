import UnitGrid31

noncomputable section
namespace SuperZeta.UnitGrid31

def drift (f : ℕ → ℂ) (c d : ℂ) (k : ℕ) := c * d^k * f k

theorem block_drift (f : ℕ → ℂ) (c d : ℂ) (r N : ℕ) :
    block (drift f c d) r N = c^r * d^(r*N+r*(r-1)) * block f r N := by
  let M := Matrix.of fun i j : Fin r => f (N+j.val+i.val)
  let v := fun i : Fin r => d^i.val
  let w := fun i : Fin r => c*d^N*v i
  let A := Matrix.of fun i j : Fin r => v j * M i j
  have h : block (drift f c d) r N = (Matrix.of fun i j : Fin r => w i * A i j).det := by
    unfold block
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,drift,A,M,w,v,pow_add]
    ring
  have hv : (∏ i : Fin r, v i)^2 = d^(r*(r-1)) := by
    unfold v
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul,
      Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id_mul_two]
  rw [h, Matrix.det_mul_column w A, show A.det = _ from Matrix.det_mul_row v M]
  change (∏ i : Fin r, c*d^N*v i) * ((∏ i : Fin r, v i) * M.det) = _ * M.det
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_pow,← pow_mul,Nat.mul_comm N r,pow_add,← hv]
  ring

theorem block_step_drift (f : ℕ → ℂ) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (r N : ℕ) :
    block (drift f c d) r (N+1) / block (drift f c d) r N =
      d^r * (block f r (N+1) / block f r N) := by
  rw [block_drift,block_drift, mul_div_mul_comm]
  have h : c^r * d^(r*(N+1)+r*(r-1)) / (c^r * d^(r*N+r*(r-1))) = d^r := by
    rw [div_eq_iff (by positivity), show r*(N+1)+r*(r-1) = r+(r*N+r*(r-1)) by ring,
      pow_add d r]
    ring
  rw [h]

theorem ratio_drift (f : ℕ → ℂ) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (n N : ℕ) :
    ratio (drift f c d) n N = d * ratio f n N := by
  rw [ratio,ratio,block_step_drift f hc hd,block_step_drift f hc hd,mul_div_mul_comm,
    pow_succ',mul_div_cancel_right₀ _ (pow_ne_zero n hd)]

theorem ratio_gain (f : ℕ → ℂ) {c : ℂ} (hc : c ≠ 0) (n N : ℕ) :
    ratio (fun k => c*f k) n N = ratio f n N := by
  have he := ratio_drift f hc (one_ne_zero : (1:ℂ) ≠ 0) n N
  unfold drift at he
  simp only [one_pow,mul_one,one_mul] at he
  exact he

theorem block_one (f : ℕ → ℂ) (N : ℕ) : block f 1 N = f N := by
  rw [block, Matrix.det_fin_one]
  rfl

theorem block_two (f : ℕ → ℂ) (N : ℕ) :
    block f 2 N = f N * f (N+2) - (f (N+1))^2 := by
  rw [block,Matrix.det_fin_two,sq]
  rfl

def curvatureFactor (f u : ℕ → ℂ) (N : ℕ) : ℂ :=
  1 + (1 - f N * f (N+2) / block f 2 N) *
    (u (N+1)^2 / (u N * u (N+2)) - 1)

theorem block_scale_two (f u : ℕ → ℂ) (N : ℕ)
    (h : block f 2 N ≠ 0) (h0 : u N ≠ 0) (h2 : u (N+2) ≠ 0) :
    block (fun k => u k*f k) 2 N =
      u N * u (N+2) * curvatureFactor f u N * block f 2 N := by
  unfold curvatureFactor
  rw [block_two] at h
  rw [block_two,block_two]
  field_simp
  ring

theorem ratio_four (f u : ℕ → ℂ) (N : ℕ)
    (h : block f 2 N ≠ 0) (h' : block f 2 (N+1) ≠ 0)
    (h0 : u N ≠ 0) (h1 : u (N+1) ≠ 0) (h2 : u (N+2) ≠ 0) (h3 : u (N+3) ≠ 0) :
    ratio (fun k => u k*f k) 1 N =
      u (N+3) / u (N+2) * (curvatureFactor f u (N+1) / curvatureFactor f u N) *
        ratio f 1 N := by
  unfold ratio
  rw [block_scale_two f u (N+1) h' h1 h3,block_scale_two f u N h h0 h2]
  simp only [block_one]
  rw [mul_div_mul_comm, mul_div_mul_comm (u (N+1)) (f (N+1)) (u N) (f N),
    mul_div_mul_comm, mul_div_mul_comm]
  have he : u (N+1) * u (N+3) / (u N * u (N+2)) = u (N+1) / u N * (u (N+3) / u (N+2)) :=
    mul_div_mul_comm _ _ _ _
  rw [he,mul_assoc (u (N+1)/u N),mul_div_cancel_left₀ _ (div_ne_zero h1 h0)]

theorem ratio_four_relative (f u : ℕ → ℂ) (N : ℕ)
    (h : block f 2 N ≠ 0) (h' : block f 2 (N+1) ≠ 0) (hz : ratio f 1 N ≠ 0)
    (h0 : u N ≠ 0) (h1 : u (N+1) ≠ 0) (h2 : u (N+2) ≠ 0) (h3 : u (N+3) ≠ 0) :
    ratio (fun k => u k*f k) 1 N / ratio f 1 N =
      u (N+3) / u (N+2) * (curvatureFactor f u (N+1) / curvatureFactor f u N) := by
  rw [ratio_four f u N h h' h0 h1 h2 h3,mul_div_cancel_right₀ _ hz]

theorem curvature_exp (f b : ℕ → ℂ) (N : ℕ) :
    curvatureFactor f (fun k => Complex.exp (b k)) N =
    1 + (1 - f N * f (N+2) / block f 2 N) *
      (Complex.exp (-(b (N+2) - 2*b (N+1) + b N)) - 1) := by
  unfold curvatureFactor
  rw [sq,← Complex.exp_add,← Complex.exp_add,← Complex.exp_sub]
  congr 4
  ring

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.block_drift
#print axioms SuperZeta.UnitGrid31.block_step_drift
#print axioms SuperZeta.UnitGrid31.ratio_drift
#print axioms SuperZeta.UnitGrid31.ratio_gain
#print axioms SuperZeta.UnitGrid31.block_one
#print axioms SuperZeta.UnitGrid31.block_two
#print axioms SuperZeta.UnitGrid31.block_scale_two
#print axioms SuperZeta.UnitGrid31.ratio_four
#print axioms SuperZeta.UnitGrid31.ratio_four_relative
#print axioms SuperZeta.UnitGrid31.curvature_exp
