import SieveBend
open Finset OrbMean30.Crossing
open scoped Classical
noncomputable section
namespace OrbBend30

def ordinate (split : ℕ → Prop) (A s x : ℝ) :=
  (∑' p : ℕ, if p.Prime ∧ 23 < p ∧ split p then
    Real.log p * tent (A*x^s/p) else 0) / (A*x^s)

/-- Rows-bend in unscaled displacements on [R,R+g]. Any prime selection,
including the splitting criterion in the paper, is allowed. -/
theorem rows_bend (split : ℕ → Prop) {A R s ν g t₀ t₁ t a K : ℝ}
    (ha : 0 < A) (hr : 0 < R) (hx : 4 ≤ A*R^s)
    (hs : 0 < s) (hv : 0 < ν) (hv' : ν ≤ 1)
    (h₀ : t₀ ∈ Set.Icc 0 g) (h₁ : t₁ ∈ Set.Icc 0 g) (ht : t ∈ Set.Icc 0 g)
    (ht' : t = (1-a)*t₀ + a*t₁) (hk : |1-a| ≤ K) (hk' : |a| ≤ K) :
    |ordinate split A s (R+t) - ((1-a)*ordinate split A s (R+t₀)+a*ordinate split A s (R+t₁))| ≤
      (1+2*K)*error s ν (A*R^s) (g/R) := by
  obtain ⟨P,hp,hP⟩ := support split (A*(R+g)^s)
  have hg := ht.1.trans ht.2
  have he (u : ℝ) (hu : u ∈ Set.Icc 0 g) :
      ordinate split A s (R+u) = Z P (A*R^s*(1+u/R)^s) := by
    have hu0 := hu.1
    have hu1 := hu.2
    have hpow : A*R^s*(1+u/R)^s = A*(R+u)^s := by
      rw [mul_assoc,← Real.mul_rpow hr.le (by positivity),show R*(1+u/R) = R+u by field_simp]
    have hle : A*(R+u)^s ≤ 2*(A*(R+g)^s) := by
      refine le_trans (show A*(R+u)^s ≤ A*(R+g)^s by gcongr) ?_
      linarith [show 0 < A*(R+g)^s by positivity]
    rw [hpow,Z,ordinate,hP _ hle]
  have hu (u : ℝ) (h : u ∈ Set.Icc 0 g) : u/R ∈ Set.Icc 0 (g/R) :=
    ⟨div_nonneg h.1 hr.le,div_le_div_of_nonneg_right h.2 hr.le⟩
  rw [he t ht,he t₀ h₀,he t₁ h₁]
  exact bend_all hx hs hv hv' hp (hu _ h₀) (hu _ h₁) (hu _ ht)
    (by rw [ht']; ring) hk hk'
#print axioms rows_bend

/-- Both regimes in Cells-crossbound, with the actual logarithmic cell length. -/
theorem cell_scale {m s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) (b : ℝ) :
    cellError (m^s) b (s*Real.log (1+1/m)) ≤
      ((32000+|b|)*s^2 + 7680*s) * (if 2 ≤ s then m^(s/2-2) else 1) := by
  have hm0 : 0 < m := by linarith
  have hl : 0 ≤ Real.log (1+1/m) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hδ : s*Real.log (1+1/m) ≤ s/m := by
    rw [div_eq_mul_one_div s m]
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+1/m by positivity)]
  have he : Real.sqrt (m^s)*(s/m)^2 = s^2*m^(s/2-2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hm0.le,show s*(1/2) = s/2 by ring,
      Real.rpow_sub hm0, Real.rpow_two]
    ring
  have hterm : Real.sqrt (m^s)*(s*Real.log (1+1/m))^2 ≤ s^2*m^(s/2-2) := by
    rw [← he]
    gcongr
  unfold cellError
  rw [mul_assoc,add_mul ((32000+|b|)*s^2),mul_assoc (32000+|b|) (s^2)]
  split
  next h =>
    refine add_le_add (mul_le_mul_of_nonneg_left hterm (by positivity)) ?_
    have h1 : 1/m ≤ m^(s/2-2) := by
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hδ.trans (by rw [div_eq_mul_one_div s m]; gcongr)) (by norm_num)
  next h =>
    have h1 : m^(s/2-2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith)
    simp only [mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hterm.trans (mul_le_of_le_one_right (sq_nonneg _) h1)) (by positivity))
      (mul_le_mul_of_nonneg_left (hδ.trans (div_le_self hs.le hm)) (by norm_num))
#print axioms cell_scale

/-- Cell coordinates after the substitution u = log x + δ y. -/
def C0 (δ : ℝ) (f : ℝ → ℝ) := δ*mean f
def C2 (δ : ℝ) (f : ℝ → ℝ) := δ*mean (fun y => Real.exp (-2*δ*y)*f y)

theorem moments {δ : ℝ} (hd : 0 < δ) (f : ℝ → ℝ) (hf : Continuous f) :
    mean f = C0 δ f / δ ∧
    mean (fun v => OrbMean30.Crossing.w δ v*f v) = (C0 δ f-C2 δ f)/δ^2 := by
  unfold C0 C2
  refine ⟨by field_simp,?_⟩
  have he : (fun v => OrbMean30.Crossing.w δ v*f v) =
      (fun v => δ⁻¹*(f v-Real.exp (-2*δ*v)*f v)) := by
    funext v; unfold OrbMean30.Crossing.w; ring
  rw [he,mean_mul,mean_sub f (fun v => Real.exp (-2*δ*v)*f v) hf (by fun_prop)]
  field_simp

theorem crossing_coordinates {P : Finset ℕ} {x b δ d : ℝ}
    (hx : 4 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/2) (hd' : 1 ≤ d) (hp : ∀ p ∈ P, p.Prime) :
    let f := centered P x b δ
    let E := cellError x b δ
    |(δ*mean (fun y => (1-OrbMean30.Crossing.weight (d*Real.exp (-(δ*y))))*f y))/Real.sqrt d| ≤
      4*(δ^3*|C0 δ f| + 2*δ^4*E +
      (δ^2*|C0 δ f-C2 δ f| + 2*δ^3*|C0 δ f| + 4*δ^4*E)/(Real.exp (-2)/6)) := by
  have hc : Continuous (centered P x b δ) := by unfold centered U tent; fun_prop
  obtain ⟨h1,h2⟩ := moments hd _ hc
  have h := crossing_prime (b := b) hx hd hu hd' hp
  dsimp only at h ⊢
  have hrd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd'
  rw [abs_div,abs_of_pos (by linarith : 0 < Real.sqrt d)]
  refine (div_le_self (abs_nonneg _) hrd).trans (h.trans (le_of_eq ?_))
  rw [h1,h2,abs_div,abs_div,abs_of_pos hd,abs_of_pos (sq_pos_of_pos hd)]
  field_simp
#print axioms moments
#print axioms crossing_coordinates


/-- A fixed separation fraction 1/K controls both extrapolation coefficients. -/
theorem separated {t t₀ t₁ g K : ℝ} (hg : 0 < g) (_hK : 0 < K)
    (h₀ : t₀ ∈ Set.Icc 0 g) (h₁ : t₁ ∈ Set.Icc 0 g) (ht : t ∈ Set.Icc 0 g)
    (hgap : g ≤ K*|t₁-t₀|) :
    let a := (t-t₀)/(t₁-t₀)
    t = (1-a)*t₀+a*t₁ ∧ |1-a| ≤ K ∧ |a| ≤ K := by
  have hn : t₁-t₀ ≠ 0 := by
    intro h
    rw [h,abs_zero,mul_zero] at hgap
    linarith
  have hp := abs_pos.mpr hn
  dsimp only
  refine ⟨by field_simp; ring,?_,?_⟩
  · rw [show 1-(t-t₀)/(t₁-t₀) = (t₁-t)/(t₁-t₀) by field_simp; ring, abs_div,div_le_iff₀ hp]
    exact le_trans (abs_le.mpr ⟨by linarith [h₁.1,ht.2],by linarith [h₁.2,ht.1]⟩) hgap
  · rw [abs_div,div_le_iff₀ hp]
    exact le_trans (abs_le.mpr ⟨by linarith [ht.1,h₀.2],by linarith [ht.2,h₀.1]⟩) hgap
#print axioms separated


def fullU (split : ℕ → Prop) (Y : ℝ) :=
  ∑' p : ℕ, if p.Prime ∧ 23 < p ∧ split p then Real.log p * tent (Y/p) else 0

/-- Cells-local in the original variable u = s log m + δ y. -/
theorem cells_local (split : ℕ → Prop) {m s : ℝ} (b : ℝ)
    (hm : 1 ≤ m) (hs : 0 < s) (hx : 4 ≤ m^s) (hsize : 2*s ≤ m) :
    let δ := s*Real.log (1+1/m)
    ∃ a₀ a₁ : ℝ, ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      let Y := Real.exp (s*Real.log m + δ*y)
      |(fullU split Y - b*Y)/Real.sqrt (m^s) - (a₀+a₁*y)| ≤
        ((32000+|b|)*s^2 + 7680*s) * (if 2 ≤ s then m^(s/2-2) else 1) := by
  let δ := s*Real.log (1+1/m)
  have hm0 : 0 < m := by linarith
  have h0 : 0 ≤ δ := mul_nonneg hs.le (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have h1 : δ ≤ 1/2 := by
    have h : Real.log (1+1/m) ≤ 1/m := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1+1/m by positivity)]
    refine (mul_le_mul_of_nonneg_left h hs.le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hm0]
    linarith
  obtain ⟨P,hp,hP⟩ := support split (m^s)
  obtain ⟨a₀,a₁,ha⟩ := cell b hx h0 h1 hp
  refine ⟨a₀,a₁,?_⟩
  intro y hy hy'
  have hu : δ*y ≤ 1/2 := by nlinarith
  have hu' : 0 ≤ δ*y := by positivity
  have he := Real.abs_exp_sub_one_sub_id_le (x := δ*y) (by rw [abs_of_nonneg hu']; linarith)
  have h2 : Real.exp (δ*y) ≤ 2 := by nlinarith [(abs_le.mp he).2]
  have h3 : m^s*Real.exp (δ*y) ≤ 2*m^s := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : Real.exp (s*Real.log m + δ*y) = m^s*Real.exp (δ*y) := by
    rw [Real.exp_add,Real.rpow_def_of_pos hm0,mul_comm s]
  change |(fullU split (Real.exp (s*Real.log m + δ*y))-b*Real.exp (s*Real.log m + δ*y)) /
      Real.sqrt (m^s) - (a₀+a₁*y)| ≤ _
  rw [h4,fullU,hP _ h3]
  exact (ha y hy hy').trans (cell_scale hm hs b)
#print axioms cells_local


/-- Exact change of variables for every cell integral. -/
theorem pull {δ : ℝ} (hd : 0 < δ) (t : ℝ) (F : ℝ → ℝ) :
    (∫ u in t..t+δ, F u) = δ*mean (fun y => F (t+δ*y)) := by
  unfold mean
  rw [intervalIntegral.integral_comp_add_mul F hd.ne' t,mul_zero,add_zero,mul_one,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]

theorem crossing_integrals {P : Finset ℕ} {x b δ d : ℝ}
    (hx : 4 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/2) (hd' : 1 ≤ d) (hp : ∀ p ∈ P, p.Prime) :
    let t := Real.log x
    let F := fun u : ℝ => (U P (Real.exp u)-b*Real.exp u)/Real.sqrt x
    let v := fun u : ℝ => x/Real.exp u
    let A₀ := ∫ u in t..t+δ, F u
    let A₂ := ∫ u in t..t+δ, v u ^ 2 * F u
    let E := cellError x b δ
    |(∫ u in t..t+δ, (1-weight (d*v u))*F u)/Real.sqrt d| ≤
      4*(δ^3*|A₀| + 2*δ^4*E +
      (δ^2*|A₀-A₂| + 2*δ^3*|A₀| + 4*δ^4*E)/(Real.exp (-2)/6)) := by
  have hx0 : 0 < x := by linarith
  have he (y : ℝ) : Real.exp (Real.log x+δ*y) = x*Real.exp (δ*y) := by
    rw [Real.exp_add,Real.exp_log hx0]
  have hr (y : ℝ) : x/(x*Real.exp (δ*y)) = Real.exp (-(δ*y)) := by
    rw [Real.exp_neg]
    field_simp
  have hs (y : ℝ) : Real.exp (-(δ*y))^2 = Real.exp (-2*δ*y) := by
    rw [sq,← Real.exp_add]
    congr 1; ring
  dsimp only
  simp only [pull hd,he,hr,hs]
  exact crossing_coordinates (b := b) hx hd hu hd' hp
#print axioms pull
#print axioms crossing_integrals

end OrbBend30
