import AbelSignedBlocks

/-!
# Signed block tests at cubic starting indices

The tent has a corner when the squared cutoff meets p, 2p or 4p.
I count those crossings separately before estimating the third difference
of the signed block and interpolating across consecutive cubes.
-/
noncomputable section
namespace FieldTarget.Abel
open ArtinPrimitiveRootsConjecture ArithmeticFunction Filter Asymptotics Finset
open private prime_extend from AbelSquareMesh
open private reading slope slope_eq from AbelSignedBlocks

variable (K : Type*) [Field K] [NumberField K]

private lemma reciprocal_second {x h m : ℝ}
    (hm : 0 < m) (hx : m ≤ x) (hh : 0 ≤ h) (hh' : h ≤ 2) :
    |((x+2*h)^2)⁻¹ - 2*((x+h)^2)⁻¹ + (x^2)⁻¹| ≤ 24/m^4 := by
  have hx₀ := hm.trans_le hx
  have hy : 0 < x+h := by positivity
  have hz : 0 < x+2*h := by positivity
  have he : ((x+2*h)^2)⁻¹ - 2*((x+h)^2)⁻¹ + (x^2)⁻¹ =
      (2*h^2*(3*(x+h)^2-h^2)) / ((x+h)^2 * (x^2*(x+2*h)^2)) := by
    field_simp
    ring
  have h₀ : 0 ≤ 3*(x+h)^2-h^2 := by nlinarith
  rw [he, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2*h^2*(3*(x+h)^2)) / ((x+h)^2 * (x^2*(x+2*h)^2)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
        (by positivity)) (by positivity)
    _ = 6*h^2 / (x^2*(x+2*h)^2) := by field_simp; ring
    _ ≤ 24/m^4 := by
      refine div_le_div₀ (by norm_num) (by nlinarith) (by positivity) ?_
      rw [show m^4 = m^2*m^2 by ring]
      exact mul_le_mul (pow_le_pow_left₀ hm.le hx 2)
        (pow_le_pow_left₀ hm.le (by linarith) 2) (sq_nonneg _) (sq_nonneg _)

private lemma tent_rough {x h m : ℝ}
    (hm : 0 < m) (hx : m ≤ x) (hh : 0 ≤ h) (hh' : h ≤ 2) (p : ℕ) :
    |closedTent ((x+2*h)^2) p - 2*closedTent ((x+h)^2) p + closedTent (x^2) p| ≤
      16/m^3 := by
  have hx₀ := hm.trans_le hx
  have hy : 0 < x+h := by positivity
  have hz : 0 < x+2*h := by positivity
  have ha := abs_le.mp (closedTent_gap (X := x^2) (Y := (x+h)^2) (by positivity)
    (pow_le_pow_left₀ hx₀.le (by linarith) 2) p)
  have hb := abs_le.mp (closedTent_gap (X := (x+h)^2) (Y := (x+2*h)^2) (by positivity)
    (pow_le_pow_left₀ hy.le (by linarith) 2) p)
  calc
    _ ≤ 2*((x^2)⁻¹-((x+2*h)^2)⁻¹) := by rw [abs_le]; constructor <;> linarith
    _ = 4*h*(x+(x+2*h))/(x^2*(x+2*h)^2) := by field_simp; ring
    _ ≤ 4*2*(2*(x+2*h))/(x^2*(x+2*h)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity)
        (by norm_num)) (by positivity)
    _ = 16 / (x^2*(x+2*h)) := by field_simp; norm_num
    _ ≤ 16 / m^3 := by
      rw [pow_succ m 2]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (pow_le_pow_left₀ hm.le hx 2) (by linarith) hm.le (sq_nonneg _))

private lemma closed_zero {p : ℕ} {X : ℝ} (h : 0 < X) (hp : X < p) :
    closedTent X p = 0 := by
  unfold closedTent
  exact max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr (inv_anti₀ h hp.le)))

private lemma tent_smooth {X Y Z R : ℝ} {p : ℕ} (hp : 1 ≤ p) (hx : 0 < X)
    (hxy : X ≤ Y) (hyz : Y ≤ Z) (h : |Z⁻¹-2*Y⁻¹+X⁻¹| ≤ R)
    (h₁ : (p:ℝ) ≤ X ∨ Z < p) (h₂ : 2*(p:ℝ) ≤ X ∨ Z < 2*p)
    (h₄ : 4*(p:ℝ) ≤ X ∨ Z < 4*p) :
    |closedTent Z p - 2*closedTent Y p + closedTent X p| ≤ 2*R := by
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  have hr := (abs_nonneg _).trans h
  have ha := abs_le.mp h
  rcases h₁ with hpX | hpZ
  · rw [closedTent_eq hz hp (hpX.trans (hxy.trans hyz)), closedTent_eq hy hp (hpX.trans hxy),
      closedTent_eq hx hp hpX]
    rcases h₂ with ha₂|ha₂
    · simp only [tent, ite_eq_right (by linarith : ¬ Z/2 < (p:ℝ)),
        ite_eq_right (by linarith : ¬ Y/2 < (p:ℝ)), ite_eq_right (by linarith : ¬ X/2 < (p:ℝ))]
      rcases h₄ with ha₄|ha₄
      · rw [ite_eq_right (by linarith : ¬ Z/4 < (p:ℝ)), ite_eq_right (by linarith : ¬ Y/4 < (p:ℝ)),
          ite_eq_right (by linarith : ¬ X/4 < (p:ℝ))]
        simp only [mul_zero, sub_zero, add_zero, abs_zero]
        positivity
      · rw [ite_eq_left (by linarith : Z/4 < (p:ℝ)), ite_eq_left (by linarith : Y/4 < (p:ℝ)),
          ite_eq_left (by linarith : X/4 < (p:ℝ)), abs_le]
        simp only [div_eq_mul_inv]
        constructor <;> linarith
    · simp only [tent, ite_eq_left (by linarith : Z/2 < (p:ℝ)),
        ite_eq_left (by linarith : Y/2 < (p:ℝ)), ite_eq_left (by linarith : X/2 < (p:ℝ)), abs_le]
      constructor <;> linarith
  · rw [closed_zero hz hpZ, closed_zero hy (hyz.trans_lt hpZ),
      closed_zero hx ((hxy.trans hyz).trans_lt hpZ)]
    simp only [mul_zero, sub_zero, add_zero, abs_zero]
    positivity

private def band (P : Finset ℕ) (X Z c : ℕ) := P.filter fun p => c*p ∈ Ioc X Z

private def crossing (P : Finset ℕ) (X Z : ℕ) :=
  (band P X Z 1 ∪ band P X Z 2) ∪ band P X Z 4

private lemma crossing_card (P : Finset ℕ) (X Z : ℕ) :
    (crossing P X Z).card ≤ 3*(Z-X) := by
  have hb (c : ℕ) (hc : 0 < c) : (band P X Z c).card ≤ Z-X := by
    rw [← Nat.card_Ioc X Z]
    refine card_le_card_of_injOn (fun p => c*p) (fun _ hp => (mem_filter.mp hp).2) ?_
    exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hc he
  unfold crossing
  exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (hb 1 (by decide)) (hb 2 (by decide)))) (hb 4 (by decide))).trans_eq
      (by omega))

private lemma no_crossing {P : Finset ℕ} {X Z p : ℕ} (hp : p ∈ P)
    (h : p ∉ crossing P X Z) :
    ((p:ℝ) ≤ X ∨ (Z:ℝ) < p) ∧ (2*(p:ℝ) ≤ X ∨ (Z:ℝ) < 2*p) ∧
      (4*(p:ℝ) ≤ X ∨ (Z:ℝ) < 4*p) := by
  simp only [crossing, band, mem_union, mem_filter, hp, true_and, mem_Ioc] at h
  exact_mod_cast (show (p ≤ X ∨ Z < p) ∧ (2*p ≤ X ∨ Z < 2*p) ∧ (4*p ≤ X ∨ Z < 4*p) by omega)

def ceilingMass (m : ℕ) : ℝ :=
  (Module.finrank ℚ K : ℝ) * Real.log ((100*(m:ℝ))^2)

private lemma ceilingMass_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ ceilingMass K m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith))

private def curvature (k h p : ℕ) :=
  closedTent ((↑(k+2*h:ℕ):ℝ)^2) p -
    2*closedTent ((↑(k+h:ℕ):ℝ)^2) p + closedTent ((k:ℝ)^2) p

private lemma sum_by_size (P : Finset ℕ) (f : ℕ → ℝ) {M B : ℝ} (hB : 0 ≤ B)
    (hc : (P.card:ℝ) ≤ M) (hf : ∀ p ∈ P, f p ≤ B) :
    ∑ p ∈ P, f p ≤ M*B := by
  refine (sum_le_sum (g := fun _ => B) hf).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hB

private theorem sum_curvature {k h m : ℕ} (hm : 1 ≤ m) (h₀ : m ≤ k) (hh : h ≤ 2)
    (hk : k+2*h ≤ 100*m) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 1 ≤ p ∧ numberFieldMangoldt K p ≤ ceilingMass K m)
    (hP : P.card ≤ (100*m)^2) :
    |∑ p ∈ P, numberFieldMangoldt K p * curvature k h p| ≤ 518400*ceilingMass K m/(m:ℝ)^2 := by
  let X := k^2
  let Z := (k+2*h)^2
  let T := crossing P X Z
  let L := ceilingMass K m
  have hL : 0 ≤ L := ceilingMass_nonneg K hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h₀' : (m:ℝ) ≤ k := by exact_mod_cast h₀
  have hh' : (h:ℝ) ≤ 2 := by exact_mod_cast hh
  have hcard : T.card ≤ 2400*m := by
    have hs : Z ≤ X + 800*m := by
      unfold Z X
      nlinarith [Nat.mul_le_mul_left (2*h) (show k+2*h+k ≤ 200*m by omega),
        Nat.mul_le_mul_right (200*m) (show 2*h ≤ 4 by omega)]
    exact (crossing_card P X Z).trans (by omega)
  have hb (p : ℕ) (hpp : p ∈ P) (B : ℝ) (hb : |curvature k h p| ≤ B) :
      |numberFieldMangoldt K p * curvature k h p| ≤ L*B := by
    rw [abs_mul, abs_of_nonneg (coeff_bounds K p).1]
    exact mul_le_mul (hp p hpp).2 hb (abs_nonneg _) hL
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_inter_add_sum_sdiff P T]
  calc
    _ ≤ (2400*(m:ℝ)) * (L * (16/(m:ℝ)^3)) +
        (100*(m:ℝ))^2 * (L * (48/(m:ℝ)^4)) := by
      apply add_le_add
      · refine sum_by_size _ _ (by positivity)
          (by exact_mod_cast (card_le_card (inter_subset_right (s₁ := P) (s₂ := T))).trans hcard) ?_
        intro p hpt
        apply hb p (mem_inter.mp hpt).1
        unfold curvature
        push_cast
        exact tent_rough hm' h₀' (Nat.cast_nonneg _) hh' p
      · refine sum_by_size _ _ (by positivity)
          (by exact_mod_cast (card_le_card (sdiff_subset (s := P) (t := T))).trans hP) ?_
        intro p hpt
        obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hpt
        apply hb p hp₁
        obtain ⟨ha,hb',hc⟩ := no_crossing hp₁ hp₂
        unfold X Z at ha hb' hc
        push_cast at ha hb' hc
        unfold curvature
        push_cast
        have hpk : 0 < (k:ℝ) := hm'.trans_le h₀'
        refine (tent_smooth (hp p hp₁).1 (by positivity)
          (pow_le_pow_left₀ hpk.le (by linarith [Nat.cast_nonneg (α := ℝ) h]) 2)
          (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) h]) 2)
          (reciprocal_second hm' h₀' (Nat.cast_nonneg h) hh') ha hb' hc).trans_eq ?_
        ring
    _ = _ := by unfold L; field_simp; ring

private lemma reading_second {k h m : ℕ} (hm : 1 ≤ m) (h₀ : m ≤ k) (hh : h ≤ 2)
    (hk : k+2*h ≤ 100*m) :
    |reading K (k+2*h) - 2*reading K (k+h) + reading K k| ≤
      518400*ceilingMass K m/(m:ℝ)^2 := by
  let P := (Icc 1 ((100*m)^2)).filter Nat.Prime
  have he (t : ℕ) (ht : m ≤ t) (hu : t ≤ 100*m) :
      reading K t =
        (∑ p ∈ P, numberFieldMangoldt K p * closedTent ((t:ℝ)^2) p) - Real.log 2/2 := by
    have ht₀ : 0 < t := hm.trans ht
    have hy : (t:ℝ)^2 ≤ (↑((100*m)^2:ℕ):ℝ) := by exact_mod_cast Nat.pow_le_pow_left hu 2
    rw [reading, prime_extend K (by positivity) hy, Nat.floor_natCast]
  have hp : ∀ p ∈ P, 1 ≤ p ∧ numberFieldMangoldt K p ≤ ceilingMass K m := by
    intro p hpp
    obtain ⟨hs,hprime⟩ := mem_filter.mp hpp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hs
    refine ⟨h₁,(coeff_majorant K p).trans ?_⟩
    rw [vonMangoldt_apply_prime hprime]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (show 0 < p from h₁)) (by exact_mod_cast h₂))
      (Nat.cast_nonneg _)
  have hP : P.card ≤ (100*m)^2 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]
    omega
  have hs := sum_curvature K hm h₀ hh hk P hp hP
  simp only [curvature, mul_add, mul_sub, mul_left_comm (numberFieldMangoldt K _) 2,
    sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  rw [he _ (by omega) hk, he (k+h) (by omega) (by omega), he k h₀ (by omega)]
  convert hs using 2
  ring

/-- Forward difference on a real sequence. -/
def jump (f : ℕ → ℝ) (n : ℕ) := f (n+1) - f n

/-- The cubic step needs a bound on the third difference of a signed block. -/
theorem block_third {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) (hu : 2*n+5 ≤ 100*m) :
    |jump (jump (jump (signedBlock K))) n| ≤ 1555200*ceilingMass K m/(m:ℝ)^2 := by
  have ha := abs_le.mp (reading_second K hm (by omega : m ≤ 2*n)
    (by norm_num : 2 ≤ 2) (by omega))
  have hb := abs_le.mp (reading_second K hm (by omega : m ≤ 2*n+1)
    (by norm_num : 2 ≤ 2) (by omega))
  have hc := abs_le.mp (reading_second K hm hn (by norm_num : 1 ≤ 2) (by omega))
  change |(slope K (n+1+1) - slope K (n+1)) - (slope K (n+1) - slope K n)| ≤ _
  simp only [slope_eq, show 2*(n+1+1)=2*n+2*2 by omega,
    show 2*n+2*2+1=2*n+1+2*2 by omega, show 2*(n+1)=2*n+2 by omega,
    show 2*n+2+1=2*n+1+2 by omega, show n+1+1=n+2*1 by omega]
  simp only [div_eq_mul_inv] at ha hb hc ⊢
  rw [abs_le]
  constructor <;> linarith

private def quad (A B C t : ℝ) := A+B*t+C*t*(t-1)/2

private def taylor (f : ℕ → ℝ) (m : ℕ) :=
  quad (f m) (jump f m) (jump (jump f) m)

private lemma sum_jump {f : ℕ → ℝ} {m n r : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h₀ : f m = 0) (h : ∀ k, m ≤ k → k ≤ r → |jump f k| ≤ D)
    (hmn : m ≤ n) (hnr : n ≤ r) :
    |f n| ≤ ((r:ℝ)-m)*D := by
  have he : ∑ k ∈ Ico m n, jump f k = f n := by
    unfold jump
    rw [sum_Ico_sub f hmn, h₀, sub_zero]
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_by_size _ _ hD ?_ ?_)
  · rw [Nat.card_Ico, Nat.cast_sub hmn]
    exact sub_le_sub (by exact_mod_cast hnr) le_rfl
  · intro k hk
    exact h k (mem_Ico.mp hk).1 ((mem_Ico.mp hk).2.le.trans hnr)

private lemma quadratic_error {f : ℕ → ℝ} {m r : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k, m ≤ k → k ≤ r → |jump (jump (jump f)) k| ≤ D)
    (n : ℕ) (hmn : m ≤ n) (hnr : n ≤ r) :
    |f n - taylor f m ((n:ℝ)-m)| ≤ ((r:ℝ)-m)^3*D := by
  let E (k : ℕ) := f k - taylor f m ((k:ℝ)-m)
  have he₀ : E m = 0 := by simp [E, taylor, quad]
  have he₁ : jump E m = 0 := by
    simp only [jump, E, taylor, quad, Nat.cast_add, Nat.cast_one]
    ring
  have he₂ : jump (jump E) m = 0 := by
    simp only [jump, E, taylor, quad, Nat.cast_add, Nat.cast_one]
    ring
  have he₃ (k : ℕ) (hl : m ≤ k) (hu : k ≤ r) : |jump (jump (jump E)) k| ≤ D := by
    have he : jump (jump (jump E)) k = jump (jump (jump f)) k := by
      simp only [jump, E, taylor, quad, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    exact h k hl hu
  let W := (r:ℝ)-m
  have hw : 0 ≤ W := sub_nonneg.mpr (by exact_mod_cast hmn.trans hnr)
  have hg (k : ℕ) (hl : m ≤ k) (hu : k ≤ r) : |jump (jump E) k| ≤ W*D :=
    sum_jump hD he₂ he₃ hl hu
  have hi (k : ℕ) (hl : m ≤ k) (hu : k ≤ r) : |jump E k| ≤ W*(W*D) :=
    sum_jump (mul_nonneg hw hD) he₁ hg hl hu
  exact (sum_jump (mul_nonneg hw (mul_nonneg hw hD)) he₀ hi hmn hnr).trans_eq (by
    unfold W
    ring)

/-- On the shorter first gap, the total variation of the three Lagrange
coefficients is at most three. -/
private lemma quad_bound {A B C U V t M : ℝ} (hU : 0 < U) (hV : 2*U ≤ V)
    (ht : 0 ≤ t) (htu : t ≤ U)
    (h₀ : |quad A B C 0| ≤ M) (h₁ : |quad A B C U| ≤ M)
    (h₂ : |quad A B C V| ≤ M) : |quad A B C t| ≤ 3*M := by
  let d := U*V*(V-U)
  let a := (U-t)*(V-t)*(V-U)
  let b := t*(V-t)*V
  let c := t*(U-t)*U
  have h₃ : 0 < V-U := by linarith
  have h₄ : 0 < V := by linarith
  have h₅ := sub_nonneg.mpr htu
  have h₆ : 0 ≤ V-t := by linarith
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hsum : a+b+c ≤ 3*d := by
    have hz : c ≤ d := by
      rw [show d = V*(V-U)*U by unfold d; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (by linarith) h₅ h₄.le) hU.le
    have he : a+b+c=d+2*c := by unfold a b c d; ring
    linarith
  have he : quad A B C t * d =
      a * quad A B C 0 + b * quad A B C U - c * quad A B C V := by
    unfold quad a b c d
    ring
  apply le_of_mul_le_mul_right _ hd
  have hed : |quad A B C t| * d = |quad A B C t * d| := by rw [abs_mul, abs_of_pos hd]
  rw [hed, he]
  have hM := (abs_nonneg _).trans h₀
  have ha₀ : |a * quad A B C 0| ≤ a*M := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left h₀ ha
  have hb₀ : |b * quad A B C U| ≤ b*M := by
    rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_left h₁ hb
  have hc₀ : |c * quad A B C V| ≤ c*M := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left h₂ hc
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ha₀, abs_le.mp hb₀, abs_le.mp hc₀,
    mul_le_mul_of_nonneg_right hsum hM]

private lemma three_nodes {f : ℕ → ℝ} {m s r n : ℕ} {D B : ℝ}
    (hms : m < s) (hsr : 2*s ≤ r+m) (hmn : m ≤ n) (hns : n ≤ s) (hD : 0 ≤ D)
    (h : ∀ k, m ≤ k → k ≤ r → |jump (jump (jump f)) k| ≤ D)
    (h₀ : |f m| ≤ B) (h₁ : |f s| ≤ B) (h₂ : |f r| ≤ B) :
    |f n| ≤ 3*B + 4*(((r:ℝ)-m)^3*D) := by
  let E := ((r:ℝ)-m)^3*D
  have hE : 0 ≤ E := by
    have : 0 ≤ (r:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast (show m ≤ r by omega))
    unfold E
    positivity
  have hs : (m:ℝ) < s := by exact_mod_cast hms
  have hu : 2*((s:ℝ)-m) ≤ (r:ℝ)-m := by
    have : 2*(s:ℝ) ≤ (r:ℝ)+m := by exact_mod_cast hsr
    linarith
  have ha (k : ℕ) (hl : m ≤ k) (hu : k ≤ r) (hb : |f k| ≤ B) :
      |taylor f m ((k:ℝ)-m)| ≤ B+E := by
    have ht := quadratic_error hD h k hl hu
    rw [abs_sub_comm] at ht
    rw [abs_le]
    unfold E
    constructor <;> linarith [abs_le.mp ht, abs_le.mp hb]
  have hq₀ : |taylor f m 0| ≤ B+E := by
    simpa using ha m le_rfl (by omega) h₀
  have hq : |taylor f m ((n:ℝ)-m)| ≤ 3*(B+E) :=
    quad_bound (sub_pos.mpr hs) hu (sub_nonneg.mpr (by exact_mod_cast hmn))
      (sub_le_sub (by exact_mod_cast hns) le_rfl)
      hq₀ (ha s hms.le (by omega) h₁) (ha r (by omega) le_rfl h₂)
  have he := quadratic_error hD h n hmn (by omega)
  rw [abs_le]
  unfold E at hq
  constructor <;> linarith [abs_le.mp he, abs_le.mp hq]

private lemma cube_width {j : ℕ} (hj : 1 ≤ j) : (j+2)^3 ≤ 27*j^3 := by
  exact (Nat.pow_le_pow_left (by omega : j+2 ≤ 3*j) 3).trans_eq (by ring)

def cubeFactor : ℝ := 4*26^3*1555200

/-- Interpolation inside the first of two consecutive cubic gaps. -/
theorem cube_interpolation {j n : ℕ} {B : ℝ} (hj : 1 ≤ j)
    (hl : j^3 ≤ n) (hu : n ≤ (j+1)^3)
    (h₀ : |signedBlock K (j^3)| ≤ B)
    (h₁ : |signedBlock K ((j+1)^3)| ≤ B)
    (h₂ : |signedBlock K ((j+2)^3)| ≤ B) :
    |signedBlock K n| ≤ 3*B + cubeFactor * ceilingMass K (j^3) := by
  have hm : 1 ≤ j^3 := Nat.one_le_pow _ _ hj
  have hL := ceilingMass_nonneg K hm
  have hthird (k : ℕ) (hk : j^3 ≤ k) (hk' : k ≤ (j+2)^3) :=
    block_third K hm hk (by have := cube_width hj; omega)
  have hms : j^3 < (j+1)^3 := by nlinarith
  have hsr : 2*(j+1)^3 ≤ (j+2)^3+j^3 := by nlinarith
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0:ℝ) < j := zero_lt_one.trans_le hj'
  have hwidth : (↑((j+2)^3:ℕ):ℝ)-↑(j^3:ℕ) ≤ 26*(j:ℝ)^2 := by
    push_cast
    nlinarith
  have hwidth₀ : 0 ≤ (↑((j+2)^3:ℕ):ℝ)-↑(j^3:ℕ) := by
    exact sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_left (by omega : j ≤ j+2) 3)
  refine (three_nodes hms hsr hl hu (by positivity) hthird h₀ h₁ h₂).trans ?_
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hwidth₀ hwidth 3) (by positivity)) (by norm_num)).trans_eq ?_
  unfold cubeFactor
  rw [Nat.cast_pow]
  field_simp

private lemma find_power {d : ℕ} (hd : d ≠ 0) (n : ℕ) : ∃ j : ℕ, j^d ≤ n ∧ n < (j+1)^d := by
  have hex : ∃ k : ℕ, n < k^d := ⟨n+1, Nat.le_self_pow hd (n+1)⟩
  have hn := Nat.find_spec hex
  have hk : 0 < Nat.find hex := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hn
    simp [zero_pow hd] at hn
  let j := Nat.find hex - 1
  have h₁ : j+1 = Nat.find hex := by unfold j; omega
  exact ⟨j,le_of_not_gt (Nat.find_min hex (by omega : j < Nat.find hex)), by rwa [h₁]⟩

private lemma ceilingMass_bound {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (0:ℝ), ∀ᶠ m : ℕ in atTop, ceilingMass K m ≤ C*(m:ℝ)^a := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  refine ⟨d*2*(Real.log 100+1), by positivity, ?_⟩
  have ho := (isLittleO_log_rpow_atTop ha).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_ge_atTop 1] with m hm hm₁
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm₁
  have hm₀ := zero_lt_one.trans_le hm'
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hm₀.le _)] at hm
  have hp := Real.one_le_rpow hm' ha.le
  have hb := le_mul_of_one_le_right hlog hp
  rw [ceilingMass, Real.log_pow, Real.log_mul (by norm_num) hm₀.ne']
  change d * _ ≤ _
  push_cast
  exact (mul_le_mul_of_nonneg_left (show (2:ℝ)*(Real.log 100 + Real.log m) ≤
    2*(Real.log 100+1)*(m:ℝ)^a by linarith [(le_abs_self _).trans hm]) hd).trans_eq (by ring)

/-- I use the same constant for every starting index after increasing it once. -/
theorem signed_blocks_of_cubes {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (h : ∀ᶠ j : ℕ in atTop, |signedBlock K (j^3)| ≤ B * ((j:ℝ)^3)^a) :
    ∃ E ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, |signedBlock K n| ≤ E * (n:ℝ)^a := by
  obtain ⟨C,hC,hc⟩ := ceilingMass_bound K ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (hc.and (eventually_ge_atTop 1)))
  have hd : 0 ≤ cubeFactor := by unfold cubeFactor; positivity
  refine ⟨3*(B*(27:ℝ)^a)+cubeFactor*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N^3)] with n hn
  obtain ⟨j,hl,hu⟩ := find_power (d := 3) (by decide) n
  have hjN : N ≤ j := by
    by_contra! hj
    exact (Nat.pow_le_pow_left hj 3).not_gt (hn.trans_lt hu)
  have hj := (hN j hjN).2.2
  have hj₃ : N ≤ j^3 := hjN.trans (Nat.le_self_pow (by decide) _)
  have hu₃ : (j+2)^3 ≤ 27*n := (cube_width hj).trans (Nat.mul_le_mul_left 27 hl)
  have hs (t : ℕ) (ht : j ≤ t) (ht' : t ≤ j+2) :
      |signedBlock K (t^3)| ≤ B * (27:ℝ)^a * (n:ℝ)^a := by
    have hx : (t:ℝ)^3 ≤ 27*n := by exact_mod_cast (Nat.pow_le_pow_left ht' 3).trans hu₃
    refine (hN t (hjN.trans ht)).1.trans ?_
    rw [mul_assoc B, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx ha.le) hB
  refine (cube_interpolation K hj hl hu.le (hs j le_rfl (by omega))
    (hs (j+1) (by omega) (by omega)) (hs (j+2) (by omega) le_rfl)).trans ?_
  rw [add_mul, mul_assoc 3, mul_assoc cubeFactor]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hN _ hj₃).2.1.trans ?_) hd)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast hl) ha.le) hC

/-- Only the signed sum with j³ ≤ k < 2j³ enters the hypothesis. -/
theorem rh_of_cube_blocks
    (h : ∀ a : ℝ, 0 < a → ∃ B ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop,
      |signedBlock K (j^3)| ≤ B * ((j:ℝ)^3)^a) : DedekindZetaRH K := by
  apply rh_of_signed_blocks K
  intro a ha
  obtain ⟨B,hB,hb⟩ := h a ha
  exact signed_blocks_of_cubes K ha hB hb

theorem zero_forces_cube_excess {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : (1+a)/2 < w.re) (h₁ : w.re < 1)
    (hz : Z w = 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ᶠ j : ℕ in atTop, B * ((j:ℝ)^3)^a < |signedBlock K (j^3)| := by
  intro h
  obtain ⟨C,hC,hc⟩ := signed_blocks_of_cubes K ha hB (h.mono fun _ hh => le_of_not_gt hh)
  exact zero_forces_signed_block_excess K hZ ha hw h₁ hz hC (hc.mono fun _ h => not_lt.mpr h)

#print axioms crossing_card
#print axioms reading_second
#print axioms block_third
#print axioms quadratic_error
#print axioms quad_bound
#print axioms cube_interpolation
#print axioms signed_blocks_of_cubes
#print axioms rh_of_cube_blocks
#print axioms zero_forces_cube_excess

end FieldTarget.Abel
