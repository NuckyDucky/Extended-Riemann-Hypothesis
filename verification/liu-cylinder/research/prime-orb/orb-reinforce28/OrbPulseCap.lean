module

public import OrbSlope
public import OrbReserve

/-! ## A pulse at the least height compatible with the two precision constraints

The leading pulse term is evaluated at the fourth root of the original
offset, with a maximum instead of a sum. The spare width can pay for
actual disjoint copies of the smaller carry alphabet.
-/

@[expose] public section
noncomputable section
namespace PrimeOrb.Pulse
open Real Envelope Reserve

def root (A : ℝ) := exp (log A / 4)
def point (q : ℕ) (A k : ℝ) := max (root A) (k + offset q)
def copies (q : ℝ) : ℕ := ⌊exp q - exp (q/4)⌋₊

theorem fourth (A : ℝ) (ha : 0 < A) : root A ^ 4 = A := by
  unfold root
  rw [← Real.exp_natCast_mul,show (↑(4:ℕ):ℝ)*(log A / 4) = log A by norm_num; ring, exp_log ha]

theorem high {A q : ℝ} (ha : exp q ≤ A) : exp (q/4) ≤ root A := by
  have t := log_le_log (exp_pos _) ha
  rw [log_exp] at t
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right t (by norm_num))

theorem offset_le {A : ℝ} {q : ℕ} (hq : 1000000 ≤ q) (ha : exp q ≤ A) :
    offset q ≤ root A := by
  have q0 : 1000000 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₁ : (q:ℝ) / 16 ≤ exp (q / 16) := by linarith only [Real.add_one_le_exp ((q:ℝ)/16)]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 4
  rw [← exp_natCast_mul, show (↑(4:ℕ):ℝ)*(q/16) = q/4 by norm_num; ring] at h₂
  have h₃ : (1000000:ℝ)^2 ≤ (q:ℝ)^2 := pow_le_pow_left₀ (by norm_num) q0 2
  refine le_trans ?_ (h₂.trans (high ha))
  unfold offset
  nlinarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (q:ℝ)),sq_nonneg (q:ℝ)]

theorem least {A k B τ : ℝ} {q : ℕ} (ha : 0 < A) (hB : A ≤ B)
    (hk : 1 ≤ k) (hp : 0 < τ) (he : B⁻¹ = τ^2)
    (hf : τ ≤ ((k + offset q)^2)⁻¹) :
    (point q A k)^4 ≤ B := by
  have hw : 0 ≤ offset q := by unfold offset; positivity
  have ht := pow_le_pow_left₀ hp.le hf 2
  rw [← he,inv_pow,← pow_mul] at ht
  have hpos : 0 < (k+offset q)^4 := by exact pow_pos (by linarith) _
  have low : (k+offset q)^4 ≤ B := (inv_le_inv₀ (ha.trans_le hB) hpos).mp ht
  unfold point
  rcases le_total (root A) (k + offset q) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h,fourth A ha]

theorem at_point {A k : ℝ} {q : ℕ} (ha : 0 < A) (hk : 1 ≤ k) :
    A ≤ (point q A k)^4 ∧ 1 ≤ point q A k ∧ k + offset q ≤ point q A k := by
  have off : 0 ≤ offset q := by unfold offset; positivity
  have low : k + offset q ≤ point q A k := le_max_right _ _
  have hr : 0 < root A := exp_pos _
  have l : root A ≤ point q A k := le_max_left _ _
  exact ⟨(fourth A ha).symm.le.trans (pow_le_pow_left₀ hr.le l 4),by linarith,low⟩

theorem slots {q A : ℝ} (hq : 1000000 ≤ q) (ha : exp q ≤ A) :
    (copies q:ℝ) ≤ A - root A := by
  have q₀ : 1 ≤ exp (q/4) := one_le_exp_iff.mpr (by linarith)
  have a := high ha
  have p := (exp_pos q).trans_le ha
  have x := q₀.trans a
  have h : root A - exp (q/4) ≤ A - exp q := by
    have e : exp (q/4)^4 = exp q := by
      rw [← exp_natCast_mul, show (↑(4:ℕ):ℝ)*(q/4) = q by norm_num; ring]
    have f : 1 ≤ (root A + exp (q/4)) * (root A^2 + exp (q/4)^2) := by
      have t := one_le_pow₀ x (n:=2)
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith)
    have mul := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr a)
    nlinarith only [mul,e,fourth A p]
  have h₁ := Nat.floor_le (sub_nonneg.mpr (exp_le_exp.mpr (by linarith : q/4 ≤ q)))
  exact h₁.trans (by linarith only [h])

theorem schedule {q : ℕ} {c C A L : ℝ} (hq : 1000000 ≤ q) (hc : 0 < c)
    (ha : exp q ≤ A) (hl : Good q c L) :
    ∀ k : ℝ, 1 ≤ k → C + width q (point q A k) + log 2 + log (k^2) ≤
      c*k + charge q c C (root A) L := by
  intro k hk
  have hq' : 1000000 ≤ (q:ℝ) := by exact_mod_cast hq
  have hr := high ha
  have r : 1 ≤ root A := le_trans (one_le_exp_iff.mpr (by linarith)) hr
  have v := log_le_log (exp_pos _) (hr.trans (le_max_left _ L))
  rw [log_exp] at v
  have u : point q A k ≤ k + root A :=
    max_le (le_add_of_nonneg_left (by linarith)) (add_le_add le_rfl (offset_le hq ha))
  have p := (at_point ((exp_pos _).trans_le ha) (q:=q) hk).2.1
  have comp : width q (point q A k) ≤ width q (k+root A) := by
    have t := log_le_log (zero_lt_one.trans_le p) u
    have l := log_nonneg p
    unfold width
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left t (by norm_num)) _) (Nat.cast_nonneg _)
  linarith only [comp,fits C (Nat.cast_nonneg _) hc r hl (by linarith only [v,hq']) k hk]

theorem room {q c C A L : ℝ} (hq : 1000000 ≤ q) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : exp q ≤ A) (hbase : exp (2*(c+C)+log 2) ≤ A) (hl : Good q c L) :
    (copies q:ℝ)*c + C + log 2 ≤ before c C A L - charge q c C (root A) L := by
  let t := max (root A) L
  have hm : root A ≤ t := le_max_left _ _
  have hL : L ≤ t := le_max_right _ _
  have ht : t ≤ root A + L := max_le
    (le_add_of_nonneg_right (by linarith [hl.1])) (le_add_of_nonneg_left (exp_pos _).le)
  have ha' := (exp_pos _).trans_le ha
  have w := (hl.2 t hL).1
  have r := log_le_log (exp_pos _) ((high ha).trans hm)
  rw [log_exp] at r
  have r1 : 1 ≤ log t := by linarith only [hq,r]
  have rl := log_le_log (zero_lt_one.trans_le hl.1) hL
  have hb := log_le_log (exp_pos _) hbase
  have hr := log_le_log (exp_pos (log A/4)) hm
  rw [log_exp] at hb hr
  have htail : tail c L ≤ 2*log L := min_le_left _ _
  have cap : C + log 2 + tail c L ≤ width q t := by
    have g := le_self_pow₀ r1 (show 4 ≠ 0 by decide)
    have z := mul_le_mul_of_nonneg_right hq (pow_nonneg (show 0 ≤ log t by linarith) 4)
    unfold width
    linarith only [hc,hC,htail,rl,hb,hr,g,z,r1]
  have budget := mul_le_mul_of_nonneg_left ht hc.le
  have saved := mul_le_mul_of_nonneg_right (slots hq ha) hc.le
  change _ ≤ C + log 2 + c*(A+L) - (C + log 2 + width q t + tail c L)
  linarith only [cap,w,budget,saved]

#print axioms least
#print axioms at_point
#print axioms slots
#print axioms schedule
#print axioms room
end PrimeOrb.Pulse
