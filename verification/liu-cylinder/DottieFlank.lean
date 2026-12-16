import DottieWords

/-! A quantitative obstruction to off-plane returns at a nonzero flank.
No basin or orbit-capture assumption is used. -/
noncomputable section
namespace FieldTarget.Spire
open Real

private theorem close_one (z : ℂ) (n : ℕ) (hs : 2*n*‖z-1‖ < 1) :
    ‖z^n - 1‖ ≤ 2*n*‖z-1‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast at hs ⊢
    have hb : 2*m*‖z-1‖ < 1 := by linarith [norm_nonneg (z-1)]
    have ha := ih hb
    have hm : ‖z^m‖ ≤ 2 := by
      have hh := norm_add_le (z^m-1) 1
      rw [sub_add_cancel,norm_one] at hh
      linarith
    rw [pow_succ,show z^m*z-1 = (z^m-1) + z^m*(z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_right hm (norm_nonneg (z-1))]

private theorem small_power (t : ℝ) (ht : t ≠ 0) (n : ℕ)
    (h : 2*n*|t| < 1) :
    let z := (⟨1,t⟩ : ℂ)
    0 < (z^n).re ∧ (0 < n → 0 < (z^n).im * t) := by
  let z : ℂ := ⟨1,t⟩
  have hb (m : ℕ) (hm : m ≤ n) : 0 < (z^m).re := by
    have hn : ‖z-1‖ = |t| := by
      rw [show z-1 = (t:ℂ) * Complex.I by apply Complex.ext <;> simp [z]]
      simp
    have hu : 2*m*‖z-1‖ < 1 := by
      rw [hn]
      exact lt_of_le_of_lt (by gcongr) h
    have ha := (Complex.abs_re_le_norm (z^m-1)).trans_lt ((close_one z m hu).trans_lt hu)
    rw [Complex.sub_re,Complex.one_re] at ha
    linarith [(abs_lt.mp ha).1]
  refine ⟨hb n le_rfl,?_⟩
  have aux (m : ℕ) (hm : m ≤ n) (hp : 0 < m) : 0 < (z^m).im * t := by
    induction m with
    | zero => omega
    | succ m ih =>
      have hm' : m ≤ n := by omega
      have h0 : 0 ≤ (z^m).im*t := by
        by_cases he : m = 0
        · simp [he]
        · exact (ih hm' (by omega)).le
      have he : (z^(m+1)).im = (z^m).re * t + (z^m).im := by
        rw [pow_succ,Complex.mul_im,show z.re = 1 by rfl,show z.im = t by rfl,mul_one]
      rw [he,add_mul,mul_assoc]
      exact add_pos_of_pos_of_nonneg (mul_pos (hb m hm') (mul_self_pos.mpr ht)) h0
  exact aux n le_rfl

theorem no_real_power (x y : ℝ) (hx : x ≠ 0) (hy : 0 < y) (m : ℕ) (hm : 0 < m)
    (hs : 2*(↑(2*m:ℕ):ℝ)*|x| < y) :
    ((⟨x,y⟩ : ℂ) ^ (2*m)).im ≠ 0 := by
  let t := -x/y
  let z : ℂ := ⟨1,t⟩
  have h₁ : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) hy.ne'
  have h₂ : 2*(↑(2*m:ℕ):ℝ)*|t| < 1 := by
    rw [show |t| = |x|/y by simp [t,abs_div,abs_of_pos hy],
      ← mul_div_assoc,div_lt_one hy]
    exact hs
  have hn : (z^(2*m)).im ≠ 0 :=
    left_ne_zero_of_mul (ne_of_gt ((small_power t h₁ _ h₂).2 (by omega)))
  have hw : (⟨x,y⟩ : ℂ) = (Complex.I * y) * z := by
    apply Complex.ext <;> simp [z,t]
    field_simp
  rw [hw,mul_pow,pow_mul (Complex.I * (y:ℂ)),mul_pow,Complex.I_sq,neg_one_mul,
     ← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_pow,Complex.mul_im,
     Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact mul_ne_zero (by exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hy.ne'))) hn

theorem ordered_words (L : ℂ) (m : ℕ) :
    ∃ u v : List Bool, u.length = 2*m ∧ v.length = 2*m ∧
    ∀ z : H × H, (step (put L))^[2*m] z = (run L u z.1,run L v z.2) := by
  induction m with
  | zero => exact ⟨[],[],rfl,rfl,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨u,v,hu,hv,h⟩ := ih
    refine ⟨u ++ [false,true],v ++ [true,false],by simp [hu,Nat.mul_succ],
      by simp [hv,Nat.mul_succ],?_⟩
    intro z
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,h,append,append]
    exact pair_return _ _ _

theorem flank_planar (x y : ℝ) (hx : x ≠ 0) (hy : 0 < y) (m : ℕ) (hm : 0 < m)
    (hs : 2*(↑(2*m:ℕ):ℝ)*|x| < y) (z : H × H)
    (h : (step (put (⟨x,y⟩ : ℂ)))^[2*m] z = z) : plane z.1 ∧ plane z.2 := by
  obtain ⟨u,v,hu,hv,he⟩ := ordered_words (⟨x,y⟩ : ℂ) m
  rw [he] at h
  have hn := no_real_power x y hx hy m hm hs
  constructor
  · by_contra hh
    apply hn
    rw [← hu]
    exact closure_condition _ _ _ (congrArg Prod.fst h) hh
  · by_contra hh
    apply hn
    rw [← hv]
    exact closure_condition _ _ _ (congrArg Prod.snd h) hh

end FieldTarget.Spire
end
#print axioms FieldTarget.Spire.flank_planar
