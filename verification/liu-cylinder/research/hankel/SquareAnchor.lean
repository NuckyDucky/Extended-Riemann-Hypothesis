import LiuMoments
import SquareOne
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology
theorem mixed_excluded_of_success {a d A B R : ℝ} {b : ℕ → ℂ} {N : ℕ} {p : ℕ → ℝ}
    (h : Success a b N p) (ha : A < 0) (hb : 0 < B) (hr : 1 < R)
    (he : Tendsto (fun n => d^n * Q a b N p n - A * R^n) atTop (𝓝 B)) : False := by
  let f (n : ℕ) := d^n * Q a b N p n
  have shift (k : ℕ) : Tendsto (fun n => f (n+k) - A * R^(n+k)) atTop (𝓝 B) :=
    he.comp (tendsto_add_atTop_nat k)
  have hl := (((shift 2).sub ((shift 1).const_mul (2*R))).add
    (he.const_mul (R^2)))
  have hc : Tendsto (fun n => f (n+2) - 2*R*f (n+1) + R^2*f n)
      atTop (𝓝 (B*(R-1)^2)) := by
    convert hl using 1
    · ext n
      simp only [f,pow_add,pow_one]
      ring
    · congr 1
      ring
  have hp := hc.eventually (lt_mem_nhds (mul_pos hb (sq_pos_of_pos (sub_pos.mpr hr))))
  have ht := he.eventually (gt_mem_nhds (show B < B+1 by linarith))
  have hg := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop ((B+1)/(-A)))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hp.and (ht.and hg))
  obtain ⟨n,hn,hw⟩ := h M
  obtain ⟨h1,h2,h3⟩ := hM n hn
  change f n - A * R^n < B+1 at h2
  have h4 := (div_lt_iff₀ (neg_pos.mpr ha)).mp h3
  have hf : f n < 0 := by linarith
  have hm : 0 ≤ f n * f (n+2) - f (n+1)^2 := normalized_det (d:=d) hw
  nlinarith only [hm,mul_neg_of_neg_of_pos hf h1,sq_nonneg (f (n+1)-R*f n)]

theorem mixed_excluded {a d A B R : ℝ} {b : ℕ → ℂ} {N : ℕ} {p : ℕ → ℝ}
    (h : Minors a b) (ha : A < 0) (hb : 0 < B) (hr : 1 < R)
    (he : Tendsto (fun n => d^n * Q a b N p n - A * R^n) atTop (𝓝 B)) : False :=
  mixed_excluded_of_success (minors_late h N p) ha hb hr he
#print axioms mixed_excluded

open Finset Metric
open scoped ComplexConjugate
theorem with_anchor_of_covers {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (hn : ∀ t : ℝ, a ≤ t → D t ≠ 0) (hs : Germ D a b)
    (h : CoversZeros D a b) (y : ℂ) (hy : D y = 0) (hy0 : y.re < 0)
    (x : ℂ) (hx : D x = 0) : x.im = 0 ∧ x.re ≤ 0 := by
  classical
  have real (z : ℂ) (hz : D z = 0) : z.im = 0 ∧ z.re < a := by
    have hi := all_real_of_covers hD (hn a le_rfl) hs h z hz
    refine ⟨hi,lt_of_not_ge fun hg => hn z.re hg ?_⟩
    rw [show (z.re:ℂ) = z from Complex.ext rfl hi.symm,hz]
  obtain ⟨xi,xa⟩ := real x hx
  obtain ⟨yi,ya⟩ := real y hy
  refine ⟨xi,?_⟩
  by_contra! xp
  have xy : x ≠ y := fun e => (ne_of_gt (hy0.trans xp)) (congrArg Complex.re e)
  let d := a-y.re
  have hd : 0 < d := sub_pos.mpr ya
  have ht : LocalSeries D a (fun n => -b n) := by
    filter_upwards [hs] with z hz
    simpa only [neg_mul] using hz.neg
  obtain ⟨s,w,hh,hw,hl⟩ := finite_part hD (hn a le_rfl) hd ht
  have mem (z : ℂ) (hz : D z = 0) (hle : y.re ≤ z.re) : z ∈ s := by
    obtain ⟨hi,ha⟩ := real z hz
    refine (hh z).mpr ⟨?_,hz⟩
    rw [mem_closedBall,dist_comm,dist_eq_norm,show (a:ℂ)-z = ((a-z.re:ℝ):ℂ) by
      apply Complex.ext <;> simp [hi],Complex.norm_of_nonneg (sub_pos.mpr ha).le]
    exact sub_le_sub_left hle a
  have xm := mem x hx (by linarith)
  have ym := mem y hy le_rfl
  let v := node a
  have inj : Set.InjOn v s := by
    intro i _ j _ e
    simpa [v,node] using e
  let g (z : ℂ) : ℂ := if z = x ∨ z = y then 1 else 0
  let P := Lagrange.interpolate s v g
  let N₀ := P.natDegree + 1
  let p₀ := fun i => 2 * ((1/2:ℂ) * P.coeff i).re
  have val₀ (z : ℂ) (hz : z ∈ s) : read N₀ p₀ (node a z) = g z := by
    have hi := (real z ((hh z).mp hz).2).1
    have hv : conj (v z) = v z := by
      simp [v,node,show conj z = z by apply Complex.ext <;> simp [hi]]
    have ev : P.eval (v z) = g z := Lagrange.eval_interpolate_at_node g inj hz
    change read (P.natDegree+1) _ (v z) = _
    unfold p₀
    rw [real_coeff,hv,ev]
    unfold g
    split <;> norm_num [show conj (2:ℂ) = 2 by rw [map_ofNat]]
  obtain ⟨N,p,heq,hsucc⟩ := h s (fun z hz => ((hh z).mp hz).2) N₀ p₀
  have val (z : ℂ) (hz : z ∈ s) : read N p (node a z) = g z :=
    (heq _ (mem_image_of_mem _ hz)).trans (val₀ z hz)
  let A := (w x:ℝ) * (-x.re * ((a-x.re)⁻¹)^2)
  let B := (w y:ℝ) * (-y.re * ((a-y.re)⁻¹)^2)
  let R := d*(a-x.re)⁻¹
  have ha : A < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hw x xm)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos xp) (by have := sub_pos.mpr xa; positivity))
  have hb : 0 < B := mul_pos (by exact_mod_cast hw y ym)
    (mul_pos (neg_pos.mpr hy0) (by have := sub_pos.mpr ya; positivity))
  have hr : 1 < R := by
    rw [show R = d/(a-x.re) by rw [div_eq_mul_inv],lt_div_iff₀ (sub_pos.mpr xa)]
    unfold d
    linarith
  apply mixed_excluded_of_success (d:=d) hsucc ha hb hr
  have he := (Complex.continuous_re.tendsto _).comp (row_error hd hl N p)
  rw [Complex.zero_re] at he
  have lim := he.add_const B
  rw [zero_add] at lim
  apply lim.congr' (.of_forall fun n => ?_)
  simp only [Function.comp_def,Complex.sub_re,Complex.re_sum,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rw [sum_subset (show ({x,y} : Finset ℂ) ⊆ s by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption) (by
    intro z hz he'
    rw [val z hz,show g z = 0 from ite_eq_right (by simpa using he')]
    simp) |>.symm]
  rw [sum_pair xy,val x xm,val y ym,show g x = 1 from ite_eq_left (.inl rfl),
    show g y = 1 from ite_eq_left (.inr rfl),one_pow,mul_one,mul_one]
  change d^n * Q a b N p n - (part a d w n x + part a d w n y) + B = _
  rw [real_part _ _ _ _ xi xa,real_part _ _ _ _ yi ya,
    show d * (a-y.re)⁻¹ = 1 from mul_inv_cancel₀ hd.ne',one_pow,mul_one]
  change d^n * Q a b N p n - (A*R^n+B) + B = _
  ring

theorem with_anchor {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (hn : ∀ t : ℝ, a ≤ t → D t ≠ 0) (hs : Germ D a b)
    (h : Minors a b) (y : ℂ) (hy : D y = 0) (hy0 : y.re < 0)
    (x : ℂ) (hx : D x = 0) : x.im = 0 ∧ x.re ≤ 0 :=
  with_anchor_of_covers hD hn hs (h.coversZeros D) y hy hy0 x hx
#print axioms with_anchor

open NumberField ArtinPrimitiveRootsConjecture
theorem field_anchor (K : Type) [Field K] [NumberField K]
    (h : Minors (9/4) (atTwo K)) (anchor : ∃ y : ℂ, D K y = 0 ∧ y.re < 0) :
    DedekindZetaRH K := by
  obtain ⟨y,hy,hy0⟩ := anchor
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  intro s hl hr hz
  exact line_of_square (with_anchor (entireD K)
    (fun t ht => nonzero_squared K (by linarith)) (germ_of_entire (entireD K) hn)
    h y hy hy0 _ (match_zero K s hl hr hz))
theorem statement_anchor
    (h : ∀ (K : Type) [Field K] [NumberField K], Minors (9/4) (atTwo K))
    (ha : ∀ (K : Type) [Field K] [NumberField K], ∃ y : ℂ, D K y = 0 ∧ y.re < 0) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  fun K _ _ => (PaintBlock.entire_iff_field K).mpr (field_anchor K (h K) (ha K))
#print axioms statement_anchor

open Matrix
def rawQ (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, p i*p j*(b (n+i+j)).re
def scaled (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (t k : ℕ) :=
  a^k * rawQ b N p (t+k)
theorem exactDiff (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (t k : ℕ) :
    LiuMoments.diff (scaled a b N p t) k = a^k * Q a b N p (t+k) := by
  simp only [LiuMoments.diff,scaled,rawQ,Q_real,pow_succ,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show t+(k+1)+i+j=t+k+i+j+1 by omega]
  ring
theorem exactDet (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (t : ℕ) :
    (LiuMoments.H (LiuMoments.diff (scaled a b N p t)) 2).det =
      a^6 * minor a b N p (t+2) := by
  rw [Matrix.det_fin_two]
  norm_num [LiuMoments.H,exactDiff,minor,← Nat.add_assoc]
  ring
theorem infinite_anchor (K : Type) [Field K] [NumberField K]
    (h : Minors (9/4) (atTwo K)) (hi : Set.Infinite {z | D K z = 0}) :
    DedekindZetaRH K := by
  classical
  apply field_anchor K h
  by_contra! he
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  have hs : Germ (D K) (9/4) (atTwo K) := germ_of_entire (entireD K) hn
  have ht : LocalSeries (D K) (9/4) (fun n => -atTwo K n) := by
    filter_upwards [hs] with z hz
    simpa only [neg_mul] using hz.neg
  obtain ⟨s,w,hh,_⟩ := finite_part (entireD K) hn (by norm_num : (0:ℝ)<9/4) ht
  apply hi
  apply s.finite_toSet.subset
  intro z hz
  change D K z = 0 at hz
  have zi := all_real (entireD K) hn hs h z hz
  have ze : (z.re:ℂ) = z := Complex.ext rfl zi.symm
  have zu : z.re < 1/4 := lt_of_not_ge fun e => nonzero_squared K e (ze.symm ▸ hz)
  refine (hh z).mpr ⟨?_,hz⟩
  rw [mem_closedBall,dist_comm,dist_eq_norm,show ((↑((9:ℝ)/4):ℂ)-z) = ((9/4-z.re:ℝ):ℂ) by
    rw [Complex.ofReal_sub,ze],Complex.norm_of_nonneg (by linarith : (0:ℝ) ≤ 9/4-z.re)]
  linarith [he z hz]
#print axioms exactDet
#print axioms infinite_anchor
