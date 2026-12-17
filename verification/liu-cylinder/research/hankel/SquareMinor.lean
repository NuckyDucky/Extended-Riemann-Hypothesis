import SquareAdjacent
/-! A nonreal node forces a strictly negative consecutive determinant for
an appropriate filtered coefficient sequence. The sign test is separate. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric NumberField ArtinPrimitiveRootsConjecture

/-- A successful determinant along arbitrarily late shifts of one fixed test. -/
def Success (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, 0 ≤ minor a b N p m

/-- A polynomial only needs to be matched on the finite list of relevant
nodes. This leaves its values at other points free, for example at a pole. -/
def Covers (a : ℝ) (b : ℕ → ℂ) (s : Finset ℂ) : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), ∃ (M : ℕ) (r : ℕ → ℝ),
    (∀ z ∈ s.image (node a), read M r z = read N p z) ∧ Success a b M r

def CoversZeros (F : ℂ → ℂ) (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ s : Finset ℂ, (∀ x ∈ s, F x = 0) → Covers a b s

theorem Minors.covers {a : ℝ} {b : ℕ → ℂ} (h : Minors a b) (s : Finset ℂ) :
    Covers a b s :=
  fun N p => ⟨N,p,fun _ _ => rfl,minors_late h N p⟩

theorem Minors.coversZeros {a : ℝ} {b : ℕ → ℂ} (h : Minors a b) (F : ℂ → ℂ) :
    CoversZeros F a b :=
  fun s _ => h.covers s

theorem selected_real_of_covers {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d) (hw : ∀ x ∈ s, 0 < w x)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    (hl : Covers a b s) {x : ℂ} (hx : x ∈ s) (hz : ‖(d:ℂ)*node a x‖ = 1) :
    conj (node a x) = node a x := by
  classical
  by_contra hn
  let z := node a x
  obtain ⟨N₀,hN⟩ := select_pair (s.image (node a)) z
  obtain ⟨p₀,hp₀⟩ := hN 1
  obtain ⟨N,p,he,hs⟩ := hl N₀ p₀
  have hp : isolates (s.image (node a)) z N p 1 :=
    fun y hy => (he y hy).trans (hp₀ y hy)
  unfold Success at hs
  choose n hn' hwin using hs
  obtain ⟨u,f,hu,_,hf,hph⟩ := phase_any hz n
  let m := fun j => n (f j)
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => hn' (f j)) hf.tendsto_atTop
  have hv := projection_limit hd ht hm hph (v:=p) (N:=N) hp hn
  have hlim := ((hv 0).mul (hv 2)).sub ((hv 1).pow 2)
  have h0 : 0 ≤ mass s a z w * (weight a z * u * ((d:ℂ)*z)^0).re *
      (mass s a z w * (weight a z * u * ((d:ℂ)*z)^2).re) -
      (mass s a z w * (weight a z * u * ((d:ℂ)*z)^1).re)^2 := by
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun j => normalized_det (d:=d) (hwin (f j))
  have hz' : conj ((d:ℂ)*z) ≠ (d:ℂ)*z := by
    rw [map_mul,Complex.conj_ofReal]
    exact fun h => hn (mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0) h)
  have hnz : z ≠ 0 := fun h => hn (by change conj z = z; simp [h])
  have hw' : weight a z * u ≠ 0 := by
    intro he
    exact hn (real_and_sign (a:=a) hnz hu (fun e => (hn e).elim)
      (by intro c; rw [he,zero_mul,Complex.zero_re])).1
  have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos (mass_pos a hw hx)) (negative_minor hw' hz')
  change mass s a z w ^ 2 * _ < 0 at hneg
  exact (not_lt_of_ge h0) (by convert hneg using 1; ring)

theorem selected_real {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d) (hw : ∀ x ∈ s, 0 < w x)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    (hl : Minors a b) {x : ℂ} (hx : x ∈ s) (hz : ‖(d:ℂ)*node a x‖ = 1) :
    conj (node a x) = node a x :=
  selected_real_of_covers hd hw ht (hl.covers s) hx hz

theorem selected_sign {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d) (hw : ∀ x ∈ s, 0 < w x)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    (hl : Signs a b) {x : ℂ} (hx : x ∈ s) (ha : x.re < a)
    (he : d = ‖(a:ℂ)-x‖) (hr : conj (node a x) = node a x) :
    0 ≤ (weight a (node a x)).re := by
  obtain ⟨N,hN⟩ := select_pair (s.image (node a)) (node a x)
  obtain ⟨p,hp⟩ := hN 1
  choose m hm hwin using signs_late hl N p
  have ht' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hp' : Tendsto (fun j => ((d:ℂ)*node a x)^m j) atTop (𝓝 1) := by
    simp [positive_phase ha he hr]
  have h1 := projection hd hw ht hx ht' hp' (v:=p) (c:=1) (N:=N) hp hwin
  rw [mark,ite_eq_left hr,map_one,mul_one] at h1
  norm_num [Complex.mul_re,pow_two] at h1
  linarith

theorem left_of_minors {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (ha : D a ≠ 0) (hs : Germ D a b)
    (h : Minors a b) (h' : Signs a b) (x : ℂ) (hx : D x = 0) (hleft : x.re < a) :
    x.im = 0 ∧ x.re ≤ 0 := by
  have hne : (a:ℂ) - x ≠ 0 := sub_ne_zero.mpr (fun he => ha (he.symm ▸ hx))
  let d := ‖(a:ℂ) - x‖
  have hd : 0 < d := norm_pos_iff.mpr hne
  have ht : LocalSeries D a (fun n => -b n) := by
    filter_upwards [hs] with z hz
    simpa only [neg_mul] using hz.neg
  obtain ⟨s,w,hx',hw,ht'⟩ := finite_part hD ha hd ht
  have hx0 := (hx' x).mpr ⟨by rw [mem_closedBall,dist_comm,dist_eq_norm],hx⟩
  have hz : ‖(d:ℂ) * node a x‖ = 1 := by
    rw [norm_mul,Complex.norm_of_nonneg hd.le,node,norm_inv]
    exact mul_inv_cancel₀ hd.ne'
  have hr := selected_real hd hw ht' h hx0 hz
  exact locate hne hr (selected_sign hd hw ht' h' hx0 hleft rfl hr)

theorem line_of_square {s : ℂ} (h : ((s-1/2)^2).im = 0 ∧ ((s-1/2)^2).re ≤ 0) :
    s.re = 1/2 := by
  obtain ⟨hi,hr⟩ := h
  let w : ℂ := s - 1/2
  change (w^2).im = 0 at hi
  change (w^2).re ≤ 0 at hr
  rw [pow_two,Complex.mul_im] at hi
  rw [pow_two,Complex.mul_re] at hr
  have hzero : w.re * w.im = 0 := by nlinarith
  have hw : w.re = 0 := by
    rcases mul_eq_zero.mp hzero with h'|h'
    · exact h'
    · rw [h'] at hr
      nlinarith
  simpa [w,sub_eq_zero] using hw


variable (K : Type) [Field K] [NumberField K]

theorem field_of_minors (h : Minors (9/4) (atTwo K)) (h' : Signs (9/4) (atTwo K)) :
    DedekindZetaRH K := by
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  intro s hl hr hz
  exact line_of_square (left_of_minors (entireD K) hn (germ_of_entire (entireD K) hn)
    h h' _ (match_zero K s hl hr hz) ((square_left hl hr).trans (by norm_num)))

theorem statement_of_minors
    (h : ∀ (L : Type) [Field L] [NumberField L], Minors (9/4) (atTwo L) ∧ Signs (9/4) (atTwo L)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  fun L _ _ => (PaintBlock.entire_iff_field L).mpr (field_of_minors L (h L).1 (h L).2)

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.selected_real
#print axioms FieldTarget.NewtonReview.SquareTest.statement_of_minors
