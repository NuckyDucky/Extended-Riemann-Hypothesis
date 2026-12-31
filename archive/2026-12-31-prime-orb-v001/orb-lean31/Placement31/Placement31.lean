import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
noncomputable section
open Filter
open scoped Topology
namespace PrimeOrb.Placement
def lam (J c : ℝ) := 2*J+98+c^2*J
def beta (J c : ℝ) := 1-(J-1)/lam J c
def R (Q : ℝ) (n : ℕ) := (n:ℝ)*Q
def N (J c Q : ℝ) (n : ℕ) := ⌈c*J*R Q n⌉₊
def valid (J c Q : ℝ) (n : ℕ) (r : ℝ) :=
  1 ≤ N J c Q n ∧ -R Q n+c ≤ r ∧ r ≤ R Q n-((N J c Q n:ℝ)-1)*c
def pos (J Q : ℝ) (n : ℕ) (r : ℝ) := (2*J+99)*R Q n-r
variable {J c Q : ℝ} {G : ℝ → ℝ} {m : ℕ → ℝ → ℝ} {D C : ℝ}

theorem log_position (n : ℕ) (r : ℝ) :
    Real.log ((Real.exp (J*R Q n))^2 * (Real.exp (R Q n))^100) - r - R Q n =
      pos J Q n r := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
  unfold pos
  push_cast
  ring

theorem span (n : ℕ) (t : ℝ) :
    (∃ r, valid J c Q n r ∧ t=pos J Q n r) ↔
      1 ≤ N J c Q n ∧ (2*J+98)*R Q n + ((N J c Q n:ℝ)-1)*c ≤ t ∧
      t ≤ (2*J+100)*R Q n-c := by
  unfold valid pos
  constructor
  · rintro ⟨r,⟨h,h₁,h₂⟩,rfl⟩
    exact ⟨h,by linarith,by linarith⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨(2*J+99)*R Q n-t,⟨h,by linarith,by linarith⟩,by ring⟩

theorem cover (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2) (n₀ : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, n₀ ≤ n ∧ ∃ r, valid J c Q n r ∧ t=pos J Q n r ∧
      lam J c*R Q n ≤ t ∧ t < lam J c*R Q n + lam J c*Q := by
  have hj : 0<J := by linarith
  have hl : 0<lam J c := by unfold lam; positivity
  have hd : 0<(2-c^2*J)*Q := mul_pos (by linarith) hQ
  let k := max (n₀+1) ⌈(lam J c*Q+c)/((2-c^2*J)*Q)⌉₊
  filter_upwards [eventually_ge_atTop ((k:ℝ)*(lam J c*Q))] with t ht
  let n := ⌊t/(lam J c*Q)⌋₊
  have kn : k ≤ n := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ht)
  have hn : n₀+1 ≤ n := (le_max_left _ _).trans kn
  have hnp : 0<n := by omega
  have hr : 0<R Q n := by unfold R; positivity
  have hp := mul_pos (mul_pos hc hj) hr
  have hN : 1 ≤ N J c Q n := Nat.ceil_pos.mpr hp
  have hceil : (N J c Q n:ℝ) < c*J*R Q n+1 := Nat.ceil_lt_add_one hp.le
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 : lam J c*R Q n ≤ t := by
    have e : (n:ℝ) ≤ t/(lam J c*Q) := Nat.floor_le (by positivity)
    unfold R
    linarith [(le_div_iff₀ (by positivity)).mp e]
  have h2 : t < lam J c*R Q n+lam J c*Q := by
    have e : t < ((n:ℝ)+1)*(lam J c*Q) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    unfold R
    linarith
  have e : (lam J c*Q+c)/((2-c^2*J)*Q) ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans kn))
  have gap := (div_le_iff₀ hd).mp e
  have h3 : t ≤ (2*J+100)*R Q n-c := by
    unfold lam at gap h2
    unfold R at h2 ⊢
    linarith
  have h4 : (2*J+98)*R Q n+((N J c Q n:ℝ)-1)*c ≤ t := by
    unfold lam at h1
    linarith [mul_lt_mul_of_pos_right hceil hc]
  obtain ⟨r,hv,he⟩ := (span (J:=J) (c:=c) (Q:=Q) n t).mpr ⟨hN,h4,h3⟩
  exact ⟨n,by omega,r,hv,he,h1,h2⟩

#print axioms log_position
#print axioms span
#print axioms cover

lemma negligible (hJ : 100000 ≤ J) (hQ : 0<Q) (D : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, D*Real.exp ((1-100*J)*R Q n) ≤ δ*Real.exp ((1-J)*R Q n) := by
  have hj : 0<J := by linarith
  have hp : 0<δ*99*J*Q := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (D/(δ*99*J*Q))
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh := (div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr hn))
  have h1 : D ≤ δ*Real.exp (99*J*R Q n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hd.le)
    unfold R
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((1-100*J)*R Q n)).le
  rw [mul_assoc,← Real.exp_add,show 99*J*R Q n+(1-100*J)*R Q n=(1-J)*R Q n by ring] at h2
  exact h2

lemma lift_bound (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2)
    (herr : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      G (pos J Q n r) - m n r ≤ D*Real.exp ((1-100*J)*R Q n))
    {δ : ℝ} (hd : 0<δ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r → m n r ≤ δ*Real.exp ((1-J)*R Q n)) :
    ∀ᶠ t : ℝ in atTop, max (G t) 0 ≤
      (2*δ*Real.exp ((J-1)*Q))*Real.exp ((beta J c-1)*t) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((herr.and hm).and (negligible hJ hQ D hd))
  filter_upwards [cover hJ hc hQ hρ k] with t ht
  obtain ⟨n,hn,r,hv,he,_,hi⟩ := ht
  obtain ⟨⟨ha,hb⟩,hd'⟩ := hk n hn
  have h0 : G t ≤ 2*δ*Real.exp ((1-J)*R Q n) := by
    rw [he]
    linarith [ha r hv,hb r hv]
  have hj : 0<J := by linarith
  have hl : 0<lam J c := by unfold lam; positivity
  have hs : (1-J)*R Q n ≤ (J-1)*Q + (beta J c-1)*t := by
    unfold beta
    have h1 := mul_le_mul_of_nonneg_left hi.le (show 0≤J-1 by linarith)
    field_simp
    linarith
  refine max_le (h0.trans ?_) (by positivity)
  rw [mul_assoc (2*δ),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)

theorem transfer (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2)
    (herr : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      G (pos J Q n r) - m n r ≤ D*Real.exp ((1-100*J)*R Q n))
    (hm : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r → m n r ≤ C*Real.exp ((1-J)*R Q n)) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in atTop, G t ≤ K*Real.exp ((beta J c-1)*t) := by
  have hd : 0 < |C| + 1 := by positivity
  have hg := lift_bound hJ hc hQ hρ herr hd (hm.mono fun n h r hr =>
    (h r hr).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.exp_pos _).le))
  exact ⟨_,hg.mono fun t ht => (le_max_left _ _).trans ht⟩

theorem small (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2)
    (herr : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      G (pos J Q n r) - m n r ≤ D*Real.exp ((1-100*J)*R Q n))
    (hm : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      max (m n r) 0 ≤ ε*Real.exp ((1-J)*R Q n)) :
    Tendsto (fun t => Real.exp (-(beta J c-1)*t)*max (G t) 0) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(4*Real.exp ((J-1)*Q))
  have hd : 0<δ := by unfold δ; positivity
  have hg := lift_bound hJ hc hQ hρ herr hd ((hm δ hd).mono fun n h r hr =>
    (le_max_left _ _).trans (h r hr))
  filter_upwards [hg] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) ?_
  rw [neg_mul,Real.exp_neg]
  unfold δ
  field_simp
  linarith
#print axioms negligible
#print axioms lift_bound
#print axioms transfer
#print axioms small

end PrimeOrb.Placement
