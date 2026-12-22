import XiSigned
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace XiTent
open XiTail Real Finset Filter

def Tail (s : Finset ℕ) (w D : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t * (∑ k ∈ s.filter (fun k => t ≤ D k), w k) ≤ B

theorem tail_of_sum (s : Finset ℕ) (w D : ℕ → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hd : ∀ k ∈ s, 0 ≤ D k) : Tail s w D (∑ k ∈ s, w k * D k) := by
  intro t _
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun k => w k * D k)
    (filter_subset (fun k => t ≤ D k) s) (fun k hk _ => mul_nonneg (hw k hk) (hd k hk)))
  refine sum_le_sum fun k hk => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hk).2 (hw k (mem_filter.mp hk).1)

theorem sum_of_tail (s : Finset ℕ) (w D : ℕ → ℝ) {δ B : ℝ} (hδ : 0 < δ) (hb : 0 ≤ B)
    (hw : ∀ k ∈ s, δ ≤ w k) (h : Tail s w D B) (hs : s.Nonempty) :
    ∑ k ∈ s, w k * D k ≤ B*(1+log (∑ k ∈ s, w k) - log δ) := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    obtain ⟨i,hi,hm⟩ := s.exists_min_image D hs
    let u := s.erase i
    have sub : u ⊆ s := erase_subset _ _
    have hw' (j) (hj : j ∈ s) : 0 < w j := hδ.trans_le (hw j hj)
    have hu : Tail u w D B := by
      intro t ht
      exact (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
        (fun j hj _ => (hw' j (mem_filter.mp hj).1).le)) ht.le).trans (h t ht)
    let m := ∑ k ∈ u, w k
    have hi0 := hw' i hi
    have htot : (∑ j ∈ s, w j) = w i + m := (add_sum_erase _ _ hi).symm
    have hpay : D i * (∑ j ∈ s, w j) ≤ B := by
      by_cases hp : 0 < D i
      · have e := h (D i) hp
        rw [filter_eq_self.mpr hm] at e
        exact e
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp)
        (sum_nonneg fun j hj => (hw' j hj).le)).trans hb
    rw [htot] at hpay ⊢
    rw [← add_sum_erase s (fun k => w k * D k) hi]
    change w i * D i + (∑ j ∈ u, w j * D j) ≤ _
    rcases u.eq_empty_or_nonempty with he | he
    · have em : m = 0 := by simp [m,he]
      rw [em,add_zero] at hpay
      rw [he,sum_empty,add_zero,em,add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (log_le_log hδ (hw i hi)) hb]
    have prev := ih u (erase_ssubset hi) (fun j hj => hw j (sub hj)) hu he
    have hx : 0 < m := sum_pos (fun j hj => hw' j (sub hj)) he
    have hy : 0 < w i + m := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hlog
    have hstep : w i / (w i + m) ≤ log (w i + m) - log m := by
      have heq : w i / (w i + m) + m / (w i + m) = 1 := by
        rw [← add_div,div_self hy.ne']
      linarith
    have hcost : w i * D i ≤ B*(w i / (w i + m)) := by
      rw [← mul_div_assoc,le_div_iff₀ hy]
      nlinarith [mul_le_mul_of_nonneg_left hpay hi0.le]
    change (∑ j ∈ u, w j * D j) ≤ B*(1+log m - log δ) at prev
    linarith [mul_le_mul_of_nonneg_left hstep hb]

def normDef (P : ℝ → ℝ) (n k : ℕ) : ℝ :=
  max (P ((n:ℝ)*k)) 0 / √((n:ℝ)*k)
def wt (k : ℕ) : ℝ := 1 / (k:ℝ)

theorem grid_norm (P : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    gridSum P (1/2) n = ∑ k ∈ Ico n (n^2), wt k * normDef P n k := by
  refine sum_congr rfl fun k hk => ?_
  have hk' := (mem_Ico.mp hk).1
  have hn' : 0 < n := by omega
  have hk'' : 0 < k := by omega
  have h : 0 < (n:ℝ)*k := by positivity
  rw [mul_comm (-(1/2:ℝ)),← rpow_def_of_pos h, rpow_neg h.le, ← sqrt_eq_rpow]
  unfold wt normDef
  ring

def positiveEnergy (P : ℝ → ℝ) (n : ℕ) :=
  ∑ k ∈ Ico n (n^2), wt k * normDef P n k ^ 2

theorem one_sided_CS (P : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    gridSum P (1/2) n ^ 2 ≤ (∑ k ∈ Ico n (n^2), wt k) * positiveEnergy P n := by
  rw [grid_norm P hn]
  unfold positiveEnergy
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; unfold wt; positivity
  · intro i _; unfold wt; positivity
  · intro i _; exact le_of_eq (by ring)


theorem harmonic {n : ℕ} (hn : 2 ≤ n) : (∑ k ∈ Ico n (n^2), wt k) ≤ 2*log n := by
  have aux (m : ℕ) (hm : n ≤ m) : (∑ k ∈ Ico n m, wt k) ≤ 2*(log m - log n) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm, Nat.cast_add, Nat.cast_one]
      have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have h := Real.log_le_sub_one_of_pos (div_pos hp (show 0 < (m:ℝ)+1 by positivity))
      rw [log_div hp.ne' (by positivity)] at h
      have e : wt m ≤ 2*(1 - (m:ℝ)/(m+1)) := by
        unfold wt
        field_simp
        linarith
      linarith
  have h := aux (n^2) (by nlinarith)
  rw [Nat.cast_pow,log_pow] at h
  push_cast at h
  linarith

def LargeValues (P : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2, Tail (Ico n (n^2)) wt (normDef P n) ((n:ℝ)^ε)

theorem from_tail (P : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hb : 0 ≤ B)
    (ht : Tail (Ico n (n^2)) wt (normDef P n) B) :
    gridSum P (1/2) n ≤ B*(1+3*log n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (Ico n (n^2)).Nonempty := ⟨n,mem_Ico.mpr ⟨le_rfl,by nlinarith⟩⟩
  have hw (k : ℕ) (hk : k ∈ Ico n (n^2)) : 1/(n:ℝ)^2 ≤ wt k := by
    have hk' := mem_Ico.mp hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact one_div_le_one_div_of_le hk0 (by exact_mod_cast hk'.2.le)
  have hw' : (∑ k ∈ Ico n (n^2), wt k) ≤ n := by
    calc
      _ ≤ ∑ _k ∈ Ico n (n^2), 1/(n:ℝ) := sum_le_sum fun k hk =>
        one_div_le_one_div_of_le hpos (by exact_mod_cast (mem_Ico.mp hk).1)
      _ ≤ (n:ℝ)^2 * (1/n) := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (n^2) n) (by positivity)
      _ = _ := by field_simp
  have hl := log_le_log (sum_pos (fun k hk => (show 0 < 1/(n:ℝ)^2 by positivity).trans_le
    (hw k hk)) hs) hw'
  rw [grid_norm _ hn]
  refine (sum_of_tail _ wt _ (by positivity) hb hw ht hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ hb
  rw [one_div,log_inv,log_pow]
  push_cast
  linarith

theorem absorb {r : ℝ} (hr : 0 < r) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 1+3*log n ≤ (n:ℝ)^r := by
  have he := (isLittleO_log_rpow_atTop hr).def (by norm_num : (0:ℝ)<1/4)
  apply eventually_atTop.1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n h hl
  change 1 ≤ log (n:ℝ) at hl
  simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ log (n:ℝ)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] at h
  linarith

theorem large_iff (P : ℝ → ℝ) : LargeValues P ↔ Critical P := by
  constructor
  · intro h ε he N
    obtain ⟨M,hM⟩ := absorb (by linarith : 0 < ε/2)
    obtain ⟨n,hn,ht⟩ := h (ε/2) (by linarith) (max N M)
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine ⟨n,by omega,(from_tail P (by omega : 2 ≤ n) (by positivity) ht).trans ?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left (hM n (by omega)) (by positivity : 0 ≤ (n:ℝ)^(ε/2)))
    rw [← Real.rpow_add hp,add_halves]
  intro h ε he N
  obtain ⟨n,hn,hg⟩ := h ε he N
  rw [grid_norm _ (by omega : 2 ≤ n)] at hg
  refine ⟨n,hn,fun t ht => le_trans ?_ hg⟩
  exact tail_of_sum _ _ _ (fun k _ => by unfold wt; positivity)
    (fun k _ => div_nonneg (le_max_right _ _) (sqrt_nonneg _)) t ht

theorem energy_to_critical (P : ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2, positiveEnergy P n ≤ (n:ℝ)^ε) :
    Critical P := by
  intro ε he N
  obtain ⟨M,hM⟩ := absorb he
  obtain ⟨n,hn,hg⟩ := h ε he (max N M)
  have hn2 : 2 ≤ n := by omega
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  have hw := (harmonic hn2).trans (show 2*log n ≤ (n:ℝ)^ε by linarith [hM n (by omega)])
  have hs := (one_sided_CS P hn2).trans (mul_le_mul hw hg
    (by unfold positiveEnergy; exact sum_nonneg fun k _ => by unfold wt; positivity) (by positivity))
  refine ⟨n,by omega,?_⟩
  nlinarith [show 0 ≤ (n:ℝ)^ε by positivity]

theorem large_ERH (h : ∀ (L : Type) [Field L] [NumberField L], LargeValues (deficit L 0)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  grid_ERH fun L _ _ => ⟨0,(large_iff _).mp (h L)⟩

#print axioms sum_of_tail
#print axioms one_sided_CS
#print axioms harmonic
#print axioms from_tail
#print axioms large_iff
#print axioms energy_to_critical
#print axioms large_ERH
end XiTent
end
