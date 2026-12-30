import XiRows

/-! Count a center only when the lower level persists throughout
its clipped neighborhood. The threshold may vary with the grid. -/
noncomputable section
namespace XiTent
open XiTail FieldTarget NumberField Finset Real Filter ArtinPrimitiveRootsConjecture

open scoped Classical
variable (K : Type) [Field K] [NumberField K]

def constant := (neighbours K).choose
theorem constant_pos : 0 < constant K := (neighbours K).choose_spec.1

def broad (D : ℕ → ℕ → ℝ) (n : ℕ) (s : ℝ) (k : ℕ) : Prop :=
    ∀ j ∈ Ico n (n^2),
    |(j:ℝ) - k| ≤ 4*s*√((n:ℝ)*k)/(constant K*n) → s ≤ D n j

def centers (D : ℕ → ℕ → ℝ) (n : ℕ) (s : ℝ) : Finset ℕ := by
  classical
  exact (Ico n (n^2)).filter (broad K D n s)

def Blocks (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2, ∀ s : ℝ, 0 < s →
    tolerance K n / 2 ≤ s → s * (∑ k ∈ centers K D n s, wt k) ≤ (n:ℝ)^ε

theorem centers_sub (D : ℕ → ℕ → ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    centers K D n s ⊆ (Ico n (n^2)).filter (fun k => s ≤ D n k) := by
  intro k hk
  have hc := constant_pos K
  obtain ⟨hi,h⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hi,h k hi (by rw [sub_self,abs_zero]; positivity)⟩

theorem sites_sub {D : ℕ → ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ k ∈ Ico n (n^2), |normDef (deficit K 0) n k - D n k| ≤ tolerance K n / 2)
    {t : ℝ} (ht : 0 < t) (hl : 2*tolerance K n ≤ t) :
    (Ico n (n^2)).filter (fun k => t ≤ normDef (deficit K 0) n k) ⊆ centers K D n (t/4) := by
  intro k hk
  obtain ⟨hi,hk'⟩ := mem_filter.mp hk
  apply mem_filter.mpr
  refine ⟨hi,?_⟩
  unfold broad
  intro j hj hr
  rw [show 4*(t/4) = t by ring] at hr
  have hp := (neighbours K).choose_spec.2 n k j hn hi hj t ht hk' hr
  linarith [(abs_le.mp (hd j hj)).2]

theorem blocks_of_large {D : ℕ → ℕ → ℝ} (hd : Tracks K D)
    (h : LargeValues (deficit K 0)) : Blocks K D := by
  have h' : FrequentSmall D := by
    apply transfer K (D:=normDef (deficit K 0)) _ h
    filter_upwards [hd] with n hn k hk
    have hv := hn k hk
    linarith [(abs_le.mp hv).1,abs_nonneg (normDef (deficit K 0) n k - D n k)]
  intro ε he N
  obtain ⟨n,hn,ht⟩ := h' ε he N
  refine ⟨n,hn,fun s hs _ => le_trans ?_ (ht s hs)⟩
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (centers_sub K D n hs)
    (fun i _ _ => by unfold wt; positivity)) hs.le

theorem blocks_iff {D : ℕ → ℕ → ℝ} (hd : Tracks K D) :
    Blocks K D ↔ LargeValues (deficit K 0) := by
  refine ⟨?_,blocks_of_large K hd⟩
  intro h ε he N
  have hr := (tendsto_rpow_atTop (show 0 < ε/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨M,hm⟩ := eventually_atTop.1 ((hd.and (scale_small K he)).and
    (hr.eventually (eventually_ge_atTop 4)))
  obtain ⟨n,hn,hg⟩ := h (ε/2) (by linarith) (max N M)
  obtain ⟨⟨hD,hb,_⟩,hp⟩ := hm n (by omega)
  change 4 ≤ (n:ℝ)^(ε/2) at hp
  have hn2 : 2 ≤ n := by omega
  refine ⟨n,by omega,?_⟩
  intro t ht
  rcases le_total t (2*tolerance K n) with hl | hl
  · have hw := (sum_le_sum_of_subset_of_nonneg (f:=wt)
        (filter_subset (fun k => t ≤ normDef (deficit K 0) n k) (Ico n (n^2)))
        (fun i _ _ => by unfold wt; positivity)).trans (harmonic hn2)
    have hs := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
    refine (mul_le_mul_of_nonneg_left hw ht.le).trans (le_trans ?_ hb)
    nlinarith
  have hu := sum_le_sum_of_subset_of_nonneg (f:=wt) (sites_sub K hn2 hD ht hl)
    (fun i _ _ => by unfold wt; positivity)
  refine (mul_le_mul_of_nonneg_left hu ht.le).trans ?_
  have he' := hg (t/4) (by linarith) (by linarith)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eq : (n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) = (n:ℝ)^ε := by rw [← Real.rpow_add hn0,add_halves]
  linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (n:ℝ)^(ε/2) by positivity)]

theorem block_ERH (h : ∀ (L : Type) [Field L] [NumberField L], Blocks L (rowNorm L)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  large_ERH fun L _ _ => (blocks_iff L (row_tracks L)).mp (h L)

#print axioms centers_sub
#print axioms sites_sub
#print axioms blocks_iff
#print axioms block_ERH
end XiTent
end
