import OrbWindow

/-!
## Selecting a common price interval

The bins count actual logarithmic centers. The threshold concerns only
the smaller windows about the selected centers, within one direction.
-/
noncomputable section
namespace OrbArithmetic.Windows
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open Filter Real Topology NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open private hi hi_pos lo lo_pos ratio centers seed_pool count covered bounds mid from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
open scoped Classical
variable {q d : ℕ} {P : ScaleParams} {wa : Nat.Primes → ℝ}

lemma bin (F : Finset ℝ) {x L span need : ℝ}
    (hs : 0 < span) (hl : 0 ≤ L) (hn : 0 ≤ need)
    (hr : ∀ z ∈ F, z ∈ Set.Icc x (x+L))
    (hc : (L/span+1)*need ≤ (F.card:ℝ)) :
    ∃ (Z : Finset ℝ) (u : ℝ), Z ⊆ F ∧ need ≤ (Z.card:ℝ) ∧
      ∀ z ∈ Z, z ∈ Set.Icc u (u+span) := by
  let f (z : ℝ) := ⌊(z-x)/span⌋₊
  let J := Finset.range (⌊L/span⌋₊+1)
  have ht : J.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hf : ∀ z ∈ F, f z ∈ J := by
    intro z hz
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(hr z hz).2]) hs.le))
  have hb : J.card • need ≤ ∑ _z ∈ F, (1:ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    refine le_trans ?_ hc
    unfold J
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.floor_le (div_nonneg hl hs.le)) _) hn
  obtain ⟨j,_,hj⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hf ht hb
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at hj
  refine ⟨_, x + (j:ℝ) * span,Finset.filter_subset (fun z => f z = j) F,hj,?_⟩
  intro z hz
  obtain ⟨hzF,rfl⟩ := Finset.mem_filter.mp hz
  have low := (le_div_iff₀ hs).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hr z hzF).1) hs.le))
  have high := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((z-x)/span))
  unfold f
  constructor <;> linarith only [low,high]

/-- The full finite set of midpoints shifted by log X. -/
def mids (s : Scale q P) : Finset ℝ :=
  s.H.intervals.image (fun i => (log i.1 + log i.2)/2 - log s.X)

theorem mids_card (s : Scale q P) : (mids s).card = s.H.card := count s

theorem mids_cover (s : Scale q P) {z x : ℝ} (hz : z ∈ mids s)
    (hx : x ∈ (Batch.mk .first z).window (radius P)) :
    x*s.X ∈ s.H.carrier :=
  covered s hz (Batch.mem_window.mp hx).1 (Batch.mem_window.mp hx).2

/-- Number of midpoints which sustain this excess on the whole local window. -/
def hotMids (s : Scale q P) (d : ℕ) (wa : Nat.Primes → ℝ) (ex : ℝ) : Finset ℝ :=
  (mids s).filter (Hot s d wa ex)

lemma mids_range (s : Scale q P) {z : ℝ} (hz : z ∈ mids s) :
    z ∈ Set.Icc (log (lo s)) (log (lo s) + 2*log s.b) := by
  have h := bounds s (mids_cover s hz (x := exp z)
    (Batch.mem_window.mpr ⟨exp_pos _,by simp [(radius P).outer_pos.le]⟩))
  have hb := log_le_log (lo_pos s) h.1
  have ht := log_le_log (exp_pos _) h.2
  have gap : log (hi s) - log (lo s) = 2*log s.b := by
    rw [← log_div (hi_pos s).ne' (lo_pos s).ne',ratio,log_pow]
    norm_num
  rw [log_exp] at hb ht
  exact ⟨hb,by linarith⟩

lemma choose_cluster (s : Scale q P) {ex span need : ℝ}
    (hs : 0 < span) (hn : 0 ≤ need)
    (hc : (2*log s.b/span+1)*need ≤ ((hotMids s d wa ex).card:ℝ)) :
    Cluster s d wa ex span need := by
  have hb : 1 ≤ (s.b:ℝ) := by exact_mod_cast s.b_pos
  obtain ⟨Z,u,sub,card,range⟩ := bin (hotMids s d wa ex) hs
    (mul_nonneg (by norm_num) (log_nonneg hb)) hn
    (fun _ h => mids_range s (Finset.mem_filter.mp h).1) hc
  refine ⟨Z,u,card,range,fun _ h => (Finset.mem_filter.mp (sub h)).2,?_⟩
  intro z hz y hy
  exact (seed_pool s).apart (Finset.mem_filter.mp (sub hz)).1
    (Finset.mem_filter.mp (sub hy)).1

lemma full (s : Scale q P) {ex : ℝ}
    (he : ∀ u ∈ s.H.carrier, log q / d + ex / s.m ≤ s.core.weight (u/s.X) wa) :
    hotMids s d wa ex = mids s := by
  refine Finset.filter_true_of_mem ?_
  intro z hz x hx
  have inH := mids_cover s hz hx
  have w := he _ inH
  rw [mul_div_cancel_right₀ _ s.X_pos.ne'] at w
  exact ⟨(bounds s inH).2,w⟩

#print axioms choose_cluster
#print axioms full
end OrbArithmetic.Windows
