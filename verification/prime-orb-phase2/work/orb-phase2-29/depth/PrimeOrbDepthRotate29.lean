import PrimeOrbDepthLink29

/-!
# Averaging the initial placement

Position vertices in adjacent pairs, then rotate the entire block.
An internal chord costs at most the mean fee at any terminal.
The sum of that mean over at most 4K dart constraints gives cap K.
-/
noncomputable section
namespace PrimeOrb.Depth
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {N a b t K : ℕ}

def rot (N t a : ℕ) : ℕ := if a+t < N then a+t else a+t-N

theorem rot_lt (ht : t < N) (ha : a < N) : rot N t a < N := by
  unfold rot
  split <;> omega

theorem rot_inj (t : ℕ) (ha : a < N) (hb : b < N)
    (h : rot N t a = rot N t b) : a = b := by
  unfold rot at h
  split_ifs at h <;> omega

theorem rot_fee (ht : t < N) (ha : a < N) (hb : b < N) :
    fee N (rot N t a) (rot N t b) = fee N a b := by
  have dich : Nat.dist (rot N t a) (rot N t b) = Nat.dist a b ∨
      Nat.dist (rot N t a) (rot N t b) + Nat.dist a b = N := by
    unfold Nat.dist rot
    split_ifs <;> omega
  unfold fee
  rcases dich with h|h
  · rw [h]
  · rw [show N - Nat.dist (rot N t a) (rot N t b) = Nat.dist a b by omega,
        show N - Nat.dist a b = Nat.dist (rot N t a) (rot N t b) by omega,mul_comm]

theorem sum_rot (ht : t < N) (f : ℕ → ℕ) :
    ∑ a ∈ range N, f (rot N t a) = ∑ a ∈ range N, f a := by
  apply sum_bij (fun a _ => rot N t a)
  · exact fun a h => mem_range.mpr (rot_lt ht (mem_range.mp h))
  · exact fun a ha b hb => rot_inj t (mem_range.mp ha) (mem_range.mp hb)
  · intro b hb
    rw [mem_range] at hb
    refine ⟨if t ≤ b then b-t else b+N-t, ?_, ?_⟩
    · rw [mem_range]
      split <;> omega
    · unfold rot
      split_ifs <;> omega
  · exact fun _ _ => rfl

def total (N : ℕ) := ∑ i ∈ range N, fee N i 0

theorem total_eq (N : ℕ) : 6*total N + N = N^3 := by
  have aux (n : ℕ) : 2*(∑ i ∈ range n, i) + n = n^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith only [ih]
  induction N with
  | zero => simp [total]
  | succ N ih =>
    have step : total (N+1) = total N + (∑ i ∈ range N, i) + N := by
      unfold total
      rw [sum_range_succ, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have : i < N := mem_range.mp hi
        simp only [fee, Nat.dist, Nat.sub_zero, Nat.zero_sub, add_zero]
        rw [show N+1-i = N-i+1 by omega,mul_add,mul_one]
      · simp [fee,Nat.dist]
    rw [step]
    nlinarith only [ih,aux N]

theorem terminal_total (ha : a < N) (hb : b < N) :
    ∑ t ∈ range N, fee N (rot N t a) b = total N := by
  calc
    _ = ∑ t ∈ range N, fee N (rot N a t) b := by
      exact sum_congr rfl fun t _ => by rw [show rot N t a = rot N a t by simp [rot,add_comm]]
    _ = ∑ t ∈ range N, fee N (rot N b t) b :=
      (sum_rot ha (fun i => fee N i b)).trans (sum_rot hb (fun i => fee N i b)).symm
    _ = total N := sum_congr rfl fun t ht => by
      have h := rot_fee hb (mem_range.mp ht) (show 0 < N by omega)
      simpa [show rot N b 0 = b by simp [rot,hb]] using h

theorem internal_total (ha : a < K) (hb : b < K) :
    ∑ t ∈ range (4*K), fee (4*K) (rot (4*K) t (a/2)) (rot (4*K) t (b/2))
      ≤ total (4*K) := by
  have hN : 0 < K := by omega
  have bound : fee (4*K) (a/2) (b/2) ≤ 2*K*K := by
    have hd : 2 * Nat.dist (a/2) (b/2) ≤ K := by unfold Nat.dist; omega
    unfold fee
    refine (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans ?_
    calc
      _ = (2*Nat.dist (a/2) (b/2)) * (2*K) := by ring
      _ ≤ K * (2*K) := Nat.mul_le_mul_right _ hd
      _ = _ := by ring
  calc
    _ ≤ ∑ _ ∈ range (4*K), 2*K*K := sum_le_sum fun t ht => by
      rw [rot_fee (mem_range.mp ht) (by omega) (by omega)]
      exact bound
    _ = 4*K*(2*K*K) := by rw [sum_const,card_range,smul_eq_mul]
    _ ≤ total (4*K) := by
      have h : 1 ≤ K*K := Nat.mul_pos hN hN
      nlinarith only [total_eq (4*K), Nat.mul_le_mul_left K h]

def cap (K : ℕ) := total (4*K)

theorem cap_eq (K : ℕ) : cap K = (32*K^3-2*K)/3 := by
  have e : 6*cap K + 4*K = 64*K^3 := by
    rw [cap,total_eq]
    ring
  omega

theorem cap_bound (K : ℕ) : cap K ≤ 12*K^3 := by
  rw [cap_eq]
  omega

/-- The selected rotation is common to all sites and both classes of constraints. -/
theorem pick {I : Type} {s : ℕ} (T : Finset I) (count : T.card+s ≤ 4*K)
    (a b : I → ℕ) (c : Fin s → ℕ) (ha : ∀ i, a i < K) (hb : ∀ i, b i < K)
    (hc : ∀ i, c i < K) (hK : 0 < K) :
    ∃ t < 4*K,
      (∑ i ∈ T, fee (4*K) (rot (4*K) t (a i/2)) (rot (4*K) t (b i/2))) +
      (∑ i : Fin s, fee (4*K) (rot (4*K) t (c i/2)) i.val) ≤ cap K := by
  let g t i := fee (4*K) (rot (4*K) t (a i/2)) (rot (4*K) t (b i/2))
  let h t (i : Fin s) := fee (4*K) (rot (4*K) t (c i/2)) i.val
  have avg : (∑ t ∈ range (4*K), ((∑ i ∈ T, g t i) + (∑ i, h t i))) ≤
      ∑ _ ∈ range (4*K), cap K := by
    rw [sum_add_distrib, sum_comm (s := range (4*K)) (t := T),
      sum_comm (s := range (4*K)) (t := (univ : Finset (Fin s)))]
    calc
      _ ≤ (∑ _ ∈ T, cap K) + (∑ _ : Fin s, cap K) := by
        refine Nat.add_le_add (sum_le_sum fun i _ => internal_total (ha i) (hb i)) ?_
        refine sum_le_sum fun i _ => le_of_eq ?_
        have hi := hc i
        exact terminal_total (a := c i/2) (b := i.val) (by omega) (by omega)
      _ ≤ _ := by
        simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,card_range,← add_mul]
        exact Nat.mul_le_mul_right _ count
  by_contra! no
  exact (not_lt_of_ge avg) (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    (fun t ht => no t (mem_range.mp ht)))

end PrimeOrb.Depth
end

#print axioms PrimeOrb.Depth.pick
#print axioms PrimeOrb.Depth.cap_eq
#print axioms PrimeOrb.Depth.internal_total
#print axioms PrimeOrb.Depth.terminal_total
