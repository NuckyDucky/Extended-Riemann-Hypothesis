import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortest clock grid with prescribed sector endpoints

The clock frame and grid interface are from OpenAI math,
Clock/Geometry/Frame and Clock/Geometry/Grid, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We allocate exactly the necessary number of steps separately to each
of the three spans. The lower bound applies to every admissible grid.
-/
namespace FieldTarget.OrbitGrid
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

private structure Walk (l h d : ℝ) (n : ℕ) where
  f : ℕ → ℝ
  start : f 0 = l
  stop : f n = h
  step (i : ℕ) : f i ≤ f (i+1) ∧ f (i+1) - f i ≤ d

noncomputable def steps (d l h : ℝ) : ℕ := ⌈(h-l)/d⌉₊

private theorem segment {l h d : ℝ} (hd : 0 < d) (hl : l ≤ h) :
    Nonempty (Walk l h d (steps d l h)) := by
  let f (i : ℕ) := min (l+i*d) h
  have hs : h-l ≤ steps d l h * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  refine ⟨⟨f,by simp [f,min_eq_left hl],min_eq_right (by linarith only [hs]),?_⟩⟩
  intro i
  unfold f
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · exact min_le_min_right _ (by linarith only [hd])
  · rcases le_total (l + (i:ℝ)*d) h with he | he
    · rw [min_eq_left he]
      linarith only [min_le_left (l+((i:ℝ)+1)*d) h]
    · rw [min_eq_right he]
      linarith only [min_le_right (l+((i:ℝ)+1)*d) h,hd]

private theorem join {l a h d : ℝ} {n m : ℕ}
    (P : Walk l a d n) (Q : Walk a h d m) :
    ∃ R : Walk l h d (n+m), (∀ i ≤ n, R.f i = P.f i) ∧
      ∀ j, R.f (n+j) = Q.f j := by
  let f (i : ℕ) := if i < n then P.f i else Q.f (i-n)
  have right (j : ℕ) : f (n+j) = Q.f j := by simp [f]
  have left (i : ℕ) (hi : i ≤ n) : f i = P.f i := by
    rcases hi.eq_or_lt with rfl | he
    · simp [f,P.stop,Q.start]
    · exact ite_eq_left he
  refine ⟨⟨f,(left 0 (Nat.zero_le _)).trans P.start,(right m).trans Q.stop,?_⟩,left,right⟩
  intro i
  by_cases hi : i < n
  · rw [left i hi.le,left (i+1) hi]
    exact P.step i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
    rw [Nat.add_assoc,right,right]
    exact Q.step j

variable {p : Params}

noncomputable def least (c : Frame p) : ℕ :=
  steps (δ p) (L p) c.openTime + steps (δ p) c.openTime c.closeTime +
    steps (δ p) c.closeTime (H p)

private theorem delta_pos (p : Params) : 0 < δ p := by
  linarith only [rates p]

private theorem count {l h d : ℝ} (hd : 0 < d) (hl : l ≤ h) :
    (h-l)/d ≤ steps d l h ∧ (steps d l h:ℝ) < (h-l)/d+1 :=
  ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hl) hd.le)⟩

/-- At most two steps beyond the unsplit count are ever needed. -/
theorem bounds (c : Frame p) :
    16000*p.m*p.B ≤ least c ∧ least c ≤ 16000*p.m*p.B + 2 := by
  have hd := delta_pos p
  have ht := two_k_mul_a p
  have hspan : (H p-L p)/δ p = 16000*(p.m:ℝ)*p.B := by
    apply (div_eq_iff hd.ne').mpr
    unfold Params.k at ht
    push_cast at ht
    unfold H L δ
    linarith only [ht]
  have hL : L p ≤ c.openTime := by linarith only [rates p,c.output_times]
  have hH : c.closeTime ≤ H p := by linarith only [rates p,c.output_times]
  obtain ⟨l₁,h₁⟩ := count hd hL
  obtain ⟨l₂,h₂⟩ := count hd c.output_times.2.1.le
  obtain ⟨l₃,h₃⟩ := count hd hH
  have he : (c.openTime-L p)/δ p + (c.closeTime-c.openTime)/δ p +
      (H p-c.closeTime)/δ p = 16000*(p.m:ℝ)*p.B := by rw [← hspan]; ring
  have lo : 16000*(p.m:ℝ)*p.B ≤ least c := by
    unfold least
    push_cast
    linarith only [l₁,l₂,l₃,he]
  have hi : (least c:ℝ) < 16000*(p.m:ℝ)*p.B+3 := by
    unfold least
    push_cast
    linarith only [h₁,h₂,h₃,he]
  have hi' : least c < 16000*p.m*p.B+3 := by exact_mod_cast hi
  exact ⟨by exact_mod_cast lo,by omega⟩

set_option exponentiation.threshold 500 in
private theorem size (c : Frame p) : (least c:ℝ) + 3 ≤ exp ((p.B:ℝ)^4) := by
  have hB : 1000000 ≤ p.B := p.q_lower.trans p.B_lower
  have hm : p.B^2 ≤ p.m :=
    (Nat.pow_le_pow_right (by omega : 0 < p.B) (by decide : 2 ≤ 500)).trans p.m_lower
  have hb : 1000000 ≤ (p.B:ℝ) := by exact_mod_cast hB
  have hm' : (p.B:ℝ)^2 ≤ p.m := by exact_mod_cast hm
  have hlarge : 16000*(p.B:ℝ) + 5 ≤ p.m := by nlinarith only [hb,hm']
  have hn : (least c:ℝ) ≤ 16000*(p.m:ℝ)*p.B + 2 := by exact_mod_cast (bounds c).2
  have h₁ : (least c:ℝ) + 3 ≤ (p.m:ℝ)^2 := by
    linarith only [hn,hlarge,hb,mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg p.m)]
  have h₂ : 2*(p.B:ℝ) ≤ (p.B:ℝ)^4 :=
    (show 2*(p.B:ℝ) ≤ (p.B:ℝ)^2 by nlinarith only [hb]).trans
      (pow_le_pow_right₀ (by linarith only [hb]) (by decide : 2 ≤ 4))
  refine h₁.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) p.m_upper 2).trans ?_)
  rw [sq,← exp_add,exp_le_exp]
  linarith only [h₂]

private theorem necessary {c : Frame p} (g : Grid c)
    (i j : Fin (g.n+1)) (h : i ≤ j) :
    steps (δ p) (g.cut i) (g.cut j) ≤ j.val - i.val := by
  have chain (v : ℕ) (hiv : i.val ≤ v) (hv : v ≤ g.n) :
      g.cut ⟨v,Nat.lt_succ_of_le hv⟩ - g.cut i ≤ ((v:ℝ)-i.val)*δ p := by
    induction v,hiv using Nat.le_induction with
    | base => simp
    | succ v _ ih =>
      have hstep := g.small ⟨v,by omega⟩
      change g.cut ⟨v+1,Nat.lt_succ_of_le hv⟩ -
        g.cut ⟨v,by omega⟩ ≤ δ p at hstep
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ih (by omega),hstep]
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub h,(div_le_iff₀ (delta_pos p))]
  exact chain j.val h (Nat.le_of_lt_succ j.isLt)

/-- The floor on the number of bins follows from the two mandatory cuts. -/
theorem minimal {c : Frame p} (g : Grid c) : least c ≤ g.n := by
  obtain ⟨i,hi⟩ := g.has_openTime
  obtain ⟨j,hj⟩ := g.has_closeTime
  have hij : i ≤ j := le_of_not_gt (fun h => c.output_times.2.1.not_ge
    (by rw [← hi,← hj]; exact g.mono h.le))
  have h₁ := necessary g 0 i (Fin.zero_le _)
  have h₂ := necessary g i j hij
  have h₃ := necessary g j (Fin.last _) (Fin.le_last _)
  rw [g.first,hi,Fin.val_zero] at h₁
  rw [hi,hj] at h₂
  rw [hj,g.last,Fin.val_last] at h₃
  unfold least
  omega

/-- The grid achieves the count bound with no further subdivision. -/
theorem optimal (c : Frame p) :
    ∃ g : Grid c, g.n = least c ∧ ∀ h : Grid c, g.n ≤ h.n := by
  have hd := delta_pos p
  have hL : L p ≤ c.openTime := by linarith only [rates p,c.output_times]
  have hH : c.closeTime ≤ H p := by linarith only [rates p,c.output_times]
  let n := steps (δ p) (L p) c.openTime
  let m := steps (δ p) c.openTime c.closeTime
  let r := steps (δ p) c.closeTime (H p)
  obtain ⟨P⟩ := segment hd hL
  obtain ⟨Q⟩ := segment hd c.output_times.2.1.le
  obtain ⟨R⟩ := segment hd hH
  obtain ⟨U,_,hu⟩ := join P Q
  obtain ⟨V,hv,_⟩ := join U R
  change Walk (L p) (H p) (δ p) (n+m+r) at V
  have hmono : Monotone V.f := monotone_nat_of_le_succ fun i => (V.step i).1
  refine ⟨⟨n+m+r,size c,fun i => V.f i.val,fun _ _ h => hmono h,
    V.start,V.stop,fun i => (V.step i.val).2,?_,?_⟩,rfl,fun h => minimal h⟩
  · exact ⟨⟨n,by omega⟩,(hv n (Nat.le_add_right n m)).trans
      ((by simpa only [Nat.add_zero] using hu 0 : U.f n = Q.f 0).trans Q.start)⟩
  · exact ⟨⟨n+m,by omega⟩,(hv _ le_rfl).trans U.stop⟩

end FieldTarget.OrbitGrid

#print axioms FieldTarget.OrbitGrid.bounds
#print axioms FieldTarget.OrbitGrid.minimal
#print axioms FieldTarget.OrbitGrid.optimal
